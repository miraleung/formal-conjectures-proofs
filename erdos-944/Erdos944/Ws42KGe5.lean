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

/-! # WS42 Part C: Higher-Color (k ≥ 5) Circulant Graph Construction -/

@[expose] public section


namespace WS42KGe5

open SimpleGraph

/-! ## Section 1: Parameters, Cyclic Distance, and Circulant Graph -/

/-- Period length `n_{k,m}` of the Jensen-type coloring. -/
def periodL (k m : ℕ) : ℕ :=
  if k % 2 = 1 then (k - 1) * m else 2 * (k - 1) * m

/-- Number of vertices `N = q * L + 1` of the circulant graph `G_{k,m,q}`. -/
def orderN (k m q : ℕ) : ℕ :=
  q * periodL k m + 1

/-- Parameter `m` chosen large enough for `k ≥ 5` and `r ≥ 1`. -/
def mParam (k r : ℕ) : ℕ :=
  if k = 5 then 18 * r + 20 else 18 * r + 3

/-- Parameter `q = 24 * r + 12` (a multiple of `4`). -/
def qParam (r : ℕ) : ℕ :=
  24 * r + 12

lemma periodL_odd {k m : ℕ} (h : k % 2 = 1) : periodL k m = (k - 1) * m := by
  simp [periodL, h]

lemma periodL_even {k m : ℕ} (h : k % 2 = 0) : periodL k m = 2 * (k - 1) * m := by
  simp [periodL, h]

lemma periodL_pos {k m : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) : 0 < periodL k m := by
  have hk1 : 4 ≤ k - 1 := by omega
  unfold periodL
  split_ifs <;> nlinarith

lemma two_mul_m_dvd_periodL {k m : ℕ} : 2 * m ∣ periodL k m := by
  unfold periodL
  split_ifs with h
  · refine ⟨(k - 1) / 2, ?_⟩
    have : 2 * ((k - 1) / 2) = k - 1 := by omega
    nlinarith
  · refine ⟨k - 1, ?_⟩
    ring

lemma periodL_even_nat {k m : ℕ} : periodL k m % 2 = 0 := by
  obtain ⟨t, ht⟩ := two_mul_m_dvd_periodL (k := k) (m := m)
  rw [ht]
  have : 2 * m * t = 2 * (m * t) := by ring
  omega

lemma two_mul_m_lt_periodL {k m : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) :
    2 * m < periodL k m := by
  have hk1 : 4 ≤ k - 1 := by omega
  unfold periodL
  split_ifs <;> nlinarith

lemma orderN_pos (k m q : ℕ) : 0 < orderN k m q := by
  unfold orderN; omega

/-- Cyclic distance on `ZMod N`. -/
def dN (N : ℕ) (u v : ZMod N) : ℕ :=
  min (v - u).val (u - v).val

lemma dN_comm (N : ℕ) (u v : ZMod N) : dN N u v = dN N v u :=
  min_comm _ _

lemma dN_self (N : ℕ) (u : ZMod N) : dN N u u = 0 := by
  simp [dN]

lemma dN_add_right (N : ℕ) (u v a : ZMod N) : dN N (u + a) (v + a) = dN N u v := by
  simp [dN]

lemma dN_sub_left (N : ℕ) (a u v : ZMod N) : dN N (a - u) (a - v) = dN N u v := by
  have h1 : (a - v) - (a - u) = u - v := by ring
  have h2 : (a - u) - (a - v) = v - u := by ring
  simp [dN, h1, h2, min_comm]

lemma zmod_neg_val {N : ℕ} [NeZero N] (x : ZMod N) (hx : x ≠ 0) :
    (-x).val = N - x.val := by
  have hlt : x.val < N := ZMod.val_lt x
  have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx ((ZMod.val_eq_zero x).mp h0))
  have hsub : ((-x : ZMod N) : ZMod N) = ((N - x.val : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
  rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma dN_natCast_of_le {N : ℕ} [NeZero N] {a b : ℕ} (hab : a ≤ b) (hdiff : b - a ≤ N / 2) :
    dN N (a : ZMod N) (b : ZMod N) = b - a := by
  have hlt : b - a < N := by
    have hN := NeZero.pos N
    omega
  have hba : ((b : ZMod N) - (a : ZMod N)).val = b - a := by
    have : (b : ZMod N) - (a : ZMod N) = ((b - a : ℕ) : ZMod N) := by
      rw [Nat.cast_sub hab]
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  unfold dN
  rw [hba]
  by_cases h0 : b - a = 0
  · have : a = b := by omega
    subst this; simp
  · have hne : (b : ZMod N) - (a : ZMod N) ≠ 0 := by
      intro heq
      have := congrArg ZMod.val heq
      rw [hba, ZMod.val_zero] at this
      exact h0 this
    have hab' : ((a : ZMod N) - (b : ZMod N)).val = N - (b - a) := by
      have : (a : ZMod N) - (b : ZMod N) = -((b : ZMod N) - (a : ZMod N)) := by ring
      rw [this, zmod_neg_val _ hne, hba]
    rw [hab']
    omega

lemma dN_natCast_eq_min {N : ℕ} [NeZero N] {a b : ℕ} (hab : a < b) (hb : b < N) :
    dN N (a : ZMod N) (b : ZMod N) = min (b - a) (N - (b - a)) := by
  have hlt : b - a < N := by omega
  have hba : ((b : ZMod N) - (a : ZMod N)).val = b - a := by
    rw [← Nat.cast_sub (le_of_lt hab), ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hne : (b : ZMod N) - (a : ZMod N) ≠ 0 := by
    intro heq
    have := congrArg ZMod.val heq
    rw [hba, ZMod.val_zero] at this
    omega
  have hab' : ((a : ZMod N) - (b : ZMod N)).val = N - (b - a) := by
    have : (a : ZMod N) - (b : ZMod N) = -((b : ZMod N) - (a : ZMod N)) := by ring
    rw [this, zmod_neg_val _ hne, hba]
  unfold dN
  rw [hba, hab']

/-- Distance set `D_1`: odd distances `< 2 * m`. -/
def InD1 (m d : ℕ) : Prop :=
  d < 2 * m ∧ d % 2 = 1

/-- Distance set `D_2`: shifted intervals by multiples of `L`. -/
def InD2 (k m q d : ℕ) : Prop :=
  ∃ q' < q / 2,
    if k % 2 = 1 then
      2 * m + q' * periodL k m ≤ d ∧ d ≤ (k - 3) * m + 1 + q' * periodL k m
    else
      2 * m + q' * periodL k m ≤ d ∧ d ≤ (k - 4) * m + 2 + q' * periodL k m

/-- Distance set `D_3`: additional shifted intervals for even `k`. -/
def InD3 (k m q d : ℕ) : Prop :=
  k % 2 = 0 ∧ ∃ q' < q / 2,
    (k + 2) * m - 1 + q' * periodL k m ≤ d ∧ d ≤ (2 * k - 4) * m + 1 + q' * periodL k m

/-- Combined circulant distance set `D = D_1 ∪ D_2 ∪ D_3`. -/
def InD (k m q d : ℕ) : Prop :=
  InD1 m d ∨ InD2 k m q d ∨ InD3 k m q d

instance (m d : ℕ) : Decidable (InD1 m d) := by unfold InD1; infer_instance
instance (k m q d : ℕ) : Decidable (InD2 k m q d) := by unfold InD2; infer_instance
instance (k m q d : ℕ) : Decidable (InD3 k m q d) := by unfold InD3; infer_instance
instance (k m q d : ℕ) : Decidable (InD k m q d) := by unfold InD; infer_instance

lemma not_inD_zero {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) : ¬ InD k m q 0 := by
  rintro (⟨_, hodd⟩ | ⟨q', _, h⟩ | ⟨_, q', _, h1, _⟩)
  · omega
  · split_ifs at h <;> omega
  · have : 7 ≤ (k + 2) * m := by nlinarith
    omega

/-- The circulant graph `G_{k,m,q}` on `ZMod (orderN k m q)`. -/
def circGraph (k m q : ℕ) (hk : 5 ≤ k) (hm : 1 ≤ m) :
    SimpleGraph (ZMod (orderN k m q)) where
  Adj u v := InD k m q (dN (orderN k m q) u v)
  symm := ⟨fun _ _ h => by rwa [dN_comm]⟩
  loopless := ⟨fun u h => by rw [dN_self] at h; exact not_inD_zero hk hm h⟩

instance (k m q : ℕ) (hk : 5 ≤ k) (hm : 1 ≤ m) :
    DecidableRel (circGraph k m q hk hm).Adj := fun u v =>
  inferInstanceAs (Decidable (InD k m q (dN (orderN k m q) u v)))

instance instNeZeroOrderN (k m q : ℕ) : NeZero (orderN k m q) :=
  ⟨Nat.ne_of_gt (orderN_pos k m q)⟩

/-- Translation automorphism `x ↦ x + a` of `circGraph`. -/
def shiftIso (k m q : ℕ) (hk : 5 ≤ k) (hm : 1 ≤ m) (a : ZMod (orderN k m q)) :
    circGraph k m q hk hm ≃g circGraph k m q hk hm where
  toEquiv := Equiv.addRight a
  map_rel_iff' := by
    intro u v
    simp [circGraph, dN_add_right]

/-- Reflection-translation automorphism `x ↦ a - x` of `circGraph`. -/
def reflectIso (k m q : ℕ) (hk : 5 ≤ k) (hm : 1 ≤ m) (a : ZMod (orderN k m q)) :
    circGraph k m q hk hm ≃g circGraph k m q hk hm where
  toEquiv := Equiv.subLeft a
  map_rel_iff' := by
    intro u v
    simp [circGraph, dN_sub_left]

lemma card_badEdges_comp_iso {V : Type*} [Fintype V] [DecidableEq V] {α : Type*} [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (e : G ≃g G) (c : V → α) :
    (WS42Common.badEdges G (c ∘ e)).card = (WS42Common.badEdges G c).card := by
  apply Finset.card_bij (fun x _ => Sym2.map e x)
  · intro x hx
    induction x using Sym2.ind with
    | _ u v =>
      rw [WS42Common.mem_badEdges_mk] at hx
      change s(e u, e v) ∈ WS42Common.badEdges G c
      rw [WS42Common.mem_badEdges_mk]
      exact ⟨e.map_rel_iff.mpr hx.1, hx.2⟩
  · intro x _ y _ hxy
    exact Sym2.map.injective e.injective hxy
  · intro y hy
    induction y using Sym2.ind with
    | _ u v =>
      rw [WS42Common.mem_badEdges_mk] at hy
      refine ⟨s(e.symm u, e.symm v), ?_, ?_⟩
      · rw [WS42Common.mem_badEdges_mk]
        exact ⟨e.symm.map_rel_iff.mpr hy.1, by simp [hy.2]⟩
      · change s(e (e.symm u), e (e.symm v)) = s(u, v)
        simp

/-! ## Section 2: Punctured `(k - 1)`-Colorability (Lemma 4.2 / Appendix A) -/

/-- Unified Jensen `(k - 1)`-coloring of `G_{k,m,q} - 0` for all `k ≥ 5`. -/
def jensenColor (k m q : ℕ) (hk : 5 ≤ k) (x : ZMod (orderN k m q)) : Fin (k - 1) :=
  let r0 := (x.val - 1) % periodL k m
  let row := r0 / (2 * m)
  let p := r0 % 2
  ⟨(2 * row + p) % (k - 1), Nat.mod_lt _ (by omega)⟩

/-- Clean existential decomposition of `x.val` for `x ≠ 0`. -/
lemma decomp_val_sub_one {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m)
    {x : ZMod (orderN k m q)} (hx : x ≠ 0) :
    ∃ qx row f p : ℕ,
      x.val = qx * periodL k m + 2 * m * row + f + p + 1 ∧
      (jensenColor k m q hk x).val = (2 * row + p) % (k - 1) ∧
      qx < q ∧ f % 2 = 0 ∧ f ≤ 2 * m - 2 ∧ p < 2 ∧
      (k % 2 = 1 → row < (k - 1) / 2) ∧ (k % 2 = 0 → row < k - 1) := by
  set L := periodL k m
  have hLpos : 0 < L := periodL_pos hk hm
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx ((ZMod.val_eq_zero x).mp h0))
  have hxlt : x.val < q * L + 1 := ZMod.val_lt x
  set qx := (x.val - 1) / L
  set r0 := (x.val - 1) % L
  set row := r0 / (2 * m)
  set rem := r0 % (2 * m)
  set p := r0 % 2
  set f := rem - p
  have hdiv1 : qx * L + r0 = x.val - 1 := by
    have := Nat.div_add_mod (x.val - 1) L
    rw [mul_comm] at this
    exact this
  have hr0_lt : r0 < L := Nat.mod_lt _ hLpos
  have h2m_pos : 0 < 2 * m := by omega
  have hdiv2 : 2 * m * row + rem = r0 := Nat.div_add_mod r0 (2 * m)
  have hrem_lt : rem < 2 * m := Nat.mod_lt _ h2m_pos
  have hp_eq : rem % 2 = p := Nat.mod_mod_of_dvd r0 ⟨m, rfl⟩
  have hqx_lt : qx < q := by
    rw [Nat.div_lt_iff_lt_mul hLpos]
    omega
  refine ⟨qx, row, f, p, ?_, rfl, hqx_lt, ?_, ?_, Nat.mod_lt _ (by omega), ?_, ?_⟩
  · omega
  · omega
  · omega
  · intro hodd
    have hL : L = 2 * m * ((k - 1) / 2) := by
      have h1 : L = (k - 1) * m := periodL_odd hodd
      have h2 : 2 * ((k - 1) / 2) = k - 1 := by omega
      nlinarith
    rw [Nat.div_lt_iff_lt_mul h2m_pos]
    nlinarith
  · intro heven
    have hL : L = 2 * m * (k - 1) := by
      have h1 : L = 2 * (k - 1) * m := periodL_even heven
      linarith
    rw [Nat.div_lt_iff_lt_mul h2m_pos]
    nlinarith

lemma jensenColor_proper_odd {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hodd : k % 2 = 1)
    {x y : ZMod (orderN k m q)} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x.val < y.val)
    (hcol : jensenColor k m q hk x = jensenColor k m q hk y) :
    ¬ InD k m q (dN (orderN k m q) x y) := by
  have hm1 : 1 ≤ m := by omega
  have hL : periodL k m = (k - 1) * m := periodL_odd hodd
  have hLeven : periodL k m % 2 = 0 := periodL_even_nat
  have h2m_lt_L : 2 * m < periodL k m := two_mul_m_lt_periodL hk hm1
  have hL2m : (k - 3) * m + 2 * m = periodL k m := by
    rw [hL]
    have : (k - 3) + 2 = k - 1 := by omega
    nlinarith
  obtain ⟨qx, rowx, fx, px, hx_eq, hcx, hqx, hfx_ev, hfx_le, hpx, hrx_odd, _⟩ :=
    decomp_val_sub_one hk hm1 hx
  obtain ⟨qy, rowy, fy, py, hy_eq, hcy, hqy, hfy_ev, hfy_le, hpy, hry_odd, _⟩ :=
    decomp_val_sub_one hk hm1 hy
  have hrx : rowx < (k - 1) / 2 := hrx_odd hodd
  have hry : rowy < (k - 1) / 2 := hry_odd hodd
  have hval : (2 * rowx + px) % (k - 1) = (2 * rowy + py) % (k - 1) := by
    rw [← hcx, ← hcy, hcol]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
  have hrow_eq : rowx = rowy := by omega
  have hp_eq : px = py := by omega
  subst hrow_eq; subst hp_eq
  have hy_lt : y.val < orderN k m q := ZMod.val_lt y
  have hdN : dN (orderN k m q) x y = min (y.val - x.val) (orderN k m q - (y.val - x.val)) := by
    have := dN_natCast_eq_min (N := orderN k m q) hxy hy_lt
    simpa [ZMod.natCast_zmod_val] using this
  rw [hdN]
  intro hinD
  have hqx_le_qy : qx ≤ qy := by
    by_contra hlt
    push Not at hlt
    have : (qy + 1) * periodL k m ≤ qx * periodL k m :=
      Nat.mul_le_mul_right (periodL k m) hlt
    have : (qy + 1) * periodL k m = qy * periodL k m + periodL k m := by ring
    omega
  set t := qy - qx
  have htL : t * periodL k m + qx * periodL k m = qy * periodL k m := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hqx_le_qy]
  have hdiff_eq : (y.val - x.val) + fx = t * periodL k m + fy := by omega
  by_cases hmin : y.val - x.val ≤ orderN k m q - (y.val - x.val)
  · rw [min_eq_left hmin] at hinD
    rcases hinD with ⟨_, hodd_d⟩ | ⟨q', _, hd2⟩ | ⟨heven, _⟩
    · have : (t * periodL k m) % 2 = 0 := by
        rw [Nat.mul_mod, hLeven]; simp
      omega
    · simp only [hodd, ↓reduceIte] at hd2
      by_cases htq : t ≤ q'
      · have : t * periodL k m ≤ q' * periodL k m := Nat.mul_le_mul_right _ htq
        omega
      · have : (q' + 1) * periodL k m ≤ t * periodL k m := Nat.mul_le_mul_right _ (by omega)
        have : (q' + 1) * periodL k m = q' * periodL k m + periodL k m := by ring
        omega
    · omega
  · rw [min_eq_right (le_of_not_ge hmin)] at hinD
    set d := orderN k m q - (y.val - x.val)
    set s := q - qy + qx
    have hs1 : 1 ≤ s := by omega
    have hsL : s * periodL k m + qy * periodL k m = q * periodL k m + qx * periodL k m := by
      have : s + qy = q + qx := by omega
      nlinarith only [this]
    have hN_eq : orderN k m q = q * periodL k m + 1 := rfl
    have hd_eq : d + fy = s * periodL k m + 1 + fx := by omega
    have hgeL : periodL k m ≤ s * periodL k m := by
      simpa using Nat.mul_le_mul_right (periodL k m) hs1
    rcases hinD with ⟨hlt2m, _⟩ | ⟨q', _, hd2⟩ | ⟨heven, _⟩
    · have : 2 * m ≤ (k - 3) * m := by
        have : 2 ≤ k - 3 := by omega
        nlinarith only [this]
      omega
    · simp only [hodd, ↓reduceIte] at hd2
      by_cases hsq : s ≤ q'
      · have : s * periodL k m ≤ q' * periodL k m := Nat.mul_le_mul_right _ hsq
        omega
      · have : (q' + 1) * periodL k m ≤ s * periodL k m := Nat.mul_le_mul_right _ (by omega)
        have : (q' + 1) * periodL k m = q' * periodL k m + periodL k m := by ring
        omega
    · omega

private lemma int_emod_add_left (a b : ℤ) : (b + a) % b = a % b := by
  rw [add_comm]
  exact Int.add_emod_right a b

/-- Helper for even `k`: row/parity relation when `(2*rowx + px) ≡ (2*rowy + py) (mod 2*s+1)`. -/
private lemma even_color_row_rel {s rowx rowy px py : ℕ}
    (hrx : rowx < 2 * s + 1) (hry : rowy < 2 * s + 1) (hpx : px < 2) (hpy : py < 2)
    (hmod : (2 * rowx + px) % (2 * s + 1) = (2 * rowy + py) % (2 * s + 1)) :
    (rowx = rowy ∧ px = py) ∨
    (px = 0 ∧ py = 1 ∧ (rowy = rowx + s ∨ rowx = rowy + s + 1)) ∨
    (px = 1 ∧ py = 0 ∧ (rowy = rowx + s + 1 ∨ rowx = rowy + s)) := by
  have h1 : (2 * rowx + px) / (2 * s + 1) = 0 ∨ (2 * rowx + px) / (2 * s + 1) = 1 := by
    have hlt : (2 * rowx + px) / (2 * s + 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
    generalize (2 * rowx + px) / (2 * s + 1) = qx at hlt ⊢
    omega
  have h2 : (2 * rowy + py) / (2 * s + 1) = 0 ∨ (2 * rowy + py) / (2 * s + 1) = 1 := by
    have hlt : (2 * rowy + py) / (2 * s + 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
    generalize (2 * rowy + py) / (2 * s + 1) = qy at hlt ⊢
    omega
  have hdx := Nat.div_add_mod (2 * rowx + px) (2 * s + 1)
  have hdy := Nat.div_add_mod (2 * rowy + py) (2 * s + 1)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rw [h1] at hdx <;> rw [h2] at hdy <;> omega

/-- Helper for even `k`: ruling out `InD2` and `InD3` from `d % L`. -/
private lemma even_not_inD23 {k m q d : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) (heven : k % 2 = 0)
    (hdm :
      ((d : ℤ) % (periodL k m : ℤ) ≤ 2 * (m : ℤ) - 1) ∨
      ((2 * (k : ℤ) - 4) * (m : ℤ) + 2 ≤ (d : ℤ) % (periodL k m : ℤ)) ∨
      (((k : ℤ) - 4) * (m : ℤ) + 3 ≤ (d : ℤ) % (periodL k m : ℤ) ∧
        (d : ℤ) % (periodL k m : ℤ) ≤ ((k : ℤ) + 2) * (m : ℤ) - 2)) :
    ¬ InD2 k m q d ∧ ¬ InD3 k m q d := by
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  have hL_int : (periodL k m : ℤ) = (2 * (k : ℤ) - 2) * (m : ℤ) := by
    rw [hL, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  have hLpos : 0 < (periodL k m : ℤ) := by nlinarith only [hL_int, hk, hm]
  have mod_sub : ∀ (q' : ℕ), q' * periodL k m ≤ d → d - q' * periodL k m < periodL k m →
      (d : ℤ) % (periodL k m : ℤ) = (d : ℤ) - (q' : ℤ) * (periodL k m : ℤ) := by
    intro q' hle hlt
    have h1 : (d : ℤ) = ((d - q' * periodL k m : ℕ) : ℤ) + (q' : ℤ) * (periodL k m : ℤ) := by
      omega
    rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  constructor
  · rintro ⟨q', _, hd2⟩
    simp only [show k % 2 ≠ 1 by omega, ↓reduceIte] at hd2
    have hsub_lt : d - q' * periodL k m < periodL k m := by
      have : (k - 4) * m + 2 < 2 * (k - 1) * m := by
        have hk4 : k - 4 < k - 1 := by omega
        nlinarith only [hk4, hm]
      omega
    have hmod := mod_sub q' (by omega) hsub_lt
    have hk4z : ((k - 4 : ℕ) : ℤ) = (k : ℤ) - 4 := by omega
    have hlo : 2 * (m : ℤ) ≤ (d : ℤ) % (periodL k m : ℤ) := by omega
    have hhi : (d : ℤ) % (periodL k m : ℤ) ≤ ((k : ℤ) - 4) * (m : ℤ) + 2 := by
      have : (d : ℤ) ≤ ((k - 4 : ℕ) : ℤ) * (m : ℤ) + 2 + (q' : ℤ) * (periodL k m : ℤ) := by
        exact_mod_cast hd2.2
      nlinarith only [this, hk4z, hmod]
    rcases hdm with h1 | h2 | ⟨h3, _⟩
    · nlinarith only [h1, hlo]
    · nlinarith only [h2, hhi, hk, hm]
    · nlinarith only [h3, hhi]
  · rintro ⟨_, q', _, hd3_lo, hd3_hi⟩
    have h2k4 : (2 * k - 4) * m + 1 < 2 * (k - 1) * m := by
      have : 2 * k - 4 + 2 = 2 * (k - 1) := by omega
      nlinarith only [this, hm]
    have hge : q' * periodL k m ≤ d := by
      have : 1 ≤ (k + 2) * m := by nlinarith only [hk, hm]
      omega
    have hmod := mod_sub q' hge (by omega)
    have h2k4z : ((2 * k - 4 : ℕ) : ℤ) = 2 * (k : ℤ) - 4 := by omega
    have hlo : ((k : ℤ) + 2) * (m : ℤ) - 1 ≤ (d : ℤ) % (periodL k m : ℤ) := by
      have h1 : 1 ≤ (k + 2) * m := by nlinarith only [hk, hm]
      have h2 : (((k + 2) * m - 1 : ℕ) : ℤ) = ((k : ℤ) + 2) * (m : ℤ) - 1 := by
        rw [Nat.cast_sub h1]; push_cast; ring
      have h3 : (((k + 2) * m - 1 : ℕ) : ℤ) + (q' : ℤ) * (periodL k m : ℤ) ≤ (d : ℤ) := by
        exact_mod_cast hd3_lo
      linarith only [h2, h3, hmod]
    have hhi : (d : ℤ) % (periodL k m : ℤ) ≤ (2 * (k : ℤ) - 4) * (m : ℤ) + 1 := by
      have : (d : ℤ) ≤ ((2 * k - 4 : ℕ) : ℤ) * (m : ℤ) + 1 + (q' : ℤ) * (periodL k m : ℤ) := by
        exact_mod_cast hd3_hi
      nlinarith only [this, h2k4z, hmod]
    rcases hdm with h1 | h2 | ⟨_, h3⟩
    · nlinarith only [h1, hlo, hk, hm]
    · nlinarith only [h2, hhi]
    · nlinarith only [h3, hlo]

lemma jensenColor_proper_even {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (heven : k % 2 = 0)
    {x y : ZMod (orderN k m q)} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x.val < y.val)
    (hcol : jensenColor k m q hk x = jensenColor k m q hk y) :
    ¬ InD k m q (dN (orderN k m q) x y) := by
  have hk6 : 6 ≤ k := by omega
  have hm1 : 1 ≤ m := by omega
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  have hLpos : 0 < periodL k m := periodL_pos hk hm1
  have hLeven : (periodL k m : ℤ) % 2 = 0 := by exact_mod_cast periodL_even_nat (k := k) (m := m)
  obtain ⟨qx, rowx, fx, px, hx_eq, hcx, hqx, hfx_ev, hfx_le, hpx, _, hrx_ev⟩ :=
    decomp_val_sub_one hk hm1 hx
  obtain ⟨qy, rowy, fy, py, hy_eq, hcy, hqy, hfy_ev, hfy_le, hpy, _, hry_ev⟩ :=
    decomp_val_sub_one hk hm1 hy
  set s := (k - 2) / 2
  have hk_eq : k - 1 = 2 * s + 1 := by omega
  have hrow_rel := even_color_row_rel (s := s)
    (hk_eq ▸ hrx_ev heven) (hk_eq ▸ hry_ev heven) hpx hpy
    (by rw [← hk_eq, ← hcx, ← hcy, hcol])
  set Δ : ℤ := (y.val : ℤ) - (x.val : ℤ)
  have hL_int : (periodL k m : ℤ) = (2 * (k : ℤ) - 2) * (m : ℤ) := by
    rw [hL, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  have h2ms : (2 : ℤ) * (m : ℤ) * (s : ℤ) = ((k : ℤ) - 2) * (m : ℤ) := by
    have : (2 : ℤ) * (s : ℤ) = (k : ℤ) - 2 := by omega
    nlinarith only [this]
  have hΔ_eq : Δ = ((qy : ℤ) - (qx : ℤ)) * (periodL k m : ℤ) +
      2 * (m : ℤ) * ((rowy : ℤ) - (rowx : ℤ)) + ((py : ℤ) - (px : ℤ)) +
      ((fy : ℤ) - (fx : ℤ)) := by
    have hx' : (x.val : ℤ) = (qx : ℤ) * (periodL k m : ℤ) + 2 * (m : ℤ) * (rowx : ℤ) +
        (fx : ℤ) + (px : ℤ) + 1 := by exact_mod_cast hx_eq
    have hy' : (y.val : ℤ) = (qy : ℤ) * (periodL k m : ℤ) + 2 * (m : ℤ) * (rowy : ℤ) +
        (fy : ℤ) + (py : ℤ) + 1 := by exact_mod_cast hy_eq
    linarith only [hx', hy']
  have hkz : (6 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk6
  have hmz : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hfz : -(2 * (m : ℤ) - 2) ≤ (fy : ℤ) - (fx : ℤ) ∧ (fy : ℤ) - (fx : ℤ) ≤ 2 * (m : ℤ) - 2 := by
    omega
  have hΔ_upper : Δ ≤ ((q : ℤ) - 1) * (periodL k m : ℤ) +
      (k : ℤ) * (m : ℤ) - 1 + (2 * (m : ℤ) - 2) := by
    have hqL : ((qy : ℤ) - (qx : ℤ)) * (periodL k m : ℤ) ≤
        ((q : ℤ) - 1) * (periodL k m : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hterm : 2 * (m : ℤ) * ((rowy : ℤ) - (rowx : ℤ)) + ((py : ℤ) - (px : ℤ)) ≤
        (k : ℤ) * (m : ℤ) - 1 := by
      rcases hrow_rel with ⟨rfl, rfl⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩
      · nlinarith only [hkz, hmz]
      · have hdiff : (rowy : ℤ) - (rowx : ℤ) = (s : ℤ) := by omega
        rw [hdiff, h1, h2]; norm_num; nlinarith only [h2ms, hmz]
      · have hdiff : (rowy : ℤ) - (rowx : ℤ) = -((s : ℤ) + 1) := by omega
        rw [hdiff, h1, h2]; norm_num; nlinarith only [h2ms, hkz, hmz]
      · have hdiff : (rowy : ℤ) - (rowx : ℤ) = (s : ℤ) + 1 := by omega
        rw [hdiff, h1, h2]; norm_num; nlinarith only [h2ms, hmz]
      · have hdiff : (rowy : ℤ) - (rowx : ℤ) = -(s : ℤ) := by omega
        rw [hdiff, h1, h2]; norm_num; nlinarith only [h2ms, hkz, hmz]
    linarith only [hΔ_eq, hqL, hterm, hfz.2]
  have hΔ_mod :
      ((Δ % (periodL k m : ℤ) ≤ 2 * (m : ℤ) - 2 ∧ Δ % 2 = 0) ∨
       ((2 * (k : ℤ) - 4) * (m : ℤ) + 2 ≤ Δ % (periodL k m : ℤ) ∧
         Δ % (periodL k m : ℤ) ≤ (periodL k m : ℤ) - 2) ∨
       (((k : ℤ) - 4) * (m : ℤ) + 3 ≤ Δ % (periodL k m : ℤ) ∧
         Δ % (periodL k m : ℤ) ≤ ((k : ℤ) + 2) * (m : ℤ) - 3)) := by
    have hΔm : Δ % (periodL k m : ℤ) =
        (2 * (m : ℤ) * ((rowy : ℤ) - (rowx : ℤ)) + ((py : ℤ) - (px : ℤ)) +
          ((fy : ℤ) - (fx : ℤ))) % (periodL k m : ℤ) := by
      rw [hΔ_eq, add_assoc, add_assoc, Int.add_comm, Int.add_mul_emod_self_right, ← add_assoc]
    rcases hrow_rel with ⟨hrr, hpp⟩ | ⟨hpx0, hpy1, h3 | h3⟩ | ⟨hpx1, hpy0, h3 | h3⟩
    · have hΔm' : Δ % (periodL k m : ℤ) = ((fy : ℤ) - (fx : ℤ)) % (periodL k m : ℤ) := by
        rw [hΔm, hrr, hpp]; simp
      have hΔ_ev : Δ % 2 = 0 := by
        have h1 : Δ = ((qy : ℤ) - (qx : ℤ)) * (periodL k m : ℤ) + ((fy : ℤ) - (fx : ℤ)) := by
          rw [hΔ_eq, hrr, hpp]; ring
        have hfx2 : (fx : ℤ) % 2 = 0 := by exact_mod_cast hfx_ev
        have hfy2 : (fy : ℤ) % 2 = 0 := by exact_mod_cast hfy_ev
        have hprod2 : (((qy : ℤ) - (qx : ℤ)) * (periodL k m : ℤ)) % 2 = 0 := by
          rw [Int.mul_emod, hLeven]; simp
        omega
      by_cases hfg : (fx : ℤ) ≤ (fy : ℤ)
      · left
        have hlt : (fy : ℤ) - (fx : ℤ) < (periodL k m : ℤ) := by
          nlinarith only [hL_int, hkz, hmz, hfz.2]
        rw [hΔm', Int.emod_eq_of_lt (by omega) hlt]
        exact ⟨hfz.2, hΔ_ev⟩
      · right; left
        have hge : 0 ≤ (periodL k m : ℤ) + ((fy : ℤ) - (fx : ℤ)) := by
          nlinarith only [hL_int, hkz, hmz, hfz.1]
        have heq : ((fy : ℤ) - (fx : ℤ)) % (periodL k m : ℤ) =
            (periodL k m : ℤ) + ((fy : ℤ) - (fx : ℤ)) := by
          rw [← int_emod_add_left, Int.emod_eq_of_lt hge (by omega)]
        rw [hΔm', heq]
        have hfg2 : (fy : ℤ) - (fx : ℤ) ≤ -2 := by omega
        constructor <;> nlinarith only [hL_int, hkz, hmz, hfz.1, hfg2]
    · right; right
      have hval' : 2 * (m : ℤ) * ((rowy : ℤ) - (rowx : ℤ)) + ((py : ℤ) - (px : ℤ)) +
          ((fy : ℤ) - (fx : ℤ)) = ((k : ℤ) - 2) * (m : ℤ) + 1 + ((fy : ℤ) - (fx : ℤ)) := by
        have hdiff : (rowy : ℤ) - (rowx : ℤ) = (s : ℤ) := by omega
        rw [hdiff, hpx0, hpy1]; norm_num; linarith only [h2ms]
      rw [hΔm, hval', Int.emod_eq_of_lt (by nlinarith only [hkz, hmz, hfz.1])
          (by nlinarith only [hL_int, hkz, hmz, hfz.2])]
      constructor <;> nlinarith only [hkz, hmz, hfz.1, hfz.2]
    · right; right
      have hval' : (periodL k m : ℤ) +
          (2 * (m : ℤ) * ((rowy : ℤ) - (rowx : ℤ)) + ((py : ℤ) - (px : ℤ)) +
            ((fy : ℤ) - (fx : ℤ))) = ((k : ℤ) - 2) * (m : ℤ) + 1 + ((fy : ℤ) - (fx : ℤ)) := by
        have hdiff : (rowy : ℤ) - (rowx : ℤ) = -((s : ℤ) + 1) := by omega
        rw [hdiff, hpx0, hpy1]; norm_num; linarith only [hL_int, h2ms]
      rw [hΔm, ← int_emod_add_left, hval',
        Int.emod_eq_of_lt (by nlinarith only [hkz, hmz, hfz.1])
          (by nlinarith only [hL_int, hkz, hmz, hfz.2])]
      constructor <;> nlinarith only [hkz, hmz, hfz.1, hfz.2]
    · right; right
      have hval' : 2 * (m : ℤ) * ((rowy : ℤ) - (rowx : ℤ)) + ((py : ℤ) - (px : ℤ)) +
          ((fy : ℤ) - (fx : ℤ)) = (k : ℤ) * (m : ℤ) - 1 + ((fy : ℤ) - (fx : ℤ)) := by
        have hdiff : (rowy : ℤ) - (rowx : ℤ) = (s : ℤ) + 1 := by omega
        rw [hdiff, hpx1, hpy0]; norm_num; linarith only [h2ms]
      rw [hΔm, hval', Int.emod_eq_of_lt (by nlinarith only [hkz, hmz, hfz.1])
          (by nlinarith only [hL_int, hkz, hmz, hfz.2])]
      constructor <;> nlinarith only [hkz, hmz, hfz.1, hfz.2]
    · right; right
      have hval' : (periodL k m : ℤ) +
          (2 * (m : ℤ) * ((rowy : ℤ) - (rowx : ℤ)) + ((py : ℤ) - (px : ℤ)) +
            ((fy : ℤ) - (fx : ℤ))) = (k : ℤ) * (m : ℤ) - 1 + ((fy : ℤ) - (fx : ℤ)) := by
        have hdiff : (rowy : ℤ) - (rowx : ℤ) = -(s : ℤ) := by omega
        rw [hdiff, hpx1, hpy0]; norm_num; linarith only [hL_int, h2ms]
      rw [hΔm, ← int_emod_add_left, hval',
        Int.emod_eq_of_lt (by nlinarith only [hkz, hmz, hfz.1])
          (by nlinarith only [hL_int, hkz, hmz, hfz.2])]
      constructor <;> nlinarith only [hkz, hmz, hfz.1, hfz.2]
  have hy_lt : y.val < orderN k m q := ZMod.val_lt y
  have hdN : dN (orderN k m q) x y = min (y.val - x.val) (orderN k m q - (y.val - x.val)) := by
    have := dN_natCast_eq_min (N := orderN k m q) hxy hy_lt
    simpa [ZMod.natCast_zmod_val] using this
  rw [hdN]
  intro hinD
  by_cases hmin : y.val - x.val ≤ orderN k m q - (y.val - x.val)
  · rw [min_eq_left hmin] at hinD
    have hΔ_nat : ((y.val - x.val : ℕ) : ℤ) = Δ := by omega
    have hbad := even_not_inD23 (q := q) (d := y.val - x.val) hk6 hm heven (by
      rw [hΔ_nat]
      rcases hΔ_mod with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
      · left; omega
      · right; left; omega
      · right; right; exact ⟨by omega, by omega⟩)
    rcases hinD with ⟨hlt2m, hodd_d⟩ | hd2 | hd3
    · have hmod_eq : Δ % (periodL k m : ℤ) = Δ :=
        Int.emod_eq_of_lt (by omega) (by nlinarith only [hL_int, hkz, hmz, hlt2m, hΔ_nat])
      rcases hΔ_mod with ⟨_, hev⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · omega
      · nlinarith only [h1, hmod_eq, hkz, hmz, hlt2m, hΔ_nat]
      · nlinarith only [h1, hmod_eq, hkz, hmz, hlt2m, hΔ_nat]
    · exact hbad.1 hd2
    · exact hbad.2 hd3
  · rw [min_eq_right (le_of_not_ge hmin)] at hinD
    set d := orderN k m q - (y.val - x.val)
    have hd_int : (d : ℤ) = (q : ℤ) * (periodL k m : ℤ) + 1 - Δ := by
      have : orderN k m q = q * periodL k m + 1 := rfl
      omega
    have hd_ge2m : 2 * (m : ℤ) ≤ (d : ℤ) := by
      nlinarith only [hd_int, hΔ_upper, hL_int, hkz, hmz]
    have hd_mod_eq : (d : ℤ) % (periodL k m : ℤ) =
        (1 - Δ % (periodL k m : ℤ)) % (periodL k m : ℤ) := by
      have h1 : (d : ℤ) = (1 - Δ) + (q : ℤ) * (periodL k m : ℤ) := by linarith only [hd_int]
      rw [h1, Int.add_mul_emod_self_right]
      have h2 := Int.emod_add_mul_ediv Δ (periodL k m : ℤ)
      have h3 : 1 - Δ = (1 - Δ % (periodL k m : ℤ)) +
          (-(Δ / (periodL k m : ℤ))) * (periodL k m : ℤ) := by linarith only [h2]
      rw [h3, Int.add_mul_emod_self_right]
    have hd_in_good :
        ((d : ℤ) % (periodL k m : ℤ) ≤ 2 * (m : ℤ) - 1) ∨
        ((2 * (k : ℤ) - 4) * (m : ℤ) + 2 ≤ (d : ℤ) % (periodL k m : ℤ)) ∨
        (((k : ℤ) - 4) * (m : ℤ) + 3 ≤ (d : ℤ) % (periodL k m : ℤ) ∧
          (d : ℤ) % (periodL k m : ℤ) ≤ ((k : ℤ) + 2) * (m : ℤ) - 2) := by
      set r := Δ % (periodL k m : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg Δ (by omega)
      have hrL : r < (periodL k m : ℤ) := Int.emod_lt_of_pos Δ (by omega)
      rw [hd_mod_eq]
      rcases hΔ_mod with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hr1 : r ≤ 1
        · left
          rw [Int.emod_eq_of_lt (by omega) (by nlinarith only [hL_int, hkz, hmz, hr0])]
          omega
        · right; left
          have heq : (1 - r) % (periodL k m : ℤ) = (periodL k m : ℤ) + (1 - r) := by
            rw [← int_emod_add_left,
              Int.emod_eq_of_lt (by nlinarith only [hL_int, hkz, hmz, h1]) (by omega)]
          rw [heq]; nlinarith only [hL_int, hkz, hmz, h1]
      · left
        have heq : (1 - r) % (periodL k m : ℤ) = (periodL k m : ℤ) + (1 - r) := by
          rw [← int_emod_add_left,
            Int.emod_eq_of_lt (by nlinarith only [hrL]) (by nlinarith only [h1, hkz, hmz])]
        rw [heq]; nlinarith only [hL_int, hkz, hmz, h1]
      · right; right
        have heq : (1 - r) % (periodL k m : ℤ) = (periodL k m : ℤ) + (1 - r) := by
          rw [← int_emod_add_left,
            Int.emod_eq_of_lt (by nlinarith only [hrL]) (by nlinarith only [h1, hkz, hmz])]
        rw [heq]
        constructor <;> nlinarith only [hL_int, hkz, hmz, h1, h2]
    have hbad := even_not_inD23 (q := q) (d := d) hk6 hm heven hd_in_good
    rcases hinD with ⟨hlt2m, _⟩ | hd2 | hd3
    · omega
    · exact hbad.1 hd2
    · exact hbad.2 hd3

/-- Lemma 4.2: Every vertex-deleted subgraph `G_{k,m,q} - v` is `(k - 1)`-colorable. -/
theorem circGraph_punctured_colorable {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m)
    (v : ZMod (orderN k m q)) :
    ∃ c : ZMod (orderN k m q) → Fin (k - 1),
      ∀ x y : ZMod (orderN k m q), x ≠ v → y ≠ v →
        (circGraph k m q hk (by omega)).Adj x y → c x ≠ c y := by
  refine ⟨fun x => jensenColor k m q hk (x - v), ?_⟩
  intro x y hx hy hadj hcol
  have hxv : x - v ≠ 0 := sub_ne_zero.mpr hx
  have hyv : y - v ≠ 0 := sub_ne_zero.mpr hy
  have hadj' : InD k m q (dN (orderN k m q) (x - v) (y - v)) := by
    have : dN (orderN k m q) (x - v) (y - v) = dN (orderN k m q) x y := by
      simpa [sub_eq_add_neg] using dN_add_right (orderN k m q) x y (-v)
    rw [this]; exact hadj
  have hne_val : (x - v).val ≠ (y - v).val := by
    intro heq
    have hxy : x - v = y - v := (ZMod.val_injective _ heq)
    rw [hxy, dN_self] at hadj'
    exact not_inD_zero hk (by omega) hadj'
  rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
  · rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
    · exact jensenColor_proper_even hk hm hev hxv hyv hlt hcol hadj'
    · exact jensenColor_proper_odd hk hm hodd hxv hyv hlt hcol hadj'
  · rw [dN_comm] at hadj'
    rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
    · exact jensenColor_proper_even hk hm hev hyv hxv hgt hcol.symm hadj'
    · exact jensenColor_proper_odd hk hm hodd hyv hxv hgt hcol.symm hadj'

/-! ## Section 3: Affected Vertices and Existence of a Clean `3L`-Block -/

/-- A vertex `v` is affected under `c` if it is incident to some monochromatic edge of `G`. -/
def affected {V α : Type*} (G : SimpleGraph V) (c : V → α) (v : V) : Prop :=
  ∃ w : V, G.Adj v w ∧ c v = c w

instance instDecidableAffected {V α : Type*} [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → α) (v : V) :
    Decidable (affected G c v) := by
  unfold affected; infer_instance

lemma affected_comp_iso {V α : Type*} {G : SimpleGraph V} (e : G ≃g G) (c : V → α) (v : V) :
    affected G (c ∘ e) v ↔ affected G c (e v) := by
  constructor
  · rintro ⟨w, hadj, hcol⟩
    exact ⟨e w, e.map_rel_iff.mpr hadj, hcol⟩
  · rintro ⟨w, hadj, hcol⟩
    refine ⟨e.symm w, ?_, ?_⟩
    · have h : G.Adj (e.symm (e v)) (e.symm w) := e.symm.map_rel_iff.mpr hadj
      simpa using h
    · change c (e v) = c (e (e.symm w))
      simpa using hcol

lemma card_affected_le_two_mul_badEdges {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → α) :
    (Finset.univ.filter (affected G c)).card ≤ 2 * (WS42Common.badEdges G c).card := by
  let ends : Sym2 V → Finset V :=
    Sym2.lift ⟨fun x y => ({x, y} : Finset V), fun _ _ => Finset.pair_comm _ _⟩
  have hsub : Finset.univ.filter (affected G c) ⊆ (WS42Common.badEdges G c).biUnion ends := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rcases hv.2 with ⟨w, hadj, hcol⟩
    rw [Finset.mem_biUnion]
    refine ⟨s(v, w), ?_, ?_⟩
    · rw [WS42Common.mem_badEdges_mk]; exact ⟨hadj, hcol⟩
    · change v ∈ ({v, w} : Finset V); simp
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := WS42Common.badEdges G c) (t := ends)
  have h3 : ∑ e ∈ WS42Common.badEdges G c, (ends e).card ≤
      ∑ _ ∈ WS42Common.badEdges G c, 2 := by
    apply Finset.sum_le_sum
    intro e _
    induction e using Sym2.ind with
    | _ x y =>
      change ({x, y} : Finset V).card ≤ 2
      exact Finset.card_le_two
  simp only [Finset.sum_const, smul_eq_mul] at h3
  omega

/-- Every window of length `(q / 4) * L = (6 * r + 3) * L` contains a clean `3 * L`-block. -/
lemma exists_clean_threeL_block {k r m : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m)
    {c : ZMod (orderN k m (qParam r)) → Fin (k - 1)}
    (hbad : (WS42Common.badEdges (circGraph k m (qParam r) hk hm) c).card ≤ r)
    (a : ZMod (orderN k m (qParam r))) :
    ∃ j < 2 * r + 1, ∀ t < 3 * periodL k m,
      ¬ affected (circGraph k m (qParam r) hk hm) c
          (a + ((j * (3 * periodL k m) + t : ℕ) : ZMod (orderN k m (qParam r)))) := by
  by_contra hall
  push Not at hall
  have hLpos : 0 < periodL k m := periodL_pos hk hm
  have hbound : ∀ (j : Fin (2 * r + 1)) (t : ℕ), t < 3 * periodL k m →
      j.val * (3 * periodL k m) + t < orderN k m (qParam r) := by
    intro j t ht
    have h1 : (j.val + 1) * (3 * periodL k m) ≤ (2 * r + 1) * (3 * periodL k m) :=
      Nat.mul_le_mul_right (3 * periodL k m) j.isLt
    have h2 : (2 * r + 1) * (3 * periodL k m) = (6 * r + 3) * periodL k m := by ring
    have h3 : (6 * r + 3) * periodL k m < (24 * r + 12) * periodL k m + 1 := by
      have : 6 * r + 3 ≤ 24 * r + 12 := by omega
      nlinarith only [this, hLpos]
    have h4 : j.val * (3 * periodL k m) + 3 * periodL k m =
        (j.val + 1) * (3 * periodL k m) := by ring
    change j.val * (3 * periodL k m) + t < (24 * r + 12) * periodL k m + 1
    omega
  choose t ht haff using fun (j : Fin (2 * r + 1)) => hall j.val j.isLt
  let f : Fin (2 * r + 1) → ZMod (orderN k m (qParam r)) :=
    fun j => a + ((j.val * (3 * periodL k m) + t j : ℕ) : ZMod (orderN k m (qParam r)))
  have hf_inj : Function.Injective f := by
    intro j1 j2 heq
    have hcast : ((j1.val * (3 * periodL k m) + t j1 : ℕ) : ZMod (orderN k m (qParam r))) =
        ((j2.val * (3 * periodL k m) + t j2 : ℕ) : ZMod (orderN k m (qParam r))) :=
      add_left_cancel heq
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hbound j1 _ (ht j1)),
      Nat.mod_eq_of_lt (hbound j2 _ (ht j2))] at hval
    have hdiv := congrArg (· / (3 * periodL k m)) hval
    have h3L : 0 < 3 * periodL k m := by omega
    have hs1 : (j1.val * (3 * periodL k m) + t j1) / (3 * periodL k m) = j1.val := by
      rw [mul_comm j1.val (3 * periodL k m), Nat.mul_add_div h3L,
        Nat.div_eq_of_lt (ht j1), add_zero]
    have hs2 : (j2.val * (3 * periodL k m) + t j2) / (3 * periodL k m) = j2.val := by
      rw [mul_comm j2.val (3 * periodL k m), Nat.mul_add_div h3L,
        Nat.div_eq_of_lt (ht j2), add_zero]
    rw [hs1, hs2] at hdiv
    exact Fin.ext hdiv
  have hcard_img : (Finset.univ.image f).card = 2 * r + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hsub : Finset.univ.image f ⊆
      Finset.univ.filter (affected (circGraph k m (qParam r) hk hm) c) := by
    intro v hv
    rw [Finset.mem_image] at hv
    rcases hv with ⟨j, _, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, haff j⟩
  have hle1 := Finset.card_le_card hsub
  have hle2 := card_affected_le_two_mul_badEdges (circGraph k m (qParam r) hk hm) c
  omega

/-! ## Section 4: Local Periodicity (Claim 4.4), Expected Color `φe`, and Subclaim B.1 -/

/-- Reusable paired-ring counting lemma: if any two distinct same-color points in
`Fin (2*s+1) × Fin 2` (`s ≥ 2`) have row difference in `{s, s + 1}`, every color
occurs **exactly twice**. -/
lemma pairedRing_count_eq_two {s : ℕ} (hs : 2 ≤ s)
    (f : Fin (2 * s + 1) × Fin 2 → Fin (2 * s + 1))
    (hsep : ∀ p1 p2 : Fin (2 * s + 1) × Fin 2, p1 ≠ p2 → p1.1.val ≤ p2.1.val →
      f p1 = f p2 → p2.1.val - p1.1.val = s ∨ p2.1.val - p1.1.val = s + 1)
    (γ : Fin (2 * s + 1)) :
    (Finset.univ.filter (fun p => f p = γ)).card = 2 := by
  have hle : ∀ c : Fin (2 * s + 1), (Finset.univ.filter (fun p => f p = c)).card ≤ 2 := by
    intro c
    by_contra hgt
    push Not at hgt
    have h2lt : 2 < (Finset.univ.filter (fun p => f p = c)).card := hgt
    rw [Finset.two_lt_card] at h2lt
    rcases h2lt with ⟨p1, hp1, p2, hp2, p3, hp3, h12, h13, h23⟩
    rw [Finset.mem_filter] at hp1 hp2 hp3
    have hgap : ∀ x y : Fin (2 * s + 1) × Fin 2, x ≠ y → f x = c → f y = c →
        (x.1.val < y.1.val ∧ (y.1.val - x.1.val = s ∨ y.1.val - x.1.val = s + 1)) ∨
        (y.1.val < x.1.val ∧ (x.1.val - y.1.val = s ∨ x.1.val - y.1.val = s + 1)) := by
      intro x y hxy hx hy
      rcases le_total x.1.val y.1.val with hle | hle
      · have h := hsep x y hxy hle (hx.trans hy.symm)
        left; exact ⟨by omega, h⟩
      · have h := hsep y x hxy.symm hle (hy.trans hx.symm)
        right; exact ⟨by omega, h⟩
    have g12 := hgap p1 p2 h12 hp1.2 hp2.2
    have g13 := hgap p1 p3 h13 hp1.2 hp3.2
    have g23 := hgap p2 p3 h23 hp2.2 hp3.2
    omega
  have hsum : ∑ c : Fin (2 * s + 1), (Finset.univ.filter (fun p => f p = c)).card =
      ∑ _ : Fin (2 * s + 1), 2 := by
    have hpart : ∑ c : Fin (2 * s + 1), (Finset.univ.filter (fun p => f p = c)).card =
        (Finset.univ : Finset (Fin (2 * s + 1) × Fin 2)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro a _ b _ hab
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hpa hpb
        rw [Finset.mem_filter] at hpa hpb
        exact hab (hpa.2.symm.trans hpb.2)
    rw [hpart, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hall := (Finset.sum_eq_sum_iff_of_le (fun c _ => hle c)).mp hsum
  exact hall γ (Finset.mem_univ γ)

/-- Adjacency of two natural-number indices at distance `≤ N / 2` in `circGraph`. -/
lemma circGraph_adj_nat {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) {a b : ℕ}
    (hab : a ≤ b) (hdiff : b - a ≤ orderN k m q / 2) (hinD : InD k m q (b - a)) :
    (circGraph k m q hk hm).Adj (a : ZMod (orderN k m q)) (b : ZMod (orderN k m q)) := by
  change InD k m q (dN (orderN k m q) (a : ZMod (orderN k m q)) (b : ZMod (orderN k m q)))
  rwa [dN_natCast_of_le hab hdiff]

/-- Clean `[1, 3L]` implies distinct colors whenever `b - a ∈ D` and `b - a ≤ N / 2`. -/
lemma clean_ne_of_inD {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk hm) c (t : ZMod (orderN k m q)))
    {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 3 * periodL k m)
    (hab : a ≤ b) (hdiff : b - a ≤ orderN k m q / 2) (hinD : InD k m q (b - a)) :
    c (a : ZMod (orderN k m q)) ≠ c (b : ZMod (orderN k m q)) := by
  intro hcol
  exact hclean a ha1 ha2 ⟨(b : ZMod (orderN k m q)), circGraph_adj_nat hk hm hab hdiff hinD, hcol⟩

/-- Clean `[1, 3L]` implies distinct colors when `b` is clean and `a ≤ b` with `b - a ∈ D`. -/
lemma clean_ne_of_inD_right {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk hm) c (t : ZMod (orderN k m q)))
    {a b : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 3 * periodL k m)
    (hab : a ≤ b) (hdiff : b - a ≤ orderN k m q / 2) (hinD : InD k m q (b - a)) :
    c (a : ZMod (orderN k m q)) ≠ c (b : ZMod (orderN k m q)) := by
  intro hcol
  exact hclean b hb1 hb2
    ⟨(a : ZMod (orderN k m q)), (circGraph_adj_nat hk hm hab hdiff hinD).symm, hcol.symm⟩

/-- For `q ≥ 12`, `3 * L ≤ N / 2`. -/
lemma three_L_le_half_N {k m q : ℕ} (hq : 12 ≤ q) :
    3 * periodL k m ≤ orderN k m q / 2 := by
  unfold orderN
  have : 6 * periodL k m ≤ q * periodL k m := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Claim 4.4(a) for odd `k`: every `L`-window in clean `[1, 3L]` has `m` vertices of each color. -/
lemma local_count_odd {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q) (hodd : k % 2 = 1)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + periodL k m - 1 ≤ 3 * periodL k m) (γ : Fin (k - 1)) :
    ((Finset.Ico i (i + periodL k m)).filter
      (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)).card = m := by
  have hm1 : 1 ≤ m := by omega
  have hL : periodL k m = (k - 1) * m := periodL_odd hodd
  have hq2 : 0 < q / 2 := by omega
  let idx : Fin m × Fin (k - 1) → ℕ :=
    fun p => i + 2 * m * (p.2.val / 2) + 2 * p.1.val + p.2.val % 2
  have hidx_mem : ∀ p : Fin m × Fin (k - 1), idx p ∈ Finset.Ico i (i + periodL k m) := by
    intro ⟨l, t⟩
    rw [Finset.mem_Ico]
    have ht : t.val / 2 ≤ (k - 3) / 2 := by omega
    have h2 : 2 * ((k - 3) / 2) = k - 3 := by omega
    have hbd : 2 * m * (t.val / 2) + 2 * l.val + t.val % 2 < (k - 1) * m := by
      have : 2 * m * (t.val / 2) ≤ (k - 3) * m := by nlinarith only [ht, h2]
      have : (k - 3) * m + 2 * m = (k - 1) * m := by
        have : k - 3 + 2 = k - 1 := by omega
        nlinarith only [this]
      omega
    dsimp [idx]
    omega
  have hidx_inj : Function.Injective idx := by
    intro ⟨l1, t1⟩ ⟨l2, t2⟩ heq
    dsimp [idx] at heq
    have h1 : 2 * m * (t1.val / 2) + (2 * l1.val + t1.val % 2) =
        2 * m * (t2.val / 2) + (2 * l2.val + t2.val % 2) := by omega
    have hrem1 : 2 * l1.val + t1.val % 2 < 2 * m := by omega
    have hrem2 : 2 * l2.val + t2.val % 2 < 2 * m := by omega
    have hdiv := congrArg (· / (2 * m)) h1
    have h2m : 0 < 2 * m := by omega
    rw [Nat.mul_add_div h2m, Nat.mul_add_div h2m,
      Nat.div_eq_of_lt hrem1, Nat.div_eq_of_lt hrem2] at hdiv
    have hq_eq : t1.val / 2 = t2.val / 2 := by omega
    rw [hq_eq] at h1
    have hl_eq : l1.val = l2.val := by omega
    have hp_eq : t1.val % 2 = t2.val % 2 := by omega
    have ht_eq : t1.val = t2.val := by omega
    exact Prod.ext (Fin.ext hl_eq) (Fin.ext ht_eq)
  have hidx_surj : ∀ x ∈ Finset.Ico i (i + periodL k m), ∃ p, idx p = x := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    set u := x - i
    have hu : u < (k - 1) * m := by omega
    set a := u / (2 * m)
    set rem := u % (2 * m)
    have h2m : 0 < 2 * m := by omega
    have hdiv : 2 * m * a + rem = u := Nat.div_add_mod u (2 * m)
    have hrem : rem < 2 * m := Nat.mod_lt u h2m
    have ha : a < (k - 1) / 2 := by
      have : 2 * ((k - 1) / 2) = k - 1 := by omega
      have hL2 : (k - 1) * m = 2 * m * ((k - 1) / 2) := by nlinarith only [this]
      rw [Nat.div_lt_iff_lt_mul h2m]; nlinarith only [hu, hL2]
    refine ⟨(⟨rem / 2, by omega⟩, ⟨2 * a + rem % 2, by omega⟩), ?_⟩
    dsimp [idx]
    have h1 : (2 * a + rem % 2) / 2 = a := by omega
    have h2 : (2 * a + rem % 2) % 2 = rem % 2 := by omega
    rw [h1, h2]
    omega
  -- For each `l : Fin m`, `t ↦ c (idx (l, t))` is injective on `Fin (k - 1)`.
  have hcol_inj : ∀ l : Fin m, Function.Injective (fun t : Fin (k - 1) =>
      c ((idx (l, t) : ℕ) : ZMod (orderN k m q))) := by
    intro l t1 t2 heq
    by_contra hne
    have hlt_or : t1.val < t2.val ∨ t2.val < t1.val :=
      Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hpair : ∀ a b : Fin (k - 1), a.val < b.val →
        c ((idx (l, a) : ℕ) : ZMod (orderN k m q)) ≠
        c ((idx (l, b) : ℕ) : ZMod (orderN k m q)) := by
      intro a b hab
      have hma := Finset.mem_Ico.mp (hidx_mem (l, a))
      have hmb := Finset.mem_Ico.mp (hidx_mem (l, b))
      have hle_ab : idx (l, a) ≤ idx (l, b) := by
        dsimp [idx]
        have hq_le : a.val / 2 ≤ b.val / 2 := Nat.div_le_div_right (le_of_lt hab)
        by_cases hqeq : a.val / 2 = b.val / 2
        · rw [hqeq]; omega
        · have hq1 : a.val / 2 + 1 ≤ b.val / 2 := by omega
          have : 2 * m * (a.val / 2) + 2 * m ≤ 2 * m * (b.val / 2) := by
            nlinarith only [hq1, hm]
          omega
      have hdiff_le : idx (l, b) - idx (l, a) ≤ orderN k m q / 2 := by
        have := three_L_le_half_N (k := k) (m := m) hq
        omega
      have hinD : InD k m q (idx (l, b) - idx (l, a)) := by
        set da := b.val / 2 - a.val / 2
        have hda_hi : da ≤ (k - 3) / 2 := by omega
        have h2da : 2 * m * (b.val / 2) = 2 * m * (a.val / 2) + 2 * m * da := by
          have : a.val / 2 ≤ b.val / 2 := Nat.div_le_div_right (le_of_lt hab)
          have : a.val / 2 + da = b.val / 2 := by omega
          nlinarith only [this]
        have hdiff_val : idx (l, b) - idx (l, a) + a.val % 2 = 2 * m * da + b.val % 2 := by
          dsimp [idx] at hle_ab ⊢
          omega
        by_cases hda0 : da = 0
        · left
          have : idx (l, b) - idx (l, a) = 1 := by
            have : a.val / 2 = b.val / 2 := by omega
            dsimp [idx]; rw [this]; omega
          rw [this]; exact ⟨by omega, by omega⟩
        · by_cases hda1 : da = 1
          · rw [hda1, mul_one] at hdiff_val
            by_cases hp : a.val % 2 = 1 ∧ b.val % 2 = 0
            · left; refine ⟨?_, ?_⟩ <;> omega
            · right; left
              refine ⟨0, hq2, ?_⟩
              simp only [hodd, ↓reduceIte, zero_mul, add_zero]
              have : 2 * m ≤ (k - 3) * m := by
                have : 2 ≤ k - 3 := by omega
                nlinarith only [this]
              omega
          · right; left
            refine ⟨0, hq2, ?_⟩
            simp only [hodd, ↓reduceIte, zero_mul, add_zero]
            have hda2 : 2 ≤ da := by omega
            have h1 : 4 * m ≤ 2 * m * da := by nlinarith only [hda2]
            have h2 : 2 * ((k - 3) / 2) = k - 3 := by omega
            have h3 : 2 * m * da ≤ (k - 3) * m := by nlinarith only [hda_hi, h2]
            omega
      exact clean_ne_of_inD hk (by omega) hclean (by omega) (by omega) hle_ab hdiff_le hinD
    rcases hlt_or with hlt | hgt
    · exact hpair t1 t2 hlt heq
    · exact hpair t2 t1 hgt heq.symm
  -- Count via the bijection `Fin m × Fin (k - 1) ≃ Ico i (i + L)`:
  have hbij : ((Finset.Ico i (i + periodL k m)).filter
      (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)).card =
      ((Finset.univ : Finset (Fin m × Fin (k - 1))).filter
        (fun p => c ((idx p : ℕ) : ZMod (orderN k m q)) = γ)).card := by
    symm
    apply Finset.card_bij (fun p _ => idx p)
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hidx_mem p, hp.2⟩
    · intro p1 _ p2 _ heq; exact hidx_inj heq
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨p, rfl⟩ := hidx_surj x hx.1
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩, rfl⟩
  rw [hbij]
  have hsum' : ((Finset.univ : Finset (Fin m × Fin (k - 1))).filter
      (fun p => c ((idx p : ℕ) : ZMod (orderN k m q)) = γ)).card =
      ∑ l : Fin m, ((Finset.univ : Finset (Fin (k - 1))).filter
        (fun t => c ((idx (l, t) : ℕ) : ZMod (orderN k m q)) = γ)).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum']
  have heach : ∀ l : Fin m, ((Finset.univ : Finset (Fin (k - 1))).filter
      (fun t => c ((idx (l, t) : ℕ) : ZMod (orderN k m q)) = γ)).card = 1 := by
    intro l
    have hbij_l : Function.Bijective (fun t : Fin (k - 1) =>
        c ((idx (l, t) : ℕ) : ZMod (orderN k m q))) :=
      Finite.injective_iff_bijective.mp (hcol_inj l)
    obtain ⟨t0, ht0⟩ := hbij_l.2 γ
    have hfilt : (Finset.univ : Finset (Fin (k - 1))).filter
        (fun t => c ((idx (l, t) : ℕ) : ZMod (orderN k m q)) = γ) = {t0} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hbij_l.1 (h.trans ht0.symm), fun h => h ▸ ht0⟩
    rw [hfilt, Finset.card_singleton]
  simp [heach]

/-- Claim 4.4(a) for even `k`: every `L`-window in clean `[1, 3L]` has `2*m` vertices per color. -/
lemma local_count_even {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q) (heven : k % 2 = 0)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + periodL k m - 1 ≤ 3 * periodL k m) (γ : Fin (k - 1)) :
    ((Finset.Ico i (i + periodL k m)).filter
      (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)).card = 2 * m := by
  have hk6 : 6 ≤ k := by omega
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  have hq2 : 0 < q / 2 := by omega
  set s := (k - 2) / 2
  have hk_eq : k - 1 = 2 * s + 1 := by omega
  have hs2 : 2 ≤ s := by omega
  let idx : Fin m × (Fin (2 * s + 1) × Fin 2) → ℕ :=
    fun p => i + 2 * m * p.2.1.val + 2 * p.1.val + p.2.2.val
  have hidx_mem : ∀ p, idx p ∈ Finset.Ico i (i + periodL k m) := by
    intro ⟨l, a, b⟩
    rw [Finset.mem_Ico]
    have ha : a.val ≤ 2 * s := by omega
    have hbd : 2 * m * a.val + 2 * l.val + b.val < 2 * (k - 1) * m := by
      have h1 : 2 * m * a.val ≤ 2 * m * (2 * s) := Nat.mul_le_mul_left _ ha
      have h2 : 2 * m * (2 * s) + 2 * m = 2 * (k - 1) * m := by
        have : 2 * s + 1 = k - 1 := by omega
        nlinarith only [this]
      omega
    dsimp [idx]; omega
  have hidx_inj : Function.Injective idx := by
    intro ⟨l1, a1, b1⟩ ⟨l2, a2, b2⟩ heq
    dsimp [idx] at heq
    have h1 : 2 * m * a1.val + (2 * l1.val + b1.val) =
        2 * m * a2.val + (2 * l2.val + b2.val) := by omega
    have hrem1 : 2 * l1.val + b1.val < 2 * m := by omega
    have hrem2 : 2 * l2.val + b2.val < 2 * m := by omega
    have h2m : 0 < 2 * m := by omega
    have hdiv := congrArg (· / (2 * m)) h1
    rw [Nat.mul_add_div h2m, Nat.mul_add_div h2m,
      Nat.div_eq_of_lt hrem1, Nat.div_eq_of_lt hrem2] at hdiv
    have ha_eq : a1.val = a2.val := by omega
    rw [ha_eq] at h1
    have hl_eq : l1.val = l2.val := by omega
    have hb_eq : b1.val = b2.val := by omega
    exact Prod.ext (Fin.ext hl_eq) (Prod.ext (Fin.ext ha_eq) (Fin.ext hb_eq))
  have hidx_surj : ∀ x ∈ Finset.Ico i (i + periodL k m), ∃ p, idx p = x := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    set u := x - i
    have hu : u < 2 * (k - 1) * m := by omega
    set a := u / (2 * m)
    set rem := u % (2 * m)
    have h2m : 0 < 2 * m := by omega
    have hdiv : 2 * m * a + rem = u := Nat.div_add_mod u (2 * m)
    have hrem : rem < 2 * m := Nat.mod_lt u h2m
    have ha : a < 2 * s + 1 := by
      have : 2 * (k - 1) * m = (2 * s + 1) * (2 * m) := by
        rw [hk_eq]; ring
      rw [Nat.div_lt_iff_lt_mul h2m]; omega
    refine ⟨(⟨rem / 2, by omega⟩, (⟨a, ha⟩, ⟨rem % 2, by omega⟩)), ?_⟩
    dsimp [idx]; omega
  -- Apply `pairedRing_count_eq_two` to each `l : Fin m`:
  let γ' : Fin (2 * s + 1) := Fin.cast hk_eq γ
  have hring : ∀ l : Fin m,
      ((Finset.univ : Finset (Fin (2 * s + 1) × Fin 2)).filter
        (fun p => Fin.cast hk_eq (c ((idx (l, p) : ℕ) : ZMod (orderN k m q))) = γ')).card = 2 := by
    intro l
    apply pairedRing_count_eq_two hs2
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ hne ha_le hcol
    dsimp at ha_le
    have hcol' : c ((idx (l, (a1, b1)) : ℕ) : ZMod (orderN k m q)) =
        c ((idx (l, (a2, b2)) : ℕ) : ZMod (orderN k m q)) := by
      simpa using congrArg (Fin.cast hk_eq.symm) hcol
    by_contra hnot
    dsimp at hnot
    push Not at hnot
    have hm1 := Finset.mem_Ico.mp (hidx_mem (l, (a1, b1)))
    have hm2 := Finset.mem_Ico.mp (hidx_mem (l, (a2, b2)))
    have hda : a2.val - a1.val = 0 ∨
        (1 ≤ a2.val - a1.val ∧ a2.val - a1.val ≤ s - 1) ∨
        (s + 2 ≤ a2.val - a1.val ∧ a2.val - a1.val ≤ 2 * s) := by omega
    have hhalf := three_L_le_half_N (k := k) (m := m) hq
    rcases hda with hda0 | ⟨hda1, hda2⟩ | ⟨hda1, hda2⟩
    · have haeq : a1 = a2 := Fin.ext (by omega)
      subst haeq
      have hbne : b1.val ≠ b2.val := fun h => hne (Prod.ext rfl (Fin.ext h))
      rcases Nat.lt_or_gt_of_ne hbne with hlt | hgt
      · have hd1 : idx (l, (a1, b2)) - idx (l, (a1, b1)) = 1 := by dsimp [idx]; omega
        have hinD : InD k m q (idx (l, (a1, b2)) - idx (l, (a1, b1))) := by
          left; rw [hd1]; exact ⟨by omega, by omega⟩
        exact clean_ne_of_inD hk (by omega) hclean (by omega) (by omega)
          (by dsimp [idx]; omega) (by omega) hinD hcol'
      · have hd1 : idx (l, (a1, b1)) - idx (l, (a1, b2)) = 1 := by dsimp [idx]; omega
        have hinD : InD k m q (idx (l, (a1, b1)) - idx (l, (a1, b2))) := by
          left; rw [hd1]; exact ⟨by omega, by omega⟩
        exact clean_ne_of_inD hk (by omega) hclean (by omega) (by omega)
          (by dsimp [idx]; omega) (by omega) hinD hcol'.symm
    · have hle_idx : idx (l, (a1, b1)) ≤ idx (l, (a2, b2)) := by
        dsimp [idx]
        have : a1.val + 1 ≤ a2.val := by omega
        have : 2 * m * a1.val + 2 * m ≤ 2 * m * a2.val := by nlinarith only [this, hm]
        omega
      set da := a2.val - a1.val
      have hdiff_eq : idx (l, (a2, b2)) - idx (l, (a1, b1)) + b1.val = 2 * m * da + b2.val := by
        dsimp [idx] at hle_idx ⊢
        have : a1.val + da = a2.val := by omega
        have : 2 * m * a1.val + 2 * m * da = 2 * m * a2.val := by nlinarith only [this]
        omega
      have hinD : InD k m q (idx (l, (a2, b2)) - idx (l, (a1, b1))) := by
        by_cases h1 : da = 1 ∧ b1.val = 1 ∧ b2.val = 0
        · rcases h1 with ⟨hda_1, hb1, hb2⟩
          rw [hda_1, mul_one, hb1, hb2] at hdiff_eq
          left; refine ⟨?_, ?_⟩ <;> omega
        · right; left
          refine ⟨0, hq2, ?_⟩
          simp only [show k % 2 ≠ 1 by omega, ↓reduceIte, zero_mul, add_zero]
          have hlo : 2 * m ≤ idx (l, (a2, b2)) - idx (l, (a1, b1)) := by
            by_cases hda_eq1 : da = 1
            · rw [hda_eq1, mul_one] at hdiff_eq; omega
            · have hda_ge2 : 2 ≤ da := by omega
              have : 4 * m ≤ 2 * m * da := by nlinarith only [hda_ge2]
              omega
          have hhi : idx (l, (a2, b2)) - idx (l, (a1, b1)) ≤ (k - 4) * m + 2 := by
            have : 2 * (s - 1) = k - 4 := by omega
            have : 2 * m * da ≤ (k - 4) * m := by nlinarith only [hda2, this]
            omega
          exact ⟨hlo, hhi⟩
      exact clean_ne_of_inD hk (by omega) hclean (by omega) (by omega)
        hle_idx (by omega) hinD hcol'
    · have hle_idx : idx (l, (a1, b1)) ≤ idx (l, (a2, b2)) := by
        dsimp [idx]
        have : a1.val + 1 ≤ a2.val := by omega
        have : 2 * m * a1.val + 2 * m ≤ 2 * m * a2.val := by nlinarith only [this, hm]
        omega
      set da := a2.val - a1.val
      have hdiff_eq : idx (l, (a2, b2)) - idx (l, (a1, b1)) + b1.val = 2 * m * da + b2.val := by
        dsimp [idx] at hle_idx ⊢
        have : a1.val + da = a2.val := by omega
        have : 2 * m * a1.val + 2 * m * da = 2 * m * a2.val := by nlinarith only [this]
        omega
      have hinD : InD k m q (idx (l, (a2, b2)) - idx (l, (a1, b1))) := by
        right; right
        refine ⟨heven, 0, hq2, ?_, ?_⟩
        · simp only [zero_mul, add_zero]
          have : 2 * (s + 2) = k + 2 := by omega
          have : (k + 2) * m ≤ 2 * m * da := by nlinarith only [hda1, this]
          omega
        · simp only [zero_mul, add_zero]
          have : 2 * (2 * s) = 2 * k - 4 := by omega
          have : 2 * m * da ≤ (2 * k - 4) * m := by nlinarith only [hda2, this]
          omega
      exact clean_ne_of_inD hk (by omega) hclean (by omega) (by omega)
        hle_idx (by omega) hinD hcol'
  have hbij : ((Finset.Ico i (i + periodL k m)).filter
      (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)).card =
      ((Finset.univ : Finset (Fin m × (Fin (2 * s + 1) × Fin 2))).filter
        (fun p => Fin.cast hk_eq (c ((idx p : ℕ) : ZMod (orderN k m q))) = γ')).card := by
    symm
    apply Finset.card_bij (fun p _ => idx p)
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨hidx_mem p, ?_⟩
      simpa [γ'] using congrArg (Fin.cast hk_eq.symm) hp.2
    · intro p1 _ p2 _ heq; exact hidx_inj heq
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨p, rfl⟩ := hidx_surj x hx.1
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simp [γ', hx.2]
  rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
  have hsum_eq : ∑ l : Fin m, ∑ p : Fin (2 * s + 1) × Fin 2,
      (if Fin.cast hk_eq (c ((idx (l, p) : ℕ) : ZMod (orderN k m q))) = γ' then 1 else 0) =
      ∑ _ : Fin m, 2 := by
    apply Finset.sum_congr rfl
    intro l _
    rw [← Finset.card_filter]
    exact hring l
  rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Unified Claim 4.4(a): every `L`-window in clean `[1, 3L]` has `L / (k - 1)` of each color. -/
lemma local_count {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + periodL k m - 1 ≤ 3 * periodL k m) (γ : Fin (k - 1)) :
    ((Finset.Ico i (i + periodL k m)).filter
      (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)).card = periodL k m / (k - 1) := by
  rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
  · rw [local_count_even hk hm hq hev hclean hi1 hi2 γ, periodL_even hev]
    have : 2 * (k - 1) * m = (k - 1) * (2 * m) := by ring
    rw [this, Nat.mul_div_right _ (by omega)]
  · rw [local_count_odd hk hm hq hodd hclean hi1 hi2 γ, periodL_odd hodd]
    rw [Nat.mul_div_right _ (by omega)]

/-- Claim 4.4(b): `c` is `L`-periodic on the clean `3L`-block `[1, 3L]`. -/
lemma local_periodic {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * periodL k m) :
    c ((i + periodL k m : ℕ) : ZMod (orderN k m q)) = c (i : ZMod (orderN k m q)) := by
  have hLpos : 0 < periodL k m := periodL_pos hk (by omega)
  set γ := c (i : ZMod (orderN k m q))
  have hc1 := local_count hk hm hq hclean hi1 (by omega) γ
  have hc2 := local_count hk hm hq hclean (i := i + 1) (by omega) (by omega) γ
  have hI1 : Finset.Ico i (i + periodL k m) = insert i (Finset.Ico (i + 1) (i + periodL k m)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hI2 : Finset.Ico (i + 1) (i + 1 + periodL k m) =
      insert (i + periodL k m) (Finset.Ico (i + 1) (i + periodL k m)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hni1 : i ∉ Finset.Ico (i + 1) (i + periodL k m) := by simp
  rw [hI1, Finset.filter_insert, ite_eq_left rfl,
    Finset.card_insert_of_notMem (fun h => hni1 (Finset.mem_filter.mp h).1)] at hc1
  rw [hI2, Finset.filter_insert] at hc2
  by_contra hne
  rw [ite_eq_right hne] at hc2
  omega

/-- Expected periodic coloring `φ_e : ℤ → Fin (k - 1)` extended from `[1, L]`. -/
def phiE (k m q : ℕ) (c : ZMod (orderN k m q) → Fin (k - 1)) (z : ℤ) : Fin (k - 1) :=
  c (((1 + ((z - 1) % (periodL k m : ℤ)).toNat : ℕ) : ZMod (orderN k m q)))

lemma phiE_eq_of_emod_eq {k m q : ℕ} (c : ZMod (orderN k m q) → Fin (k - 1)) {x y : ℤ}
    (h : (x - y) % (periodL k m : ℤ) = 0) :
    phiE k m q c x = phiE k m q c y := by
  unfold phiE
  have hmod : (x - 1) % (periodL k m : ℤ) = (y - 1) % (periodL k m : ℤ) := by
    have : x - 1 = (y - 1) + (x - y) := by ring
    rw [this, Int.add_emod, h, add_zero, Int.emod_emod]
  rw [hmod]

lemma phiE_add_L {k m q : ℕ} (c : ZMod (orderN k m q) → Fin (k - 1)) (z : ℤ) :
    phiE k m q c (z + periodL k m) = phiE k m q c z :=
  phiE_eq_of_emod_eq c (by simp)

lemma phiE_sub_L {k m q : ℕ} (c : ZMod (orderN k m q) → Fin (k - 1)) (z : ℤ) :
    phiE k m q c (z - periodL k m) = phiE k m q c z :=
  phiE_eq_of_emod_eq c (by simp)

lemma phiE_eq_c_of_clean {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 3 * periodL k m) :
    phiE k m q c (i : ℤ) = c (i : ZMod (orderN k m q)) := by
  have hLpos : 0 < periodL k m := periodL_pos hk (by omega)
  have hsub : ((i : ℤ) - 1) % (periodL k m : ℤ) = (((i - 1) % periodL k m : ℕ) : ℤ) := by
    have : (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) := by omega
    rw [this]; exact_mod_cast rfl
  unfold phiE
  rw [hsub, Int.toNat_natCast]
  by_cases h1 : i ≤ periodL k m
  · have : (i - 1) % periodL k m = i - 1 := Nat.mod_eq_of_lt (by omega)
    rw [this, show 1 + (i - 1) = i by omega]
  · by_cases h2 : i ≤ 2 * periodL k m
    · have hmod : (i - 1) % periodL k m = i - 1 - periodL k m := by
        have h' : i - 1 = (i - 1 - periodL k m) + periodL k m := by omega
        conv_lhs => rw [h']
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show 1 + (i - 1 - periodL k m) = i - periodL k m by omega]
      have := local_periodic hk hm hq hclean (i := i - periodL k m) (by omega) (by omega)
      rw [show i - periodL k m + periodL k m = i by omega] at this
      exact this.symm
    · have hmod : (i - 1) % periodL k m = i - 1 - 2 * periodL k m := by
        have h' : i - 1 = (i - 1 - 2 * periodL k m) + periodL k m * 2 := by omega
        conv_lhs => rw [h']
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show 1 + (i - 1 - 2 * periodL k m) = i - 2 * periodL k m by omega]
      have hstep1 := local_periodic hk hm hq hclean (i := i - 2 * periodL k m) (by omega) (by omega)
      have hstep2 := local_periodic hk hm hq hclean (i := i - periodL k m) (by omega) (by omega)
      rw [show i - 2 * periodL k m + periodL k m = i - periodL k m by omega] at hstep1
      rw [show i - periodL k m + periodL k m = i by omega] at hstep2
      exact (hstep2.trans hstep1).symm

/-- Subclaim B.1 (for all `k ≥ 5`): if `(x - y) % L = d` with `d < L` and `InD k m q d`,
then `phiE x ≠ phiE y`. -/
lemma phiE_ne_of_inD {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {x y : ℤ} {d : ℕ} (hd_lt : d < periodL k m) (hinD : InD k m q d)
    (hmod : (x - y) % (periodL k m : ℤ) = (d : ℤ)) :
    phiE k m q c x ≠ phiE k m q c y := by
  have hLpos : 0 < periodL k m := periodL_pos hk (by omega)
  have hnn_x : 0 ≤ (x - 1) % (periodL k m : ℤ) :=
    Int.emod_nonneg (x - 1) (by omega : (periodL k m : ℤ) ≠ 0)
  have hlt_x : (x - 1) % (periodL k m : ℤ) < (periodL k m : ℤ) :=
    Int.emod_lt_of_pos (x - 1) (by omega : (0 : ℤ) < periodL k m)
  let rx : ℕ := ((x - 1) % (periodL k m : ℤ)).toNat
  have hrx_z : (rx : ℤ) = (x - 1) % (periodL k m : ℤ) := Int.toNat_of_nonneg hnn_x
  have hrx_lt : rx < periodL k m := by omega
  let i0 : ℕ := periodL k m + 1 + rx
  let j0 : ℕ := i0 - d
  have hmod_x : (x - (i0 : ℤ)) % (periodL k m : ℤ) = 0 := by
    have hdiv := Int.emod_add_mul_ediv (x - 1) (periodL k m : ℤ)
    have hdiff : x - (i0 : ℤ) = ((x - 1) / (periodL k m : ℤ) - 1) * (periodL k m : ℤ) := by
      have : (i0 : ℤ) = (periodL k m : ℤ) + 1 + (rx : ℤ) := by
        simp only [i0, Nat.cast_add, Nat.cast_one]
      linarith only [hrx_z, hdiv, this]
    rw [hdiff]; exact Int.mul_emod_left _ _
  have hi0_eq : phiE k m q c x = c (i0 : ZMod (orderN k m q)) := by
    rw [phiE_eq_of_emod_eq c hmod_x,
      phiE_eq_c_of_clean hk hm hq hclean (by dsimp [i0]; omega) (by dsimp [i0]; omega)]
  have hj0_eq : phiE k m q c y = c (j0 : ZMod (orderN k m q)) := by
    have hmod_y : (y - (j0 : ℤ)) % (periodL k m : ℤ) = 0 := by
      have hj0z : (j0 : ℤ) = (i0 : ℤ) - (d : ℤ) := by dsimp [j0, i0]; omega
      have hdecomp : y - (j0 : ℤ) = (x - (i0 : ℤ)) - ((x - y) - (d : ℤ)) := by linarith only [hj0z]
      rw [hdecomp, Int.sub_emod, hmod_x, zero_sub]
      have hxy : ((x - y) - (d : ℤ)) % (periodL k m : ℤ) = 0 := by
        rw [Int.sub_emod, hmod,
          Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt),
          sub_self, Int.zero_emod]
      rw [hxy]; simp
    rw [phiE_eq_of_emod_eq c hmod_y,
      phiE_eq_c_of_clean hk hm hq hclean (by dsimp [j0, i0]; omega) (by dsimp [j0, i0]; omega)]
  rw [hi0_eq, hj0_eq]
  have hhalf := three_L_le_half_N (k := k) (m := m) hq
  have hsub : i0 - j0 = d := by dsimp [j0, i0]; omega
  exact (clean_ne_of_inD hk (by omega) hclean (a := j0) (b := i0)
    (by dsimp [j0, i0]; omega) (by dsimp [j0, i0]; omega)
    (by dsimp [j0, i0]; omega) (by dsimp [j0, i0]; omega) (hsub ▸ hinD)).symm

/-- Every `L`-interval in `ℕ` has `L / (k - 1)` occurrences of each expected color `γ`. -/
lemma phiE_count_Ico {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    (a : ℕ) (γ : Fin (k - 1)) :
    ((Finset.Ico a (a + periodL k m)).filter
      (fun x : ℕ => phiE k m q c (x : ℤ) = γ)).card =
      periodL k m / (k - 1) := by
  have hLpos : 0 < periodL k m := periodL_pos hk (by omega)
  let f : ℕ → ℕ := fun x => 1 + (((x : ℤ) - 1) % (periodL k m : ℤ)).toNat
  have hf_mem : ∀ x : ℕ, f x ∈ Finset.Ico 1 (1 + periodL k m) := by
    intro x
    rw [Finset.mem_Ico]
    have hnn := Int.emod_nonneg ((x : ℤ) - 1) (by omega : (periodL k m : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos ((x : ℤ) - 1) (by omega : (0 : ℤ) < periodL k m)
    have hto : ((((x : ℤ) - 1) % (periodL k m : ℤ)).toNat : ℤ) =
        ((x : ℤ) - 1) % (periodL k m : ℤ) := Int.toNat_of_nonneg hnn
    dsimp [f]; omega
  have hf_phi : ∀ x : ℕ, c ((f x : ℕ) : ZMod (orderN k m q)) = phiE k m q c (x : ℤ) :=
    fun _ => rfl
  have hcard : ((Finset.Ico a (a + periodL k m)).filter
      (fun x : ℕ => phiE k m q c (x : ℤ) = γ)).card =
      ((Finset.Ico 1 (1 + periodL k m)).filter
        (fun y : ℕ => c (y : ZMod (orderN k m q)) = γ)).card := by
    apply Finset.card_bij (fun x _ => f x)
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hf_mem x, by rw [hf_phi]; exact hx.2⟩
    · intro x1 hx1 x2 hx2 heq
      rw [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
      have h1 : (((x1 : ℤ) - 1) % (periodL k m : ℤ)) =
          (((x2 : ℤ) - 1) % (periodL k m : ℤ)) := by
        have hnn1 := Int.emod_nonneg ((x1 : ℤ) - 1) (by omega : (periodL k m : ℤ) ≠ 0)
        have hnn2 := Int.emod_nonneg ((x2 : ℤ) - 1) (by omega : (periodL k m : ℤ) ≠ 0)
        dsimp [f] at heq; omega
      have hdiv : (periodL k m : ℤ) ∣ ((x1 : ℤ) - (x2 : ℤ)) := by
        rw [Int.dvd_iff_emod_eq_zero]
        have : (x1 : ℤ) - (x2 : ℤ) = ((x1 : ℤ) - 1) - ((x2 : ℤ) - 1) := by ring
        rw [this, Int.sub_emod, h1]; simp
      obtain ⟨t, ht⟩ := hdiv
      have ht0 : t = 0 := by nlinarith only [ht, hx1.1.1, hx1.1.2, hx2.1.1, hx2.1.2, hLpos]
      rw [ht0, mul_zero] at ht
      omega
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_Ico] at hy
      have hnn := Int.emod_nonneg ((y : ℤ) - (a : ℤ)) (by omega : (periodL k m : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos ((y : ℤ) - (a : ℤ)) (by omega : (0 : ℤ) < periodL k m)
      let r : ℕ := (((y : ℤ) - (a : ℤ)) % (periodL k m : ℤ)).toNat
      have hrz : (r : ℤ) = ((y : ℤ) - (a : ℤ)) % (periodL k m : ℤ) := Int.toNat_of_nonneg hnn
      have hr_lt : r < periodL k m := by omega
      refine ⟨a + r, ?_, ?_⟩
      · have hmod : ((a + r : ℕ) : ℤ) - (y : ℤ) =
            -(((y : ℤ) - (a : ℤ)) / (periodL k m : ℤ)) * (periodL k m : ℤ) := by
          have hd := Int.emod_add_mul_ediv ((y : ℤ) - (a : ℤ)) (periodL k m : ℤ)
          push_cast; linarith only [hrz, hd]
        have hphi_eq : phiE k m q c ((a + r : ℕ) : ℤ) = c (y : ZMod (orderN k m q)) := by
          have h1 : phiE k m q c ((a + r : ℕ) : ℤ) = phiE k m q c (y : ℤ) :=
            phiE_eq_of_emod_eq c (by rw [hmod]; exact Int.mul_emod_left _ _)
          rw [h1, phiE_eq_c_of_clean hk hm hq hclean hy.1.1 (by omega)]
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, hphi_eq.trans hy.2⟩
      · have hmod : (((a + r : ℕ) : ℤ) - 1) % (periodL k m : ℤ) =
            ((y : ℤ) - 1) % (periodL k m : ℤ) := by
          have hd := Int.emod_add_mul_ediv ((y : ℤ) - (a : ℤ)) (periodL k m : ℤ)
          have h1 : ((a + r : ℕ) : ℤ) - 1 = ((y : ℤ) - 1) +
              (-(((y : ℤ) - (a : ℤ)) / (periodL k m : ℤ))) * (periodL k m : ℤ) := by
            push_cast; linarith only [hrz, hd]
          rw [h1, Int.add_mul_emod_self_right]
        dsimp [f]
        rw [← Nat.cast_add, hmod, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
  rw [hcard]
  exact local_count hk hm hq hclean (le_refl 1) (by omega) γ

/-! ## Section 5: Two Color Options (Claim 4.8) -/

/-- Claim 4.8 for odd `k ≥ 5`: for `1 ≤ i ≤ (q / 4 + 1) * L`, `c i ∈ {φ_e i, φ_e (i - 1)}`. -/
lemma two_color_options_odd {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q) (hodd : k % 2 = 1)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ (q / 4 + 1) * periodL k m) :
    c (i : ZMod (orderN k m q)) = phiE k m q c (i : ℤ) ∨
      c (i : ZMod (orderN k m q)) = phiE k m q c ((i : ℤ) - 1) := by
  by_cases hle : i ≤ 3 * periodL k m
  · left; exact (phiE_eq_c_of_clean hk hm hq hclean hi1 hle).symm
  push Not at hle
  have hL : periodL k m = (k - 1) * m := periodL_odd hodd
  have hLpos : 0 < periodL k m := periodL_pos hk (by omega)
  have hq2 : 0 < q / 2 := by omega
  let i0 : ℕ := 2 * periodL k m + 1 + (i - 1) % periodL k m
  have hi0_lo : 2 * periodL k m + 1 ≤ i0 := by dsimp [i0]; omega
  have hi0_hi : i0 ≤ 3 * periodL k m := by
    have := Nat.mod_lt (i - 1) hLpos
    dsimp [i0]; omega
  have hdiv_i : periodL k m * ((i - 1) / periodL k m) + (i - 1) % periodL k m = i - 1 :=
    Nat.div_add_mod (i - 1) (periodL k m)
  let q' : ℕ := (i - 1) / periodL k m - 2
  have hq'_ge1 : 1 ≤ q' := by
    have : 3 * periodL k m ≤ i - 1 := by omega
    have hge3 : 3 ≤ (i - 1) / periodL k m := by
      rw [Nat.le_div_iff_mul_le hLpos]; omega
    dsimp [q']; omega
  have hq'_lt : q' < q / 2 := by
    have hle_div : (i - 1) / periodL k m ≤ q / 4 + 1 := by
      have : i - 1 < (q / 4 + 1) * periodL k m := by omega
      have := (Nat.div_lt_iff_lt_mul hLpos).mpr this
      omega
    dsimp [q']; omega
  have hi_eq : i = i0 + q' * periodL k m := by
    have hge3 : 3 ≤ (i - 1) / periodL k m := by
      rw [Nat.le_div_iff_mul_le hLpos]; omega
    have hmul : (q' + 2) * periodL k m = periodL k m * ((i - 1) / periodL k m) := by
      have : q' + 2 = (i - 1) / periodL k m := by dsimp [q']; omega
      rw [this, mul_comm]
    have hadd : (q' + 2) * periodL k m = q' * periodL k m + 2 * periodL k m := by ring
    dsimp [i0]; omega
  have hmod_i0 : ((i : ℤ) - (i0 : ℤ)) % (periodL k m : ℤ) = 0 := by
    have hsub : (i : ℤ) - (i0 : ℤ) = (q' : ℤ) * (periodL k m : ℤ) := by
      have : (i : ℤ) = (i0 : ℤ) + (q' : ℤ) * (periodL k m : ℤ) := by exact_mod_cast hi_eq
      linarith only [this]
    rw [hsub]; exact Int.mul_emod_left _ _
  have hmod_i0_sub : (((i : ℤ) - 1) - ((i0 - 1 : ℕ) : ℤ)) % (periodL k m : ℤ) = 0 := by
    have hsub : ((i : ℤ) - 1) - ((i0 - 1 : ℕ) : ℤ) = (i : ℤ) - (i0 : ℤ) := by omega
    rw [hsub]; exact hmod_i0
  have hkm_L : (k - 3) * m + 2 * m = periodL k m := by
    rw [hL, ← add_mul, show k - 3 + 2 = k - 1 by omega]
  let idx : Fin (k - 1) → ℕ := fun t => i0 - 2 * m * (t.val / 2) - t.val % 2
  have hidx_bounds : ∀ t : Fin (k - 1), periodL k m + 1 ≤ idx t ∧ idx t ≤ 3 * periodL k m := by
    intro t
    have ht : t.val / 2 ≤ (k - 3) / 2 := by omega
    have h2 : 2 * ((k - 3) / 2) = k - 3 := by omega
    have hle_t : 2 * m * (t.val / 2) ≤ (k - 3) * m := by nlinarith only [ht, h2]
    dsimp [idx]; omega
  -- `c ∘ idx` is injective because `idx` is a `(k - 1)`-clique inside clean `[1, 3L]`.
  have hinj : Function.Injective (fun t : Fin (k - 1) => c (idx t : ZMod (orderN k m q))) := by
    intro t1 t2 hcol
    by_contra hne
    have hlt_or : t1.val < t2.val ∨ t2.val < t1.val := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hclique : ∀ a b : Fin (k - 1), a.val < b.val →
        c (idx a : ZMod (orderN k m q)) ≠ c (idx b : ZMod (orderN k m q)) := by
      intro a b hab
      have ha_bd := hidx_bounds a
      have hb_bd := hidx_bounds b
      have hhalf := three_L_le_half_N (k := k) (m := m) hq
      have hba_le : idx b ≤ idx a := by
        dsimp [idx]
        by_cases hqeq : a.val / 2 = b.val / 2
        · rw [hqeq]; omega
        · have : a.val / 2 + 1 ≤ b.val / 2 := by omega
          have : 2 * m * (a.val / 2) + 2 * m ≤ 2 * m * (b.val / 2) := by nlinarith only [this, hm]
          omega
      have hinD : InD k m q (idx a - idx b) := by
        by_cases hqeq : a.val / 2 = b.val / 2
        · have hd1 : idx a - idx b = 1 := by
            dsimp [idx] at ha_bd hb_bd ⊢
            rw [hqeq] at ha_bd ⊢
            omega
          left; rw [hd1]; exact ⟨by omega, by omega⟩
        · set da := b.val / 2 - a.val / 2
          have hda1 : 1 ≤ da := by omega
          have hda2 : da ≤ (k - 3) / 2 := by omega
          have hmul : 2 * m * (a.val / 2) + 2 * m * da = 2 * m * (b.val / 2) := by
            have : a.val / 2 + da = b.val / 2 := by omega
            nlinarith only [this]
          have hdiff_eq : idx a - idx b + a.val % 2 = 2 * m * da + b.val % 2 := by
            have ha_sub : 2 * m * (a.val / 2) + a.val % 2 ≤ i0 := by
              have h1 : a.val / 2 ≤ (k - 3) / 2 := by omega
              have h2 : 2 * ((k - 3) / 2) = k - 3 := by omega
              have : 2 * m * (a.val / 2) ≤ (k - 3) * m := by nlinarith only [h1, h2]
              omega
            have hb_sub : 2 * m * (b.val / 2) + b.val % 2 ≤ i0 := by
              have h1 : b.val / 2 ≤ (k - 3) / 2 := by omega
              have h2 : 2 * ((k - 3) / 2) = k - 3 := by omega
              have : 2 * m * (b.val / 2) ≤ (k - 3) * m := by nlinarith only [h1, h2]
              omega
            dsimp [idx] at hba_le ⊢; omega
          by_cases h1 : da = 1 ∧ a.val % 2 = 1 ∧ b.val % 2 = 0
          · rcases h1 with ⟨hda_1, ha1, hb0⟩
            rw [hda_1, mul_one, ha1, hb0] at hdiff_eq
            left; exact ⟨by omega, by omega⟩
          · right; left
            refine ⟨0, hq2, ?_⟩
            simp only [hodd, ↓reduceIte, zero_mul, add_zero]
            have hlo : 2 * m ≤ idx a - idx b := by
              by_cases hda_eq1 : da = 1
              · rw [hda_eq1, mul_one] at hdiff_eq; omega
              · have hda_ge2 : 2 ≤ da := by omega
                have : 4 * m ≤ 2 * m * da := by nlinarith only [hda_ge2]
                omega
            have hhi : idx a - idx b ≤ (k - 3) * m + 1 := by
              have h2 : 2 * ((k - 3) / 2) = k - 3 := by omega
              have : 2 * m * da ≤ (k - 3) * m := by nlinarith only [hda2, h2]
              omega
            exact ⟨hlo, hhi⟩
      exact (clean_ne_of_inD hk (by omega) hclean (a := idx b) (b := idx a)
        (by omega) (by omega) hba_le (by omega) hinD).symm
    rcases hlt_or with hlt | hgt
    · exact hclique t1 t2 hlt hcol
    · exact hclique t2 t1 hgt hcol.symm
  have hsurj : Function.Surjective (fun t : Fin (k - 1) => c (idx t : ZMod (orderN k m q))) :=
    Finite.surjective_of_injective hinj
  obtain ⟨t, ht_col⟩ := hsurj (c (i : ZMod (orderN k m q)))
  dsimp only at ht_col
  have ht_lt2 : t.val < 2 := by
    by_contra hge2
    push Not at hge2
    have ht_bd := hidx_bounds t
    have hq_ge1 : 1 ≤ t.val / 2 := by omega
    have hq_le : t.val / 2 ≤ (k - 3) / 2 := by omega
    have hdiff_eq : i - idx t = q' * periodL k m + 2 * m * (t.val / 2) + t.val % 2 := by
      have : 2 * m * (t.val / 2) + t.val % 2 ≤ i0 := by
        have h2 : 2 * ((k - 3) / 2) = k - 3 := by omega
        have : 2 * m * (t.val / 2) ≤ (k - 3) * m := by nlinarith only [hq_le, h2]
        omega
      dsimp [idx]; omega
    have hdiff_half : i - idx t ≤ orderN k m q / 2 := by
      unfold orderN
      have h1 : (q / 4) * periodL k m ≤ (q / 2) * periodL k m :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 * (q / 2) ≤ q := by omega
      have h3 : 2 * ((q / 2) * periodL k m) ≤ q * periodL k m := by
        have : 2 * ((q / 2) * periodL k m) = (2 * (q / 2)) * periodL k m := by ring
        rw [this]; exact Nat.mul_le_mul_right _ h2
      have h4 : i - idx t ≤ (q / 4) * periodL k m := by
        have : (q / 4 + 1) * periodL k m = (q / 4) * periodL k m + periodL k m := by ring
        omega
      omega
    have hinD : InD k m q (i - idx t) := by
      right; left
      refine ⟨q', hq'_lt, ?_⟩
      simp only [hodd, ↓reduceIte]
      have hlo : 2 * m + q' * periodL k m ≤ i - idx t := by
        have : 2 * m ≤ 2 * m * (t.val / 2) := by nlinarith only [hq_ge1]
        omega
      have hhi : i - idx t ≤ (k - 3) * m + 1 + q' * periodL k m := by
        have h2 : 2 * ((k - 3) / 2) = k - 3 := by omega
        have : 2 * m * (t.val / 2) ≤ (k - 3) * m := by nlinarith only [hq_le, h2]
        omega
      exact ⟨hlo, hhi⟩
    exact clean_ne_of_inD hk (by omega) hclean (a := idx t) (b := i)
      (by omega) (by omega) (by omega) hdiff_half hinD ht_col
  rcases (by omega : t.val = 0 ∨ t.val = 1) with ht0 | ht1
  · left
    have hidx0 : idx t = i0 := by dsimp [idx]; rw [ht0]; simp
    rw [← ht_col, hidx0, ← phiE_eq_c_of_clean hk hm hq hclean (by omega) hi0_hi]
    exact (phiE_eq_of_emod_eq c hmod_i0).symm
  · right
    have hidx1 : idx t = i0 - 1 := by dsimp [idx]; rw [ht1]; simp
    rw [← ht_col, hidx1, ← phiE_eq_c_of_clean hk hm hq hclean (by omega) (by omega)]
    exact (phiE_eq_of_emod_eq c hmod_i0_sub).symm

/-- Claim 4.8 for ALL even `k ≥ 6` (unified paired-ring proof from Section 8.2 of `paper_k4`). -/
lemma two_color_options_even {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    (heven : k % 2 = 0)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ (q / 4 + 1) * periodL k m) :
    c (i : ZMod (orderN k m q)) = phiE k m q c (i : ℤ) ∨
      c (i : ZMod (orderN k m q)) = phiE k m q c ((i : ℤ) - 1) := by
  by_cases hle : i ≤ 3 * periodL k m
  · left; exact (phiE_eq_c_of_clean hk hm hq hclean hi1 hle).symm
  push Not at hle
  have hk6 : 6 ≤ k := by omega
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  have hLpos : 0 < periodL k m := periodL_pos hk (by omega)
  have hq2 : 0 < q / 2 := by omega
  let s : ℕ := (k - 2) / 2
  have hk_eq : k - 1 = 2 * s + 1 := by dsimp [s]; omega
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  let i0 : ℕ := 2 * periodL k m + 1 + (i - 1) % periodL k m
  have hi0_lo : 2 * periodL k m + 1 ≤ i0 := by dsimp [i0]; omega
  have hi0_hi : i0 ≤ 3 * periodL k m := by
    have := Nat.mod_lt (i - 1) hLpos
    dsimp [i0]; omega
  have hdiv_i : periodL k m * ((i - 1) / periodL k m) + (i - 1) % periodL k m = i - 1 :=
    Nat.div_add_mod (i - 1) (periodL k m)
  let q' : ℕ := (i - 1) / periodL k m - 2
  have hq'_lt : q' < q / 2 := by
    have hle_div : (i - 1) / periodL k m ≤ q / 4 + 1 := by
      have : i - 1 < (q / 4 + 1) * periodL k m := by omega
      have := (Nat.div_lt_iff_lt_mul hLpos).mpr this
      omega
    dsimp [q']; omega
  have hi_eq : i = i0 + q' * periodL k m := by
    have hge3 : 3 ≤ (i - 1) / periodL k m := by
      rw [Nat.le_div_iff_mul_le hLpos]; omega
    have hmul : (q' + 2) * periodL k m = periodL k m * ((i - 1) / periodL k m) := by
      have : q' + 2 = (i - 1) / periodL k m := by dsimp [q']; omega
      rw [this, mul_comm]
    have hadd : (q' + 2) * periodL k m = q' * periodL k m + 2 * periodL k m := by ring
    dsimp [i0]; omega
  have hmod_i0 : ((i : ℤ) - (i0 : ℤ)) % (periodL k m : ℤ) = 0 := by
    have hsub : (i : ℤ) - (i0 : ℤ) = (q' : ℤ) * (periodL k m : ℤ) := by
      have : (i : ℤ) = (i0 : ℤ) + (q' : ℤ) * (periodL k m : ℤ) := by exact_mod_cast hi_eq
      linarith only [this]
    rw [hsub]; exact Int.mul_emod_left _ _
  have hmod_i0_sub : (((i : ℤ) - 1) - ((i0 - 1 : ℕ) : ℤ)) % (periodL k m : ℤ) = 0 := by
    have hsub : ((i : ℤ) - 1) - ((i0 - 1 : ℕ) : ℤ) = (i : ℤ) - (i0 : ℤ) := by omega
    rw [hsub]; exact hmod_i0
  let idx : Fin (2 * s + 1) × Fin 2 → ℕ := fun p => i0 - 1 - 2 * m * p.1.val + p.2.val
  have hidx_bounds : ∀ p : Fin (2 * s + 1) × Fin 2,
      periodL k m + 1 ≤ idx p ∧ idx p ≤ 3 * periodL k m := by
    intro ⟨a, b⟩
    have ha : a.val ≤ k - 2 := by omega
    have hmul : 2 * m * a.val + 2 * m ≤ periodL k m := by
      rw [hL]
      have : a.val + 1 ≤ k - 1 := by omega
      have : 2 * m * (a.val + 1) ≤ 2 * m * (k - 1) := Nat.mul_le_mul_left _ this
      linarith only [this]
    dsimp [idx]; omega
  -- Paired-ring property on `idx`: same color implies `a2 - a1 ∈ {s, s + 1}`.
  let f : Fin (2 * s + 1) × Fin 2 → Fin (2 * s + 1) :=
    fun p => Fin.cast hk_eq (c (idx p : ZMod (orderN k m q)))
  have hpair : ∀ p1 p2 : Fin (2 * s + 1) × Fin 2, p1 ≠ p2 → p1.1.val ≤ p2.1.val →
      f p1 = f p2 → p2.1.val - p1.1.val = s ∨ p2.1.val - p1.1.val = s + 1 := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ hne ha_le hcol
    dsimp at ha_le ⊢
    have hcol' : c (idx (a1, b1) : ZMod (orderN k m q)) =
        c (idx (a2, b2) : ZMod (orderN k m q)) := by
      simpa [f] using congrArg (Fin.cast hk_eq.symm) hcol
    by_contra hnot
    push Not at hnot
    have hb1 := hidx_bounds (a1, b1)
    have hb2 := hidx_bounds (a2, b2)
    have hhalf := three_L_le_half_N (k := k) (m := m) hq
    have hda : a2.val - a1.val = 0 ∨
        (1 ≤ a2.val - a1.val ∧ a2.val - a1.val ≤ s - 1) ∨
        (s + 2 ≤ a2.val - a1.val ∧ a2.val - a1.val ≤ 2 * s) := by omega
    rcases hda with hda0 | ⟨hda1, hda2⟩ | ⟨hda1, hda2⟩
    · have haeq : a1 = a2 := Fin.ext (by omega)
      subst haeq
      have hbne : b1.val ≠ b2.val := fun h => hne (Prod.ext rfl (Fin.ext h))
      rcases Nat.lt_or_gt_of_ne hbne with hlt | hgt
      · have hd1 : idx (a1, b2) - idx (a1, b1) = 1 := by dsimp [idx]; omega
        have hinD : InD k m q (idx (a1, b2) - idx (a1, b1)) := by
          left; rw [hd1]; exact ⟨by omega, by omega⟩
        exact clean_ne_of_inD hk (by omega) hclean (by omega) (by omega)
          (by dsimp [idx]; omega) (by omega) hinD hcol'
      · have hd1 : idx (a1, b1) - idx (a1, b2) = 1 := by dsimp [idx]; omega
        have hinD : InD k m q (idx (a1, b1) - idx (a1, b2)) := by
          left; rw [hd1]; exact ⟨by omega, by omega⟩
        exact clean_ne_of_inD hk (by omega) hclean (by omega) (by omega)
          (by dsimp [idx]; omega) (by omega) hinD hcol'.symm
    · set da := a2.val - a1.val
      have hsub_le : 2 * m * a2.val ≤ i0 - 1 := by
        have : 2 * m * a2.val ≤ periodL k m := by
          rw [hL]; have : a2.val ≤ k - 1 := by omega
          have := Nat.mul_le_mul_left (2 * m) this; linarith only [this]
        omega
      have hmul : 2 * m * a1.val + 2 * m * da = 2 * m * a2.val := by
        have : a1.val + da = a2.val := by omega
        nlinarith only [this]
      have hle_idx : idx (a2, b2) ≤ idx (a1, b1) := by
        have : 2 * m ≤ 2 * m * da := by nlinarith only [hda1]
        dsimp [idx]; omega
      have hdiff_eq : idx (a1, b1) - idx (a2, b2) + b2.val = 2 * m * da + b1.val := by
        dsimp [idx] at hle_idx ⊢; omega
      have hinD : InD k m q (idx (a1, b1) - idx (a2, b2)) := by
        by_cases h1 : da = 1 ∧ b1.val = 0 ∧ b2.val = 1
        · rcases h1 with ⟨hda_1, hb1_0, hb2_1⟩
          rw [hda_1, mul_one, hb1_0, hb2_1] at hdiff_eq
          left; exact ⟨by omega, by omega⟩
        · right; left
          refine ⟨0, hq2, ?_⟩
          simp only [show k % 2 ≠ 1 by omega, ↓reduceIte, zero_mul, add_zero]
          have hlo : 2 * m ≤ idx (a1, b1) - idx (a2, b2) := by
            by_cases hda_eq1 : da = 1
            · rw [hda_eq1, mul_one] at hdiff_eq; omega
            · have hda_ge2 : 2 ≤ da := by omega
              have : 4 * m ≤ 2 * m * da := by nlinarith only [hda_ge2]
              omega
          have hhi : idx (a1, b1) - idx (a2, b2) ≤ (k - 4) * m + 2 := by
            have : 2 * (s - 1) = k - 4 := by dsimp [s]; omega
            have : 2 * m * da ≤ (k - 4) * m := by nlinarith only [hda2, this]
            omega
          exact ⟨hlo, hhi⟩
      exact (clean_ne_of_inD hk (by omega) hclean (a := idx (a2, b2)) (b := idx (a1, b1))
        (by omega) (by omega) hle_idx (by omega) hinD).symm hcol'
    · set da := a2.val - a1.val
      have hsub_le : 2 * m * a2.val ≤ i0 - 1 := by
        have : 2 * m * a2.val ≤ periodL k m := by
          rw [hL]; have : a2.val ≤ k - 1 := by omega
          have := Nat.mul_le_mul_left (2 * m) this; linarith only [this]
        omega
      have hmul : 2 * m * a1.val + 2 * m * da = 2 * m * a2.val := by
        have : a1.val + da = a2.val := by omega
        nlinarith only [this]
      have hle_idx : idx (a2, b2) ≤ idx (a1, b1) := by
        have : 2 * m ≤ 2 * m * da := by nlinarith only [hda1]
        dsimp [idx]; omega
      have hdiff_eq : idx (a1, b1) - idx (a2, b2) + b2.val = 2 * m * da + b1.val := by
        dsimp [idx] at hle_idx ⊢; omega
      have hinD : InD k m q (idx (a1, b1) - idx (a2, b2)) := by
        right; right
        refine ⟨heven, 0, hq2, ?_, ?_⟩
        · simp only [zero_mul, add_zero]
          have : 2 * (s + 2) = k + 2 := by dsimp [s]; omega
          have : (k + 2) * m ≤ 2 * m * da := by nlinarith only [hda1, this]
          omega
        · simp only [zero_mul, add_zero]
          have : 2 * (2 * s) = 2 * k - 4 := by dsimp [s]; omega
          have : 2 * m * da ≤ (2 * k - 4) * m := by nlinarith only [hda2, this]
          omega
      exact (clean_ne_of_inD hk (by omega) hclean (a := idx (a2, b2)) (b := idx (a1, b1))
        (by omega) (by omega) hle_idx (by omega) hinD).symm hcol'
  -- Every color occurs exactly 2 times in `idx`, so `c i` occurs at two distinct pairs `p1 ≠ p2`.
  have hcnt2 := pairedRing_count_eq_two hs2 f hpair (Fin.cast hk_eq (c (i : ZMod (orderN k m q))))
  have h1lt : 1 < ((Finset.univ : Finset (Fin (2 * s + 1) × Fin 2)).filter
      (fun p => f p = Fin.cast hk_eq (c (i : ZMod (orderN k m q))))).card := by omega
  obtain ⟨p1, hp1, p2, hp2, hpne⟩ := Finset.one_lt_card.mp h1lt
  rw [Finset.mem_filter] at hp1 hp2
  -- Neither `p1` nor `p2` can be in rows `1..s-1` or `s+2..2s` (adjacent to `i` via `D2 ∪ D3`).
  have hrow_ok : ∀ p : Fin (2 * s + 1) × Fin 2,
      f p = Fin.cast hk_eq (c (i : ZMod (orderN k m q))) →
      p.1.val = 0 ∨ p.1.val = s ∨ p.1.val = s + 1 := by
    intro ⟨a, b⟩ hfp
    dsimp at hfp ⊢
    have hcol : c (idx (a, b) : ZMod (orderN k m q)) = c (i : ZMod (orderN k m q)) := by
      simpa [f] using congrArg (Fin.cast hk_eq.symm) hfp
    by_contra hnot
    push Not at hnot
    have hbd := hidx_bounds (a, b)
    have hsub_le : 2 * m * a.val ≤ i0 - 1 := by
      have : 2 * m * a.val ≤ periodL k m := by
        rw [hL]; have : a.val ≤ k - 1 := by omega
        have := Nat.mul_le_mul_left (2 * m) this; linarith only [this]
      omega
    have hdiff_eq : i - idx (a, b) + b.val = q' * periodL k m + 2 * m * a.val + 1 := by
      dsimp [idx]; omega
    have hdiff_half : i - idx (a, b) ≤ orderN k m q / 2 := by
      unfold orderN
      have h1 : (q / 4) * periodL k m ≤ (q / 2) * periodL k m :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 * (q / 2) ≤ q := by omega
      have h3 : 2 * ((q / 2) * periodL k m) ≤ q * periodL k m := by
        have : 2 * ((q / 2) * periodL k m) = (2 * (q / 2)) * periodL k m := by ring
        rw [this]; exact Nat.mul_le_mul_right _ h2
      have h4 : i - idx (a, b) ≤ (q / 4) * periodL k m := by
        have : (q / 4 + 1) * periodL k m = (q / 4) * periodL k m + periodL k m := by ring
        omega
      omega
    have hinD : InD k m q (i - idx (a, b)) := by
      rcases (by omega : (1 ≤ a.val ∧ a.val ≤ s - 1) ∨ (s + 2 ≤ a.val ∧ a.val ≤ 2 * s)) with
        ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · right; left
        refine ⟨q', hq'_lt, ?_⟩
        simp only [show k % 2 ≠ 1 by omega, ↓reduceIte]
        have hlo : 2 * m + q' * periodL k m ≤ i - idx (a, b) := by
          have : 2 * m ≤ 2 * m * a.val := by nlinarith only [ha1]
          omega
        have hhi : i - idx (a, b) ≤ (k - 4) * m + 2 + q' * periodL k m := by
          have : 2 * (s - 1) = k - 4 := by dsimp [s]; omega
          have : 2 * m * a.val ≤ (k - 4) * m := by nlinarith only [ha2, this]
          omega
        exact ⟨hlo, hhi⟩
      · right; right
        refine ⟨heven, q', hq'_lt, ?_, ?_⟩
        · have : 2 * (s + 2) = k + 2 := by dsimp [s]; omega
          have : (k + 2) * m ≤ 2 * m * a.val := by nlinarith only [ha1, this]
          omega
        · have : 2 * (2 * s) = 2 * k - 4 := by dsimp [s]; omega
          have : 2 * m * a.val ≤ (2 * k - 4) * m := by nlinarith only [ha2, this]
          omega
    exact clean_ne_of_inD hk (by omega) hclean (a := idx (a, b)) (b := i)
      (by omega) (by omega) (by omega) hdiff_half hinD hcol
  -- At least one of `p1, p2` must have `a.val = 0`, because two distinct pairs in `{s, s + 1}`
  -- have `|a2 - a1| ≤ 1 < s`, contradicting `hpair`.
  have hex0 : ∃ p : Fin (2 * s + 1) × Fin 2,
      p.1.val = 0 ∧ f p = Fin.cast hk_eq (c (i : ZMod (orderN k m q))) := by
    rcases hrow_ok p1 hp1.2 with h1 | h1 | h1
    · exact ⟨p1, h1, hp1.2⟩
    · rcases hrow_ok p2 hp2.2 with h2 | h2 | h2
      · exact ⟨p2, h2, hp2.2⟩
      · exfalso
        have := hpair p1 p2 hpne (by omega) (hp1.2.trans hp2.2.symm)
        omega
      · exfalso
        have := hpair p1 p2 hpne (by omega) (hp1.2.trans hp2.2.symm)
        omega
    · rcases hrow_ok p2 hp2.2 with h2 | h2 | h2
      · exact ⟨p2, h2, hp2.2⟩
      · exfalso
        have := hpair p2 p1 hpne.symm (by omega) (hp2.2.trans hp1.2.symm)
        omega
      · exfalso
        have := hpair p1 p2 hpne (by omega) (hp1.2.trans hp2.2.symm)
        omega
  obtain ⟨⟨a, b⟩, ha0, hfp⟩ := hex0
  have hcol : c (idx (a, b) : ZMod (orderN k m q)) = c (i : ZMod (orderN k m q)) := by
    simpa [f] using congrArg (Fin.cast hk_eq.symm) hfp
  rcases (by omega : b.val = 0 ∨ b.val = 1) with hb0 | hb1
  · right
    have hidx_eq : idx (a, b) = i0 - 1 := by dsimp [idx]; rw [ha0, hb0]; simp
    rw [← hcol, hidx_eq, ← phiE_eq_c_of_clean hk hm hq hclean (by omega) (by omega)]
    exact (phiE_eq_of_emod_eq c hmod_i0_sub).symm
  · left
    have hidx_eq : idx (a, b) = i0 := by dsimp [idx]; rw [ha0, hb1]; omega
    rw [← hcol, hidx_eq, ← phiE_eq_c_of_clean hk hm hq hclean (by omega) hi0_hi]
    exact (phiE_eq_of_emod_eq c hmod_i0).symm

/-- Unified Claim 4.8: for all `k ≥ 5` and `1 ≤ i ≤ (q / 4 + 1) * L`,
`c i = phiE i ∨ c i = phiE (i - 1)`. -/
lemma two_color_options {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ (q / 4 + 1) * periodL k m) :
    c (i : ZMod (orderN k m q)) = phiE k m q c (i : ℤ) ∨
      c (i : ZMod (orderN k m q)) = phiE k m q c ((i : ℤ) - 1) := by
  rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
  · exact two_color_options_even hk hm hq hev hclean hi1 hi2
  · exact two_color_options_odd hk hm hq hodd hclean hi1 hi2

/-! ## Section 6: Local Structure (Claim 4.6 for `k ≥ 6`) -/

/-- Helper: `2 * m ∈ D_2`, so `phiE (z + 2 * m) ≠ phiE z` for all `k ≥ 5` and `z : ℤ`. -/
lemma phiE_ne_add_two_m {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk (by omega)) c (t : ZMod (orderN k m q)))
    (z : ℤ) :
    phiE k m q c (z + 2 * (m : ℤ)) ≠ phiE k m q c z := by
  have h2m_lt : 2 * m < periodL k m := by
    unfold periodL
    split_ifs with h
    · have : 4 * m ≤ (k - 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
    · have : 8 * m ≤ 2 * (k - 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
  have hinD : InD k m q (2 * m) := by
    right; left
    refine ⟨0, by omega, ?_⟩
    split_ifs with h
    · simp only [zero_mul, add_zero]
      have : 2 * m ≤ (k - 3) * m := Nat.mul_le_mul_right m (by omega)
      omega
    · simp only [zero_mul, add_zero]
      have : 2 * m ≤ (k - 4) * m := Nat.mul_le_mul_right m (by omega)
      omega
  apply phiE_ne_of_inD hk hm hq hclean h2m_lt hinD
  have hsub : (z + 2 * (m : ℤ)) - z = ((2 * m : ℕ) : ℤ) := by push_cast; ring
  rw [hsub]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr h2m_lt)

/-- Claim 4.7 (Case 1): for odd `k ≥ 7`, every color class of `φ_e` is a block of `m`
consecutive same-parity vertices modulo `L`. -/
lemma odd_ge7_color_class_block {k m q : ℕ} (hk : 7 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    (hodd : k % 2 = 1)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q)))
    (γ : Fin (k - 1)) :
    ∃ t : ℤ, ∀ z : ℤ, phiE k m q c z = γ ↔
      ∃ a : ℕ, a < m ∧ (z - (t + 2 * (a : ℤ))) % (periodL k m : ℤ) = 0 := by
  have hk5 : 5 ≤ k := by omega
  have hL : periodL k m = (k - 1) * m := periodL_odd hodd
  have hLpos : 0 < periodL k m := periodL_pos hk5 (by omega)
  have hLdiv : periodL k m / (k - 1) = m := by rw [hL, Nat.mul_div_right _ (by omega)]
  -- Pick some `j ∈ [1, 1 + L)` with `phiE j = γ`.
  have hcnt1 := phiE_count_Ico hk5 hm hq hclean 1 γ
  rw [hLdiv] at hcnt1
  have hne1 : ((Finset.Ico 1 (1 + periodL k m)).filter
      (fun x : ℕ => phiE k m q c (x : ℤ) = γ)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨j, hj⟩ := hne1
  rw [Finset.mem_filter, Finset.mem_Ico] at hj
  -- Look at `S_γ` inside `Ico (j + 2 * m) (j + 2 * m + L)`.
  let Sγ := (Finset.Ico (j + 2 * m) (j + 2 * m + periodL k m)).filter
    (fun x : ℕ => phiE k m q c (x : ℤ) = γ)
  have hSγ_card : Sγ.card = m := by
    have := phiE_count_Ico hk5 hm hq hclean (j + 2 * m) γ
    rwa [hLdiv] at this
  have hSγ_ne : Sγ.Nonempty := Finset.card_pos.mp (by omega)
  -- Every `l ∈ Sγ` lies in `[j + L - 2 * m + 2, j + L + 2 * m)`.
  have hSγ_lo : ∀ l ∈ Sγ, j + periodL k m - 2 * m + 2 ≤ l := by
    intro l hl
    rw [Finset.mem_filter, Finset.mem_Ico] at hl
    by_contra hlt
    push Not at hlt
    set d := l - j
    have hd_lo : 2 * m ≤ d := by omega
    have hkm : (k - 3) * m + 2 * m = periodL k m := by
      rw [hL, ← add_mul, show k - 3 + 2 = k - 1 by omega]
    have hd_hi : d ≤ (k - 3) * m + 1 := by omega
    have hd_lt : d < periodL k m := by omega
    have hinD : InD k m q d := by
      right; left
      refine ⟨0, by omega, ?_⟩
      simp only [hodd, ↓reduceIte, zero_mul, add_zero]
      exact ⟨hd_lo, hd_hi⟩
    have hmod : ((l : ℤ) - (j : ℤ)) % (periodL k m : ℤ) = (d : ℤ) := by
      have : (l : ℤ) - (j : ℤ) = (d : ℤ) := by omega
      rw [this]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt)
    exact phiE_ne_of_inD hk5 hm hq hclean hd_lt hinD hmod (hl.2.trans hj.2.symm)
  -- Let `t0` be the minimum element of `Sγ`.
  let t0 := Sγ.min' hSγ_ne
  have ht0_mem : t0 ∈ Sγ := Finset.min'_mem Sγ hSγ_ne
  have ht0_phi : phiE k m q c (t0 : ℤ) = γ := (Finset.mem_filter.mp ht0_mem).2
  have ht0_lo : j + periodL k m - 2 * m + 2 ≤ t0 := hSγ_lo t0 ht0_mem
  -- Every `l ∈ Sγ` satisfies `l = t0 + 2 * a` for some `a < m`.
  let T := (Finset.range m).image (fun a : ℕ => t0 + 2 * a)
  have hSγ_sub : Sγ ⊆ T := by
    intro l hl
    have hl_ge : t0 ≤ l := Finset.min'_le Sγ l hl
    have hl_hi : l < j + 2 * m + periodL k m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hl).1).2
    have hl_phi : phiE k m q c (l : ℤ) = γ := (Finset.mem_filter.mp hl).2
    set d := l - t0
    have hd_bd : d < 4 * m - 2 := by
      have h4m : 2 * m ≤ periodL k m := by
        rw [hL]; have : 6 * m ≤ (k - 1) * m := Nat.mul_le_mul_right m (by omega); omega
      omega
    have hd_lt_L : d < periodL k m := by
      rw [hL]
      have : 6 * m ≤ (k - 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
    have hd_lt_2m : d < 2 * m := by
      by_contra hge
      push Not at hge
      have hhi : d ≤ (k - 3) * m + 1 := by
        have : 4 * m ≤ (k - 3) * m := Nat.mul_le_mul_right m (by omega)
        omega
      have hinD : InD k m q d := by
        right; left
        refine ⟨0, by omega, ?_⟩
        simp only [hodd, ↓reduceIte, zero_mul, add_zero]
        exact ⟨hge, hhi⟩
      have hmod : ((l : ℤ) - (t0 : ℤ)) % (periodL k m : ℤ) = (d : ℤ) := by
        have : (l : ℤ) - (t0 : ℤ) = (d : ℤ) := by omega
        rw [this]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt_L)
      exact phiE_ne_of_inD hk5 hm hq hclean hd_lt_L hinD hmod (hl_phi.trans ht0_phi.symm)
    have hd_even : d % 2 = 0 := by
      by_contra hne
      have hodd_d : d % 2 = 1 := by omega
      have hinD : InD k m q d := Or.inl ⟨hd_lt_2m, hodd_d⟩
      have hmod : ((l : ℤ) - (t0 : ℤ)) % (periodL k m : ℤ) = (d : ℤ) := by
        have : (l : ℤ) - (t0 : ℤ) = (d : ℤ) := by omega
        rw [this]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt_L)
      exact phiE_ne_of_inD hk5 hm hq hclean hd_lt_L hinD hmod (hl_phi.trans ht0_phi.symm)
    rw [Finset.mem_image]
    exact ⟨d / 2, Finset.mem_range.mpr (by omega), by omega⟩
  have hT_card : T.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hSγ_eq_T : Sγ = T := Finset.eq_of_subset_of_card_le hSγ_sub (by omega)
  refine ⟨(t0 : ℤ), fun z => ?_⟩
  constructor
  · intro hz
    have hnn := Int.emod_nonneg (z - ((j + 2 * m : ℕ) : ℤ)) (by omega : (periodL k m : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos (z - ((j + 2 * m : ℕ) : ℤ)) (by omega : (0 : ℤ) < periodL k m)
    let r : ℕ := ((z - ((j + 2 * m : ℕ) : ℤ)) % (periodL k m : ℤ)).toNat
    have hrz : (r : ℤ) = (z - ((j + 2 * m : ℕ) : ℤ)) % (periodL k m : ℤ) :=
      Int.toNat_of_nonneg hnn
    have hr_lt : r < periodL k m := by omega
    let w : ℕ := j + 2 * m + r
    have hmod_zw : (z - (w : ℤ)) % (periodL k m : ℤ) = 0 := by
      have hd := Int.emod_add_mul_ediv (z - ((j + 2 * m : ℕ) : ℤ)) (periodL k m : ℤ)
      have hw : (w : ℤ) = ((j + 2 * m : ℕ) : ℤ) + (r : ℤ) := Nat.cast_add (j + 2 * m) r
      have hdiff : z - (w : ℤ) =
          ((z - ((j + 2 * m : ℕ) : ℤ)) / (periodL k m : ℤ)) * (periodL k m : ℤ) := by
        linarith only [hd, hrz, hw]
      rw [hdiff]; exact Int.mul_emod_left _ _
    have hw_phi : phiE k m q c (w : ℤ) = γ := by
      rw [← phiE_eq_of_emod_eq c hmod_zw]; exact hz
    have hw_mem : w ∈ Sγ := by
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by dsimp [w]; omega, by dsimp [w]; omega⟩, hw_phi⟩
    rw [hSγ_eq_T, Finset.mem_image] at hw_mem
    obtain ⟨a, ha, hwa⟩ := hw_mem
    rw [Finset.mem_range] at ha
    refine ⟨a, ha, ?_⟩
    have hwa_z : (w : ℤ) = (t0 : ℤ) + 2 * (a : ℤ) := by exact_mod_cast hwa.symm
    rwa [← hwa_z]
  · rintro ⟨a, ha, hmod⟩
    have hmem : t0 + 2 * a ∈ Sγ := by
      rw [hSγ_eq_T, Finset.mem_image]
      exact ⟨a, Finset.mem_range.mpr ha, rfl⟩
    have hphi := (Finset.mem_filter.mp hmem).2
    have hcast : ((t0 + 2 * a : ℕ) : ℤ) = (t0 : ℤ) + 2 * (a : ℤ) := by push_cast; ring
    rw [phiE_eq_of_emod_eq c hmod, ← hcast]
    exact hphi

/-- Claim 4.6 for odd `k ≥ 7`. -/
lemma local_structure_odd_ge7 {k m q : ℕ} (hk : 7 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    (hodd : k % 2 = 1)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q))) :
    ∃ tEven tOdd : ℤ, tEven % 2 = 0 ∧ tOdd % 2 = 1 ∧
      ∀ z : ℤ, (phiE k m q c z ≠ phiE k m q c (z - 2)) ↔
        ((z - tEven) % (2 * (m : ℤ)) = 0 ∨ (z - tOdd) % (2 * (m : ℤ)) = 0) := by
  have hk5 : 5 ≤ k := by omega
  have hL : periodL k m = (k - 1) * m := periodL_odd hodd
  -- Gap lemma: two distinct same-parity transition points are at distance `≥ 2 * m`.
  have hgap : ∀ x y : ℤ, x < y → (y - x) % 2 = 0 →
      phiE k m q c x ≠ phiE k m q c (x - 2) →
      phiE k m q c y ≠ phiE k m q c (y - 2) →
      2 * (m : ℤ) ≤ y - x := by
    intro x y hxy hpar hx hy
    by_contra hlt
    push Not at hlt
    obtain ⟨t, ht⟩ := odd_ge7_color_class_block hk hm hq hodd hclean (phiE k m q c x)
    obtain ⟨a, ha, hax⟩ := (ht x).mp rfl
    have ha0 : a = 0 := by
      by_contra hne
      have hpred : (x - 2 - (t + 2 * ((a - 1 : ℕ) : ℤ))) % (periodL k m : ℤ) = 0 := by
        have : x - 2 - (t + 2 * ((a - 1 : ℕ) : ℤ)) = x - (t + 2 * (a : ℤ)) := by omega
        rwa [this]
      exact hx ((ht (x - 2)).mpr ⟨a - 1, by omega, hpred⟩).symm
    subst ha0
    simp only [Nat.cast_zero, mul_zero, add_zero] at hax
    let b : ℕ := ((y - x) / 2).toNat
    have hb_ge1 : 1 ≤ b := by dsimp [b]; omega
    have hb_lt : b < m := by dsimp [b]; omega
    have h2b : 2 * (b : ℤ) = y - x := by dsimp [b]; omega
    have hy1 : phiE k m q c y = phiE k m q c x := by
      apply (ht y).mpr
      refine ⟨b, hb_lt, ?_⟩
      have : y - (t + 2 * (b : ℤ)) = x - t := by linarith only [h2b]
      rwa [this]
    have hy2 : phiE k m q c (y - 2) = phiE k m q c x := by
      apply (ht (y - 2)).mpr
      refine ⟨b - 1, by omega, ?_⟩
      have : y - 2 - (t + 2 * ((b - 1 : ℕ) : ℤ)) = x - t := by omega
      rwa [this]
    exact hy (hy1.trans hy2.symm)
  -- Helper: given any `p : ℤ`, there exists a transition point `t = p + 2 * u` with `1 ≤ u ≤ m`.
  have hex_step : ∀ p : ℤ, ∃ u : ℕ, 1 ≤ u ∧ u ≤ m ∧
      phiE k m q c (p + 2 * (u : ℤ)) ≠ phiE k m q c (p + 2 * (u : ℤ) - 2) := by
    intro p
    by_contra hall
    push Not at hall
    have hconst : ∀ u : ℕ, u ≤ m → phiE k m q c (p + 2 * (u : ℤ)) = phiE k m q c p := by
      intro u hu
      induction u with
      | zero => simp
      | succ u ih =>
        have hstep := hall (u + 1) (by omega) hu
        have hsub : p + 2 * ((u + 1 : ℕ) : ℤ) - 2 = p + 2 * (u : ℤ) := by push_cast; ring
        rw [hsub] at hstep
        exact hstep.trans (ih (by omega))
    have hm_eq := hconst m (le_refl m)
    exact phiE_ne_add_two_m hk5 hm hq hclean p hm_eq
  -- Stepping forward by `2 * m` preserves being a transition point.
  have hstep_fwd : ∀ t : ℤ,
      phiE k m q c t ≠ phiE k m q c (t - 2) →
      phiE k m q c (t + 2 * (m : ℤ)) ≠ phiE k m q c (t + 2 * (m : ℤ) - 2) := by
    intro t ht
    obtain ⟨u, hu1, hu2, htu⟩ := hex_step t
    have hge := hgap t (t + 2 * (u : ℤ)) (by omega) (by omega) ht htu
    have hum : u = m := by omega
    rwa [hum] at htu
  -- By `L`-periodicity (`L = ((k - 1) / 2) * (2 * m)`), `t + 2 * m * n` is always a transition.
  have hstep_all : ∀ t : ℤ,
      phiE k m q c t ≠ phiE k m q c (t - 2) →
      ∀ n : ℤ, phiE k m q c (t + 2 * (m : ℤ) * n) ≠ phiE k m q c (t + 2 * (m : ℤ) * n - 2) := by
    intro t ht
    have hnat : ∀ d : ℕ,
        phiE k m q c (t + 2 * (m : ℤ) * (d : ℤ)) ≠
          phiE k m q c (t + 2 * (m : ℤ) * (d : ℤ) - 2) := by
      intro d
      induction d with
      | zero => simpa using ht
      | succ d ih =>
        have h1 := hstep_fwd _ ih
        have h2 : t + 2 * (m : ℤ) * ((d + 1 : ℕ) : ℤ) =
            t + 2 * (m : ℤ) * (d : ℤ) + 2 * (m : ℤ) := by
          push_cast; ring
        rw [h2]; exact h1
    intro n
    let s := (k - 1) / 2
    have hs_pos : 0 < s := by dsimp [s]; omega
    have hL_eq : (periodL k m : ℤ) = 2 * (m : ℤ) * (s : ℤ) := by
      rw [hL]
      have : k - 1 = 2 * s := by dsimp [s]; omega
      rw [this]; push_cast; ring
    have hnn := Int.emod_nonneg n (by omega : (s : ℤ) ≠ 0)
    let d : ℕ := (n % (s : ℤ)).toNat
    have hdz : (d : ℤ) = n % (s : ℤ) := Int.toNat_of_nonneg hnn
    have hmod : ((t + 2 * (m : ℤ) * n) - (t + 2 * (m : ℤ) * (d : ℤ))) % (periodL k m : ℤ) = 0 := by
      have hd := Int.emod_add_mul_ediv n (s : ℤ)
      have hdiff : (t + 2 * (m : ℤ) * n) - (t + 2 * (m : ℤ) * (d : ℤ)) =
          (n / (s : ℤ)) * (periodL k m : ℤ) := by
        rw [hL_eq]; nlinarith only [hd, hdz]
      rw [hdiff]; exact Int.mul_emod_left _ _
    have hmod2 : ((t + 2 * (m : ℤ) * n - 2) - (t + 2 * (m : ℤ) * (d : ℤ) - 2)) %
        (periodL k m : ℤ) = 0 := by
      have : (t + 2 * (m : ℤ) * n - 2) - (t + 2 * (m : ℤ) * (d : ℤ) - 2) =
          (t + 2 * (m : ℤ) * n) - (t + 2 * (m : ℤ) * (d : ℤ)) := by ring
      rwa [this]
    rw [phiE_eq_of_emod_eq c hmod, phiE_eq_of_emod_eq c hmod2]
    exact hnat d
  obtain ⟨u0, _, _, ht0⟩ := hex_step 0
  obtain ⟨u1, _, _, ht1⟩ := hex_step 1
  let tEven : ℤ := 0 + 2 * (u0 : ℤ)
  let tOdd : ℤ := 1 + 2 * (u1 : ℤ)
  refine ⟨tEven, tOdd, by dsimp [tEven]; omega, by dsimp [tOdd]; omega, fun z => ?_⟩
  constructor
  · intro hz
    by_cases hpar : z % 2 = 0
    · left
      by_contra hne
      have hnn := Int.emod_nonneg (z - tEven) (by omega : 2 * (m : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos (z - tEven) (by omega : (0 : ℤ) < 2 * (m : ℤ))
      let qz := (z - tEven) / (2 * (m : ℤ))
      let rz := (z - tEven) % (2 * (m : ℤ))
      have hd := Int.emod_add_mul_ediv (z - tEven) (2 * (m : ℤ))
      let x := tEven + 2 * (m : ℤ) * qz
      have hzx : z - x = rz := by dsimp [x, qz, rz]; linarith only [hd]
      have hx_tr := hstep_all tEven ht0 qz
      have hpar_zx : (z - x) % 2 = 0 := by
        have h2q : (2 * (m : ℤ) * qz) % 2 = 0 := by rw [mul_assoc]; exact Int.mul_emod_right 2 _
        have : z - x = (z - tEven) - 2 * (m : ℤ) * qz := by dsimp [x]; ring
        rw [this, Int.sub_emod, h2q, sub_zero, Int.emod_emod]
        dsimp [tEven]; omega
      have hge := hgap x z (by omega) hpar_zx hx_tr hz
      omega
    · right
      by_contra hne
      have hnn := Int.emod_nonneg (z - tOdd) (by omega : 2 * (m : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos (z - tOdd) (by omega : (0 : ℤ) < 2 * (m : ℤ))
      let qz := (z - tOdd) / (2 * (m : ℤ))
      let rz := (z - tOdd) % (2 * (m : ℤ))
      have hd := Int.emod_add_mul_ediv (z - tOdd) (2 * (m : ℤ))
      let x := tOdd + 2 * (m : ℤ) * qz
      have hzx : z - x = rz := by dsimp [x, qz, rz]; linarith only [hd]
      have hx_tr := hstep_all tOdd ht1 qz
      have hpar_zx : (z - x) % 2 = 0 := by
        have h2q : (2 * (m : ℤ) * qz) % 2 = 0 := by rw [mul_assoc]; exact Int.mul_emod_right 2 _
        have : z - x = (z - tOdd) - 2 * (m : ℤ) * qz := by dsimp [x]; ring
        rw [this, Int.sub_emod, h2q, sub_zero, Int.emod_emod]
        dsimp [tOdd]; omega
      have hge := hgap x z (by omega) hpar_zx hx_tr hz
      omega
  · rintro (h0 | h1)
    · have hd := Int.emod_add_mul_ediv (z - tEven) (2 * (m : ℤ))
      have hz_eq : z = tEven + 2 * (m : ℤ) * ((z - tEven) / (2 * (m : ℤ))) := by
        linarith only [hd, h0]
      rw [hz_eq]
      exact hstep_all tEven ht0 _
    · have hd := Int.emod_add_mul_ediv (z - tOdd) (2 * (m : ℤ))
      have hz_eq : z = tOdd + 2 * (m : ℤ) * ((z - tOdd) / (2 * (m : ℤ))) := by
        linarith only [hd, h1]
      rw [hz_eq]
      exact hstep_all tOdd ht1 _

/-- Subclaim B.2 (Part 1) for ALL even `k ≥ 6`: in `Q_z = {z + 2*m*a + b}`, two distinct
same-color elements with `a1 ≤ a2` satisfy `a2 - a1 ∈ {s, s + 1}` where `s = (k - 2) / 2`. -/
lemma subclaim_B2_pair {k m q : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q) (heven : k % 2 = 0)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q)))
    (z : ℤ) {a1 a2 : Fin (k - 1)} {b1 b2 : Fin 2}
    (hne : (a1, b1) ≠ (a2, b2)) (hle : a1.val ≤ a2.val)
    (hcol : phiE k m q c (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)) =
      phiE k m q c (z + 2 * (m : ℤ) * (a2.val : ℤ) + (b2.val : ℤ))) :
    a2.val - a1.val = (k - 2) / 2 ∨ a2.val - a1.val = (k - 2) / 2 + 1 := by
  have hk5 : 5 ≤ k := by omega
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  let s := (k - 2) / 2
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  have hk_eq : k - 1 = 2 * s + 1 := by dsimp [s]; omega
  by_contra hnot
  push Not at hnot
  have hda : a2.val - a1.val = 0 ∨
      (1 ≤ a2.val - a1.val ∧ a2.val - a1.val ≤ s - 1) ∨
      (s + 2 ≤ a2.val - a1.val ∧ a2.val - a1.val ≤ 2 * s) := by omega
  rcases hda with hda0 | ⟨hda1, hda2⟩ | ⟨hda1, hda2⟩
  · have haeq : a1 = a2 := Fin.ext (by omega)
    subst haeq
    have hbne : b1.val ≠ b2.val := fun h => hne (Prod.ext rfl (Fin.ext h))
    have h1lt : 1 < periodL k m := by
      rw [hL]; have : 10 * m ≤ 2 * (k - 1) * m := Nat.mul_le_mul_right m (by omega); omega
    have hinD1 : InD k m q 1 := Or.inl ⟨by omega, by omega⟩
    rcases Nat.lt_or_gt_of_ne hbne with hlt | hgt
    · have hmod : ((z + 2 * (m : ℤ) * (a1.val : ℤ) + (b2.val : ℤ)) -
          (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ))) % (periodL k m : ℤ) = (1 : ℤ) := by
        have : (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b2.val : ℤ)) -
            (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)) = (1 : ℤ) := by omega
        rw [this]
        exact Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr h1lt)
      exact phiE_ne_of_inD hk5 hm hq hclean h1lt hinD1 hmod hcol.symm
    · have hmod : ((z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)) -
          (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b2.val : ℤ))) % (periodL k m : ℤ) = (1 : ℤ) := by
        have : (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)) -
            (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b2.val : ℤ)) = (1 : ℤ) := by omega
        rw [this]
        exact Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr h1lt)
      exact phiE_ne_of_inD hk5 hm hq hclean h1lt hinD1 hmod hcol
  · set da := a2.val - a1.val
    let d : ℕ := 2 * m * da + b2.val - b1.val
    have h2m_le : 2 * m ≤ 2 * m * da := by nlinarith only [hda1]
    have hd_z : (z + 2 * (m : ℤ) * (a2.val : ℤ) + (b2.val : ℤ)) -
        (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)) = (d : ℤ) := by
      have ha_eq : (a2.val : ℤ) - (a1.val : ℤ) = (da : ℤ) := by omega
      have hge : b1.val ≤ 2 * m * da + b2.val := by omega
      have hdn : (d : ℤ) = ((2 * m * da : ℕ) : ℤ) + (b2.val : ℤ) - (b1.val : ℤ) := by
        rw [show d = 2 * m * da + b2.val - b1.val from rfl, Nat.cast_sub hge, Nat.cast_add]
      push_cast at hdn
      nlinarith only [ha_eq, hdn]
    have hd_hi : d ≤ (k - 4) * m + 1 := by
      have h2s : 2 * (s - 1) = k - 4 := by dsimp [s]; omega
      have : 2 * m * da ≤ (k - 4) * m := by nlinarith only [hda2, h2s]
      dsimp [d]; omega
    have hd_lt : d < periodL k m := by
      rw [hL]
      have : (k - 4) * m + 4 * m ≤ 2 * (k - 1) * m := by
        have : (k - 4) + 4 ≤ 2 * (k - 1) := by omega
        nlinarith only [this]
      omega
    have hinD : InD k m q d := by
      by_cases h1 : da = 1 ∧ b1.val = 1 ∧ b2.val = 0
      · rcases h1 with ⟨hda_1, hb1, hb2⟩
        have hd_val : d = 2 * m - 1 := by dsimp [d]; rw [hda_1, hb1, hb2]; omega
        left; rw [hd_val]; exact ⟨by omega, by omega⟩
      · right; left
        refine ⟨0, by omega, ?_⟩
        simp only [show k % 2 ≠ 1 by omega, ↓reduceIte, zero_mul, add_zero]
        have hlo : 2 * m ≤ d := by
          by_cases hda_eq1 : da = 1
          · dsimp [d]; rw [hda_eq1, mul_one]; omega
          · have hda_ge2 : 2 ≤ da := by omega
            have : 4 * m ≤ 2 * m * da := by nlinarith only [hda_ge2]
            dsimp [d]; omega
        exact ⟨hlo, by omega⟩
    have hmod : ((z + 2 * (m : ℤ) * (a2.val : ℤ) + (b2.val : ℤ)) -
        (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ))) % (periodL k m : ℤ) = (d : ℤ) := by
      rw [hd_z]; exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt)
    exact phiE_ne_of_inD hk5 hm hq hclean hd_lt hinD hmod hcol.symm
  · set da := a2.val - a1.val
    let d : ℕ := 2 * m * da + b2.val - b1.val
    have h2m_le : 2 * m ≤ 2 * m * da := by nlinarith only [hda1]
    have hd_z : (z + 2 * (m : ℤ) * (a2.val : ℤ) + (b2.val : ℤ)) -
        (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)) = (d : ℤ) := by
      have ha_eq : (a2.val : ℤ) - (a1.val : ℤ) = (da : ℤ) := by omega
      have hge : b1.val ≤ 2 * m * da + b2.val := by omega
      have hdn : (d : ℤ) = ((2 * m * da : ℕ) : ℤ) + (b2.val : ℤ) - (b1.val : ℤ) := by
        rw [show d = 2 * m * da + b2.val - b1.val from rfl, Nat.cast_sub hge, Nat.cast_add]
      push_cast at hdn
      nlinarith only [ha_eq, hdn]
    have hd_lo : (k + 2) * m - 1 ≤ d := by
      have h2s : 2 * (s + 2) = k + 2 := by dsimp [s]; omega
      have : (k + 2) * m ≤ 2 * m * da := by nlinarith only [hda1, h2s]
      dsimp [d]; omega
    have hd_hi : d ≤ (2 * k - 4) * m + 1 := by
      have h2s : 2 * (2 * s) = 2 * k - 4 := by dsimp [s]; omega
      have : 2 * m * da ≤ (2 * k - 4) * m := by nlinarith only [hda2, h2s]
      dsimp [d]; omega
    have hd_lt : d < periodL k m := by
      rw [hL]
      have : (2 * k - 4) * m + 2 * m = 2 * (k - 1) * m := by
        have : 2 * k - 4 + 2 = 2 * (k - 1) := by omega
        nlinarith only [this]
      omega
    have hinD : InD k m q d := by
      right; right
      refine ⟨heven, 0, by omega, ?_, ?_⟩
      · simpa only [zero_mul, add_zero] using hd_lo
      · simpa only [zero_mul, add_zero] using hd_hi
    have hmod : ((z + 2 * (m : ℤ) * (a2.val : ℤ) + (b2.val : ℤ)) -
        (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ))) % (periodL k m : ℤ) = (d : ℤ) := by
      rw [hd_z]; exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt)
    exact phiE_ne_of_inD hk5 hm hq hclean hd_lt hinD hmod hcol.symm

/-- Subclaim B.2 (Part 2) for ALL even `k ≥ 6`: every color appears exactly twice in `Q_z`. -/
lemma subclaim_B2_count {k m q : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q) (heven : k % 2 = 0)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q)))
    (z : ℤ) (γ : Fin (k - 1)) :
    ((Finset.univ : Finset (Fin (k - 1) × Fin 2)).filter
      (fun p => phiE k m q c (z + 2 * (m : ℤ) * (p.1.val : ℤ) + (p.2.val : ℤ)) = γ)).card =
      2 := by
  let s := (k - 2) / 2
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  have hk_eq : k - 1 = 2 * s + 1 := by dsimp [s]; omega
  let f : Fin (2 * s + 1) × Fin 2 → Fin (2 * s + 1) := fun p =>
    Fin.cast hk_eq (phiE k m q c (z + 2 * (m : ℤ) * (p.1.val : ℤ) + (p.2.val : ℤ)))
  have hpair : ∀ p1 p2 : Fin (2 * s + 1) × Fin 2, p1 ≠ p2 → p1.1.val ≤ p2.1.val →
      f p1 = f p2 → p2.1.val - p1.1.val = s ∨ p2.1.val - p1.1.val = s + 1 := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ hne hle hcol
    dsimp at hle ⊢
    have hcol' : phiE k m q c (z + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)) =
        phiE k m q c (z + 2 * (m : ℤ) * (a2.val : ℤ) + (b2.val : ℤ)) := by
      simpa [f] using congrArg (Fin.cast hk_eq.symm) hcol
    have hne' : (Fin.cast hk_eq.symm a1, b1) ≠ (Fin.cast hk_eq.symm a2, b2) := by
      intro h; apply hne
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1)) h2
    exact subclaim_B2_pair hk hm hq heven hclean z hne' (by simpa using hle) (by simpa using hcol')
  have h2 := pairedRing_count_eq_two hs2 f hpair (Fin.cast hk_eq γ)
  trans ((Finset.univ : Finset (Fin (2 * s + 1) × Fin 2)).filter
      (fun p => f p = Fin.cast hk_eq γ)).card
  · apply Finset.card_bij (fun p _ => (Fin.cast hk_eq p.1, p.2))
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [f] using congrArg (Fin.cast hk_eq) hp.2
    · intro p1 _ p2 _ h
      have h1 := congrArg (fun q => q.1.val) h
      have h2' := congrArg Prod.snd h
      exact Prod.ext (Fin.ext (by simpa using h1)) h2'
    · intro ⟨a, b⟩ h
      rw [Finset.mem_filter] at h
      refine ⟨(Fin.cast hk_eq.symm a, b), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [f] using congrArg (Fin.cast hk_eq.symm) h.2
      · ext <;> simp
  · exact h2

private lemma int_neg_emod_zero {a b : ℤ} (h : a % b = 0) : (-a) % b = 0 :=
  Int.dvd_iff_emod_eq_zero.mp (dvd_neg.mpr (Int.dvd_iff_emod_eq_zero.mpr h))

/-- Subclaim B.3 for ALL even `k ≥ 6`: `phiE i ∈ {phiE (i - 2), phiE (i + 2 * m - 2)}`. -/
lemma subclaim_B3 {k m q : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q) (heven : k % 2 = 0)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q)))
    (i : ℤ) :
    phiE k m q c i = phiE k m q c (i - 2) ∨
      phiE k m q c i = phiE k m q c (i + 2 * (m : ℤ) - 2) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hne1, hne2⟩
  have hk5 : 5 ≤ k := by omega
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  let s := (k - 2) / 2
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  have hk_eq : k - 1 = 2 * s + 1 := by dsimp [s]; omega
  set γ := phiE k m q c i
  -- Step 1: Compare `Q_{i - 2}` and `Q_{i - 1}` to find `a0` in `R_{i - 2}` of color `γ`.
  let cntR : ℤ → ℕ := fun u =>
    ((Finset.univ : Finset (Fin (k - 1))).filter
      (fun a => phiE k m q c (u + 2 * (m : ℤ) * (a.val : ℤ)) = γ)).card
  have hsplit : ∀ u : ℤ, cntR u + cntR (u + 1) = 2 := by
    intro u
    have hq2 := subclaim_B2_count hk hm hq heven hclean u γ
    rw [← hq2, Finset.card_filter, Fintype.sum_prod_type]
    have hsum2 : ∀ a : Fin (k - 1),
        ∑ b : Fin 2,
          (if phiE k m q c (u + 2 * (m : ℤ) * (a.val : ℤ) + (b.val : ℤ)) = γ then 1 else 0) =
        (if phiE k m q c (u + 2 * (m : ℤ) * (a.val : ℤ)) = γ then 1 else 0) +
        (if phiE k m q c ((u + 1) + 2 * (m : ℤ) * (a.val : ℤ)) = γ then 1 else 0) := by
      intro a
      rw [Fin.sum_univ_two]
      have h0 : u + 2 * (m : ℤ) * (a.val : ℤ) + ((0 : Fin 2).val : ℤ) =
          u + 2 * (m : ℤ) * (a.val : ℤ) := by simp
      have h1 : u + 2 * (m : ℤ) * (a.val : ℤ) + ((1 : Fin 2).val : ℤ) =
          (u + 1) + 2 * (m : ℤ) * (a.val : ℤ) := by simp; ring
      rw [h0, h1]
    simp_rw [hsum2, Finset.sum_add_distrib, ← Finset.card_filter]
    rfl
  have hR_i : 1 ≤ cntR i := by
    apply Finset.card_pos.mpr
    refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [γ]
  have hR_im2 : 1 ≤ cntR (i - 2) := by
    have h1 := hsplit (i - 2)
    have h2 := hsplit (i - 1)
    have hrew1 : (i - 2) + 1 = i - 1 := by ring
    have hrew2 : (i - 1) + 1 = i := by ring
    rw [hrew1] at h1; rw [hrew2] at h2
    omega
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hR_im2
  rw [Finset.mem_filter] at ha0
  let x : ℤ := (i - 2) + 2 * (m : ℤ) * (a0.val : ℤ)
  have hx_phi : phiE k m q c x = γ := ha0.2
  -- Step 2: Show `b0 := (k - 1 - a0) % (k - 1) ∈ {s, s + 1}`.
  let b0 : ℕ := if a0.val = 0 then 0 else k - 1 - a0.val
  have hb0_lt : b0 < k - 1 := by dsimp [b0]; split_ifs <;> omega
  have hmod_ix : (i - x) % (periodL k m : ℤ) =
      (2 + 2 * (m : ℤ) * (b0 : ℤ)) % (periodL k m : ℤ) := by
    dsimp [x, b0]
    split_ifs with ha0_0
    · rw [ha0_0]; simp
    · have hdiff : (i - (i - 2 + 2 * (m : ℤ) * (a0.val : ℤ))) -
          (2 + 2 * (m : ℤ) * ((k - 1 - a0.val : ℕ) : ℤ)) = -(periodL k m : ℤ) := by
        rw [hL]
        have : ((k - 1 - a0.val : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (a0.val : ℤ) := by omega
        rw [this]; push_cast; ring
      have : i - (i - 2 + 2 * (m : ℤ) * (a0.val : ℤ)) =
          (2 + 2 * (m : ℤ) * ((k - 1 - a0.val : ℕ) : ℤ)) + (-1) * (periodL k m : ℤ) := by
        linarith only [hdiff]
      rw [this, Int.add_mul_emod_self_right]
  have hb0_mid : b0 = s ∨ b0 = s + 1 := by
    by_contra hnot_b
    push Not at hnot_b
    by_cases hb0_0 : b0 = 0
    · have ha0_0 : a0.val = 0 := by dsimp [b0] at hb0_0; split_ifs at hb0_0 <;> omega
      have hx_eq : x = i - 2 := by dsimp [x]; rw [ha0_0]; simp
      exact hne1 (hx_eq ▸ hx_phi.symm)
    · by_cases hb0_last : b0 = 2 * s
      · have ha0_1 : a0.val = 1 := by dsimp [b0] at hb0_last; split_ifs at hb0_last <;> omega
        have hx_eq : x = i + 2 * (m : ℤ) - 2 := by dsimp [x]; rw [ha0_1]; push_cast; ring
        exact hne2 (hx_eq ▸ hx_phi.symm)
      · let d : ℕ := 2 + 2 * m * b0
        have hd_lt : d < periodL k m := by
          rw [hL]
          have : b0 + 1 ≤ k - 1 := by omega
          have : 2 * m * (b0 + 1) ≤ 2 * m * (k - 1) := Nat.mul_le_mul_left _ this
          dsimp [d]; linarith only [this, hm]
        have hmod_d : (i - x) % (periodL k m : ℤ) = (d : ℤ) := by
          rw [hmod_ix]
          have : 2 + 2 * (m : ℤ) * (b0 : ℤ) = (d : ℤ) := by dsimp [d]
          rw [this]
          exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt)
        have hinD : InD k m q d := by
          rcases (by omega : (1 ≤ b0 ∧ b0 ≤ s - 1) ∨ (s + 2 ≤ b0 ∧ b0 ≤ 2 * s - 1)) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; left
            refine ⟨0, by omega, ?_⟩
            simp only [show k % 2 ≠ 1 by omega, ↓reduceIte, zero_mul, add_zero]
            have hlo : 2 * m ≤ d := by
              have : 2 * m ≤ 2 * m * b0 := by nlinarith only [h1]
              dsimp [d]; omega
            have hhi : d ≤ (k - 4) * m + 2 := by
              have h2s : 2 * (s - 1) = k - 4 := by dsimp [s]; omega
              have : 2 * m * b0 ≤ (k - 4) * m := by nlinarith only [h2, h2s]
              dsimp [d]; omega
            exact ⟨hlo, hhi⟩
          · right; right
            refine ⟨heven, 0, by omega, ?_, ?_⟩
            · simp only [zero_mul, add_zero]
              have h2s : 2 * (s + 2) = k + 2 := by dsimp [s]; omega
              have : (k + 2) * m ≤ 2 * m * b0 := by nlinarith only [h1, h2s]
              dsimp [d]; omega
            · simp only [zero_mul, add_zero]
              have h2s : 2 * (2 * s - 1) = 2 * k - 6 := by dsimp [s]; omega
              have : 2 * m * b0 ≤ (2 * k - 6) * m := by nlinarith only [h2, h2s]
              have : (2 * k - 6) * m + 2 * m = (2 * k - 4) * m := by
                have : 2 * k - 6 + 2 = 2 * k - 4 := by omega
                nlinarith only [this]
              dsimp [d]; omega
        exact phiE_ne_of_inD hk5 hm hq hclean hd_lt hinD hmod_d hx_phi.symm
  -- Step 3: Find the other element `y = x + 2 * m * a1 + b1` of color `γ` in `Q_x`.
  have hQ_x := subclaim_B2_count hk hm hq heven hclean x γ
  have h1lt : 1 < ((Finset.univ : Finset (Fin (k - 1) × Fin 2)).filter
      (fun p => phiE k m q c (x + 2 * (m : ℤ) * (p.1.val : ℤ) + (p.2.val : ℤ)) = γ)).card := by
    omega
  obtain ⟨p1, hp1, p2, hp2, hpne⟩ := Finset.one_lt_card.mp h1lt
  rw [Finset.mem_filter] at hp1 hp2
  let p0 : Fin (k - 1) × Fin 2 := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hex_other : ∃ p : Fin (k - 1) × Fin 2, p ≠ p0 ∧
      phiE k m q c (x + 2 * (m : ℤ) * (p.1.val : ℤ) + (p.2.val : ℤ)) = γ := by
    by_cases h : p1 = p0
    · exact ⟨p2, fun h2 => hpne (h.trans h2.symm), hp2.2⟩
    · exact ⟨p1, h, hp1.2⟩
  obtain ⟨⟨a1, b1⟩, hp_ne0, hy_phi⟩ := hex_other
  have ha1_mid : a1.val = s ∨ a1.val = s + 1 := by
    have hpair := subclaim_B2_pair hk hm hq heven hclean x
      (a1 := ⟨0, by omega⟩) (b1 := ⟨0, by omega⟩)
      (a2 := a1) (b2 := b1) hp_ne0.symm (Nat.zero_le _) (by simpa [hx_phi] using hy_phi.symm)
    simpa [s] using hpair
  let y : ℤ := x + 2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)
  -- Step 4: Check all 6 combinations of `(b0 - a1) ∈ {-1, 0, 1}` and `b1 ∈ {0, 1}`!
  have hmod_iy : (i - y) % (periodL k m : ℤ) =
      (2 + 2 * (m : ℤ) * ((b0 : ℤ) - (a1.val : ℤ)) - (b1.val : ℤ)) % (periodL k m : ℤ) := by
    have hsub : i - y = (i - x) - (2 * (m : ℤ) * (a1.val : ℤ) + (b1.val : ℤ)) := by dsimp [y]; ring
    rw [hsub, Int.sub_emod, hmod_ix, ← Int.sub_emod]
    congr 1; ring
  have hdiff_cases : (b0 : ℤ) - (a1.val : ℤ) = 0 ∨
      (b0 : ℤ) - (a1.val : ℤ) = 1 ∨
      (b0 : ℤ) - (a1.val : ℤ) = -1 := by omega
  have hb1_cases : b1.val = 0 ∨ b1.val = 1 := by omega
  have hL_gt : 2 * m + 2 < periodL k m := by
    rw [hL]; have : 10 * m ≤ 2 * (k - 1) * m := Nat.mul_le_mul_right m (by omega); omega
  rcases hdiff_cases with hba0 | hba1 | hbam1
  · rcases hb1_cases with hb1_0 | hb1_1
    · -- `i - y ≡ 2 (mod L)` ⇒ `y ≡ i - 2 (mod L)`
      have hmod2 : (y - (i - 2)) % (periodL k m : ℤ) = 0 := by
        rw [hba0, hb1_0] at hmod_iy
        have hiy2 : (i - y) % (periodL k m : ℤ) = 2 := by
          simpa using hmod_iy.trans (Int.emod_eq_of_lt (by omega) (by omega))
        have : y - (i - 2) = -(i - y - 2) := by ring
        rw [this]
        apply int_neg_emod_zero
        have h2mod : (2 : ℤ) % (periodL k m : ℤ) = 2 :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [Int.sub_emod, hiy2, h2mod, sub_self, Int.zero_emod]
      have := phiE_eq_of_emod_eq c hmod2
      exact hne1 (by rw [← this]; exact hy_phi.symm)
    · -- `i - y ≡ 1 (mod L)` ⇒ `1 ∈ D1`
      rw [hba0, hb1_1] at hmod_iy
      have hiy1 : (i - y) % (periodL k m : ℤ) = (1 : ℕ) := by
        simpa using hmod_iy.trans (Int.emod_eq_of_lt (by omega) (by omega))
      exact phiE_ne_of_inD hk5 hm hq hclean (by omega) (Or.inl ⟨by omega, by omega⟩) hiy1
        hy_phi.symm
  · -- `b0 - a1 = 1`: `i - y ≡ 2 * m + 2 - b1 ∈ {2 * m + 1, 2 * m + 2} ⊆ D2`
    let d : ℕ := 2 * m + 2 - b1.val
    have hd_lt : d < periodL k m := by dsimp [d]; omega
    have hinD : InD k m q d := by
      right; left
      refine ⟨0, by omega, ?_⟩
      simp only [show k % 2 ≠ 1 by omega, ↓reduceIte, zero_mul, add_zero]
      have : 2 * m ≤ (k - 4) * m := Nat.mul_le_mul_right m (by omega)
      dsimp [d]; omega
    have hiy : (i - y) % (periodL k m : ℤ) = (d : ℤ) := by
      rw [hba1] at hmod_iy
      have : 2 + 2 * (m : ℤ) * 1 - (b1.val : ℤ) = (d : ℤ) := by dsimp [d]; omega
      rw [this] at hmod_iy
      exact hmod_iy.trans (Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt))
    exact phiE_ne_of_inD hk5 hm hq hclean hd_lt hinD hiy hy_phi.symm
  · rcases hb1_cases with hb1_0 | hb1_1
    · -- `b0 - a1 = -1, b1 = 0`: `i - y ≡ 2 - 2 * m (mod L)` ⇒ `y ≡ i + 2 * m - 2 (mod L)`
      have hmod2 : (y - (i + 2 * (m : ℤ) - 2)) % (periodL k m : ℤ) = 0 := by
        rw [hbam1, hb1_0] at hmod_iy
        have : y - (i + 2 * (m : ℤ) - 2) = -((i - y) - (2 - 2 * (m : ℤ))) := by ring
        rw [this]
        apply int_neg_emod_zero
        rw [Int.sub_emod, hmod_iy]
        have hsimp : (2 + 2 * (m : ℤ) * -1 - ((0 : ℕ) : ℤ)) = 2 - 2 * (m : ℤ) := by push_cast; ring
        rw [hsimp, sub_self, Int.zero_emod]
      have := phiE_eq_of_emod_eq c hmod2
      exact hne2 (by rw [← this]; exact hy_phi.symm)
    · -- `b0 - a1 = -1, b1 = 1`: `i - y ≡ 1 - 2 * m (mod L)` ⇒ `y - i ≡ 2 * m - 1 ∈ D1`
      have hyi : (y - i) % (periodL k m : ℤ) = ((2 * m - 1 : ℕ) : ℤ) := by
        rw [hbam1, hb1_1] at hmod_iy
        have h1 : (y - i - ((2 * m - 1 : ℕ) : ℤ)) % (periodL k m : ℤ) = 0 := by
          have : y - i - ((2 * m - 1 : ℕ) : ℤ) = -((i - y) - (1 - 2 * (m : ℤ))) := by omega
          rw [this]
          apply int_neg_emod_zero
          rw [Int.sub_emod, hmod_iy]
          have hsimp : (2 + 2 * (m : ℤ) * -1 - ((1 : ℕ) : ℤ)) = 1 - 2 * (m : ℤ) := by
            push_cast; ring
          rw [hsimp, sub_self, Int.zero_emod]
        have h2 : y - i = ((2 * m - 1 : ℕ) : ℤ) + (y - i - ((2 * m - 1 : ℕ) : ℤ)) := by ring
        rw [h2, Int.add_emod, h1, add_zero, Int.emod_emod]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
      exact phiE_ne_of_inD hk5 hm hq hclean (d := 2 * m - 1) (by omega)
        (Or.inl ⟨by omega, by omega⟩) hyi hy_phi

/-- Subclaim B.4 for ALL even `k ≥ 6`: transition points are `2 * m`-periodic. -/
lemma subclaim_B4 {k m q : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q) (heven : k % 2 = 0)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q)))
    {x y : ℤ} (hmod : (x - y) % (2 * (m : ℤ)) = 0) :
    (phiE k m q c x = phiE k m q c (x - 2)) ↔ (phiE k m q c y = phiE k m q c (y - 2)) := by
  have hk5 : 5 ≤ k := by omega
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  -- One forward step: `phiE z ≠ phiE (z - 2) → phiE (z + 2 * m) ≠ phiE (z + 2 * m - 2)`.
  have hstep : ∀ z : ℤ,
      phiE k m q c z ≠ phiE k m q c (z - 2) →
      phiE k m q c (z + 2 * (m : ℤ)) ≠ phiE k m q c (z + 2 * (m : ℤ) - 2) := by
    intro z hne heq
    have hB3 := subclaim_B3 hk hm hq heven hclean z
    have h1 : phiE k m q c z = phiE k m q c (z + 2 * (m : ℤ) - 2) := hB3.resolve_left hne
    exact phiE_ne_add_two_m hk5 hm hq hclean z (heq.trans h1.symm)
  have hstep_nat : ∀ (d : ℕ) (z : ℤ),
      phiE k m q c z ≠ phiE k m q c (z - 2) →
      phiE k m q c (z + 2 * (m : ℤ) * (d : ℤ)) ≠
        phiE k m q c (z + 2 * (m : ℤ) * (d : ℤ) - 2) := by
    intro d
    induction d with
    | zero => intro z hz; simpa using hz
    | succ d ih =>
      intro z hz
      have h1 := hstep _ (ih z hz)
      have h2 : z + 2 * (m : ℤ) * ((d + 1 : ℕ) : ℤ) = z + 2 * (m : ℤ) * (d : ℤ) + 2 * (m : ℤ) := by
        push_cast; ring
      rw [h2]; exact h1
  -- For any `n : ℤ`, reduce `n` mod `(k - 1)` using `L = 2 * m * (k - 1)`!
  have hstep_int : ∀ (z n : ℤ),
      phiE k m q c z ≠ phiE k m q c (z - 2) →
      phiE k m q c (z + 2 * (m : ℤ) * n) ≠ phiE k m q c (z + 2 * (m : ℤ) * n - 2) := by
    intro z n hz
    have hnn := Int.emod_nonneg n (by omega : ((k - 1 : ℕ) : ℤ) ≠ 0)
    let d : ℕ := (n % ((k - 1 : ℕ) : ℤ)).toNat
    have hdz : (d : ℤ) = n % ((k - 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
    have hL_eq : (periodL k m : ℤ) = 2 * (m : ℤ) * ((k - 1 : ℕ) : ℤ) := by
      rw [hL]; push_cast; ring
    have hmod1 : ((z + 2 * (m : ℤ) * n) - (z + 2 * (m : ℤ) * (d : ℤ))) % (periodL k m : ℤ) = 0 := by
      have hd := Int.emod_add_mul_ediv n ((k - 1 : ℕ) : ℤ)
      have hdiff : (z + 2 * (m : ℤ) * n) - (z + 2 * (m : ℤ) * (d : ℤ)) =
          (n / ((k - 1 : ℕ) : ℤ)) * (periodL k m : ℤ) := by
        rw [hL_eq]; nlinarith only [hd, hdz]
      rw [hdiff]; exact Int.mul_emod_left _ _
    have hmod2 : ((z + 2 * (m : ℤ) * n - 2) - (z + 2 * (m : ℤ) * (d : ℤ) - 2)) %
        (periodL k m : ℤ) = 0 := by
      have : (z + 2 * (m : ℤ) * n - 2) - (z + 2 * (m : ℤ) * (d : ℤ) - 2) =
          (z + 2 * (m : ℤ) * n) - (z + 2 * (m : ℤ) * (d : ℤ)) := by ring
      rwa [this]
    rw [phiE_eq_of_emod_eq c hmod1, phiE_eq_of_emod_eq c hmod2]
    exact hstep_nat d z hz
  have hd := Int.emod_add_mul_ediv (x - y) (2 * (m : ℤ))
  have hxy : x = y + 2 * (m : ℤ) * ((x - y) / (2 * (m : ℤ))) := by linarith only [hd, hmod]
  have hyx : y = x + 2 * (m : ℤ) * (-((x - y) / (2 * (m : ℤ)))) := by linarith only [hd, hmod]
  constructor
  · intro hx; by_contra hy
    exact hstep_int y ((x - y) / (2 * (m : ℤ))) hy (hxy ▸ hx)
  · intro hy; by_contra hx
    exact hstep_int x (-((x - y) / (2 * (m : ℤ)))) hx (hyx ▸ hy)

/-- Subclaim B.5 for ALL even `k ≥ 6`: every ring `R_z = {z + 2 * m * a | a < k - 1}` is
rainbow (every color appears once). -/
lemma subclaim_B5_inj {k m q : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q) (heven : k % 2 = 0)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q)))
    (z : ℤ) :
    Function.Injective (fun a : Fin (k - 1) => phiE k m q c (z + 2 * (m : ℤ) * (a.val : ℤ))) := by
  have hk5 : 5 ≤ k := by omega
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  let s := (k - 2) / 2
  have hk_eq : k - 1 = 2 * s + 1 := by dsimp [s]; omega
  intro a1 a2 hcol
  by_contra hne
  -- Reduce to `(x, y)` with `(y - x) % L = (k - 2) * m` and `phiE x = phiE y`.
  have hex_pair : ∃ x y : ℤ, (y - x) % (periodL k m : ℤ) = (((k - 2) * m : ℕ) : ℤ) ∧
      phiE k m q c x = phiE k m q c y := by
    have hlt_or : a1.val < a2.val ∨ a2.val < a1.val :=
      Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hfrom : ∀ u v : Fin (k - 1), u.val < v.val →
        phiE k m q c (z + 2 * (m : ℤ) * (u.val : ℤ)) =
          phiE k m q c (z + 2 * (m : ℤ) * (v.val : ℤ)) →
        ∃ x y : ℤ, (y - x) % (periodL k m : ℤ) = (((k - 2) * m : ℕ) : ℤ) ∧
          phiE k m q c x = phiE k m q c y := by
      intro u v huv hcol_uv
      have hpair := subclaim_B2_pair hk hm hq heven hclean z
        (a1 := u) (b1 := ⟨0, by omega⟩) (a2 := v) (b2 := ⟨0, by omega⟩)
        (fun h => by have := congrArg (fun p => p.1.val) h; dsimp at this; omega)
        (by omega) (by simpa using hcol_uv)
      have hkm_lt : (k - 2) * m < periodL k m := by
        rw [hL]
        have : k - 2 < 2 * (k - 1) := by omega
        exact Nat.mul_lt_mul_of_pos_right this (by omega)
      rcases hpair with hs_eq | hs1_eq
      · refine ⟨z + 2 * (m : ℤ) * (u.val : ℤ), z + 2 * (m : ℤ) * (v.val : ℤ), ?_, hcol_uv⟩
        have hsub : (z + 2 * (m : ℤ) * (v.val : ℤ)) - (z + 2 * (m : ℤ) * (u.val : ℤ)) =
            (((k - 2) * m : ℕ) : ℤ) := by
          have h1 : (v.val : ℤ) - (u.val : ℤ) = (s : ℤ) := by dsimp [s]; omega
          have h2 : 2 * (s : ℤ) = ((k - 2 : ℕ) : ℤ) := by dsimp [s]; omega
          push_cast; nlinarith only [h1, h2]
        rw [hsub]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hkm_lt)
      · refine ⟨z + 2 * (m : ℤ) * (v.val : ℤ), z + 2 * (m : ℤ) * (u.val : ℤ), ?_, hcol_uv.symm⟩
        have hsub : (z + 2 * (m : ℤ) * (u.val : ℤ)) - (z + 2 * (m : ℤ) * (v.val : ℤ)) =
            (((k - 2) * m : ℕ) : ℤ) + (-1) * (periodL k m : ℤ) := by
          rw [hL]
          have h1 : (v.val : ℤ) - (u.val : ℤ) = (s : ℤ) + 1 := by dsimp [s]; omega
          have h2 : 2 * (s : ℤ) = ((k - 2 : ℕ) : ℤ) := by dsimp [s]; omega
          have h3 : ((k - 2 : ℕ) : ℤ) + 2 + ((k - 2 : ℕ) : ℤ) = 2 * ((k - 1 : ℕ) : ℤ) := by omega
          push_cast; nlinarith only [h1, h2, h3]
        rw [hsub, Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hkm_lt)
    rcases hlt_or with hlt | hgt
    · exact hfrom a1 a2 hlt hcol
    · exact hfrom a2 a1 hgt hcol.symm
  obtain ⟨x, y, hmod_yx, hxy_col⟩ := hex_pair
  set γ := phiE k m q c x
  -- Induction on `l : ℕ`: `phiE (x + 2 * l) = γ ∧ phiE (y + 2 * l) = γ`.
  have hind : ∀ l : ℕ, phiE k m q c (x + 2 * (l : ℤ)) = γ ∧ phiE k m q c (y + 2 * (l : ℤ)) = γ := by
    intro l
    induction l with
    | zero => simpa [γ] using hxy_col.symm
    | succ l ih =>
      let w : ℤ := y + 2 * (l : ℤ) + 2 - 2 * (m : ℤ)
      -- `(w - (x + 2 * l)) % L = (k - 4) * m + 2 ∈ D2`!
      let d : ℕ := (k - 4) * m + 2
      have hd_lt : d < periodL k m := by
        rw [hL]
        have : (k - 4) * m + 4 * m ≤ 2 * (k - 1) * m := by
          have : (k - 4) + 4 ≤ 2 * (k - 1) := by omega
          nlinarith only [this]
        dsimp [d]; omega
      have hinD : InD k m q d := by
        right; left
        refine ⟨0, by omega, ?_⟩
        simp only [show k % 2 ≠ 1 by omega, ↓reduceIte, zero_mul, add_zero]
        have : 2 * m ≤ (k - 4) * m := Nat.mul_le_mul_right m (by omega)
        dsimp [d]; omega
      have hmod_w : (w - (x + 2 * (l : ℤ))) % (periodL k m : ℤ) = (d : ℤ) := by
        have h1 : w - (x + 2 * (l : ℤ)) = (y - x) + (2 - 2 * (m : ℤ)) := by dsimp [w]; ring
        have hkm_lt : (k - 2) * m < periodL k m := by
          rw [hL]
          have : k - 2 < 2 * (k - 1) := by omega
          exact Nat.mul_lt_mul_of_pos_right this (by omega)
        have hkm_mod : (((k - 2) * m : ℕ) : ℤ) % (periodL k m : ℤ) = (((k - 2) * m : ℕ) : ℤ) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hkm_lt)
        rw [h1, Int.add_emod, hmod_yx, ← hkm_mod, ← Int.add_emod]
        have h2 : (((k - 2) * m : ℕ) : ℤ) + (2 - 2 * (m : ℤ)) = (d : ℤ) := by
          dsimp [d]
          have : (k - 4) + 2 = k - 2 := by omega
          have : ((k - 4) * m : ℕ) + 2 * m = (k - 2) * m := by nlinarith only [this]
          omega
        rw [h2]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt)
      have hw_ne : phiE k m q c w ≠ phiE k m q c (x + 2 * (l : ℤ)) :=
        phiE_ne_of_inD hk5 hm hq hclean hd_lt hinD hmod_w
      have hw_ne2 : phiE k m q c w ≠ phiE k m q c (w + 2 * (m : ℤ) - 2) := by
        have : w + 2 * (m : ℤ) - 2 = y + 2 * (l : ℤ) := by dsimp [w]; ring
        rw [this, ih.2, ← ih.1]
        exact hw_ne
      have hw_eq : phiE k m q c w = phiE k m q c (w - 2) :=
        (subclaim_B3 hk hm hq heven hclean w).resolve_right hw_ne2
      have hmod_wy : (w - (y + 2 * ((l + 1 : ℕ) : ℤ))) % (2 * (m : ℤ)) = 0 := by
        have : w - (y + 2 * ((l + 1 : ℕ) : ℤ)) = (-1) * (2 * (m : ℤ)) := by
          dsimp [w]; ring
        rw [this]; exact Int.mul_emod_left _ _
      have hmod_wx : (w - (x + 2 * ((l + 1 : ℕ) : ℤ))) % (2 * (m : ℤ)) = 0 := by
        have hdiv : (2 * (m : ℤ)) ∣ (y - x) := by
          have hd_yx := Int.emod_add_mul_ediv (y - x) (periodL k m : ℤ)
          rw [hmod_yx] at hd_yx
          refine ⟨(s : ℤ) + ((k - 1 : ℕ) : ℤ) * ((y - x) / (periodL k m : ℤ)), ?_⟩
          have hL_eq : (periodL k m : ℤ) = 2 * (m : ℤ) * ((k - 1 : ℕ) : ℤ) := by
            rw [hL]; push_cast; ring
          have h2s : 2 * (s : ℤ) = ((k - 2 : ℕ) : ℤ) := by dsimp [s]; omega
          have hkm_z : (((k - 2) * m : ℕ) : ℤ) = ((k - 2 : ℕ) : ℤ) * (m : ℤ) := by push_cast; ring
          have h1 : (periodL k m : ℤ) * ((y - x) / (periodL k m : ℤ)) =
              2 * (m : ℤ) * ((k - 1 : ℕ) : ℤ) * ((y - x) / (periodL k m : ℤ)) := by
            rw [hL_eq]
          nlinarith only [hd_yx, h2s, hkm_z, h1]
        obtain ⟨q_yx, hq_yx⟩ := hdiv
        have : w - (x + 2 * ((l + 1 : ℕ) : ℤ)) = (q_yx - 1) * (2 * (m : ℤ)) := by
          dsimp [w]; linarith only [hq_yx]
        rw [this]; exact Int.mul_emod_left _ _
      have hy_step := (subclaim_B4 hk hm hq heven hclean hmod_wy).mp hw_eq
      have hx_step := (subclaim_B4 hk hm hq heven hclean hmod_wx).mp hw_eq
      have hsub_x : x + 2 * ((l + 1 : ℕ) : ℤ) - 2 = x + 2 * (l : ℤ) := by push_cast; ring
      have hsub_y : y + 2 * ((l + 1 : ℕ) : ℤ) - 2 = y + 2 * (l : ℤ) := by push_cast; ring
      rw [hsub_x] at hx_step; rw [hsub_y] at hy_step
      exact ⟨hx_step.trans ih.1, hy_step.trans ih.2⟩
  have hm_eq := (hind m).1
  exact phiE_ne_add_two_m hk5 hm hq hclean x hm_eq

/-- Discrete intermediate value theorem for a `0/1`-step counter. -/
private lemma discrete_ivt {f : ℕ → ℕ} (hf0 : f 0 = 0) (hstep : ∀ n, f (n + 1) ≤ f n + 1)
    {N a : ℕ} (ha : a ≤ f N) : ∃ u ≤ N, f u = a := by
  induction N with
  | zero => exact ⟨0, le_refl 0, by omega⟩
  | succ N ih =>
    by_cases hle : a ≤ f N
    · obtain ⟨u, hu, hfu⟩ := ih hle
      exact ⟨u, by omega, hfu⟩
    · have := hstep N
      exact ⟨N + 1, le_refl _, by omega⟩

/-- Claim 4.6 for ALL even `k ≥ 6` (unified Appendix B). -/
lemma local_structure_even_ge6 {k m q : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    (heven : k % 2 = 0)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q))) :
    ∃ tEven tOdd : ℤ, tEven % 2 = 0 ∧ tOdd % 2 = 1 ∧
      ∀ z : ℤ, (phiE k m q c z ≠ phiE k m q c (z - 2)) ↔
        ((z - tEven) % (2 * (m : ℤ)) = 0 ∨ (z - tOdd) % (2 * (m : ℤ)) = 0) := by
  have hk5 : 5 ≤ k := by omega
  have hL : periodL k m = 2 * (k - 1) * m := periodL_even heven
  -- For each parity `p : ℤ`, prove a unique `v0 < m` has `phiE` changing at `p + 2 * (v0 + 1)`.
  have huniq_par : ∀ p : ℤ, ∃ t : ℤ, t % 2 = p % 2 ∧
      ∀ z : ℤ, z % 2 = p % 2 →
        (phiE k m q c z ≠ phiE k m q c (z - 2) ↔ (z - t) % (2 * (m : ℤ)) = 0) := by
    intro p
    let countT : ℕ → ℕ := fun u =>
      ((Finset.range u).filter (fun v : ℕ =>
        phiE k m q c (p + 2 * ((v + 1 : ℕ) : ℤ)) ≠ phiE k m q c (p + 2 * (v : ℤ)))).card
    have hcount0 : countT 0 = 0 := by simp [countT]
    have hcount_succ : ∀ u : ℕ, countT (u + 1) = countT u +
        (if phiE k m q c (p + 2 * ((u + 1 : ℕ) : ℤ)) ≠ phiE k m q c (p + 2 * (u : ℤ))
          then 1 else 0) := by
      intro u
      dsimp [countT]
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [add_zero]
      · rw [Finset.card_insert_of_notMem (by simp)]
    -- Key shift identity: `phiE (p + 2*u + 2*m*j) = phiE (p + 2*m*(j + countT u))`.
    have hshift : ∀ (u : ℕ) (j : ℤ),
        phiE k m q c (p + 2 * (u : ℤ) + 2 * (m : ℤ) * j) =
          phiE k m q c (p + 2 * (m : ℤ) * (j + (countT u : ℤ))) := by
      intro u
      induction u with
      | zero => intro j; simp [hcount0]
      | succ u ih =>
        intro j
        have hmod_step : ((p + 2 * ((u + 1 : ℕ) : ℤ) + 2 * (m : ℤ) * j) -
            (p + 2 * ((u + 1 : ℕ) : ℤ))) % (2 * (m : ℤ)) = 0 := by
          have : (p + 2 * ((u + 1 : ℕ) : ℤ) + 2 * (m : ℤ) * j) -
              (p + 2 * ((u + 1 : ℕ) : ℤ)) = j * (2 * (m : ℤ)) := by ring
          rw [this]; exact Int.mul_emod_left _ _
        have hsub_u : p + 2 * ((u + 1 : ℕ) : ℤ) - 2 = p + 2 * (u : ℤ) := by push_cast; ring
        have hsub_uj : p + 2 * ((u + 1 : ℕ) : ℤ) + 2 * (m : ℤ) * j - 2 =
            p + 2 * (u : ℤ) + 2 * (m : ℤ) * j := by push_cast; ring
        by_cases hch : phiE k m q c (p + 2 * ((u + 1 : ℕ) : ℤ)) =
            phiE k m q c (p + 2 * (u : ℤ))
        · have hcnt : countT (u + 1) = countT u := by
            rw [hcount_succ, ite_eq_right (not_not.mpr hch), add_zero]
          have hB4 := (subclaim_B4 hk hm hq heven hclean hmod_step).mpr (by rwa [hsub_u])
          rw [hsub_uj] at hB4
          rw [hcnt, hB4, ih j]
        · have hcnt : countT (u + 1) = countT u + 1 := by
            rw [hcount_succ, ite_eq_left hch]
          have hB4 : phiE k m q c (p + 2 * ((u + 1 : ℕ) : ℤ) + 2 * (m : ℤ) * j) ≠
              phiE k m q c (p + 2 * ((u + 1 : ℕ) : ℤ) + 2 * (m : ℤ) * j - 2) := by
            intro heq
            have := (subclaim_B4 hk hm hq heven hclean hmod_step).mp heq
            rw [hsub_u] at this; exact hch this
          have hB3 := (subclaim_B3 hk hm hq heven hclean _).resolve_left hB4
          have hrew : p + 2 * ((u + 1 : ℕ) : ℤ) + 2 * (m : ℤ) * j + 2 * (m : ℤ) - 2 =
              p + 2 * (u : ℤ) + 2 * (m : ℤ) * (j + 1) := by push_cast; ring
          rw [hrew] at hB3
          rw [hB3, ih (j + 1), hcnt]
          congr 1; push_cast; ring
    -- Plug in `u = m, j = 0`: `phiE (p + 2*m) = phiE (p + 2*m*(countT m))`.
    have hm0 : phiE k m q c (p + 2 * (m : ℤ)) =
        phiE k m q c (p + 2 * (m : ℤ) * (countT m : ℤ)) := by
      have := hshift m 0
      simpa [add_comm] using this
    -- Reduce `countT m` mod `k - 1` using `subclaim_B5_inj`: `countT m % (k - 1) = 1`.
    have hcm_mod : countT m % (k - 1) = 1 := by
      let r1 : Fin (k - 1) := ⟨1, by omega⟩
      let r2 : Fin (k - 1) := ⟨countT m % (k - 1), Nat.mod_lt _ (by omega)⟩
      have hmod_r2 : ((p + 2 * (m : ℤ) * (countT m : ℤ)) -
          (p + 2 * (m : ℤ) * (r2.val : ℤ))) % (periodL k m : ℤ) = 0 := by
        have hdiv := Nat.div_add_mod (countT m) (k - 1)
        have hdiff : (p + 2 * (m : ℤ) * (countT m : ℤ)) -
            (p + 2 * (m : ℤ) * (r2.val : ℤ)) =
            ((countT m / (k - 1) : ℕ) : ℤ) * (periodL k m : ℤ) := by
          have hL_z : (periodL k m : ℤ) = 2 * ((k - 1 : ℕ) : ℤ) * (m : ℤ) := by
            rw [hL]; push_cast; ring
          have hdiv_z : ((k - 1 : ℕ) : ℤ) * ((countT m / (k - 1) : ℕ) : ℤ) +
              ((countT m % (k - 1) : ℕ) : ℤ) = (countT m : ℤ) := by exact_mod_cast hdiv
          have hr2 : (r2.val : ℤ) = ((countT m % (k - 1) : ℕ) : ℤ) := rfl
          rw [hL_z, hr2]
          nlinarith only [hdiv_z]
        rw [hdiff]; exact Int.mul_emod_left _ _
      have heq : phiE k m q c (p + 2 * (m : ℤ) * (r1.val : ℤ)) =
          phiE k m q c (p + 2 * (m : ℤ) * (r2.val : ℤ)) := by
        rw [← phiE_eq_of_emod_eq c hmod_r2]
        simpa [r1] using hm0
      have hfin := subclaim_B5_inj hk hm hq heven hclean p heq
      have hval := congrArg Fin.val hfin
      simpa [r1, r2] using hval.symm
    -- Show `countT m = 1`!
    have hcm_eq1 : countT m = 1 := by
      by_contra hne1
      have hge_k : k ≤ countT m := by
        have hdiv : countT m = (k - 1) * (countT m / (k - 1)) + countT m % (k - 1) :=
          (Nat.div_add_mod _ _).symm
        have hdiv_pos : 1 ≤ countT m / (k - 1) :=
          Nat.pos_of_ne_zero fun h0 => by
            rw [h0, mul_zero, zero_add, hcm_mod] at hdiv
            exact hne1 hdiv
        have : k - 1 ≤ (k - 1) * (countT m / (k - 1)) := Nat.le_mul_of_pos_right _ hdiv_pos
        omega
      have hsurj := Finite.surjective_of_injective (subclaim_B5_inj hk hm hq heven hclean p)
      obtain ⟨a0, ha0⟩ := hsurj (phiE k m q c (p + 1))
      dsimp only at ha0
      have ha0_pos : 1 ≤ a0.val := by
        by_contra h0
        have ha0_0 : a0.val = 0 := by omega
        rw [ha0_0] at ha0
        have h1lt : 1 < periodL k m := by
          rw [hL]; have : 10 * m ≤ 2 * (k - 1) * m := Nat.mul_le_mul_right m (by omega); omega
        have hmod1 : ((p + 1) - p) % (periodL k m : ℤ) = (1 : ℕ) := by
          have : (p + 1) - p = 1 := by ring
          rw [this]; exact Int.emod_eq_of_lt (by omega) (by omega)
        exact phiE_ne_of_inD hk5 hm hq hclean h1lt (Or.inl ⟨by omega, by omega⟩) hmod1
          (by simpa using ha0.symm)
      obtain ⟨u, hu_le, hcu⟩ := discrete_ivt hcount0
        (fun n => by rw [hcount_succ]; split_ifs <;> omega)
        (N := m) (a := a0.val) (by omega)
      have hu_pos : 1 ≤ u := by
        by_contra h0; have hu0 : u = 0 := by omega
        rw [hu0, hcount0] at hcu; omega
      have hphi_u : phiE k m q c (p + 2 * (u : ℤ)) = phiE k m q c (p + 1) := by
        have h1 := hshift u 0
        simp only [mul_zero, add_zero, zero_add] at h1
        rw [h1, hcu, ha0]
      let d : ℕ := 2 * u - 1
      have hd_lt : d < periodL k m := by
        rw [hL]; have : 10 * m ≤ 2 * (k - 1) * m := Nat.mul_le_mul_right m (by omega)
        dsimp [d]; omega
      have hinD : InD k m q d := Or.inl ⟨by dsimp [d]; omega, by dsimp [d]; omega⟩
      have hmod_d : ((p + 2 * (u : ℤ)) - (p + 1)) % (periodL k m : ℤ) = (d : ℤ) := by
        have : (p + 2 * (u : ℤ)) - (p + 1) = (d : ℤ) := by dsimp [d]; omega
        rw [this]; exact Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hd_lt)
      exact phiE_ne_of_inD hk5 hm hq hclean hd_lt hinD hmod_d hphi_u
    -- Extract the unique `v0 < m` from `countT m = 1`.
    obtain ⟨v0, hv0⟩ := Finset.card_eq_one.mp hcm_eq1
    have hv0_mem : v0 ∈ (Finset.range m).filter (fun v : ℕ =>
        phiE k m q c (p + 2 * ((v + 1 : ℕ) : ℤ)) ≠ phiE k m q c (p + 2 * (v : ℤ))) := by
      rw [hv0]; exact Finset.mem_singleton_self v0
    rw [Finset.mem_filter, Finset.mem_range] at hv0_mem
    let t : ℤ := p + 2 * ((v0 + 1 : ℕ) : ℤ)
    refine ⟨t, by dsimp [t]; omega, fun z hz_par => ?_⟩
    have hnn := Int.emod_nonneg (z - (p + 2)) (by omega : 2 * (m : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos (z - (p + 2)) (by omega : (0 : ℤ) < 2 * (m : ℤ))
    have hrem_even : ((z - (p + 2)) % (2 * (m : ℤ))) % 2 = 0 := by
      have hd := Int.emod_add_mul_ediv (z - (p + 2)) (2 * (m : ℤ))
      have h2q : (2 * (m : ℤ) * ((z - (p + 2)) / (2 * (m : ℤ)))) % 2 = 0 := by
        rw [mul_assoc]; exact Int.mul_emod_right 2 _
      have : (z - (p + 2)) % (2 * (m : ℤ)) =
          (z - (p + 2)) - 2 * (m : ℤ) * ((z - (p + 2)) / (2 * (m : ℤ))) := by linarith only [hd]
      rw [this, Int.sub_emod, h2q, sub_zero, Int.emod_emod]
      omega
    let v : ℕ := (((z - (p + 2)) % (2 * (m : ℤ))) / 2).toNat
    have hv_lt : v < m := by dsimp [v]; omega
    have h2v : 2 * (v : ℤ) = (z - (p + 2)) % (2 * (m : ℤ)) := by dsimp [v]; omega
    have hmod_zv : (z - (p + 2 * ((v + 1 : ℕ) : ℤ))) % (2 * (m : ℤ)) = 0 := by
      have hd := Int.emod_add_mul_ediv (z - (p + 2)) (2 * (m : ℤ))
      have hdiff : z - (p + 2 * ((v + 1 : ℕ) : ℤ)) =
          ((z - (p + 2)) / (2 * (m : ℤ))) * (2 * (m : ℤ)) := by
        push_cast; linarith only [hd, h2v]
      rw [hdiff]; exact Int.mul_emod_left _ _
    have hsub_v : p + 2 * ((v + 1 : ℕ) : ℤ) - 2 = p + 2 * (v : ℤ) := by push_cast; ring
    have hB4 := subclaim_B4 hk hm hq heven hclean hmod_zv
    rw [hsub_v] at hB4
    constructor
    · intro hne
      have hv_ne : phiE k m q c (p + 2 * ((v + 1 : ℕ) : ℤ)) ≠ phiE k m q c (p + 2 * (v : ℤ)) :=
        fun heq => hne (hB4.mpr heq)
      have hv_in : v ∈ (Finset.range m).filter (fun w : ℕ =>
          phiE k m q c (p + 2 * ((w + 1 : ℕ) : ℤ)) ≠ phiE k m q c (p + 2 * (w : ℤ))) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, hv_ne⟩
      rw [hv0, Finset.mem_singleton] at hv_in
      rw [hv_in] at hmod_zv
      exact hmod_zv
    · intro hzt
      have hv_eq : v = v0 := by
        have hdiff : ((p + 2 * ((v + 1 : ℕ) : ℤ)) - t) % (2 * (m : ℤ)) = 0 := by
          have : (p + 2 * ((v + 1 : ℕ) : ℤ)) - t =
              (z - t) - (z - (p + 2 * ((v + 1 : ℕ) : ℤ))) := by ring
          rw [this, Int.sub_emod, hzt, hmod_zv]; simp
        have h2diff : (p + 2 * ((v + 1 : ℕ) : ℤ)) - t = 2 * ((v : ℤ) - (v0 : ℤ)) := by
          dsimp [t]; ring
        rw [h2diff] at hdiff
        obtain ⟨q_v, hq_v⟩ := Int.dvd_iff_emod_eq_zero.mpr hdiff
        have hqv0 : q_v = 0 := by nlinarith only [hq_v, hv_lt, hv0_mem.1]
        rw [hqv0, mul_zero] at hq_v
        omega
      rw [hv_eq] at hB4
      intro heq
      exact hv0_mem.2 (hB4.mp heq)
  obtain ⟨tEven, htEven_par, hEven⟩ := huniq_par 0
  obtain ⟨tOdd, htOdd_par, hOdd⟩ := huniq_par 1
  refine ⟨tEven, tOdd, by simpa using htEven_par, by simpa using htOdd_par, fun z => ?_⟩
  by_cases hz : z % 2 = 0
  · rw [hEven z (by simpa using hz)]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · exfalso
        have hd := Int.emod_add_mul_ediv (z - tOdd) (2 * (m : ℤ))
        have h2q : (2 * (m : ℤ) * ((z - tOdd) / (2 * (m : ℤ)))) % 2 = 0 := by
          rw [mul_assoc]; exact Int.mul_emod_right 2 _
        have hze : (z - tOdd) % 2 = 0 := by
          have : z - tOdd = 2 * (m : ℤ) * ((z - tOdd) / (2 * (m : ℤ))) := by linarith only [hd, h]
          rw [this]; exact h2q
        omega
  · have hz1 : z % 2 = 1 := by omega
    rw [hOdd z (by simpa using hz1)]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · exfalso
        have hd := Int.emod_add_mul_ediv (z - tEven) (2 * (m : ℤ))
        have h2q : (2 * (m : ℤ) * ((z - tEven) / (2 * (m : ℤ)))) % 2 = 0 := by
          rw [mul_assoc]; exact Int.mul_emod_right 2 _
        have hze : (z - tEven) % 2 = 0 := by
          have : z - tEven = 2 * (m : ℤ) * ((z - tEven) / (2 * (m : ℤ))) := by linarith only [hd, h]
          rw [this]; exact h2q
        omega
      · exact h

/-- Unified Claim 4.6 (Local Structure) for all `k ≥ 6`. -/
lemma local_structure_ge6 {k m q : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q (by omega) (by omega)) c (t : ZMod (orderN k m q))) :
    ∃ tEven tOdd : ℤ, tEven % 2 = 0 ∧ tOdd % 2 = 1 ∧
      ∀ z : ℤ, (phiE k m q c z ≠ phiE k m q c (z - 2)) ↔
        ((z - tEven) % (2 * (m : ℤ)) = 0 ∨ (z - tOdd) % (2 * (m : ℤ)) = 0) := by
  rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
  · exact local_structure_even_ge6 hk hm hq hev hclean
  · exact local_structure_odd_ge7 (by omega) hm hq hodd hclean

/-! ## Section 7: Claim 4.9 and Forward Agreement (Lemma 4.3) -/

/-- Any `Ico a (a + len)` contains at most `(len + 1) / 2` elements of a given parity `p`. -/
lemma card_Ico_parity_le (a len p : ℕ) :
    ((Finset.Ico a (a + len)).filter (fun x : ℕ => x % 2 = p)).card ≤ (len + 1) / 2 := by
  induction len using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 =>
      have hsub : (Finset.Ico a (a + 1)).filter (fun x : ℕ => x % 2 = p) ⊆ Finset.Ico a (a + 1) :=
        Finset.filter_subset _ _
      have := Finset.card_le_card hsub
      simp only [Nat.card_Ico, add_tsub_cancel_left] at this
      omega
    | n + 2 =>
      have hstep := ih n (by omega)
      have hIco : Finset.Ico a (a + (n + 2)) =
          insert (a + n + 1) (insert (a + n) (Finset.Ico a (a + n))) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.filter_insert, Finset.filter_insert]
      have hni1 : a + n + 1 ∉ (Finset.Ico a (a + n)).filter (fun x : ℕ => x % 2 = p) := by
        simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      have hni0 : a + n ∉ (Finset.Ico a (a + n)).filter (fun x : ℕ => x % 2 = p) := by
        simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      have hne_pair : a + n + 1 ≠ a + n := by omega
      by_cases h0 : (a + n) % 2 = p
      · have h1 : (a + n + 1) % 2 ≠ p := by omega
        rw [ite_eq_left h0, ite_eq_right h1, Finset.card_insert_of_notMem hni0]
        omega
      · rw [ite_eq_right h0]
        by_cases h1 : (a + n + 1) % 2 = p
        · rw [ite_eq_left h1, Finset.card_insert_of_notMem hni1]; omega
        · rw [ite_eq_right h1]; omega

/-- Core bipartite bad-edge bound for Claim 4.9: inside any `2 * m`-interval `Ico a (a + 2 * m)`,
the product of even and odd occurrences of color `γ` is at most `(badEdges G c).card`. -/
lemma prod_parity_le_badEdges {k m q : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)} (a : ℕ) (γ : Fin (k - 1)) :
    let S := (Finset.Ico a (a + 2 * m)).filter (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)
    (S.filter (fun x : ℕ => x % 2 = 0)).card * (S.filter (fun x : ℕ => x % 2 = 1)).card ≤
      (WS42Common.badEdges (circGraph k m q hk (by omega)) c).card := by
  intro S
  set Se := S.filter (fun x : ℕ => x % 2 = 0)
  set So := S.filter (fun x : ℕ => x % 2 = 1)
  have h2m_lt_half : 2 * m ≤ orderN k m q / 2 := by
    have hL := two_mul_m_lt_periodL hk (by omega : 1 ≤ m)
    have h3L := three_L_le_half_N (k := k) (m := m) hq
    omega
  have h2m_lt_N : 2 * m < orderN k m q := by
    have := orderN_pos k m q; omega
  have hinj_zmod : ∀ x y : ℕ, x ∈ Finset.Ico a (a + 2 * m) → y ∈ Finset.Ico a (a + 2 * m) →
      (x : ZMod (orderN k m q)) = (y : ZMod (orderN k m q)) → x = y := by
    intro x y hx hy heq
    rw [Finset.mem_Ico] at hx hy
    rcases le_total x y with hle | hle
    · have hsub : ((y - x : ℕ) : ZMod (orderN k m q)) = 0 := by
        rw [Nat.cast_sub hle, heq, sub_self]
      have hval := congrArg ZMod.val hsub
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · have hsub : ((x - y : ℕ) : ZMod (orderN k m q)) = 0 := by
        rw [Nat.cast_sub hle, heq, sub_self]
      have hval := congrArg ZMod.val hsub
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
      omega
  have hcard_prod : (Se ×ˢ So).card = Se.card * So.card := Finset.card_product Se So
  rw [← hcard_prod]
  let f : ℕ × ℕ → Sym2 (ZMod (orderN k m q)) :=
    fun p => s((p.1 : ZMod (orderN k m q)), (p.2 : ZMod (orderN k m q)))
  have hf_mem : ∀ p ∈ Se ×ˢ So,
      f p ∈ WS42Common.badEdges (circGraph k m q hk (by omega)) c := by
    intro ⟨x, y⟩ hp
    rw [Finset.mem_product] at hp
    have hxS := Finset.mem_filter.mp hp.1
    have hyS := Finset.mem_filter.mp hp.2
    have hxI := Finset.mem_filter.mp hxS.1
    have hyI := Finset.mem_filter.mp hyS.1
    have hxB := Finset.mem_Ico.mp hxI.1
    have hyB := Finset.mem_Ico.mp hyI.1
    dsimp [f]
    rw [WS42Common.mem_badEdges_mk]
    refine ⟨?_, hxI.2.trans hyI.2.symm⟩
    rcases le_total x y with hle | hle
    · exact circGraph_adj_nat hk (by omega) hle (by omega) (Or.inl ⟨by omega, by omega⟩)
    · exact (circGraph_adj_nat hk (by omega) hle (by omega) (Or.inl ⟨by omega, by omega⟩)).symm
  have hf_inj : Set.InjOn f ((Se ×ˢ So : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 hfeq
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    have hx1 := Finset.mem_filter.mp h1.1
    have hy1 := Finset.mem_filter.mp h1.2
    have hx2 := Finset.mem_filter.mp h2.1
    have hy2 := Finset.mem_filter.mp h2.2
    have hx1I := (Finset.mem_filter.mp hx1.1).1
    have hy1I := (Finset.mem_filter.mp hy1.1).1
    have hx2I := (Finset.mem_filter.mp hx2.1).1
    have hy2I := (Finset.mem_filter.mp hy2.1).1
    dsimp [f] at hfeq
    rw [Sym2.eq_iff] at hfeq
    rcases hfeq with ⟨hx, hy⟩ | ⟨hxy, _⟩
    · exact Prod.ext (hinj_zmod x1 x2 hx1I hx2I hx) (hinj_zmod y1 y2 hy1I hy2I hy)
    · exfalso
      have := hinj_zmod x1 y2 hx1I hy2I hxy
      omega
  have hsub : (Se ×ˢ So).image f ⊆ WS42Common.badEdges (circGraph k m q hk (by omega)) c := by
    intro e he
    rw [Finset.mem_image] at he
    rcases he with ⟨p, hp, rfl⟩
    exact hf_mem p hp
  calc (Se ×ˢ So).card
      = ((Se ×ˢ So).image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (WS42Common.badEdges (circGraph k m q hk (by omega)) c).card := Finset.card_le_card hsub

/-- Claim 4.9: If a color `γ` appears on both an even and an odd index inside `Ico a (a + 2 * m)`
and `(badEdges G c).card ≤ r`, then `γ` appears at most `2 * r` times in `Ico a (a + 2 * m)`. -/
lemma card_le_two_r_of_both_parities {k m q r : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hq : 12 ≤ q)
    {c : ZMod (orderN k m q) → Fin (k - 1)}
    (hbad : (WS42Common.badEdges (circGraph k m q hk (by omega)) c).card ≤ r)
    {a : ℕ} {γ : Fin (k - 1)} {u v : ℕ}
    (hu : u ∈ Finset.Ico a (a + 2 * m)) (hv : v ∈ Finset.Ico a (a + 2 * m))
    (hcu : c (u : ZMod (orderN k m q)) = γ) (hcv : c (v : ZMod (orderN k m q)) = γ)
    (hpar : u % 2 ≠ v % 2) :
    ((Finset.Ico a (a + 2 * m)).filter
      (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)).card ≤ 2 * r := by
  set S := (Finset.Ico a (a + 2 * m)).filter (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)
  set Se := S.filter (fun x : ℕ => x % 2 = 0)
  set So := S.filter (fun x : ℕ => x % 2 = 1)
  have hprod := (prod_parity_le_badEdges hk hm hq a γ).trans hbad
  have hpart : S.card = Se.card + So.card := by
    have hdisj : Disjoint Se So := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have hunion : Se ∪ So = S := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Se, So]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, h1⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨hu, hcu⟩
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, hcv⟩
  have hpos_e : 1 ≤ Se.card := by
    apply Finset.card_pos.mpr
    by_cases h : u % 2 = 0
    · exact ⟨u, Finset.mem_filter.mpr ⟨huS, h⟩⟩
    · exact ⟨v, Finset.mem_filter.mpr ⟨hvS, by omega⟩⟩
  have hpos_o : 1 ≤ So.card := by
    apply Finset.card_pos.mpr
    by_cases h : u % 2 = 1
    · exact ⟨u, Finset.mem_filter.mpr ⟨huS, h⟩⟩
    · exact ⟨v, Finset.mem_filter.mpr ⟨hvS, by omega⟩⟩
  change Se.card * So.card ≤ r at hprod
  have he_le : Se.card ≤ r := by nlinarith only [hprod, hpos_o]
  have ho_le : So.card ≤ r := by nlinarith only [hprod, hpos_e]
  omega

/-- No first deviation for `k ≥ 6` (Lemma 4.3 Case 1). -/
lemma no_first_deviation_ge6 {k r : ℕ} (hk : 6 ≤ k) (hr : 1 ≤ r)
    {c : ZMod (orderN k (mParam k r) (qParam r)) → Fin (k - 1)}
    (hbad : (WS42Common.badEdges (circGraph k (mParam k r) (qParam r) (by omega)
      (by unfold mParam; split_ifs <;> omega)) c).card ≤ r)
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k (mParam k r) →
      ¬ affected (circGraph k (mParam k r) (qParam r) (by omega)
        (by unfold mParam; split_ifs <;> omega)) c (t : ZMod (orderN k (mParam k r) (qParam r))))
    {i : ℕ} (hi_lo : 3 * periodL k (mParam k r) ≤ i)
    (hi_hi : i + 1 ≤ (qParam r / 4) * periodL k (mParam k r))
    (hi_ok : c (i : ZMod (orderN k (mParam k r) (qParam r))) =
      phiE k (mParam k r) (qParam r) c (i : ℤ))
    (hi_dev : c ((i + 1 : ℕ) : ZMod (orderN k (mParam k r) (qParam r))) ≠
      phiE k (mParam k r) (qParam r) c ((i + 1 : ℕ) : ℤ)) :
    False := by
  let m := mParam k r
  let q := qParam r
  change 3 * periodL k m ≤ i at hi_lo
  change i + 1 ≤ (q / 4) * periodL k m at hi_hi
  have hm_eq : m = 18 * r + 3 := by dsimp [m, mParam]; split_ifs <;> omega
  have hq_eq : q = 24 * r + 12 := rfl
  have hm2 : 2 ≤ m := by omega
  have hq12 : 12 ≤ q := by omega
  have hk5 : 5 ≤ k := by omega
  have h2m_lt_L : 2 * m < periodL k m := two_mul_m_lt_periodL hk5 (by omega)
  -- By Claim 4.8 at `i + 1`, `c (i + 1) = phiE i = c i =: γ`.
  have hopt_i1 := two_color_options hk5 hm2 hq12 hclean (i := i + 1) (by omega) (by
    have : (q / 4) * periodL k m ≤ (q / 4 + 1) * periodL k m := Nat.mul_le_mul_right _ (by omega)
    omega)
  have hsub_i1 : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by push_cast; ring
  rw [hsub_i1] at hopt_i1
  have hci1 : c ((i + 1 : ℕ) : ZMod (orderN k m q)) = phiE k m q c (i : ℤ) :=
    hopt_i1.resolve_left hi_dev
  set γ := phiE k m q c (i : ℤ)
  -- Apply Claim 4.6 (`local_structure_ge6`).
  obtain ⟨tEven, tOdd, htEven_p, htOdd_p, hloc⟩ := local_structure_ge6 hk hm2 hq12 hclean
  let tSame : ℤ := if i % 2 = 0 then tEven else tOdd
  let tOpp : ℤ := if i % 2 = 0 then tOdd else tEven
  have htSame_p : tSame % 2 = (i : ℤ) % 2 := by dsimp [tSame]; split_ifs <;> omega
  have htOpp_p : tOpp % 2 ≠ (i : ℤ) % 2 := by dsimp [tOpp]; split_ifs <;> omega
  have hloc' : ∀ z : ℤ, phiE k m q c z ≠ phiE k m q c (z - 2) ↔
      (z - tSame) % (2 * (m : ℤ)) = 0 ∨ (z - tOpp) % (2 * (m : ℤ)) = 0 := by
    intro z; rw [hloc z]; dsimp [tSame, tOpp]; split_ifs <;> tauto
  -- Define `t0 ∈ [i - 2 * m + 2, i]` with `t0 ≡ tSame (mod 2 * m)`.
  have hnn0 := Int.emod_nonneg ((i : ℤ) - tSame) (by omega : 2 * (m : ℤ) ≠ 0)
  have hlt0 := Int.emod_lt_of_pos ((i : ℤ) - tSame) (by omega : (0 : ℤ) < 2 * (m : ℤ))
  let r0 : ℕ := (((i : ℤ) - tSame) % (2 * (m : ℤ))).toNat
  have hr0_z : (r0 : ℤ) = ((i : ℤ) - tSame) % (2 * (m : ℤ)) := Int.toNat_of_nonneg hnn0
  have hr0_lt : r0 < 2 * m := by omega
  have hr0_even : r0 % 2 = 0 := by
    have hd := Int.emod_add_mul_ediv ((i : ℤ) - tSame) (2 * (m : ℤ))
    have h2q : (2 * (m : ℤ) * (((i : ℤ) - tSame) / (2 * (m : ℤ)))) % 2 = 0 := by
      rw [mul_assoc]; exact Int.mul_emod_right 2 _
    have hrem_e : (((i : ℤ) - tSame) % (2 * (m : ℤ))) % 2 = 0 := by
      have : ((i : ℤ) - tSame) % (2 * (m : ℤ)) =
          ((i : ℤ) - tSame) - 2 * (m : ℤ) * (((i : ℤ) - tSame) / (2 * (m : ℤ))) := by
        linarith only [hd]
      rw [this, Int.sub_emod, h2q, sub_zero, Int.emod_emod]; omega
    omega
  let t0 : ℕ := i - r0
  have ht0_ge1 : 1 ≤ t0 := by dsimp [t0]; omega
  have ht0_le_i : t0 ≤ i := by dsimp [t0]; omega
  have hi1_lt_end : i + 1 < t0 + 2 * m := by dsimp [t0]; omega
  have ht0_par : t0 % 2 = i % 2 := by dsimp [t0]; omega
  have ht0_mod : ((t0 : ℤ) - tSame) % (2 * (m : ℤ)) = 0 := by
    have hd := Int.emod_add_mul_ediv ((i : ℤ) - tSame) (2 * (m : ℤ))
    have hdiff : (t0 : ℤ) - tSame = (((i : ℤ) - tSame) / (2 * (m : ℤ))) * (2 * (m : ℤ)) := by
      have : (t0 : ℤ) = (i : ℤ) - (r0 : ℤ) := by dsimp [t0]; omega
      linarith only [hd, hr0_z, this]
    rw [hdiff]; exact Int.mul_emod_left _ _
  -- Define `t1 ∈ (t0, t0 + 2 * m)` with `t1 ≡ tOpp (mod 2 * m)`.
  have hnn1 := Int.emod_nonneg (tOpp - (t0 : ℤ)) (by omega : 2 * (m : ℤ) ≠ 0)
  have hlt1 := Int.emod_lt_of_pos (tOpp - (t0 : ℤ)) (by omega : (0 : ℤ) < 2 * (m : ℤ))
  let r1 : ℕ := ((tOpp - (t0 : ℤ)) % (2 * (m : ℤ))).toNat
  have hr1_z : (r1 : ℤ) = (tOpp - (t0 : ℤ)) % (2 * (m : ℤ)) := Int.toNat_of_nonneg hnn1
  have hr1_lt : r1 < 2 * m := by omega
  have hr1_odd : r1 % 2 = 1 := by
    have hd := Int.emod_add_mul_ediv (tOpp - (t0 : ℤ)) (2 * (m : ℤ))
    have h2q : (2 * (m : ℤ) * ((tOpp - (t0 : ℤ)) / (2 * (m : ℤ)))) % 2 = 0 := by
      rw [mul_assoc]; exact Int.mul_emod_right 2 _
    have hrem_o : ((tOpp - (t0 : ℤ)) % (2 * (m : ℤ))) % 2 = 1 := by
      have : (tOpp - (t0 : ℤ)) % (2 * (m : ℤ)) =
          (tOpp - (t0 : ℤ)) - 2 * (m : ℤ) * ((tOpp - (t0 : ℤ)) / (2 * (m : ℤ))) := by
        linarith only [hd]
      rw [this, Int.sub_emod, h2q, sub_zero, Int.emod_emod]; omega
    omega
  let t1 : ℕ := t0 + r1
  have ht0_lt_t1 : t0 < t1 := by dsimp [t1]; omega
  have ht1_lt_end : t1 < t0 + 2 * m := by dsimp [t1]; omega
  have ht1_par : t1 % 2 ≠ t0 % 2 := by dsimp [t1]; omega
  have ht1_mod : ((t1 : ℤ) - tOpp) % (2 * (m : ℤ)) = 0 := by
    have hd := Int.emod_add_mul_ediv (tOpp - (t0 : ℤ)) (2 * (m : ℤ))
    have hdiff : (t1 : ℤ) - tOpp = (-((tOpp - (t0 : ℤ)) / (2 * (m : ℤ)))) * (2 * (m : ℤ)) := by
      have : (t1 : ℤ) = (t0 : ℤ) + (r1 : ℤ) := Nat.cast_add t0 r1
      linarith only [hd, hr1_z, this]
    rw [hdiff]; exact Int.mul_emod_left _ _
  -- Helper: no integer `z` with `a < z < a + 2 * m` and `(a - base) % (2 * m) = 0` satisfies
  -- `(z - base) % (2 * m) = 0`.
  have hno_hit : ∀ (a z : ℕ) (base : ℤ), a < z → z < a + 2 * m →
      ((a : ℤ) - base) % (2 * (m : ℤ)) = 0 → ((z : ℤ) - base) % (2 * (m : ℤ)) ≠ 0 := by
    intro a z base haz hza ha0 hz0
    have hdiff : ((z : ℤ) - (a : ℤ)) % (2 * (m : ℤ)) = 0 := by
      have : (z : ℤ) - (a : ℤ) = ((z : ℤ) - base) - ((a : ℤ) - base) := by ring
      rw [this, Int.sub_emod, hz0, ha0]; simp
    have hlt_eq : ((z : ℤ) - (a : ℤ)) % (2 * (m : ℤ)) = (z : ℤ) - (a : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    omega
  -- Helper: opposite parity implies `% (2 * m) ≠ 0`.
  have hne_mod_of_par : ∀ (z : ℕ) (base : ℤ), (z : ℤ) % 2 ≠ base % 2 →
      ((z : ℤ) - base) % (2 * (m : ℤ)) ≠ 0 := by
    intro z base hpar h0
    have hd := Int.emod_add_mul_ediv ((z : ℤ) - base) (2 * (m : ℤ))
    have h2q : (2 * (m : ℤ) * (((z : ℤ) - base) / (2 * (m : ℤ)))) % 2 = 0 := by
      rw [mul_assoc]; exact Int.mul_emod_right 2 _
    have : ((z : ℤ) - base) % 2 = 0 := by
      have heq : (z : ℤ) - base = 2 * (m : ℤ) * (((z : ℤ) - base) / (2 * (m : ℤ))) := by
        linarith only [hd, h0]
      rw [heq]; exact h2q
    omega
  -- Constant `phiE` on same-parity elements of `[t0, t0 + 2 * m)`: all equal `phiE t0`.
  have hphi_same : ∀ u : ℕ, u < m →
      phiE k m q c ((t0 + 2 * u : ℕ) : ℤ) = phiE k m q c (t0 : ℤ) := by
    intro u hu
    induction u with
    | zero => simp
    | succ u ih =>
      have hne1 := hno_hit t0 (t0 + 2 * (u + 1)) tSame (by omega) (by omega) ht0_mod
      have hne2 := hne_mod_of_par (t0 + 2 * (u + 1)) tOpp (by omega)
      have hstep : phiE k m q c ((t0 + 2 * (u + 1) : ℕ) : ℤ) =
          phiE k m q c (((t0 + 2 * (u + 1) : ℕ) : ℤ) - 2) := by
        by_contra hne
        rcases (hloc' _).mp hne with h1 | h2
        · exact hne1 h1
        · exact hne2 h2
      have hrew : ((t0 + 2 * (u + 1) : ℕ) : ℤ) - 2 = ((t0 + 2 * u : ℕ) : ℤ) := by push_cast; ring
      rw [hrew] at hstep
      exact hstep.trans (ih (by omega))
  have hphi_t0_eq_γ : phiE k m q c (t0 : ℤ) = γ := by
    have h1 := hphi_same (r0 / 2) (by omega)
    have h2 : t0 + 2 * (r0 / 2) = i := by dsimp [t0]; omega
    rw [h2] at h1
    exact h1.symm
  have hphi_same' : ∀ z : ℕ, t0 ≤ z → z < t0 + 2 * m → z % 2 = t0 % 2 →
      phiE k m q c (z : ℤ) = γ := by
    intro z hz1 hz2 hzp
    have h1 := hphi_same ((z - t0) / 2) (by omega)
    have h2 : t0 + 2 * ((z - t0) / 2) = z := by omega
    rw [h2, hphi_t0_eq_γ] at h1
    exact h1
  -- Constant `phiE` on opposite-parity elements in `[t0, t1)`: all equal `c1 := phiE (t0 + 1)`.
  set c1 := phiE k m q c ((t0 + 1 : ℕ) : ℤ)
  have hphi_opp1 : ∀ z : ℕ, t0 < z → z < t1 → z % 2 ≠ t0 % 2 →
      phiE k m q c (z : ℤ) = c1 := by
    intro z hz1 hz2 hzp
    have hind : ∀ u : ℕ, t0 + 1 + 2 * u < t1 →
        phiE k m q c ((t0 + 1 + 2 * u : ℕ) : ℤ) = c1 := by
      intro u hu
      induction u with
      | zero => simp [c1]
      | succ u ih =>
        have hne1 := hne_mod_of_par (t0 + 1 + 2 * (u + 1)) tSame (by omega)
        have hne2 : (((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ) - tOpp) % (2 * (m : ℤ)) ≠ 0 := by
          intro h0
          have hdiff : ((t1 : ℤ) - ((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ)) % (2 * (m : ℤ)) = 0 := by
            have : (t1 : ℤ) - ((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ) =
                ((t1 : ℤ) - tOpp) - (((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ) - tOpp) := by ring
            rw [this, Int.sub_emod, ht1_mod, h0]; simp
          have hlt_eq : ((t1 : ℤ) - ((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ)) % (2 * (m : ℤ)) =
              (t1 : ℤ) - ((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ) :=
            Int.emod_eq_of_lt (by omega) (by omega)
          omega
        have hstep : phiE k m q c ((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ) =
            phiE k m q c (((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ) - 2) := by
          by_contra hne
          rcases (hloc' _).mp hne with h1 | h2
          · exact hne1 h1
          · exact hne2 h2
        have hrew : ((t0 + 1 + 2 * (u + 1) : ℕ) : ℤ) - 2 = ((t0 + 1 + 2 * u : ℕ) : ℤ) := by
          push_cast; ring
        rw [hrew] at hstep
        exact hstep.trans (ih (by omega))
    have h1 := hind ((z - (t0 + 1)) / 2) (by omega)
    have h2 : t0 + 1 + 2 * ((z - (t0 + 1)) / 2) = z := by omega
    rwa [h2] at h1
  -- Constant `phiE` on opposite-parity elements in `[t1, t0 + 2 * m)`: all equal `c2 := phiE t1`.
  set c2 := phiE k m q c (t1 : ℤ)
  have hphi_opp2 : ∀ z : ℕ, t1 ≤ z → z < t0 + 2 * m → z % 2 ≠ t0 % 2 →
      phiE k m q c (z : ℤ) = c2 := by
    intro z hz1 hz2 hzp
    have hind : ∀ u : ℕ, t1 + 2 * u < t0 + 2 * m →
        phiE k m q c ((t1 + 2 * u : ℕ) : ℤ) = c2 := by
      intro u hu
      induction u with
      | zero => simp [c2]
      | succ u ih =>
        have hne1 := hne_mod_of_par (t1 + 2 * (u + 1)) tSame (by omega)
        have hne2 := hno_hit t1 (t1 + 2 * (u + 1)) tOpp (by omega) (by omega) ht1_mod
        have hstep : phiE k m q c ((t1 + 2 * (u + 1) : ℕ) : ℤ) =
            phiE k m q c (((t1 + 2 * (u + 1) : ℕ) : ℤ) - 2) := by
          by_contra hne
          rcases (hloc' _).mp hne with h1 | h2
          · exact hne1 h1
          · exact hne2 h2
        have hrew : ((t1 + 2 * (u + 1) : ℕ) : ℤ) - 2 = ((t1 + 2 * u : ℕ) : ℤ) := by
          push_cast; ring
        rw [hrew] at hstep
        exact hstep.trans (ih (by omega))
    have h1 := hind ((z - t1) / 2) (by omega)
    have h2 : t1 + 2 * ((z - t1) / 2) = z := by omega
    rwa [h2] at h1
  -- Pick the larger of `T1 = Ico (t0 + 1) t1` and `T2 = Ico t1 (t0 + 2 * m)` (size `≥ m`).
  have hex_win : ∃ (u : ℕ) (c' : Fin (k - 1)),
      t0 ≤ u ∧ u + m ≤ t0 + 2 * m ∧
      ∀ z ∈ Finset.Ico u (u + m),
        c (z : ZMod (orderN k m q)) = γ ∨ c (z : ZMod (orderN k m q)) = c' := by
    have hbound_z : ∀ z : ℕ, z < t0 + 2 * m → z ≤ (q / 4 + 1) * periodL k m := by
      intro z hz
      have : (q / 4 + 1) * periodL k m = (q / 4) * periodL k m + periodL k m := by ring
      omega
    by_cases hbig : m ≤ t1 - (t0 + 1)
    · refine ⟨t0 + 1, c1, by omega, by omega, fun z hz => ?_⟩
      rw [Finset.mem_Ico] at hz
      have hopt := two_color_options hk5 hm2 hq12 hclean (i := z) (by omega)
        (hbound_z z (by omega))
      have hsub1 : (z : ℤ) - 1 = ((z - 1 : ℕ) : ℤ) := by omega
      rw [hsub1] at hopt
      by_cases hzp : z % 2 = t0 % 2
      · rcases hopt with h | h
        · left; rw [h, hphi_same' z (by omega) (by omega) hzp]
        · right; rw [h, hphi_opp1 (z - 1) (by omega) (by omega) (by omega)]
      · rcases hopt with h | h
        · right; rw [h, hphi_opp1 z (by omega) (by omega) hzp]
        · left; rw [h, hphi_same' (z - 1) (by omega) (by omega) (by omega)]
    · refine ⟨t1, c2, by omega, by omega, fun z hz => ?_⟩
      rw [Finset.mem_Ico] at hz
      have hopt := two_color_options hk5 hm2 hq12 hclean (i := z) (by omega)
        (hbound_z z (by omega))
      have hsub1 : (z : ℤ) - 1 = ((z - 1 : ℕ) : ℤ) := by omega
      rw [hsub1] at hopt
      by_cases hzp : z % 2 = t0 % 2
      · rcases hopt with h | h
        · left; rw [h, hphi_same' z (by omega) (by omega) hzp]
        · right; rw [h, hphi_opp2 (z - 1) (by omega) (by omega) (by omega)]
      · rcases hopt with h | h
        · right; rw [h, hphi_opp2 z (by omega) (by omega) hzp]
        · left; rw [h, hphi_same' (z - 1) (by omega) (by omega) (by omega)]
  obtain ⟨u, c', hu_lo, hu_hi, hu_col⟩ := hex_win
  -- Inside `W = Ico t0 (t0 + 2 * m)`, `γ` occurs at `i` and `i + 1`, so `≤ 2 * r` times.
  have hγ_le : ((Finset.Ico t0 (t0 + 2 * m)).filter
      (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)).card ≤ 2 * r :=
    card_le_two_r_of_both_parities hk5 hm2 hq12 hbad
      (Finset.mem_Ico.mpr ⟨ht0_le_i, by omega⟩)
      (Finset.mem_Ico.mpr ⟨by omega, hi1_lt_end⟩) hi_ok hci1 (by omega)
  -- Therefore inside `U = Ico u (u + m) ⊆ W`, `c'` occurs `≥ m - 2 * r` times.
  let U := Finset.Ico u (u + m)
  let Uγ := U.filter (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ)
  let Uc := U.filter (fun x : ℕ => c (x : ZMod (orderN k m q)) = c')
  have hU_sub : U ⊆ Uγ ∪ Uc := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hu_col x hx with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hU_card : U.card = m := by simp [U]
  have hUγ_le : Uγ.card ≤ 2 * r := by
    have hsub : Uγ ⊆ (Finset.Ico t0 (t0 + 2 * m)).filter
        (fun x : ℕ => c (x : ZMod (orderN k m q)) = γ) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
      exact ⟨⟨by omega, by omega⟩, hx.2⟩
    exact (Finset.card_le_card hsub).trans hγ_le
  have hUc_ge : m - 2 * r ≤ Uc.card := by
    have h1 := Finset.card_le_card hU_sub
    have h2 := Finset.card_union_le Uγ Uc
    omega
  -- Since `m - 2 * r > (m + 1) / 2`, `Uc` contains both an even and an odd element!
  have hUc_even_pos : 0 < (Uc.filter (fun x : ℕ => x % 2 = 0)).card := by
    have hodd_le : (Uc.filter (fun x : ℕ => x % 2 = 1)).card ≤ (m + 1) / 2 := by
      have hsub : Uc.filter (fun x : ℕ => x % 2 = 1) ⊆ U.filter (fun x : ℕ => x % 2 = 1) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨(Finset.mem_filter.mp hx.1).1, hx.2⟩
      exact (Finset.card_le_card hsub).trans (card_Ico_parity_le u m 1)
    have hpart : Uc.card = (Uc.filter (fun x : ℕ => x % 2 = 0)).card +
        (Uc.filter (fun x : ℕ => x % 2 = 1)).card := by
      have hdisj : Disjoint (Uc.filter (fun x : ℕ => x % 2 = 0))
          (Uc.filter (fun x : ℕ => x % 2 = 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rw [Finset.mem_filter] at h1 h2; omega
      have hun : Uc.filter (fun x : ℕ => x % 2 = 0) ∪ Uc.filter (fun x : ℕ => x % 2 = 1) = Uc := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
          · exact Or.inl ⟨h, h0⟩
          · exact Or.inr ⟨h, h1⟩
      calc Uc.card
          = (Uc.filter (fun x : ℕ => x % 2 = 0) ∪ Uc.filter (fun x : ℕ => x % 2 = 1)).card := by
            rw [hun]
        _ = (Uc.filter (fun x : ℕ => x % 2 = 0)).card +
            (Uc.filter (fun x : ℕ => x % 2 = 1)).card := Finset.card_union_of_disjoint hdisj
    omega
  have hUc_odd_pos : 0 < (Uc.filter (fun x : ℕ => x % 2 = 1)).card := by
    have heven_le : (Uc.filter (fun x : ℕ => x % 2 = 0)).card ≤ (m + 1) / 2 := by
      have hsub : Uc.filter (fun x : ℕ => x % 2 = 0) ⊆ U.filter (fun x : ℕ => x % 2 = 0) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨(Finset.mem_filter.mp hx.1).1, hx.2⟩
      exact (Finset.card_le_card hsub).trans (card_Ico_parity_le u m 0)
    have hpart : Uc.card = (Uc.filter (fun x : ℕ => x % 2 = 0)).card +
        (Uc.filter (fun x : ℕ => x % 2 = 1)).card := by
      have hdisj : Disjoint (Uc.filter (fun x : ℕ => x % 2 = 0))
          (Uc.filter (fun x : ℕ => x % 2 = 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rw [Finset.mem_filter] at h1 h2; omega
      have hun : Uc.filter (fun x : ℕ => x % 2 = 0) ∪ Uc.filter (fun x : ℕ => x % 2 = 1) = Uc := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
          · exact Or.inl ⟨h, h0⟩
          · exact Or.inr ⟨h, h1⟩
      calc Uc.card
          = (Uc.filter (fun x : ℕ => x % 2 = 0) ∪ Uc.filter (fun x : ℕ => x % 2 = 1)).card := by
            rw [hun]
        _ = (Uc.filter (fun x : ℕ => x % 2 = 0)).card +
            (Uc.filter (fun x : ℕ => x % 2 = 1)).card := Finset.card_union_of_disjoint hdisj
    omega
  obtain ⟨xe, hxe⟩ := Finset.card_pos.mp hUc_even_pos
  obtain ⟨xo, hxo⟩ := Finset.card_pos.mp hUc_odd_pos
  rw [Finset.mem_filter] at hxe hxo
  have hxeU := Finset.mem_filter.mp hxe.1
  have hxoU := Finset.mem_filter.mp hxo.1
  have hxeB := Finset.mem_Ico.mp hxeU.1
  have hxoB := Finset.mem_Ico.mp hxoU.1
  -- Apply Claim 4.9 to `c'` on `W = Ico t0 (t0 + 2 * m)`: `Uc.card ≤ 2 * r`, contradiction!
  have hc'_le : ((Finset.Ico t0 (t0 + 2 * m)).filter
      (fun x : ℕ => c (x : ZMod (orderN k m q)) = c')).card ≤ 2 * r :=
    card_le_two_r_of_both_parities hk5 hm2 hq12 hbad
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hxeU.2 hxoU.2 (by omega)
  have hUc_le : Uc.card ≤ 2 * r := by
    have hsub : Uc ⊆ (Finset.Ico t0 (t0 + 2 * m)).filter
        (fun x : ℕ => c (x : ZMod (orderN k m q)) = c') := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
      exact ⟨⟨by omega, by omega⟩, hx.2⟩
    exact (Finset.card_le_card hsub).trans hc'_le
  omega

/-- No first deviation for `k = 5` (Lemma 4.3 Case 2). -/
lemma no_first_deviation_k5 {r : ℕ} (hr : 1 ≤ r)
    {c : ZMod (orderN 5 (mParam 5 r) (qParam r)) → Fin (5 - 1)}
    (hbad : (WS42Common.badEdges (circGraph 5 (mParam 5 r) (qParam r) (le_refl 5)
      (by unfold mParam; simp only [↓reduceIte]; omega)) c).card ≤ r)
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL 5 (mParam 5 r) →
      ¬ affected (circGraph 5 (mParam 5 r) (qParam r) (le_refl 5)
        (by unfold mParam; simp only [↓reduceIte]; omega)) c
        (t : ZMod (orderN 5 (mParam 5 r) (qParam r))))
    {i : ℕ} (hi_lo : 3 * periodL 5 (mParam 5 r) ≤ i)
    (hi_hi : i + 1 ≤ (qParam r / 4) * periodL 5 (mParam 5 r))
    (hmin : ∀ j : ℕ, 1 ≤ j → j ≤ i →
      c (j : ZMod (orderN 5 (mParam 5 r) (qParam r))) =
        phiE 5 (mParam 5 r) (qParam r) c (j : ℤ))
    (hi_dev : c ((i + 1 : ℕ) : ZMod (orderN 5 (mParam 5 r) (qParam r))) ≠
      phiE 5 (mParam 5 r) (qParam r) c ((i + 1 : ℕ) : ℤ)) :
    False := by
  let m := mParam 5 r
  let q := qParam r
  change 3 * periodL 5 m ≤ i at hi_lo
  change i + 1 ≤ (q / 4) * periodL 5 m at hi_hi
  have hm_eq : m = 18 * r + 20 := by dsimp [m, mParam]
  have hq_eq : q = 24 * r + 12 := rfl
  have hm2 : 2 ≤ m := by omega
  have hq12 : 12 ≤ q := by omega
  have hL : periodL 5 m = 4 * m := by simp [periodL]
  -- Step 1: Parity separation of `phiE` for `k = 5`: opposite-parity integers have distinct `phiE`.
  have hpar_sep : ∀ x y : ℤ, x % 2 ≠ y % 2 → phiE 5 m q c x ≠ phiE 5 m q c y := by
    intro x y hxy
    have hnn := Int.emod_nonneg (x - y) (by omega : (4 * m : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos (x - y) (by omega : (0 : ℤ) < 4 * m)
    let d : ℕ := ((x - y) % (4 * m : ℤ)).toNat
    have hdz : (d : ℤ) = (x - y) % (4 * m : ℤ) := Int.toNat_of_nonneg hnn
    have hd_lt : d < 4 * m := by omega
    have hd_odd : d % 2 = 1 := by
      have hd := Int.emod_add_mul_ediv (x - y) (4 * m : ℤ)
      have h4q : ((4 * m : ℤ) * ((x - y) / (4 * m : ℤ))) % 2 = 0 := by
        have : (4 * m : ℤ) * ((x - y) / (4 * m : ℤ)) = 2 * (2 * m * ((x - y) / (4 * m : ℤ))) := by
          ring
        rw [this]; exact Int.mul_emod_right 2 _
      have : ((x - y) % (4 * m : ℤ)) % 2 = 1 := by
        have heq : (x - y) % (4 * m : ℤ) = (x - y) - (4 * m : ℤ) * ((x - y) / (4 * m : ℤ)) := by
          linarith only [hd]
        rw [heq, Int.sub_emod, h4q, sub_zero, Int.emod_emod]; omega
      omega
    by_cases h2m : d < 2 * m
    · apply phiE_ne_of_inD (le_refl 5) hm2 hq12 hclean (d := d) (by omega)
        (Or.inl ⟨h2m, hd_odd⟩)
      rw [hL]; push_cast; exact hdz.symm
    · have hinv_lt : 4 * m - d < 2 * m := by omega
      have hinv_odd : (4 * m - d) % 2 = 1 := by omega
      have hyx : (y - x) % (periodL 5 m : ℤ) = ((4 * m - d : ℕ) : ℤ) := by
        have hd := Int.emod_add_mul_ediv (x - y) (4 * m : ℤ)
        have heq : y - x = ((4 * m - d : ℕ) : ℤ) +
            (-((x - y) / (4 * m : ℤ)) - 1) * (periodL 5 m : ℤ) := by
          rw [hL]
          have hsub : ((4 * m - d : ℕ) : ℤ) = 4 * (m : ℤ) - (d : ℤ) := by omega
          push_cast; linarith only [hd, hdz, hsub]
        rw [heq, Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
      exact (phiE_ne_of_inD (le_refl 5) hm2 hq12 hclean (d := 4 * m - d) (by omega)
        (Or.inl ⟨hinv_lt, hinv_odd⟩) hyx).symm
  -- Identify the 4 pairwise distinct colors of `Fin 4`.
  set γ := phiE 5 m q c (i : ℤ)
  set γ2 := phiE 5 m q c ((i : ℤ) + 2 * (m : ℤ))
  set δ := phiE 5 m q c ((i : ℤ) - 1)
  set ε := phiE 5 m q c (((i : ℤ) - 1) + 2 * (m : ℤ))
  have hγ_ne_γ2 : γ ≠ γ2 := (phiE_ne_add_two_m (le_refl 5) hm2 hq12 hclean (i : ℤ)).symm
  have hδ_ne_ε : δ ≠ ε := (phiE_ne_add_two_m (le_refl 5) hm2 hq12 hclean ((i : ℤ) - 1)).symm
  have hγ_ne_δ : γ ≠ δ := hpar_sep _ _ (by omega)
  have hγ_ne_ε : γ ≠ ε := hpar_sep _ _ (by omega)
  have hγ2_ne_δ : γ2 ≠ δ := hpar_sep _ _ (by omega)
  have hγ2_ne_ε : γ2 ≠ ε := hpar_sep _ _ (by omega)
  have hall4 : ∀ x : Fin 4, x = γ ∨ x = γ2 ∨ x = δ ∨ x = ε := by
    intro x
    have hcard : ({γ, γ2, δ, ε} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hγ_ne_γ2, hγ_ne_δ, hγ_ne_ε]),
        Finset.card_insert_of_notMem (by simp [hγ2_ne_δ, hγ2_ne_ε]),
        Finset.card_insert_of_notMem (by simp [hδ_ne_ε]),
        Finset.card_singleton]
    have huniv : ({γ, γ2, δ, ε} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have hmem : x ∈ ({γ, γ2, δ, ε} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hsame_par_col : ∀ z : ℤ, z % 2 = (i : ℤ) % 2 →
      phiE 5 m q c z = γ ∨ phiE 5 m q c z = γ2 := by
    intro z hz
    rcases hall4 (phiE 5 m q c z) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; exact hpar_sep z ((i : ℤ) - 1) (by omega) h
    · exfalso; exact hpar_sep z (((i : ℤ) - 1) + 2 * (m : ℤ)) (by omega) h
  have hopp_par_col : ∀ z : ℤ, z % 2 ≠ (i : ℤ) % 2 →
      phiE 5 m q c z = δ ∨ phiE 5 m q c z = ε := by
    intro z hz
    rcases hall4 (phiE 5 m q c z) with h | h | h | h
    · exfalso; exact hpar_sep z (i : ℤ) hz h
    · exfalso; exact hpar_sep z ((i : ℤ) + 2 * (m : ℤ)) (by omega) h
    · exact Or.inl h
    · exact Or.inr h
  -- Step 2: `c i = γ`, `c (i + 1) = γ`, `c (i - 1) = δ`.
  have hci : c (i : ZMod (orderN 5 m q)) = γ := hmin i (by omega) (le_refl i)
  have hcim1 : c ((i - 1 : ℕ) : ZMod (orderN 5 m q)) = δ := by
    have h1 := hmin (i - 1) (by omega) (by omega)
    have h2 : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
    rwa [h2] at h1
  have hopt_i1 := two_color_options (le_refl 5) hm2 hq12 hclean (i := i + 1) (by omega) (by
    have : (q / 4) * periodL 5 m ≤ (q / 4 + 1) * periodL 5 m := Nat.mul_le_mul_right _ (by omega)
    omega)
  have hsub_i1 : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by push_cast; ring
  rw [hsub_i1] at hopt_i1
  have hci1 : c ((i + 1 : ℕ) : ZMod (orderN 5 m q)) = γ := hopt_i1.resolve_left hi_dev
  -- Step 3: Intervals `SL = Ico (i - 2*m + 2) (i + 2)` and `SR = Ico (i - 1) (i + 2*m - 1)`.
  let SL := Finset.Ico (i - 2 * m + 2) (i + 2)
  let SR := Finset.Ico (i - 1) (i + 2 * m - 1)
  have hSL_len : i - 2 * m + 2 + 2 * m = i + 2 := by omega
  have hSR_len : i - 1 + 2 * m = i + 2 * m - 1 := by omega
  have hSL_γ_c : (SL.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = γ)).card ≤ 2 * r := by
    have := card_le_two_r_of_both_parities (le_refl 5) hm2 hq12 hbad
      (a := i - 2 * m + 2) (γ := γ) (u := i) (v := i + 1)
      (Finset.mem_Ico.mpr (by omega)) (Finset.mem_Ico.mpr (by omega)) hci hci1 (by omega)
    rwa [hSL_len] at this
  have hSR_γ_c : (SR.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = γ)).card ≤ 2 * r := by
    have := card_le_two_r_of_both_parities (le_refl 5) hm2 hq12 hbad
      (a := i - 1) (γ := γ) (u := i) (v := i + 1)
      (Finset.mem_Ico.mpr (by omega)) (Finset.mem_Ico.mpr (by omega)) hci hci1 (by omega)
    rwa [hSR_len] at this
  -- On `SL`, `phiE = γ` implies `x ≤ i`, so `c x = γ`.
  have hSL_γ_phi : (SL.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ)).card ≤ 2 * r := by
    have hsub : SL.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ) ⊆
        SL.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = γ) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have hxB := Finset.mem_Ico.mp hx.1
      have hne_i1 : x ≠ i + 1 := by
        intro h; rw [h] at hx
        exact hpar_sep ((i + 1 : ℕ) : ℤ) (i : ℤ) (by omega) hx.2
      rw [hmin x (by omega) (by omega)]
      exact hx.2
    exact (Finset.card_le_card hsub).trans hSL_γ_c
  -- Step 4: Lower bound `Sγ := SR.filter (phiE = γ)` via `W4` of length `4 * m = L`.
  let W4 := Finset.Ico (i - 2 * m + 2) (i - 2 * m + 2 + periodL 5 m)
  have hW4_cnt : (W4.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ)).card = m := by
    have := phiE_count_Ico (le_refl 5) hm2 hq12 hclean (i - 2 * m + 2) γ
    rw [hL, show 4 * m / (5 - 1) = m by omega] at this
    exact this
  let extra : Finset ℕ := {i + 2 * m - 1, i + 2 * m, i + 2 * m + 1}
  have hextra_le : extra.card ≤ 3 := by
    calc extra.card ≤ ({i + 2 * m, i + 2 * m + 1} : Finset ℕ).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (({i + 2 * m + 1} : Finset ℕ).card + 1) + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by simp
  let Sγ := SR.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ)
  have hW4_sub : W4.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ) ⊆
      SL.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ) ∪ Sγ ∪ extra := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_Ico] at hx
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : x < i + 2
    · exact Or.inl (Or.inl ⟨Finset.mem_Ico.mpr ⟨hx.1.1, h1⟩, hx.2⟩)
    · by_cases h2 : x < i + 2 * m - 1
      · exact Or.inl (Or.inr ⟨Finset.mem_Ico.mpr ⟨by omega, h2⟩, hx.2⟩)
      · right
        have hx_hi : x < i + 2 * m + 2 := by omega
        simp only [extra, Finset.mem_insert, Finset.mem_singleton]
        omega
  have hSγ_ge : m - 2 * r - 3 ≤ Sγ.card := by
    have h1 := Finset.card_le_card hW4_sub
    have h2 := Finset.card_union_le
      (SL.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ) ∪ Sγ) extra
    have h3 := Finset.card_union_le
      (SL.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ)) Sγ
    omega
  -- Every `x ∈ Sγ` has `x % 2 = i % 2`, hence `x ≥ i`, hence `x - 1 ∈ SR`.
  have hSγ_par : ∀ x ∈ Sγ, x % 2 = i % 2 := by
    intro x hx
    have hphi := (Finset.mem_filter.mp hx).2
    by_contra hne
    exact hpar_sep (x : ℤ) (i : ℤ) (by omega) hphi
  -- Step 5: Bound `Sγ.filter (c = δ)` by `2 * r` (since `i - 1 ∈ SR` has `c (i - 1) = δ`).
  have hSγ_δ_le : (Sγ.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = δ)).card ≤ 2 * r := by
    by_cases hne : (Sγ.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = δ)).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      rw [Finset.mem_filter] at hx0
      have hx0_SR := (Finset.mem_filter.mp hx0.1).1
      have hx0_par := hSγ_par x0 hx0.1
      have hSR_δ := card_le_two_r_of_both_parities (le_refl 5) hm2 hq12 hbad
        (a := i - 1) (γ := δ) (u := i - 1) (v := x0)
        (Finset.mem_Ico.mpr (by omega)) (by rwa [hSR_len]) hcim1 hx0.2 (by omega)
      rw [hSR_len] at hSR_δ
      have hsub : Sγ.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = δ) ⊆
          SR.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = δ) := by
        intro x hx; rw [Finset.mem_filter] at hx ⊢
        exact ⟨(Finset.mem_filter.mp hx.1).1, hx.2⟩
      exact (Finset.card_le_card hsub).trans hSR_δ
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  -- Step 6: `Sγε := Sγ.filter (c = ε)` has `≥ m - 6 * r - 3` elements.
  let Sγε := Sγ.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = ε)
  have hSR_bound : ∀ x ∈ SR, x ≤ (q / 4 + 1) * periodL 5 m := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    have : (q / 4 + 1) * periodL 5 m = (q / 4) * periodL 5 m + periodL 5 m := by ring
    omega
  have hSγ_cover : Sγ ⊆ SR.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = γ) ∪
      Sγ.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = δ) ∪ Sγε := by
    intro x hx
    have hxSR := (Finset.mem_filter.mp hx).1
    have hxphi := (Finset.mem_filter.mp hx).2
    have hxpar := hSγ_par x hx
    have hxB := Finset.mem_Ico.mp hxSR
    have hopt := two_color_options (le_refl 5) hm2 hq12 hclean (i := x) (by omega)
      (hSR_bound x hxSR)
    rw [hxphi] at hopt
    rw [Finset.mem_union, Finset.mem_union]
    rcases hopt with h | h
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hxSR, h⟩))
    · rcases hopp_par_col ((x : ℤ) - 1) (by omega) with hδ | hε
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hx, h.trans hδ⟩))
      · exact Or.inr (Finset.mem_filter.mpr ⟨hx, h.trans hε⟩)
  have hSγε_ge : m - 6 * r - 3 ≤ Sγε.card := by
    have h1 := Finset.card_le_card hSγ_cover
    have h2 := Finset.card_union_le
      (SR.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = γ) ∪
        Sγ.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = δ)) Sγε
    have h3 := Finset.card_union_le
      (SR.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = γ))
      (Sγ.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = δ))
    omega
  -- Step 7: Inject `Sγε` via `x ↦ x - 1` into `Sε := SR.filter (phiE = ε)`.
  let Sε := SR.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = ε)
  have hSε_ge : m - 6 * r - 3 ≤ Sε.card := by
    have hsub : Sγε.image (fun x : ℕ => x - 1) ⊆ Sε := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      have hxSR := (Finset.mem_filter.mp hx.1).1
      have hxphi := (Finset.mem_filter.mp hx.1).2
      have hxpar := hSγ_par x hx.1
      have hxB := Finset.mem_Ico.mp hxSR
      have hx_ge_i : i ≤ x := by omega
      have hopt := two_color_options (le_refl 5) hm2 hq12 hclean (i := x) (by omega)
        (hSR_bound x hxSR)
      rw [hxphi, hx.2] at hopt
      have hxm1 : phiE 5 m q c ((x : ℤ) - 1) = ε := (hopt.resolve_left hγ_ne_ε.symm).symm
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      have : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
      rwa [this]
    have hinj : Set.InjOn (fun x : ℕ => x - 1) (Sγε : Set ℕ) := by
      intro x1 hx1 x2 hx2 heq
      dsimp only at heq
      rw [Finset.mem_coe] at hx1 hx2
      have hb1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).1
      have hb2 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).1
      omega
    have hcard := Finset.card_image_of_injOn hinj
    have hle := Finset.card_le_card hsub
    omega
  -- Step 8: Since `Sγε.card > 2 * r` (parity `i % 2`), no opposite-parity `x ∈ SR` has `c x = ε`.
  have hno_opp_ε : ∀ x ∈ SR, x % 2 ≠ i % 2 → c (x : ZMod (orderN 5 m q)) ≠ ε := by
    intro x hx hxpar hcx
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < Sγε.card)
    rw [Finset.mem_filter] at hx0
    have hx0SR := (Finset.mem_filter.mp hx0.1).1
    have hx0par := hSγ_par x0 hx0.1
    have hSR_ε := card_le_two_r_of_both_parities (le_refl 5) hm2 hq12 hbad
      (a := i - 1) (γ := ε) (u := x0) (v := x)
      (by rwa [hSR_len]) (by rwa [hSR_len]) hx0.2 hcx (by omega)
    rw [hSR_len] at hSR_ε
    have hsub : Sγε ⊆ SR.filter (fun y : ℕ => c (y : ZMod (orderN 5 m q)) = ε) := by
      intro y hy; rw [Finset.mem_filter] at hy ⊢
      exact ⟨(Finset.mem_filter.mp hy.1).1, hy.2⟩
    have := (Finset.card_le_card hsub).trans hSR_ε
    omega
  -- Step 9: For every `x ∈ Sε`, `c x ≠ ε`, so `c x = phiE (x - 1) ∈ {γ, γ2}` and `x - 1 ∈ SR`.
  -- Hence `Sγ2 := SR.filter (phiE = γ2)` has `≥ m - 8 * r - 3` elements!
  let Sεγ2 := Sε.filter (fun x : ℕ => phiE 5 m q c ((x - 1 : ℕ) : ℤ) = γ2)
  have hSε_cover : Sε ⊆ SR.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = γ) ∪ Sεγ2 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hxB := Finset.mem_Ico.mp hx.1
    have hxpar : x % 2 ≠ i % 2 := by
      intro h; exact hpar_sep (x : ℤ) (((i : ℤ) - 1) + 2 * (m : ℤ)) (by omega) hx.2
    have hcx_ne : c (x : ZMod (orderN 5 m q)) ≠ ε := hno_opp_ε x hx.1 hxpar
    have hopt := two_color_options (le_refl 5) hm2 hq12 hclean (i := x) (by omega)
      (hSR_bound x hx.1)
    rw [hx.2] at hopt
    have hcx_eq : c (x : ZMod (orderN 5 m q)) = phiE 5 m q c ((x : ℤ) - 1) :=
      hopt.resolve_left hcx_ne
    have hsub1 : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
    rw [Finset.mem_union]
    rcases hsame_par_col ((x : ℤ) - 1) (by omega) with hγ | hγ2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx.1, hcx_eq.trans hγ⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr hx, by rwa [hsub1]⟩)
  have hSεγ2_ge : m - 8 * r - 3 ≤ Sεγ2.card := by
    have h1 := Finset.card_le_card hSε_cover
    have h2 := Finset.card_union_le
      (SR.filter (fun x : ℕ => c (x : ZMod (orderN 5 m q)) = γ)) Sεγ2
    omega
  let Sγ2 := SR.filter (fun x : ℕ => phiE 5 m q c (x : ℤ) = γ2)
  have hSγ2_ge : m - 8 * r - 3 ≤ Sγ2.card := by
    have hsub : Sεγ2.image (fun x : ℕ => x - 1) ⊆ Sγ2 := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      have hx_ε := Finset.mem_filter.mp hx.1
      have hxB := Finset.mem_Ico.mp hx_ε.1
      have hx_ne_im1 : x ≠ i - 1 := by
        intro h; rw [h] at hx_ε
        have : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
        rw [this] at hx_ε
        exact hδ_ne_ε hx_ε.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hx.2⟩
    have hinj : Set.InjOn (fun x : ℕ => x - 1) (Sεγ2 : Set ℕ) := by
      intro x1 hx1 x2 hx2 heq
      dsimp only at heq
      rw [Finset.mem_coe] at hx1 hx2
      have hb1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).1
      have hb2 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).1
      omega
    have hcard := Finset.card_image_of_injOn hinj
    have hle := Finset.card_le_card hsub
    omega
  -- Step 10: `Sγ` and `Sγ2` are disjoint subsets of `SR.filter (· % 2 = i % 2)` (size `≤ m`)!
  have hdisj : Disjoint Sγ Sγ2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hγ_ne_γ2 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hunion_sub : Sγ ∪ Sγ2 ⊆ SR.filter (fun x : ℕ => x % 2 = i % 2) := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with h1 | h2
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, hSγ_par x h1⟩
    · have h2f := Finset.mem_filter.mp h2
      refine Finset.mem_filter.mpr ⟨h2f.1, ?_⟩
      by_contra hne
      exact hpar_sep (x : ℤ) ((i : ℤ) + 2 * (m : ℤ)) (by omega) h2f.2
  have hpar_le : (SR.filter (fun x : ℕ => x % 2 = i % 2)).card ≤ m := by
    have := card_Ico_parity_le (i - 1) (2 * m) (i % 2)
    rw [hSR_len] at this
    change (SR.filter (fun x : ℕ => x % 2 = i % 2)).card ≤ (2 * m + 1) / 2 at this
    omega
  have hsum_le : Sγ.card + Sγ2.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hunion_sub).trans hpar_le
  omega

/-- Lemma 4.3 (Forward Agreement): if `[1, 3 * L]` is clean and `(badEdges G c).card ≤ r`,
then `c i = phiE i` for all `1 ≤ i ≤ (q / 4) * L`. -/
lemma forward_agreement {k r : ℕ} (hk : 5 ≤ k) (hr : 1 ≤ r)
    {c : ZMod (orderN k (mParam k r) (qParam r)) → Fin (k - 1)}
    (hbad : (WS42Common.badEdges (circGraph k (mParam k r) (qParam r) hk
      (by unfold mParam; split_ifs <;> omega)) c).card ≤ r)
    (hclean : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k (mParam k r) →
      ¬ affected (circGraph k (mParam k r) (qParam r) hk
        (by unfold mParam; split_ifs <;> omega)) c (t : ZMod (orderN k (mParam k r) (qParam r))))
    {idx : ℕ} (h1 : 1 ≤ idx) (h2 : idx ≤ (qParam r / 4) * periodL k (mParam k r)) :
    c (idx : ZMod (orderN k (mParam k r) (qParam r))) =
      phiE k (mParam k r) (qParam r) c (idx : ℤ) := by
  induction idx using Nat.strong_induction_on with
  | h n ih =>
    by_cases hle : n ≤ 3 * periodL k (mParam k r)
    · exact (phiE_eq_c_of_clean hk (by unfold mParam; split_ifs <;> omega)
        (by unfold qParam; omega) hclean h1 hle).symm
    · push Not at hle
      by_contra hdev
      have hLpos : 0 < periodL k (mParam k r) :=
        periodL_pos hk (by unfold mParam; split_ifs <;> omega)
      have hmin : ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
          c (j : ZMod (orderN k (mParam k r) (qParam r))) =
            phiE k (mParam k r) (qParam r) c (j : ℤ) := fun j hj1 hj2 =>
        ih j (by omega) hj1 (by omega)
      have hn_eq : n - 1 + 1 = n := by omega
      by_cases hk5 : k = 5
      · subst hk5
        exact no_first_deviation_k5 hr hbad hclean (i := n - 1) (by omega) (by omega)
          hmin (by rwa [hn_eq])
      · have hk6 : 6 ≤ k := by omega
        exact no_first_deviation_ge6 hk6 hr hbad hclean (i := n - 1) (by omega) (by omega)
          (hmin (n - 1) (by omega) (le_refl _)) (by rwa [hn_eq])

/-! ## Section 8: Global Periodicity and Main Theorem (`erdos944_k_ge_5`) -/

/-- Any `(k - 1)`-coloring with `≤ r` monochromatic edges is globally `L`-periodic. -/
lemma global_periodic_of_le_r_badEdges {k r : ℕ} (hk : 5 ≤ k) (hr : 1 ≤ r)
    {c : ZMod (orderN k (mParam k r) (qParam r)) → Fin (k - 1)}
    (hbad : (WS42Common.badEdges (circGraph k (mParam k r) (qParam r) hk
      (by unfold mParam; split_ifs <;> omega)) c).card ≤ r)
    (v : ZMod (orderN k (mParam k r) (qParam r))) :
    c (v + (periodL k (mParam k r) : ZMod (orderN k (mParam k r) (qParam r)))) = c v := by
  let m := mParam k r
  let q := qParam r
  have hm1 : 1 ≤ m := by dsimp [m, mParam]; split_ifs <;> omega
  have hLpos : 0 < periodL k m := periodL_pos hk hm1
  obtain ⟨j, hj_lt, hj_clean⟩ := exists_clean_threeL_block hk hm1 hbad v
  let a : ZMod (orderN k m q) := v + (((j + 1) * (3 * periodL k m) : ℕ) : ZMod (orderN k m q))
  let e := reflectIso k m q hk hm1 a
  let c' := c ∘ e
  have hbad' : (WS42Common.badEdges (circGraph k m q hk hm1) c').card ≤ r := by
    rw [card_badEdges_comp_iso e c]; exact hbad
  have hclean' : ∀ t : ℕ, 1 ≤ t → t ≤ 3 * periodL k m →
      ¬ affected (circGraph k m q hk hm1) c' (t : ZMod (orderN k m q)) := by
    intro t ht1 ht2
    rw [affected_comp_iso e c]
    have he_eq : e (t : ZMod (orderN k m q)) =
        v + ((j * (3 * periodL k m) + (3 * periodL k m - t) : ℕ) : ZMod (orderN k m q)) := by
      change a - (t : ZMod (orderN k m q)) = _
      dsimp [a]
      have hnat : j * (3 * periodL k m) + (3 * periodL k m - t) + t =
          (j + 1) * (3 * periodL k m) := by
        have : (j + 1) * (3 * periodL k m) = j * (3 * periodL k m) + 3 * periodL k m := by ring
        omega
      have hcast : (((j * (3 * periodL k m) + (3 * periodL k m - t) : ℕ) : ZMod (orderN k m q))) +
          (t : ZMod (orderN k m q)) =
          (((j + 1) * (3 * periodL k m) : ℕ) : ZMod (orderN k m q)) := by
        rw [← Nat.cast_add, hnat]
      linear_combination -hcast
    rw [he_eq]
    exact hj_clean (3 * periodL k m - t) (by omega)
  let xv : ℕ := (j + 1) * (3 * periodL k m)
  have hxv_hi : xv ≤ (q / 4) * periodL k m := by
    have hq4 : q / 4 = 6 * r + 3 := by dsimp [q, qParam]; omega
    rw [hq4]
    have h1 : (j + 1) * (3 * periodL k m) ≤ (2 * r + 1) * (3 * periodL k m) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 * r + 1) * (3 * periodL k m) = (6 * r + 3) * periodL k m := by ring
    dsimp [xv]; omega
  have hxv_lo : 3 * periodL k m ≤ xv := by
    have : 1 * (3 * periodL k m) ≤ (j + 1) * (3 * periodL k m) := Nat.mul_le_mul_right _ (by omega)
    dsimp [xv]; omega
  have h1 := forward_agreement hk hr hbad' hclean' (idx := xv) (by omega) hxv_hi
  have h2 := forward_agreement hk hr hbad' hclean' (idx := xv - periodL k m) (by omega)
    (by change xv - periodL k m ≤ (q / 4) * periodL k m; omega)
  have hphi_eq : phiE k m q c' ((xv - periodL k m : ℕ) : ℤ) = phiE k m q c' (xv : ℤ) := by
    have : ((xv - periodL k m : ℕ) : ℤ) = (xv : ℤ) - (periodL k m : ℤ) := by omega
    rw [this]; exact phiE_sub_L c' (xv : ℤ)
  have hc'_eq : c' ((xv - periodL k m : ℕ) : ZMod (orderN k m q)) =
      c' (xv : ZMod (orderN k m q)) := by
    rw [h2, hphi_eq, ← h1]
  have he1 : e (xv : ZMod (orderN k m q)) = v := by
    change a - (xv : ZMod (orderN k m q)) = v
    dsimp [a, xv]; ring
  have he2 : e ((xv - periodL k m : ℕ) : ZMod (orderN k m q)) =
      v + (periodL k m : ZMod (orderN k m q)) := by
    change a - ((xv - periodL k m : ℕ) : ZMod (orderN k m q)) =
      v + (periodL k m : ZMod (orderN k m q))
    rw [Nat.cast_sub (by omega)]
    dsimp [a, xv]; ring
  change c (e ((xv - periodL k m : ℕ) : ZMod (orderN k m q))) =
    c (e (xv : ZMod (orderN k m q))) at hc'_eq
  rwa [he1, he2] at hc'_eq

/-- Every `(k - 1)`-coloring of `circGraph k (mParam k r) (qParam r)` has `> r` bad edges. -/
theorem badEdges_gt_r {k r : ℕ} (hk : 5 ≤ k) (hr : 1 ≤ r)
    (c : ZMod (orderN k (mParam k r) (qParam r)) → Fin (k - 1)) :
    r < (WS42Common.badEdges (circGraph k (mParam k r) (qParam r) hk
      (by unfold mParam; split_ifs <;> omega)) c).card := by
  by_contra hle
  push Not at hle
  let m := mParam k r
  let q := qParam r
  have hm1 : 1 ≤ m := by dsimp [m, mParam]; split_ifs <;> omega
  have hLpos : 0 < periodL k m := periodL_pos hk hm1
  -- Global `L`-periodicity iterated `q` times gives `c (v - 1) = c v` for every vertex `v`.
  have hper := global_periodic_of_le_r_badEdges hk hr hle
  have hiter : ∀ (t : ℕ) (v : ZMod (orderN k m q)),
      c (v + ((t * periodL k m : ℕ) : ZMod (orderN k m q))) = c v := by
    intro t
    induction t with
    | zero => intro v; simp
    | succ t ih =>
      intro v
      have hcast : (((t + 1) * periodL k m : ℕ) : ZMod (orderN k m q)) =
          ((t * periodL k m : ℕ) : ZMod (orderN k m q)) +
            (periodL k m : ZMod (orderN k m q)) := by
        have : (t + 1) * periodL k m = t * periodL k m + periodL k m := by ring
        rw [this, Nat.cast_add]
      rw [hcast, ← add_assoc, hper, ih v]
  have hqL : ((q * periodL k m : ℕ) : ZMod (orderN k m q)) = -1 := by
    have hN : ((q * periodL k m + 1 : ℕ) : ZMod (orderN k m q)) = 0 :=
      ZMod.natCast_self (orderN k m q)
    rw [Nat.cast_add, Nat.cast_one] at hN
    exact eq_neg_of_add_eq_zero_left hN
  have hstep1 : ∀ v : ZMod (orderN k m q), c (v - 1) = c v := by
    intro v
    have := hiter q v
    rw [hqL, ← sub_eq_add_neg] at this
    exact this
  -- Pick a clean vertex `v` from `exists_clean_threeL_block`; its neighbor `v - 1` has color `c v`.
  obtain ⟨j, _, hj_clean⟩ := exists_clean_threeL_block hk hm1 hle 0
  let v : ZMod (orderN k m q) := 0 + ((j * (3 * periodL k m) + 0 : ℕ) : ZMod (orderN k m q))
  have hv_clean : ¬ affected (circGraph k m q hk hm1) c v := hj_clean 0 (by omega)
  have hadj : (circGraph k m q hk hm1).Adj v (v - 1) := by
    change InD k m q (dN (orderN k m q) v (v - 1))
    have hd1 : dN (orderN k m q) v (v - 1) = 1 := by
      have hsh := dN_add_right (orderN k m q) (0 : ZMod (orderN k m q)) (1 : ZMod (orderN k m q))
        (v - 1)
      have h0 : (0 : ZMod (orderN k m q)) + (v - 1) = v - 1 := by ring
      have h1 : (1 : ZMod (orderN k m q)) + (v - 1) = v := by ring
      rw [h0, h1] at hsh
      rw [dN_comm, hsh]
      have hhalf : 1 ≤ orderN k m q / 2 := by
        have : 2 ≤ orderN k m q := by
          unfold orderN; dsimp [q, qParam]; nlinarith only [hLpos]
        omega
      simpa using dN_natCast_of_le (N := orderN k m q) (a := 0) (b := 1) (by omega) (by omega)
    rw [hd1]
    left; exact ⟨by dsimp [m, mParam]; split_ifs <;> omega, by omega⟩
  exact hv_clean ⟨v - 1, hadj, (hstep1 v).symm⟩

/-- Main theorem (WS42 Part C): For all `k ≥ 5` and `r ≥ 1`, there exists a `k`-vertex-critical
graph on a `Type 0` vertex set whose critical edge sets all have cardinality strictly greater
than `r`. -/
theorem erdos944_k_ge_5 (k r : ℕ) (hk : 5 ≤ k) (hr : 1 ≤ r) :
    ∃ (V : Type 0) (G : SimpleGraph V), WS42Common.IsErdos944Prop G k r := by
  have hm2 : 2 ≤ mParam k r := by unfold mParam; split_ifs <;> omega
  refine ⟨ZMod (orderN k (mParam k r) (qParam r)),
    circGraph k (mParam k r) (qParam r) hk (by omega), ?_⟩
  apply WS42Common.isErdos944Prop_of_punctured_and_badEdges _ k r (by omega) hr
  · intro v
    exact circGraph_punctured_colorable hk hm2 v
  · intro c
    exact badEdges_gt_r hk hr c

end WS42KGe5
