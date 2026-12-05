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

public import Erdos620.Defs

/-!
# Extremal Weights, Cross-Mass Bounds, and Triangle Peeling (AEKS Base)

This module formalizes the foundational extremal-weight, random-multiplier, cross-mass,
splitting-preservation, and triangle-peeling machinery (Sections 2 and 3.1):

1. Core weighted graph functionals: `wSum`, `edgeMass`, `triMass`, `crossMass`,
   `nbhdWeight`, `commonWeight`, `nbhdTriSum`, `potF`, `gx`, `CrossMassBound`, `IsMaxPotF`.
2. Elementary monotonicity and upper-bound properties of `gx`.
3. **Lemma 2.1**: Existence, positivity, stationarity (`log (1 / w v) = nbhdWeight G w v`),
   and exact variational identity for maximizers of `potF`.
4. **Lemma 2.2**: Finite-support random multipliers for $K_r$-free graphs with mean $1$,
   bounded range, and small expected edge mass.
5. **Lemma 2.3**: Cross-mass bound with constant $16 r^2$ for maximizers of `potF` on $K_r$-free
   graphs.
6. **Lemma 3.2**: Preservation of `CrossMassBound`, `edgeMass`, `triMass`, and `nbhdWeight`
   under directed-edge-injective homomorphisms (vertex splitting, edge/vertex deletion).
7. **Lemma 3.3**: Triangle-mass counting identities and iterative edge peeling by common-neighbor
   weight threshold $\tau$.
-/

@[expose] public section

namespace Erdos620.AEKS

/-! ### Part 1: Core Definitions -/

/-- Total vertex weight on a finset `S`. -/
def wSum {V : Type*} (w : V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, w v

/-- Undirected weighted edge mass $M_G(w) = \frac{1}{2} \sum_{u,v} \mathbf{1}_{u \sim v} w_u w_v$. -/
noncomputable def edgeMass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0

/-- Undirected weighted triangle mass $T_G(w)$. -/
noncomputable def triMass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ u : V, ∑ v : V, ∑ z : V,
    if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0

/-- Directed cross mass $e_{G,w}(S, D) = \sum_{u \in S} \sum_{v \in D} \mathbf{1}_{u \sim v} w_u w_v$. -/
def crossMass {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (S D : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ D, if G.Adj u v then w u * w v else 0

/-- Open neighborhood weight $w(N_G(u))$. -/
def nbhdWeight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (u : V) : ℝ :=
  ∑ v : V, if G.Adj u v then w v else 0

/-- Common-neighbor weight $c_{uv} = w(N_G(u) \cap N_G(v))$. -/
def commonWeight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (u v : V) : ℝ :=
  ∑ z : V, if G.Adj u z ∧ G.Adj v z then w z else 0

/-- Neighborhood triangle-weight sum $h_u = \sum_{v \in N_G(u)} w_v c_{uv}$. -/
def nbhdTriSum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (u : V) : ℝ :=
  ∑ v : V, if G.Adj u v then w v * commonWeight G w u v else 0

/-- Entropy-minus-edge potential $F_G(w) = \sum_v w_v (1 - \log w_v) - M_G(w)$. -/
noncomputable def potF {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : ℝ :=
  ∑ v : V, w v * (1 - Real.log (w v)) - edgeMass G w

/-- The auxiliary cross-mass envelope $g_x(s) = s(x + \log^+(1/s))$ for $s > 0$ and $0$ for $s \le 0$. -/
noncomputable def gx (x s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else s * (x + max 0 (Real.log (1 / s)))

/-- Cross-mass bound with constant `C` for a weighted graph `(G, w)`. -/
def CrossMassBound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (C : ℝ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → ∀ S D : Finset V,
    wSum w S ≤ Real.exp x → wSum w D ≤ Real.exp x →
    crossMass G w S D ≤ C * gx x (wSum w S)

/-- Predicate expressing that `w` maximizes `potF G` over all nonnegative weight vectors. -/
def IsMaxPotF {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∀ q : V → ℝ, (∀ v, 0 ≤ q v) → potF G q ≤ potF G w

/-! ### Part 2: Basic Properties of `gx` -/

lemma gx_nonneg {x s : ℝ} (hx : 0 ≤ x) : 0 ≤ gx x s := by
  unfold gx
  split_ifs with hs
  · exact le_rfl
  · push Not at hs
    have h1 : 0 ≤ x + max 0 (Real.log (1 / s)) := add_nonneg hx (le_max_left _ _)
    exact mul_nonneg hs.le h1

private lemma gx_mono_of_le_one {x s₁ s₂ : ℝ} (hx : 1 ≤ x)
    (hs₁ : 0 < s₁) (h : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) : gx x s₁ ≤ gx x s₂ := by
  have hs₂pos : 0 < s₂ := lt_of_lt_of_le hs₁ h
  have hlog₁ : 0 ≤ Real.log (1 / s₁) := Real.log_nonneg ((one_le_div hs₁).mpr (h.trans hs₂))
  have hlog₂ : 0 ≤ Real.log (1 / s₂) := Real.log_nonneg ((one_le_div hs₂pos).mpr hs₂)
  unfold gx
  rw [ite_eq_right (not_le.mpr hs₁), ite_eq_right (not_le.mpr hs₂pos),
    max_eq_right hlog₁, max_eq_right hlog₂,
    one_div, Real.log_inv, one_div, Real.log_inv]
  have hlog_step : s₁ * (Real.log s₂ - Real.log s₁) ≤ s₂ - s₁ := by
    have hdiv := Real.log_le_sub_one_of_pos (div_pos hs₂pos hs₁)
    rw [Real.log_div hs₂pos.ne' hs₁.ne'] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv hs₁.le
    have hs1ne : s₁ ≠ 0 := hs₁.ne'
    calc s₁ * (Real.log s₂ - Real.log s₁)
        ≤ s₁ * (s₂ / s₁ - 1) := hmul
      _ = s₂ - s₁ := by field_simp
  have hlog₂_le : Real.log s₂ ≤ 0 := Real.log_nonpos hs₂pos.le hs₂
  have hcoeff : 1 ≤ x - Real.log s₂ := by linarith
  have hdiff : s₂ - s₁ ≤ (s₂ - s₁) * (x - Real.log s₂) := by
    nlinarith
  linarith

private lemma gx_mono_of_one_le {x s₁ s₂ : ℝ} (hx : 0 ≤ x)
    (hs₁ : 1 ≤ s₁) (h : s₁ ≤ s₂) : gx x s₁ ≤ gx x s₂ := by
  have hs₁pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one hs₁
  have hs₂pos : 0 < s₂ := lt_of_lt_of_le hs₁pos h
  have hlog₁ : Real.log (1 / s₁) ≤ 0 :=
    Real.log_nonpos (div_nonneg zero_le_one hs₁pos.le) ((div_le_one hs₁pos).mpr hs₁)
  have hlog₂ : Real.log (1 / s₂) ≤ 0 :=
    Real.log_nonpos (div_nonneg zero_le_one hs₂pos.le) ((div_le_one hs₂pos).mpr (hs₁.trans h))
  unfold gx
  rw [ite_eq_right (not_le.mpr hs₁pos), ite_eq_right (not_le.mpr hs₂pos),
    max_eq_left hlog₁, max_eq_left hlog₂]
  nlinarith

lemma gx_mono {x s₁ s₂ : ℝ} (hx : 1 ≤ x) (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
    gx x s₁ ≤ gx x s₂ := by
  rcases eq_or_lt_of_le hs₁ with rfl | hs₁pos
  · simp only [gx, le_rfl, ↓reduceIte]
    exact gx_nonneg (by linarith)
  · by_cases h1 : 1 ≤ s₁
    · exact gx_mono_of_one_le (by linarith) h1 h
    · push Not at h1
      by_cases h2 : s₂ ≤ 1
      · exact gx_mono_of_le_one hx hs₁pos h h2
      · push Not at h2
        exact (gx_mono_of_le_one hx hs₁pos h1.le le_rfl).trans
          (gx_mono_of_one_le (by linarith) le_rfl h2.le)

lemma gx_le_two_mul_x_mul_max {x b : ℝ} (hb : 0 ≤ b) (hx : 1 ≤ x) :
    gx x b ≤ 2 * x * max b (Real.exp (-x)) := by
  set m := max b (Real.exp (-x))
  have hbm : b ≤ m := le_max_left _ _
  have hm_ge : Real.exp (-x) ≤ m := le_max_right _ _
  have hm_pos : 0 < m := lt_of_lt_of_le (Real.exp_pos (-x)) hm_ge
  have hstep : gx x b ≤ gx x m := gx_mono hx hb hbm
  have hdiv : 1 / m ≤ Real.exp x := by
    rw [div_le_iff₀ hm_pos]
    calc (1 : ℝ) = Real.exp x * Real.exp (-x) := by rw [← Real.exp_add]; simp
      _ ≤ Real.exp x * m := mul_le_mul_of_nonneg_left hm_ge (Real.exp_pos x).le
  have hlog : Real.log (1 / m) ≤ x := by
    calc Real.log (1 / m) ≤ Real.log (Real.exp x) :=
          Real.log_le_log (one_div_pos.mpr hm_pos) hdiv
      _ = x := Real.log_exp x
  have hmax : max 0 (Real.log (1 / m)) ≤ x := max_le (by linarith) hlog
  have hgx_m : gx x m ≤ 2 * x * m := by
    unfold gx
    rw [ite_eq_right (not_le.mpr hm_pos)]
    nlinarith
  exact hstep.trans hgx_m

/-! ### Part 3: Lemma 2.1 (Existence, Stationarity, and Variational Identity for `potF`) -/

private lemma edgeMass_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) : 0 ≤ edgeMass G w := by
  unfold edgeMass
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_)
  split_ifs
  · exact mul_nonneg (hw u) (hw v)
  · exact le_rfl

private lemma nbhdWeight_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (u : V) : 0 ≤ nbhdWeight G w u := by
  unfold nbhdWeight
  refine Finset.sum_nonneg fun v _ => ?_
  split_ifs
  · exact hw v
  · exact le_rfl

private lemma mul_one_sub_log_le_one {t : ℝ} (ht : 0 ≤ t) : t * (1 - Real.log t) ≤ 1 := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr htpos)
    rw [Real.log_inv] at h
    have hmul := mul_le_mul_of_nonneg_left h htpos.le
    have htne : t ≠ 0 := htpos.ne'
    have hrhs : t * (t⁻¹ - 1) = 1 - t := by field_simp
    linarith

private lemma continuous_potF {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Continuous (potF G) := by
  unfold potF edgeMass
  refine Continuous.sub ?_ ?_
  · refine continuous_finsetSum _ fun v _ => ?_
    have hEq : (fun w : V → ℝ => w v * (1 - Real.log (w v))) =
        (fun w : V → ℝ => w v - w v * Real.log (w v)) := by
      funext w; ring
    rw [hEq]
    exact (continuous_apply v).sub (Real.continuous_mul_log.comp (continuous_apply v))
  · refine continuous_const.mul (continuous_finsetSum _ fun u _ =>
      continuous_finsetSum _ fun v _ => ?_)
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      exact (continuous_apply u).mul (continuous_apply v)
    · simp only [hadj, ↓reduceIte]
      exact continuous_const

private lemma potF_zero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    potF G (fun _ => 0) = 0 := by
  unfold potF edgeMass
  simp

theorem exists_isMaxPotF {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ w : V → ℝ, IsMaxPotF G w := by
  classical
  set B : ℝ := Real.exp ((Fintype.card V : ℝ) + 2)
  have hB_pos : 0 < B := Real.exp_pos _
  set box : Set (V → ℝ) := Set.univ.pi (fun _ : V => Set.Icc (0 : ℝ) B)
  have hcomp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hzero_mem : (fun _ : V => (0 : ℝ)) ∈ box := fun _ _ => ⟨le_rfl, hB_pos.le⟩
  obtain ⟨w, hw_mem, hw_max⟩ := hcomp.exists_isMaxOn ⟨_, hzero_mem⟩ (continuous_potF G).continuousOn
  refine ⟨w, fun v => (hw_mem v (Set.mem_univ v)).1, fun q hq => ?_⟩
  by_cases hq_box : q ∈ box
  · exact hw_max hq_box
  · have hzero_le : 0 ≤ potF G w := by
      rw [← potF_zero G]
      exact hw_max hzero_mem
    have hex : ∃ v₀ : V, B < q v₀ := by
      by_contra hall
      push Not at hall
      exact hq_box fun v _ => ⟨hq v, hall v⟩
    obtain ⟨v₀, hv₀⟩ := hex
    have hB_gt_one : 1 < B := Real.one_lt_exp_iff.mpr (by positivity)
    have hqv₀_gt_one : 1 < q v₀ := hB_gt_one.trans hv₀
    have hlog_gt : (Fintype.card V : ℝ) + 2 < Real.log (q v₀) := by
      calc (Fintype.card V : ℝ) + 2 = Real.log B := (Real.log_exp _).symm
        _ < Real.log (q v₀) := Real.log_lt_log hB_pos hv₀
    have hv₀_term : q v₀ * (1 - Real.log (q v₀)) < -((Fintype.card V : ℝ) + 1) := by
      have hneg : 1 - Real.log (q v₀) < -((Fintype.card V : ℝ) + 1) := by linarith
      have hneg0 : 1 - Real.log (q v₀) < 0 := by
        have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
        linarith
      nlinarith
    have hrest : ∑ v ∈ Finset.univ.erase v₀, q v * (1 - Real.log (q v)) ≤ (Fintype.card V : ℝ) := by
      calc ∑ v ∈ Finset.univ.erase v₀, q v * (1 - Real.log (q v))
          ≤ ∑ _v ∈ Finset.univ.erase v₀, (1 : ℝ) :=
            Finset.sum_le_sum fun v _ => mul_one_sub_log_le_one (hq v)
        _ = ((Finset.univ.erase v₀).card : ℝ) := by simp
        _ ≤ (Fintype.card V : ℝ) := by
            exact_mod_cast (Finset.card_le_card (Finset.erase_subset v₀ Finset.univ)).trans_eq
              Finset.card_univ
    have hsum : ∑ v : V, q v * (1 - Real.log (q v)) < 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
      linarith
    have hq_lt : potF G q < 0 := by
      unfold potF
      have hem : 0 ≤ edgeMass G q := edgeMass_nonneg G hq
      linarith
    linarith

private lemma edgeMass_update_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (v : V) (t : ℝ) :
    edgeMass G (Function.update w v t) - edgeMass G w = (t - w v) * nbhdWeight G w v := by
  unfold edgeMass nbhdWeight
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hinner :
      ∑ u : V, ((∑ z : V, if G.Adj u z then Function.update w v t u * Function.update w v t z else 0) -
        (∑ z : V, if G.Adj u z then w u * w z else 0)) =
      2 * ((t - w v) * ∑ z : V, if G.Adj v z then w z else 0) := by
    have h1 : ∀ u : V,
        (∑ z : V, if G.Adj u z then Function.update w v t u * Function.update w v t z else 0) -
        (∑ z : V, if G.Adj u z then w u * w z else 0) =
        if u = v then (t - w v) * ∑ z : V, if G.Adj v z then w z else 0
        else if G.Adj u v then (t - w v) * w u else 0 := by
      intro u
      rw [← Finset.sum_sub_distrib]
      by_cases huv : u = v
      · subst huv
        rw [ite_eq_left rfl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hadj : G.Adj u z
        · have hzu : z ≠ u := (G.ne_of_adj hadj).symm
          simp [hadj, Function.update_of_ne hzu]
          ring
        · simp [hadj]
      · rw [ite_eq_right huv]
        have hterm : ∀ z : V,
            (if G.Adj u z then Function.update w v t u * Function.update w v t z else 0) -
            (if G.Adj u z then w u * w z else 0) =
            if z = v then (if G.Adj u v then (t - w v) * w u else 0) else 0 := by
          intro z
          by_cases hzv : z = v
          · subst hzv
            by_cases hadj : G.Adj u z
            · simp [hadj, Function.update_of_ne huv]
              ring
            · simp [hadj]
          · simp [Function.update_of_ne huv, hzv]
        simp_rw [hterm]
        simp
    simp_rw [h1]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    simp only [↓reduceIte]
    have hrest :
        ∑ u ∈ Finset.univ.erase v,
          (if u = v then (t - w v) * ∑ z : V, if G.Adj v z then w z else 0
           else if G.Adj u v then (t - w v) * w u else 0) =
        (t - w v) * ∑ z : V, if G.Adj v z then w z else 0 := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      simp only [G.loopless.irrefl v, ↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun u hu => ?_
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      rw [ite_eq_right huv]
      by_cases hadj : G.Adj u v
      · rw [ite_eq_left hadj, ite_eq_left hadj.symm]
      · rw [ite_eq_right hadj, ite_eq_right (fun h => hadj h.symm), mul_zero]
    rw [hrest]
    ring
  rw [hinner]
  ring

private lemma potF_update_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (v : V) (t : ℝ) :
    potF G (Function.update w v t) - potF G w =
      (t * (1 - Real.log t) - t * nbhdWeight G w v) -
      (w v * (1 - Real.log (w v)) - w v * nbhdWeight G w v) := by
  unfold potF
  have hsum :
      (∑ u : V, Function.update w v t u * (1 - Real.log (Function.update w v t u))) -
      (∑ u : V, w u * (1 - Real.log (w u))) =
      t * (1 - Real.log t) - w v * (1 - Real.log (w v)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hzero : ∑ u ∈ Finset.univ.erase v,
        (Function.update w v t u * (1 - Real.log (Function.update w v t u)) -
          w u * (1 - Real.log (w u))) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hu).1, sub_self]
    simp [hzero]
  have hedge := edgeMass_update_sub G w v t
  linarith

theorem isMaxPotF_pos_and_stationarity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : IsMaxPotF G w) (v : V) :
    0 < w v ∧ w v ≤ 1 ∧ Real.log (1 / w v) = nbhdWeight G w v := by
  set s : ℝ := nbhdWeight G w v
  set t₀ : ℝ := Real.exp (-s)
  have ht₀_pos : 0 < t₀ := Real.exp_pos (-s)
  have hmax : potF G (Function.update w v t₀) ≤ potF G w := by
    refine hw.2 _ fun u => ?_
    by_cases huv : u = v
    · subst huv; simp [ht₀_pos.le]
    · simp [Function.update_of_ne huv, hw.1 u]
  have hsub := potF_update_sub G w v t₀
  have hφ_t₀ : t₀ * (1 - Real.log t₀) - t₀ * s = t₀ := by
    have : Real.log t₀ = -s := Real.log_exp (-s)
    rw [this]; ring
  have hineq : t₀ ≤ w v * (1 - Real.log (w v)) - w v * s := by
    change potF G (Function.update w v t₀) - potF G w =
      (t₀ * (1 - Real.log t₀) - t₀ * s) - (w v * (1 - Real.log (w v)) - w v * s) at hsub
    linarith
  have hwv_pos : 0 < w v := by
    rcases eq_or_lt_of_le (hw.1 v) with h0 | hpos
    · exfalso
      rw [← h0] at hineq
      simp at hineq
      linarith
    · exact hpos
  have hwv_eq : w v = t₀ := by
    by_contra hne
    have hratio_ne : t₀ / w v ≠ 1 := by
      intro h1
      exact hne ((div_eq_one_iff_eq hwv_pos.ne').mp h1).symm
    have hlt := Real.log_lt_sub_one_of_pos (div_pos ht₀_pos hwv_pos) hratio_ne
    rw [Real.log_div ht₀_pos.ne' hwv_pos.ne', Real.log_exp] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hwv_pos
    have hwvne : w v ≠ 0 := hwv_pos.ne'
    have hsimp : w v * (t₀ / w v - 1) = t₀ - w v := by field_simp
    linarith
  have hs_nonneg : 0 ≤ s := nbhdWeight_nonneg G hw.1 v
  refine ⟨hwv_pos, ?_, ?_⟩
  · rw [hwv_eq]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · rw [hwv_eq, one_div, Real.log_inv, Real.log_exp, neg_neg]

private lemma edgeMass_sub_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w q : V → ℝ) :
    edgeMass G q - edgeMass G w =
      edgeMass G (fun v => q v - w v) + ∑ v : V, (q v - w v) * nbhdWeight G w v := by
  unfold edgeMass nbhdWeight
  have h1 :
      ∑ u : V, ∑ v : V, (if G.Adj u v then (q u - w u) * (q v - w v) else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then q u * q v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0) -
      (∑ u : V, ∑ v : V, if G.Adj u v then q u * w v else 0) -
      (∑ u : V, ∑ v : V, if G.Adj u v then w u * q v else 0) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hsymm :
      (∑ u : V, ∑ v : V, if G.Adj u v then w u * q v else 0) =
      ∑ u : V, ∑ v : V, if G.Adj u v then q u * w v else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj v u
    · rw [ite_eq_left hadj, ite_eq_left hadj.symm]; ring
    · rw [ite_eq_right hadj, ite_eq_right (fun h => hadj h.symm)]
  have hlin :
      ∑ u : V, (q u - w u) * (∑ v : V, if G.Adj u v then w v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then q u * w v else 0) -
      (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [h1, hsymm, hlin]
  ring

theorem potF_sub_eq_of_isMaxPotF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w q : V → ℝ}
    (hw : IsMaxPotF G w) (hq : ∀ v, 0 ≤ q v) :
    0 ≤ potF G w - potF G q ∧
      potF G w - potF G q =
        (∑ v : V, (q v * Real.log (q v / w v) - q v + w v)) +
        edgeMass G (fun v => q v - w v) := by
  refine ⟨sub_nonneg.mpr (hw.2 q hq), ?_⟩
  have hedge := edgeMass_sub_eq G w q
  have hstat : ∀ v : V, nbhdWeight G w v = -Real.log (w v) := fun v => by
    have h := (isMaxPotF_pos_and_stationarity G hw v).2.2
    rw [one_div, Real.log_inv] at h
    exact h.symm
  have hpot : potF G w - potF G q =
      (∑ v : V, (w v * (1 - Real.log (w v)) - q v * (1 - Real.log (q v)) +
        (q v - w v) * nbhdWeight G w v)) + edgeMass G (fun v => q v - w v) := by
    unfold potF
    have hsum :
        (∑ v : V, w v * (1 - Real.log (w v))) - (∑ v : V, q v * (1 - Real.log (q v))) +
        (∑ v : V, (q v - w v) * nbhdWeight G w v) =
        ∑ v : V, (w v * (1 - Real.log (w v)) - q v * (1 - Real.log (q v)) +
          (q v - w v) * nbhdWeight G w v) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  rw [hpot]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hstat v]
  have hwv_pos : 0 < w v := (isMaxPotF_pos_and_stationarity G hw v).1
  rcases eq_or_lt_of_le (hq v) with hq0 | hqpos
  · rw [← hq0]
    simp
    ring
  · rw [Real.log_div hqpos.ne' hwv_pos.ne']
    ring

/-! ### Part 4: Lemma 2.2 (Random Multipliers with Small Expected Edge Mass) -/

private lemma cliqueFree_induce_of_common_nbr {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (hcf : G.CliqueFree (r + 1))
    (S : Finset V) (u : V) (hu : ∀ v ∈ S, G.Adj u v) :
    (G.induce (S : Set V)).CliqueFree r := by
  intro T hT
  let f : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let T' : Finset V := T.map f
  have hu_not_mem : u ∉ T' := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨x, -, hx⟩
    have hxu : x.1 = u := hx
    have := hu x.1 x.2
    rw [hxu] at this
    exact G.loopless.irrefl u this
  have hcl : G.IsNClique (r + 1) (insert u T') := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · rcases Finset.mem_map.mp hy' with ⟨b, -, rfl⟩
          exact hu b.1 b.2
      · rcases Finset.mem_map.mp hx' with ⟨a, haT, rfl⟩
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hu a.1 a.2).symm
        · rcases Finset.mem_map.mp hy' with ⟨b, hbT, rfl⟩
          have hab : a ≠ b := fun h => hxy (congrArg Subtype.val h)
          exact hT.1 haT hbT hab
    · rw [Finset.card_insert_of_notMem hu_not_mem, Finset.card_map, hT.2]
  exact hcf (insert u T') hcl

private lemma no_adj_of_cliqueFree_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hcf : G.CliqueFree 2) (u v : V) : ¬ G.Adj u v := by
  intro hadj
  have hne : u ≠ v := G.ne_of_adj hadj
  have hcl : G.IsNClique 2 ({u, v} : Finset V) := by
    refine ⟨?_, Finset.card_pair hne⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hadj
    · exact hadj.symm
    · exact (hxy rfl).elim
  exact hcf {u, v} hcl

private lemma peel_heavy_nbhds {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (thresh : ℝ) (hth : 0 ≤ thresh) :
    ∀ (A : Finset V),
      ∃ (Vs : List (Finset V)) (R : Finset V),
        R ⊆ A ∧
        (∀ S ∈ Vs, S ⊆ A) ∧
        Vs.Pairwise Disjoint ∧
        (∀ S ∈ Vs, Disjoint S R) ∧
        (∀ v ∈ A, v ∈ R ∨ ∃ S ∈ Vs, v ∈ S) ∧
        (∀ S ∈ Vs, thresh < wSum w S ∧ ∃ u : V, ∀ v ∈ S, G.Adj u v) ∧
        (∀ u ∈ R, (∑ v ∈ R, if G.Adj u v then w v else 0) ≤ thresh) := by
  intro A
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hex : ∃ u ∈ A, thresh < ∑ v ∈ A, if G.Adj u v then w v else 0
    · obtain ⟨u, huA, hu_heavy⟩ := hex
      let S : Finset V := A.filter (fun v => G.Adj u v)
      have hSA : S ⊆ A := Finset.filter_subset _ _
      have hSw : wSum w S = ∑ v ∈ A, if G.Adj u v then w v else 0 := by
        unfold wSum
        rw [Finset.sum_filter]
      have hS_heavy : thresh < wSum w S := by rw [hSw]; exact hu_heavy
      have hS_nonempty : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty] at hS_heavy
        unfold wSum at hS_heavy
        simp at hS_heavy
        linarith
      have hlt : (A \ S).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hSA hS_nonempty)
      obtain ⟨Vs', R', hR'sub, hVs'sub, hpair', hdisjR', hcov', hheavy', hrem'⟩ :=
        ih (A \ S).card hlt (A \ S) rfl
      refine ⟨S :: Vs', R', hR'sub.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_, ?_, hrem'⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact hSA
        · exact (hVs'sub T hT').trans Finset.sdiff_subset
      · rw [List.pairwise_cons]
        refine ⟨fun T hT => ?_, hpair'⟩
        exact Finset.disjoint_left.mpr fun v hvS hvT =>
          (Finset.mem_sdiff.mp (hVs'sub T hT hvT)).2 hvS
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact Finset.disjoint_left.mpr fun v hvS hvR =>
            (Finset.mem_sdiff.mp (hR'sub hvR)).2 hvS
        · exact hdisjR' T hT'
      · intro v hvA
        by_cases hvS : v ∈ S
        · exact Or.inr ⟨S, List.mem_cons_self, hvS⟩
        · rcases hcov' v (Finset.mem_sdiff.mpr ⟨hvA, hvS⟩) with hvR | ⟨T, hT, hvT⟩
          · exact Or.inl hvR
          · exact Or.inr ⟨T, List.mem_cons_of_mem S hT, hvT⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact ⟨hS_heavy, u, fun v hv => (Finset.mem_filter.mp hv).2⟩
        · exact hheavy' T hT'
    · push Not at hex
      refine ⟨[], A, Finset.Subset.refl _, ?_, List.Pairwise.nil, ?_, fun v hv => Or.inl hv, ?_, hex⟩
      · intro _ h; cases h
      · intro _ h; cases h
      · intro _ h; cases h

private lemma list_sum_wSum_le_univ {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (Vs : List (Finset V)) (hpair : Vs.Pairwise Disjoint) :
    (Vs.map (wSum w)).sum ≤ wSum w Finset.univ := by
  have hbi : ∀ (L : List (Finset V)), L.Pairwise Disjoint →
      (L.map (wSum w)).sum = ∑ v ∈ L.foldr (· ∪ ·) ∅, w v := by
    intro L hL
    induction L with
    | nil => simp
    | cons S rest ih =>
      rw [List.pairwise_cons] at hL
      have hdisj : Disjoint S (rest.foldr (· ∪ ·) ∅) := by
        rw [Finset.disjoint_left]
        intro v hvS hvU
        have : ∃ T ∈ rest, v ∈ T := by
          clear hL ih hvS
          induction rest with
          | nil => simp at hvU
          | cons T ts ih2 =>
            simp only [List.foldr_cons, Finset.mem_union] at hvU
            rcases hvU with hvT | hvts
            · exact ⟨T, List.mem_cons_self, hvT⟩
            · rcases ih2 hvts with ⟨T', hT', hvT'⟩
              exact ⟨T', List.mem_cons_of_mem T hT', hvT'⟩
        rcases this with ⟨T, hT, hvT⟩
        exact Finset.disjoint_left.mp (hL.1 T hT) hvS hvT
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, wSum]
      rw [Finset.sum_union hdisj, ih hL.2]
  rw [hbi Vs hpair]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hw v

private lemma edgeMass_restrict_eq_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (f : V → ℝ)
    (hf : ∀ v, v ∉ S → f v = 0) :
    edgeMass G f = edgeMass (G.induce (S : Set V)) (fun x => f x.1) := by
  unfold edgeMass
  congr 1
  have h1 :
      ∑ u : V, ∑ v : V, (if G.Adj u v then f u * f v else 0) =
      ∑ u ∈ S, ∑ v ∈ S, (if G.Adj u v then f u * f v else 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro v _ hvS
      simp [hf v hvS]
    · intro u _ huS
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [hf u huS]
  rw [h1]
  have h2 :
      (∑ u : S, ∑ v : S, if (G.induce (S : Set V)).Adj u v then f u.1 * f v.1 else 0) =
      ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then f u * f v else 0 := by
    change (∑ u : S, ∑ v : S, if G.Adj u.1 v.1 then f u.1 * f v.1 else 0) = _
    rw [Finset.sum_coe_sort S (fun u => ∑ v : S, if G.Adj u v.1 then f u * f v.1 else 0)]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact Finset.sum_coe_sort S (fun v => if G.Adj u v then f u * f v else 0)
  exact h2.symm

private lemma list_flatMap_sum_eq {α β : Type*} (L : List α) (f : α → List β) (g : β → ℝ) :
    ((L.flatMap f).map g).sum = (L.map (fun a => ((f a).map g).sum)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_sum_map_mul_left {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map (fun a => c * f a)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_sum_le_sum {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma list_sum_eq_zero_of_all_zero {α : Type*} (L : List α) (f : α → ℝ)
    (h : ∀ a ∈ L, f a = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem a hx)]

private lemma list_sum_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun a => f a + g a)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_sub {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun a => f a - g a)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_finset {α ι : Type*} (L : List α) (I : Finset ι) (f : α → ι → ℝ) :
    (L.map (fun a => ∑ i ∈ I, f a i)).sum = ∑ i ∈ I, (L.map (fun a => f a i)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private lemma list_sum_eq_single_of_pairwise {α : Type*} (L : List α) (f : α → ℝ)
    (a₀ : α) (ha₀ : a₀ ∈ L) (huniq : ∀ b ∈ L, f b ≠ 0 → b = a₀)
    (hnodup : L.Nodup) : (L.map f).sum = f a₀ := by
  induction L with
  | nil => simp at ha₀
  | cons a rest ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha₀ with rfl | ha₀'
    · have hrest : (rest.map f).sum = 0 := by
        refine list_sum_eq_zero_of_all_zero rest f fun b hb => ?_
        by_contra hne
        have hba := huniq b (List.mem_cons_of_mem a₀ hb) hne
        exact hnodup.1 (hba ▸ hb)
      rw [hrest, add_zero]
    · have hfa : f a = 0 := by
        by_contra hne
        have haa₀ := huniq a List.mem_cons_self hne
        exact hnodup.1 (haa₀ ▸ ha₀')
      rw [hfa, zero_add]
      exact ih ha₀' (fun b hb => huniq b (List.mem_cons_of_mem a hb)) hnodup.2

private lemma br_step_eq (r : ℕ) (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    (8 / ε) * ((2 : ℝ) ^ (r * (r - 2)) * (ε / 4) ^ (-((r - 2 : ℕ) : ℤ))) =
      (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) * ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) := by
  have hεne : ε ≠ 0 := hε.ne'
  have h4 : (ε / 4) ^ (-((r - 2 : ℕ) : ℤ)) =
      ε ^ (-((r - 2 : ℕ) : ℤ)) * (2 : ℝ) ^ (2 * (r - 2)) := by
    rw [div_eq_mul_inv, mul_zpow]
    have h2 : ((4 : ℝ)⁻¹) ^ (-((r - 2 : ℕ) : ℤ)) = (2 : ℝ) ^ (2 * (r - 2)) := by
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4eq, inv_zpow, zpow_neg, inv_inv, zpow_natCast, ← pow_mul]
    rw [h2]
  rw [h4]
  have hpow2 : (8 : ℝ) * (2 : ℝ) ^ (r * (r - 2)) * (2 : ℝ) ^ (2 * (r - 2)) =
      (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, ← pow_add, ← pow_add]
    congr 1
    have hsub1 : r + 1 - 2 = r - 1 := by omega
    rw [hsub1]
    have hk : r = (r - 2) + 2 := by omega
    have h1 : r - 1 = (r - 2) + 1 := by omega
    rw [h1]
    set k := r - 2
    have hrk : r = k + 2 := hk
    rw [hrk]
    ring
  have hpowε : ε⁻¹ * ε ^ (-((r - 2 : ℕ) : ℤ)) = ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ hεne]
    congr 1
    omega
  calc (8 / ε) * ((2 : ℝ) ^ (r * (r - 2)) * (ε ^ (-((r - 2 : ℕ) : ℤ)) * (2 : ℝ) ^ (2 * (r - 2))))
      = ((8 : ℝ) * (2 : ℝ) ^ (r * (r - 2)) * (2 : ℝ) ^ (2 * (r - 2))) *
          (ε⁻¹ * ε ^ (-((r - 2 : ℕ) : ℤ))) := by ring
    _ = (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) * ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) := by
        rw [hpow2, hpowε]

private lemma one_le_br (r : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    1 ≤ (2 : ℝ) ^ (r * (r - 2)) * ε ^ (-((r - 2 : ℕ) : ℤ)) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r * (r - 2)) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ ε ^ (-((r - 2 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact one_le_pow₀ ((one_le_inv₀ hε).mpr (by linarith))
  exact one_le_mul_of_one_le_of_one_le h1 h2

private lemma two_le_br_succ (r : ℕ) (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    2 ≤ (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) * ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) := by
  have hexp : 1 ≤ (r + 1) * (r + 1 - 2) := by
    have : 1 ≤ r + 1 - 2 := by omega
    nlinarith
  have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) := pow_le_pow_right₀ (by norm_num) hexp
  have h2 : (1 : ℝ) ≤ ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact one_le_pow₀ ((one_le_inv₀ hε).mpr (by linarith))
  nlinarith

theorem exists_random_multipliers {r : ℕ} (hr : 2 ≤ r)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree r)
    (w : V → ℝ) (hw : ∀ v, 0 < w v) {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2) :
    ∃ L : List (ℝ × (V → ℝ)),
      (∀ p ∈ L, 0 ≤ p.1) ∧
      (L.map Prod.fst).sum = 1 ∧
      (∀ p ∈ L, ∀ v, 0 ≤ p.2 v ∧
        p.2 v ≤ (2 : ℝ) ^ (r * (r - 2)) * ε ^ (-((r - 2 : ℕ) : ℤ))) ∧
      (∀ v, (L.map (fun p => p.1 * p.2 v)).sum = 1) ∧
      (L.map (fun p => p.1 * edgeMass G (fun v => w v * p.2 v))).sum ≤
        ε * (wSum w Finset.univ) ^ 2 := by
  induction r, hr using Nat.le_induction generalizing V ε with
  | base =>
    refine ⟨[(1, fun _ => 1)], ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro p hp v
      simp only [List.mem_singleton] at hp
      subst hp
      simp
    · intro v; simp
    · have hem : edgeMass G (fun v => w v * 1) = 0 := by
        unfold edgeMass
        simp [no_adj_of_cliqueFree_two hcf]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, hem]
      positivity
  | succ r hr ih =>
    set s : ℝ := wSum w Finset.univ
    set η : ℝ := ε / 4
    have hη_pos : 0 < η := by positivity
    have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun v _ => (hw v).le
    have hw_nn : ∀ v, 0 ≤ w v := fun v => (hw v).le
    obtain ⟨Vs, R, -, -, hpair, hdisjR, hcov, hheavy, hrem⟩ :=
      peel_heavy_nbhds G w (η * s) (mul_nonneg hη_pos.le hs_nonneg) Finset.univ
    have hR_edge : (1 / 2 : ℝ) * ∑ u ∈ R, ∑ v ∈ R, (if G.Adj u v then w u * w v else 0) ≤
        (1 / 2 : ℝ) * η * s ^ 2 := by
      have h1 : ∑ u ∈ R, ∑ v ∈ R, (if G.Adj u v then w u * w v else 0) ≤
          ∑ u ∈ R, w u * (η * s) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hpull : (∑ v ∈ R, if G.Adj u v then w u * w v else 0) =
            w u * ∑ v ∈ R, if G.Adj u v then w v else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> ring
        rw [hpull]
        exact mul_le_mul_of_nonneg_left (hrem u hu) (hw_nn u)
      have h2 : ∑ u ∈ R, w u * (η * s) = wSum w R * (η * s) := by
        unfold wSum; rw [Finset.sum_mul]
      have hRw : wSum w R ≤ s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun v _ _ => hw_nn v
      have hηs : 0 ≤ η * s := mul_nonneg hη_pos.le hs_nonneg
      have h3 : wSum w R * (η * s) ≤ η * s ^ 2 := by nlinarith
      linarith
    by_cases hVs_nil : Vs = []
    · have hRuniv : R = Finset.univ := by
        ext v
        simp only [Finset.mem_univ, iff_true]
        rcases hcov v (Finset.mem_univ v) with hvR | ⟨S, hS, _⟩
        · exact hvR
        · rw [hVs_nil] at hS; simp at hS
      refine ⟨[(1, fun _ => 1)], ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · intro p hp v
        simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨zero_le_one, one_le_br (r + 1) hε hε_le⟩
      · intro v; simp
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
          mul_one]
        have hem : edgeMass G w ≤ (1 / 2 : ℝ) * η * s ^ 2 := by
          unfold edgeMass
          rw [← hRuniv]
          exact hR_edge
        have hη_le : (1 / 2 : ℝ) * η * s ^ 2 ≤ ε * s ^ 2 := by
          have : 0 ≤ s ^ 2 := sq_nonneg s
          change (1 / 2 : ℝ) * (ε / 4) * s ^ 2 ≤ ε * s ^ 2
          nlinarith
        exact hem.trans hη_le
    · obtain ⟨S₀, rest, hVs⟩ := List.exists_cons_of_ne_nil hVs_nil
      have hVs_nonempty : ∀ S ∈ Vs, S.Nonempty := fun S hS => by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hh := (hheavy S hS).1
        rw [hempty] at hh
        unfold wSum at hh
        simp at hh
        have : 0 ≤ η * s := mul_nonneg hη_pos.le hs_nonneg
        linarith
      have hVs_nodup : Vs.Nodup := by
        refine List.Pairwise.imp_of_mem ?_ hpair
        intro S T hS _ hdisj hEq
        subst hEq
        obtain ⟨v, hv⟩ := hVs_nonempty S hS
        exact Finset.disjoint_left.mp hdisj hv hv
      set b : ℝ := (Vs.map (wSum w)).sum
      have hb_le_s : b ≤ s := list_sum_wSum_le_univ w hw_nn Vs hpair
      have hS_pos : ∀ S ∈ Vs, 0 < wSum w S := fun S hS => by
        have := (hheavy S hS).1
        have : 0 ≤ η * s := mul_nonneg hη_pos.le hs_nonneg
        linarith
      have hb_pos : 0 < b := by
        have hmem : S₀ ∈ Vs := by rw [hVs]; exact List.mem_cons_self
        have h0 : 0 < wSum w S₀ := hS_pos S₀ hmem
        have hle : wSum w S₀ ≤ b := by
          rw [show b = (Vs.map (wSum w)).sum from rfl, hVs]
          simp only [List.map_cons, List.sum_cons]
          have hrest_nn : 0 ≤ (rest.map (wSum w)).sum := by
            refine List.sum_nonneg ?_
            intro x hx
            rcases List.mem_map.mp hx with ⟨T, hT, rfl⟩
            exact (hS_pos T (by rw [hVs]; exact List.mem_cons_of_mem S₀ hT)).le
          linarith
        linarith
      let pOf : Finset V → ℝ := fun S => wSum w S / (2 * b)
      have hpOf_pos : ∀ S ∈ Vs, 0 < pOf S := fun S hS =>
        div_pos (hS_pos S hS) (by positivity)
      have hpOf_gt : ∀ S ∈ Vs, ε / 8 < pOf S := fun S hS => by
        have hh : η * s < wSum w S := (hheavy S hS).1
        have h1 : (ε / 8) * (2 * b) = η * b := by
          change (ε / 8) * (2 * b) = (ε / 4) * b; ring
        have h2 : η * b ≤ η * s := mul_le_mul_of_nonneg_left hb_le_s hη_pos.le
        rw [lt_div_iff₀ (by positivity)]
        linarith
      have hε'_pos : 0 < ε / 4 := by positivity
      have hε'_le : ε / 4 ≤ 1 / 2 := by linarith
      have hrec : ∀ S : Finset V, S ∈ Vs →
          ∃ L : List (ℝ × (S → ℝ)),
            (∀ p ∈ L, 0 ≤ p.1) ∧
            (L.map Prod.fst).sum = 1 ∧
            (∀ p ∈ L, ∀ x : S, 0 ≤ p.2 x ∧
              p.2 x ≤ (2 : ℝ) ^ (r * (r - 2)) * (ε / 4) ^ (-((r - 2 : ℕ) : ℤ))) ∧
            (∀ x : S, (L.map (fun p => p.1 * p.2 x)).sum = 1) ∧
            (L.map (fun p => p.1 * edgeMass (G.induce (S : Set V))
              (fun x => w x.1 * p.2 x))).sum ≤ (ε / 4) * (wSum w S) ^ 2 := by
        intro S hS
        obtain ⟨u, hu⟩ := (hheavy S hS).2
        have hcfS : (G.induce (S : Set V)).CliqueFree r :=
          cliqueFree_induce_of_common_nbr hcf S u hu
        obtain ⟨LS, hLS1, hLS2, hLS3, hLS4, hLS5⟩ :=
          ih (G.induce (S : Set V)) hcfS (fun x => w x.1) (fun x => hw x.1) hε'_pos hε'_le
        have hwSum_eq : wSum (fun x : (S : Set V) => w x.1) Finset.univ = wSum w S := by
          unfold wSum
          convert Finset.sum_coe_sort S w
        rw [hwSum_eq] at hLS5
        exact ⟨LS, hLS1, hLS2, hLS3, hLS4, hLS5⟩
      classical
      choose recL hrec1 hrec2 hrec3 hrec4 hrec5 using hrec
      let liftS : ∀ S : Finset V, List (ℝ × (V → ℝ)) := fun S =>
        if hS : S ∈ Vs then
          (recL S hS).map (fun pm =>
            (pOf S * pm.1, fun v => if hv : v ∈ S then pm.2 ⟨v, hv⟩ / pOf S else 0))
        else []
      let mR : V → ℝ := fun v => if v ∈ R then 2 else 0
      let L : List (ℝ × (V → ℝ)) := ((1 / 2 : ℝ), mR) :: Vs.flatMap liftS
      refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
      · -- 1. All probabilities are nonnegative
        intro pm hpm
        rcases List.mem_cons.mp hpm with rfl | hpm'
        · norm_num
        · rcases List.mem_flatMap.mp hpm' with ⟨S, hS, hmem⟩
          simp only [liftS, dite_eq_left hS, List.mem_map] at hmem
          rcases hmem with ⟨q, hq, rfl⟩
          exact mul_nonneg (hpOf_pos S hS).le (hrec1 S hS q hq)
      · -- 2. Sum of probabilities is 1
        simp only [L, List.map_cons, List.sum_cons, list_flatMap_sum_eq]
        have hpart : (Vs.map (fun S => ((liftS S).map Prod.fst).sum)).sum = 1 / 2 := by
          have hcongr : Vs.map (fun S => ((liftS S).map Prod.fst).sum) = Vs.map pOf := by
            refine List.map_congr_left fun S hS => ?_
            simp only [liftS, dite_eq_left hS, List.map_map]
            change ((recL S hS).map (fun q => pOf S * q.1)).sum = pOf S
            rw [list_sum_map_mul_left, hrec2 S hS, mul_one]
          rw [hcongr]
          have hdiv : (Vs.map pOf).sum = (1 / (2 * b)) * (Vs.map (wSum w)).sum := by
            rw [← list_sum_map_mul_left]
            congr 1
            refine List.map_congr_left fun S _ => ?_
            simp only [pOf]; ring
          rw [hdiv]
          change (1 / (2 * b)) * b = 1 / 2
          field_simp [hb_pos.ne']
        rw [hpart]
        norm_num
      · -- 3. Multiplier range bounds
        intro pm hpm v
        rcases List.mem_cons.mp hpm with rfl | hpm'
        · refine ⟨by simp only [mR]; split_ifs <;> norm_num, ?_⟩
          have hmR_le : mR v ≤ 2 := by simp only [mR]; split_ifs <;> norm_num
          exact hmR_le.trans (two_le_br_succ r hr hε hε_le)
        · rcases List.mem_flatMap.mp hpm' with ⟨S, hS, hmem⟩
          simp only [liftS, dite_eq_left hS, List.mem_map] at hmem
          rcases hmem with ⟨q, hq, rfl⟩
          dsimp only
          by_cases hv : v ∈ S
          · rw [dite_eq_left hv]
            have hqb := hrec3 S hS q hq ⟨v, hv⟩
            have hp_pos := hpOf_pos S hS
            refine ⟨div_nonneg hqb.1 hp_pos.le, ?_⟩
            have hinv : (pOf S)⁻¹ ≤ 8 / ε := by
              have hp_gt := hpOf_gt S hS
              rw [inv_le_iff_one_le_mul₀ hp_pos]
              have : (8 / ε) * (ε / 8) = 1 := by field_simp [hε.ne']
              nlinarith [mul_le_mul_of_nonneg_left hp_gt.le (show (0 : ℝ) ≤ 8 / ε by positivity)]
            calc q.2 ⟨v, hv⟩ / pOf S
                = (pOf S)⁻¹ * q.2 ⟨v, hv⟩ := by ring
              _ ≤ (8 / ε) * ((2 : ℝ) ^ (r * (r - 2)) * (ε / 4) ^ (-((r - 2 : ℕ) : ℤ))) :=
                  mul_le_mul hinv hqb.2 hqb.1 (by positivity)
              _ = (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) * ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) :=
                  br_step_eq r hr hε
          · rw [dite_eq_right hv]
            exact ⟨le_rfl, (one_le_br (r + 1) hε hε_le).trans' zero_le_one⟩
      · -- 4. Expected multiplier equals 1 at every vertex
        intro v
        simp only [L, List.map_cons, List.sum_cons, list_flatMap_sum_eq]
        have hS_contrib : ∀ S ∈ Vs,
            ((liftS S).map (fun p => p.1 * p.2 v)).sum = if v ∈ S then 1 else 0 := by
          intro S hS
          simp only [liftS, dite_eq_left hS, List.map_map]
          by_cases hv : v ∈ S
          · rw [ite_eq_left hv]
            have hpne : pOf S ≠ 0 := (hpOf_pos S hS).ne'
            have hmap_eq : (recL S hS).map ((fun p : ℝ × (V → ℝ) => p.1 * p.2 v) ∘
                fun pm => (pOf S * pm.1, fun u => if hu : u ∈ S then pm.2 ⟨u, hu⟩ / pOf S else 0)) =
                (recL S hS).map (fun pm => pm.1 * pm.2 ⟨v, hv⟩) := by
              refine List.map_congr_left fun pm _ => ?_
              simp only [Function.comp_apply, dite_eq_left hv]
              field_simp [hpne]
            rw [hmap_eq]
            exact hrec4 S hS ⟨v, hv⟩
          · rw [ite_eq_right hv]
            refine list_sum_eq_zero_of_all_zero _ _ fun pm _ => ?_
            simp [hv]
        have hsum_eq : (Vs.map (fun S => ((liftS S).map (fun p => p.1 * p.2 v)).sum)).sum =
            (Vs.map (fun S => if v ∈ S then (1 : ℝ) else 0)).sum := by
          congr 1
          exact List.map_congr_left hS_contrib
        rw [hsum_eq]
        rcases hcov v (Finset.mem_univ v) with hvR | ⟨S₁, hS₁, hvS₁⟩
        · have hv_not_Vs : ∀ S ∈ Vs, v ∉ S := fun S hS hvS =>
            Finset.disjoint_left.mp (hdisjR S hS) hvS hvR
          have hzero : (Vs.map (fun S => if v ∈ S then (1 : ℝ) else 0)).sum = 0 :=
            list_sum_eq_zero_of_all_zero _ _ fun S hS => ite_eq_right (hv_not_Vs S hS)
          simp [mR, hvR, hzero]
        · have hv_not_R : v ∉ R := fun hvR =>
            Finset.disjoint_left.mp (hdisjR S₁ hS₁) hvS₁ hvR
          have huniq : ∀ T ∈ Vs, (if v ∈ T then (1 : ℝ) else 0) ≠ 0 → T = S₁ := by
            intro T hT hne
            have hvT : v ∈ T := by by_contra h; exact hne (ite_eq_right h)
            by_contra hneT
            have hdisj : Disjoint T S₁ := by
              rcases List.pairwise_iff_getElem.mp hpair with hp
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hT
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hS₁
              rcases lt_trichotomy i j with hij | rfl | hji
              · exact hp i j hi hj hij
              · exact (hneT rfl).elim
              · exact (hp j i hj hi hji).symm
            exact Finset.disjoint_left.mp hdisj hvT hvS₁
          have hone : (Vs.map (fun S => if v ∈ S then (1 : ℝ) else 0)).sum = 1 := by
            rw [list_sum_eq_single_of_pairwise Vs (fun S => if v ∈ S then (1 : ℝ) else 0)
              S₁ hS₁ huniq hVs_nodup, ite_eq_left hvS₁]
          simp [mR, hv_not_R, hone]
      · -- 5. Expected edge mass bound
        simp only [L, List.map_cons, List.sum_cons, list_flatMap_sum_eq]
        have hR_term : (1 / 2 : ℝ) * edgeMass G (fun v => w v * mR v) ≤ η * s ^ 2 := by
          have hemR : edgeMass G (fun v => w v * mR v) =
              4 * ((1 / 2 : ℝ) * ∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then w u * w v else 0) := by
            unfold edgeMass
            have h1 :
                ∑ u : V, ∑ v : V, (if G.Adj u v then w u * mR u * (w v * mR v) else 0) =
                ∑ u ∈ R, ∑ v ∈ R, (if G.Adj u v then 4 * (w u * w v) else 0) := by
              rw [← Finset.sum_subset (Finset.subset_univ R)]
              · refine Finset.sum_congr rfl fun u hu => ?_
                rw [← Finset.sum_subset (Finset.subset_univ R)]
                · refine Finset.sum_congr rfl fun v hv => ?_
                  simp only [mR, ite_eq_left hu, ite_eq_left hv]
                  split_ifs <;> ring
                · intro v _ hv
                  simp [mR, hv]
              · intro u _ hu
                refine Finset.sum_eq_zero fun v _ => ?_
                simp [mR, hu]
            rw [h1]
            have h2 : ∑ u ∈ R, ∑ v ∈ R, (if G.Adj u v then 4 * (w u * w v) else 0) =
                4 * ∑ u ∈ R, ∑ v ∈ R, (if G.Adj u v then w u * w v else 0) := by
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              split_ifs <;> ring
            rw [h2]
            ring
          rw [hemR]
          linarith
        have hVs_term :
            (Vs.map (fun S => ((liftS S).map
              (fun p => p.1 * edgeMass G (fun v => w v * p.2 v))).sum)).sum ≤
            (ε / 2) * b ^ 2 := by
          have hstep : ∀ S ∈ Vs,
              ((liftS S).map (fun p => p.1 * edgeMass G (fun v => w v * p.2 v))).sum ≤
              (ε / 2) * b * wSum w S := by
            intro S hS
            simp only [liftS, dite_eq_left hS, List.map_map]
            have hp_pos := hpOf_pos S hS
            have hpne := hp_pos.ne'
            have hmap_eq :
                (recL S hS).map ((fun p : ℝ × (V → ℝ) => p.1 * edgeMass G (fun v => w v * p.2 v)) ∘
                  fun pm => (pOf S * pm.1,
                    fun v => if hv : v ∈ S then pm.2 ⟨v, hv⟩ / pOf S else 0)) =
                (recL S hS).map (fun pm =>
                  (pOf S)⁻¹ * (pm.1 * edgeMass (G.induce (S : Set V)) (fun x => w x.1 * pm.2 x))) := by
              refine List.map_congr_left fun pm _ => ?_
              simp only [Function.comp_apply]
              have hrestr := edgeMass_restrict_eq_induce G S
                (fun v => w v * (if hv : v ∈ S then pm.2 ⟨v, hv⟩ / pOf S else 0))
                (fun v hv => by simp [hv])
              rw [hrestr]
              have hscale :
                  edgeMass (G.induce (S : Set V))
                    (fun x => w x.1 * (if hv : x.1 ∈ S then pm.2 ⟨x.1, hv⟩ / pOf S else 0)) =
                  (pOf S)⁻¹ ^ 2 *
                    edgeMass (G.induce (S : Set V)) (fun x => w x.1 * pm.2 x) := by
                unfold edgeMass
                dsimp only
                rw [← mul_assoc, mul_comm ((pOf S)⁻¹ ^ 2) (1 / 2 : ℝ), mul_assoc]
                congr 1
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
                have hu : (if hv : u.1 ∈ S then pm.2 ⟨u.1, hv⟩ / pOf S else 0) = pm.2 u / pOf S :=
                  dite_eq_left (Finset.mem_coe.mp u.2)
                have hv : (if hv : v.1 ∈ S then pm.2 ⟨v.1, hv⟩ / pOf S else 0) = pm.2 v / pOf S :=
                  dite_eq_left (Finset.mem_coe.mp v.2)
                rw [hu, hv]
                split_ifs <;> ring
              rw [hscale]
              field_simp [hpne]
            rw [hmap_eq, list_sum_map_mul_left]
            calc (pOf S)⁻¹ * ((recL S hS).map (fun pm =>
                    pm.1 * edgeMass (G.induce (S : Set V)) (fun x => w x.1 * pm.2 x))).sum
                ≤ (pOf S)⁻¹ * ((ε / 4) * (wSum w S) ^ 2) :=
                  mul_le_mul_of_nonneg_left (hrec5 S hS) (inv_nonneg.mpr hp_pos.le)
              _ = (ε / 2) * b * wSum w S := by
                  simp only [pOf]
                  have hSwne : wSum w S ≠ 0 := (hS_pos S hS).ne'
                  field_simp [hSwne, hb_pos.ne']
                  ring
          calc (Vs.map (fun S => ((liftS S).map
                (fun p => p.1 * edgeMass G (fun v => w v * p.2 v))).sum)).sum
              ≤ (Vs.map (fun S => (ε / 2) * b * wSum w S)).sum :=
                list_sum_le_sum Vs _ _ hstep
            _ = (ε / 2) * b * (Vs.map (wSum w)).sum := list_sum_map_mul_left Vs _ _
            _ = (ε / 2) * b ^ 2 := by change (ε / 2) * b * b = (ε / 2) * b ^ 2; ring
        have hb2_le : b ^ 2 ≤ s ^ 2 := by nlinarith
        have hfin : η * s ^ 2 + (ε / 2) * b ^ 2 ≤ ε * s ^ 2 := by
          change (ε / 4) * s ^ 2 + (ε / 2) * b ^ 2 ≤ ε * s ^ 2
          nlinarith
        linarith

/-! ### Part 5: Lemma 2.3 (Cross-Mass Bound for Maximizers of `potF`) -/

private lemma cliqueFree_induce {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (hcf : G.CliqueFree r) (S : Finset V) :
    (G.induce (S : Set V)).CliqueFree r := by
  intro T hT
  let f : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine hcf (T.map f) ⟨?_, by rw [Finset.card_map, hT.2]⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
  exact hT.1 ha hb fun h => hxy (congrArg Subtype.val h)

private lemma crossMass_disjoint_pointwise
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → ℝ} (hw : IsMaxPotF G w)
    {x k br Ar : ℝ} (hk_pos : 0 < k)
    (hlog_br : Real.log (1 + k * br) ≤ Ar * x)
    {S D : Finset V} (hdisj : Disjoint S D)
    {m : S → ℝ} (hm : ∀ u : S, 0 ≤ m u ∧ m u ≤ br) :
    0 ≤ (k * Ar * x * (∑ u : S, w u.1 * m u) + wSum w D) +
      (k ^ 2 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * m u) +
        (1 / 2 : ℝ) * (wSum w D) ^ 2 -
        k * ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * m u * w v else 0) := by
  have hw_pos : ∀ v : V, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
  set t : ℝ := wSum w D
  let q : V → ℝ := fun v =>
    if h : v ∈ S then (1 + k * m ⟨v, h⟩) * w v
    else if v ∈ D then 0
    else w v
  have hq_nn : ∀ v : V, 0 ≤ q v := fun v => by
    simp only [q]
    split_ifs with hvS hvD
    · have hm0 := (hm ⟨v, hvS⟩).1
      exact mul_nonneg (by positivity) (hw_pos v).le
    · exact le_rfl
    · exact (hw_pos v).le
  have hvar := potF_sub_eq_of_isMaxPotF G hw hq_nn
  have hvtx : (∑ v : V, (q v * Real.log (q v / w v) - q v + w v)) ≤
      k * Ar * x * (∑ u : S, w u.1 * m u) + t := by
    have hsplit : (∑ v : V, (q v * Real.log (q v / w v) - q v + w v)) =
        (∑ v ∈ S, (q v * Real.log (q v / w v) - q v + w v)) +
        (∑ v ∈ D, (q v * Real.log (q v / w v) - q v + w v)) := by
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvSD => ?_
      rw [Finset.mem_union, not_or] at hvSD
      simp [q, hvSD.1, hvSD.2, div_self (hw_pos v).ne']
    rw [hsplit]
    have hDsum : ∑ v ∈ D, (q v * Real.log (q v / w v) - q v + w v) = t := by
      unfold t wSum
      refine Finset.sum_congr rfl fun v hvD => ?_
      have hvS : v ∉ S := Finset.disjoint_right.mp hdisj hvD
      simp [q, hvS, hvD]
    have hSsum : ∑ v ∈ S, (q v * Real.log (q v / w v) - q v + w v) ≤
        k * Ar * x * (∑ u : S, w u.1 * m u) := by
      rw [← Finset.sum_coe_sort S (fun v => q v * Real.log (q v / w v) - q v + w v),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      set y : ℝ := k * m u
      have hmu := hm u
      have hy_nn : 0 ≤ y := mul_nonneg hk_pos.le hmu.1
      have hy_le : y ≤ k * br := mul_le_mul_of_nonneg_left hmu.2 hk_pos.le
      have hlog_y : Real.log (1 + y) ≤ Ar * x :=
        (Real.log_le_log (by linarith) (by linarith)).trans hlog_br
      have hlog_le_y : Real.log (1 + y) ≤ y := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + y by linarith)
        linarith
      have hstep : (1 + y) * Real.log (1 + y) - y ≤ y * (Ar * x) := by
        have h1 : (1 + y) * Real.log (1 + y) - y ≤ y * Real.log (1 + y) := by linarith
        have h2 : y * Real.log (1 + y) ≤ y * (Ar * x) := mul_le_mul_of_nonneg_left hlog_y hy_nn
        linarith
      have hq_u : q u.1 = (1 + y) * w u.1 := by simp [q, u.2, y]
      have hdiv : q u.1 / w u.1 = 1 + y := by
        rw [hq_u, mul_div_cancel_right₀ _ (hw_pos u.1).ne']
      have hrewrite : q u.1 * Real.log (q u.1 / w u.1) - q u.1 + w u.1 =
          w u.1 * ((1 + y) * Real.log (1 + y) - y) := by
        rw [hdiv, hq_u]; ring
      rw [hrewrite]
      have hmul := mul_le_mul_of_nonneg_left hstep (hw_pos u.1).le
      calc w u.1 * ((1 + y) * Real.log (1 + y) - y)
          ≤ w u.1 * (y * (Ar * x)) := hmul
        _ = k * Ar * x * (w u.1 * m u) := by simp only [y]; ring
    rw [hDsum]
    linarith
  have hedge : edgeMass G (fun v => q v - w v) ≤
      k ^ 2 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * m u) +
      (1 / 2 : ℝ) * t ^ 2 -
      k * ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * m u * w v else 0 := by
    let d : V → ℝ := fun v => q v - w v
    have hd_zero : ∀ v, v ∉ S ∪ D → d v = 0 := fun v hv => by
      rw [Finset.mem_union, not_or] at hv
      simp [d, q, hv.1, hv.2]
    have hd_S : ∀ v (hv : v ∈ S), d v = k * (w v * m ⟨v, hv⟩) := fun v hv => by
      simp only [d, q, dite_eq_left hv]; ring
    have hd_D : ∀ v, v ∈ D → d v = -w v := fun v hv => by
      have hvS : v ∉ S := Finset.disjoint_right.mp hdisj hv
      simp only [d, q, dite_eq_right hvS, ite_eq_left hv]; ring
    have hdecomp :
        ∑ u : V, ∑ v : V, (if G.Adj u v then d u * d v else 0) =
        (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then d u * d v else 0) +
        (∑ u ∈ S, ∑ v ∈ D, if G.Adj u v then d u * d v else 0) +
        (∑ u ∈ D, ∑ v ∈ S, if G.Adj u v then d u * d v else 0) +
        (∑ u ∈ D, ∑ v ∈ D, if G.Adj u v then d u * d v else 0) := by
      have h1 :
          ∑ u : V, ∑ v : V, (if G.Adj u v then d u * d v else 0) =
          ∑ u ∈ S ∪ D, ∑ v ∈ S ∪ D, (if G.Adj u v then d u * d v else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ (S ∪ D))]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_subset (Finset.subset_univ (S ∪ D))]
          intro v _ hv; simp [hd_zero v hv]
        · intro u _ hu
          refine Finset.sum_eq_zero fun v _ => ?_
          simp [hd_zero u hu]
      rw [h1, Finset.sum_union hdisj]
      simp only [Finset.sum_union hdisj, Finset.sum_add_distrib]
      ring
    have hSS : (1 / 2 : ℝ) * (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then d u * d v else 0) =
        k ^ 2 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * m u) := by
      unfold edgeMass
      dsimp only
      rw [← mul_assoc, mul_comm (k ^ 2) (1 / 2 : ℝ), mul_assoc]
      congr 1
      rw [← Finset.sum_coe_sort S (fun u => ∑ v ∈ S, if G.Adj u v then d u * d v else 0),
        Finset.mul_sum]
      refine Finset.sum_congr (by ext x; simp) fun u _ => ?_
      rw [← Finset.sum_coe_sort S (fun v => if G.Adj u.1 v then d u.1 * d v else 0),
        Finset.mul_sum]
      refine Finset.sum_congr (by ext x; simp) fun v _ => ?_
      change (if G.Adj u.1 v.1 then d u.1 * d v.1 else 0) =
        k ^ 2 * (if G.Adj u.1 v.1 then (w u.1 * m u) * (w v.1 * m v) else 0)
      have hdu : d u.1 = k * (w u.1 * m u) := hd_S u.1 u.2
      have hdv : d v.1 = k * (w v.1 * m v) := hd_S v.1 v.2
      rw [hdu, hdv]
      split_ifs <;> ring
    have hDD : ∑ u ∈ D, ∑ v ∈ D, (if G.Adj u v then d u * d v else 0) ≤ t ^ 2 := by
      calc ∑ u ∈ D, ∑ v ∈ D, (if G.Adj u v then d u * d v else 0)
          ≤ ∑ u ∈ D, ∑ v ∈ D, w u * w v := by
            refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
            rw [hd_D u hu, hd_D v hv]
            split_ifs
            · linarith
            · exact mul_nonneg (hw_pos u).le (hw_pos v).le
        _ = t ^ 2 := by
            unfold t wSum
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
    have hSD : ∑ u ∈ S, ∑ v ∈ D, (if G.Adj u v then d u * d v else 0) =
        -k * ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * m u * w v else 0 := by
      rw [← Finset.sum_coe_sort S (fun u => ∑ v ∈ D, if G.Adj u v then d u * d v else 0),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hdu : d u.1 = k * (w u.1 * m u) := hd_S u.1 u.2
      rw [hdu, hd_D v hv]
      split_ifs <;> ring
    have hDS : ∑ u ∈ D, ∑ v ∈ S, (if G.Adj u v then d u * d v else 0) =
        ∑ u ∈ S, ∑ v ∈ D, (if G.Adj u v then d u * d v else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hadj : G.Adj v u
      · rw [ite_eq_left hadj, ite_eq_left hadj.symm]; ring
      · rw [ite_eq_right hadj, ite_eq_right (fun h => hadj h.symm)]
    have hem_eq : edgeMass G d = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then d u * d v else 0 := rfl
    rw [hem_eq, hdecomp, hDS]
    linarith
  linarith [hvar.1, hvar.2]

private lemma crossMass_disjoint_error_bound {r : ℕ} {x s t cm : ℝ}
    (hx : 1 ≤ x) (hS_lo : Real.exp (-x) ≤ s) (hS_hi : s ≤ Real.exp x)
    (ht_nn : 0 ≤ t) (hD_hi : t ≤ Real.exp x)
    (hmain : Real.exp (4 * x) * cm ≤
      Real.exp (4 * x) * (4 + 8 * ((r : ℝ) - 2) + (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2) *
        x * s + t + s ^ 2 + (1 / 2 : ℝ) * t ^ 2) :
    cm ≤ (4 * (r : ℝ) ^ 2) * x * s := by
  set k : ℝ := Real.exp (4 * x)
  set Ar : ℝ := 4 + 8 * ((r : ℝ) - 2) + (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2
  have hk_pos : 0 < k := Real.exp_pos _
  have hs_pos : 0 < s := lt_of_lt_of_le (Real.exp_pos (-x)) hS_lo
  have hx_nn : 0 ≤ x := by linarith
  have hexp_le1 : Real.exp x ≤ k := Real.exp_le_exp.mpr (by linarith)
  have herr1 : s ^ 2 ≤ k * (x * s) := by
    have h1 : s ≤ k * x := calc
      s ≤ Real.exp x := hS_hi
      _ ≤ k := hexp_le1
      _ = k * 1 := (mul_one k).symm
      _ ≤ k * x := mul_le_mul_of_nonneg_left hx hk_pos.le
    calc s ^ 2 = s * s := sq s
      _ ≤ (k * x) * s := mul_le_mul_of_nonneg_right h1 hs_pos.le
      _ = k * (x * s) := by ring
  have herr2 : t ≤ k * (x * s) := by
    have h1 : Real.exp x ≤ k * Real.exp (-x) := by
      simp only [k, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2 : t ≤ k * s := hD_hi.trans (h1.trans (mul_le_mul_of_nonneg_left hS_lo hk_pos.le))
    calc t ≤ k * s := h2
      _ = (k * s) * 1 := (mul_one _).symm
      _ ≤ (k * s) * x := mul_le_mul_of_nonneg_left hx (mul_nonneg hk_pos.le hs_pos.le)
      _ = k * (x * s) := by ring
  have herr3 : (1 / 2 : ℝ) * t ^ 2 ≤ k * (x * s) := by
    have ht2 : t ^ 2 ≤ Real.exp (2 * x) := by
      have hsq : Real.exp (2 * x) = Real.exp x ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hsq, sq, sq]
      exact mul_le_mul hD_hi hD_hi ht_nn (Real.exp_pos x).le
    have h1 : Real.exp (2 * x) ≤ k * Real.exp (-x) := by
      simp only [k, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2 : t ^ 2 ≤ k * s := ht2.trans (h1.trans (mul_le_mul_of_nonneg_left hS_lo hk_pos.le))
    have h3 : (1 / 2 : ℝ) * t ^ 2 ≤ k * s := by
      have : 0 ≤ t ^ 2 := sq_nonneg t
      linarith
    calc (1 / 2 : ℝ) * t ^ 2 ≤ k * s := h3
      _ = (k * s) * 1 := (mul_one _).symm
      _ ≤ (k * s) * x := mul_le_mul_of_nonneg_left hx (mul_nonneg hk_pos.le hs_pos.le)
      _ = k * (x * s) := by ring
  have hAr_le : Ar + 3 ≤ 4 * (r : ℝ) ^ 2 := by
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hsq : 0 ≤ 1 + (r : ℝ) * ((r : ℝ) - 2) := by
      have : 1 + (r : ℝ) * ((r : ℝ) - 2) = ((r : ℝ) - 1) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have h1 : (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2 ≤ 1 + (r : ℝ) * ((r : ℝ) - 2) := by
      calc (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2
          ≤ (1 + (r : ℝ) * ((r : ℝ) - 2)) * 1 := mul_le_mul_of_nonneg_left hlog2_le hsq
        _ = 1 + (r : ℝ) * ((r : ℝ) - 2) := mul_one _
    have h2 : 0 ≤ 3 * ((r : ℝ) - 1) ^ 2 + 5 := by positivity
    simp only [Ar]
    linarith [h1, h2]
  have hbound : k * cm ≤ k * ((4 * (r : ℝ) ^ 2) * x * s) := by
    have h1 : k * cm ≤ k * ((Ar + 3) * x * s) := by linarith
    have h2 : (Ar + 3) * x * s ≤ (4 * (r : ℝ) ^ 2) * x * s := by
      have hxs : 0 ≤ x * s := mul_nonneg hx_nn hs_pos.le
      calc (Ar + 3) * x * s = (Ar + 3) * (x * s) := by ring
        _ ≤ (4 * (r : ℝ) ^ 2) * (x * s) := mul_le_mul_of_nonneg_right hAr_le hxs
        _ = (4 * (r : ℝ) ^ 2) * x * s := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hk_pos.le)
  exact le_of_mul_le_mul_left hbound hk_pos

private lemma crossMass_disjoint_middle {r : ℕ} (hr : 2 ≤ r)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree r)
    {w : V → ℝ} (hw : IsMaxPotF G w)
    {x : ℝ} (hx : 1 ≤ x) {S D : Finset V} (hdisj : Disjoint S D)
    (hS_lo : Real.exp (-x) ≤ wSum w S) (hS_hi : wSum w S ≤ Real.exp x)
    (hD_hi : wSum w D ≤ Real.exp x) :
    crossMass G w S D ≤ (4 * (r : ℝ) ^ 2) * x * wSum w S := by
  set s : ℝ := wSum w S
  set t : ℝ := wSum w D
  set ε : ℝ := Real.exp (-8 * x)
  set k : ℝ := Real.exp (4 * x)
  set Ar : ℝ := 4 + 8 * ((r : ℝ) - 2) + (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2
  have hε_pos : 0 < ε := Real.exp_pos _
  have hk_pos : 0 < k := Real.exp_pos _
  have hε_le : ε ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp (8 * x) := by
      have h := Real.add_one_le_exp (8 * x)
      linarith
    have h2 : ε = (Real.exp (8 * x))⁻¹ := by
      simp only [ε, ← Real.exp_neg]; ring_nf
    rw [h2, one_div]
    exact inv_anti₀ (by norm_num) h1
  have hw_pos : ∀ v : V, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
  obtain ⟨L, hL1, hL2, hL3, hL4, hL5⟩ :=
    exists_random_multipliers hr (G.induce (S : Set V)) (cliqueFree_induce hcf S)
      (fun u : S => w u.1) (fun u : S => hw_pos u.1) hε_pos hε_le
  have hwSumS : wSum (fun u : S => w u.1) Finset.univ = s := by
    unfold wSum s
    exact Finset.sum_coe_sort S w
  rw [hwSumS] at hL5
  have ht_nn : 0 ≤ t := Finset.sum_nonneg fun v _ => (hw_pos v).le
  set br : ℝ := (2 : ℝ) ^ (r * (r - 2)) * ε ^ (-((r - 2 : ℕ) : ℤ))
  have hbr_ge_one : 1 ≤ br := one_le_br r hε_pos hε_le
  have hk_ge_one : 1 ≤ k := Real.one_le_exp (by linarith)
  have hlog_br : Real.log (1 + k * br) ≤ Ar * x := by
    have h1_le : 1 ≤ k * br := one_le_mul_of_one_le_of_one_le hk_ge_one hbr_ge_one
    have h2 : 1 + k * br ≤ 2 * k * br := by linarith
    have hlog1 : Real.log (1 + k * br) ≤ Real.log (2 * k * br) :=
      Real.log_le_log (by linarith) h2
    have hlog2 : Real.log (2 * k * br) =
        (4 + 8 * ((r : ℝ) - 2)) * x + (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2 := by
      have hεpow : ε ^ (-((r - 2 : ℕ) : ℤ)) = Real.exp (8 * ((r : ℝ) - 2) * x) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        have hεinv : ε⁻¹ = Real.exp (8 * x) := by
          simp only [ε, ← Real.exp_neg]; ring_nf
        rw [hεinv, ← Real.exp_nat_mul]
        congr 1
        have hcast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
          rw [Nat.cast_sub hr, Nat.cast_ofNat]
        rw [hcast]
        ring
      have h2kbr : 2 * k * br =
          (2 : ℝ) ^ (1 + r * (r - 2)) * Real.exp ((4 + 8 * ((r : ℝ) - 2)) * x) := by
        calc 2 * k * br
            = (2 * (2 : ℝ) ^ (r * (r - 2))) *
                (Real.exp (4 * x) * Real.exp (8 * ((r : ℝ) - 2) * x)) := by
                simp only [br, hεpow, k]; ring
          _ = (2 : ℝ) ^ (1 + r * (r - 2)) * Real.exp ((4 + 8 * ((r : ℝ) - 2)) * x) := by
                rw [pow_add, pow_one, ← Real.exp_add]
                congr 2
                ring
      rw [h2kbr, Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp]
      have hcast : ((1 + r * (r - 2) : ℕ) : ℝ) = 1 + (r : ℝ) * ((r : ℝ) - 2) := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_ofNat]
      rw [hcast]
      ring
    have hlog2_nn : 0 ≤ (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2 := by
      have hsq : 0 ≤ 1 + (r : ℝ) * ((r : ℝ) - 2) := by
        have : 1 + (r : ℝ) * ((r : ℝ) - 2) = ((r : ℝ) - 1) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
      exact mul_nonneg hsq (Real.log_nonneg (by norm_num))
    calc Real.log (1 + k * br) ≤ Real.log (2 * k * br) := hlog1
      _ = (4 + 8 * ((r : ℝ) - 2)) * x + (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2 := hlog2
      _ ≤ (4 + 8 * ((r : ℝ) - 2)) * x + ((1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2) * x := by
          have := mul_le_mul_of_nonneg_left hx hlog2_nn
          linarith
      _ = Ar * x := by simp only [Ar]; ring
  -- Average the pointwise inequality over L
  have havg : 0 ≤ (L.map (fun pm => pm.1 * (
      (k * Ar * x * (∑ u : S, w u.1 * pm.2 u) + t) +
      (k ^ 2 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u) +
        (1 / 2 : ℝ) * t ^ 2 -
        k * ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * pm.2 u * w v else 0)))).sum := by
    refine List.sum_nonneg fun z hz => ?_
    rcases List.mem_map.mp hz with ⟨pm, hpm, rfl⟩
    exact mul_nonneg (hL1 pm hpm)
      (crossMass_disjoint_pointwise G hw hk_pos hlog_br hdisj (hL3 pm hpm))
  -- Evaluate each average term
  have hterm1 : (L.map (fun pm => pm.1 * (k * Ar * x * ∑ u : S, w u.1 * pm.2 u))).sum =
      k * Ar * x * s := by
    have h1 : (L.map (fun pm => pm.1 * (k * Ar * x * ∑ u : S, w u.1 * pm.2 u))).sum =
        k * Ar * x * (L.map (fun pm => ∑ u : S, w u.1 * (pm.1 * pm.2 u))).sum := by
      rw [← list_sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun pm _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [h1, list_sum_finset L Finset.univ]
    have h2 : ∑ u : S, (L.map (fun pm => w u.1 * (pm.1 * pm.2 u))).sum = s := by
      have : ∀ u : S, (L.map (fun pm => w u.1 * (pm.1 * pm.2 u))).sum = w u.1 := fun u => by
        rw [list_sum_map_mul_left, hL4 u, mul_one]
      simp_rw [this]
      exact Finset.sum_coe_sort S w
    rw [h2]
  have hterm2 : (L.map (fun pm => pm.1 * t)).sum = t := by
    have : (L.map (fun pm => pm.1 * t)).sum = t * (L.map Prod.fst).sum := by
      rw [← list_sum_map_mul_left]
      congr 1; refine List.map_congr_left fun pm _ => by ring
    rw [this, hL2, mul_one]
  have hterm3 : (L.map (fun pm => pm.1 * (k ^ 2 *
      edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u)))).sum ≤ s ^ 2 := by
    have h1 : (L.map (fun pm => pm.1 * (k ^ 2 *
        edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u)))).sum =
        k ^ 2 * (L.map (fun pm =>
          pm.1 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u))).sum := by
      rw [← list_sum_map_mul_left]
      congr 1; refine List.map_congr_left fun pm _ => by ring
    rw [h1]
    have hk2ε : k ^ 2 * ε = 1 := by
      simp only [k, ε, sq, ← Real.exp_add]
      have : 4 * x + 4 * x + -8 * x = 0 := by ring
      rw [this, Real.exp_zero]
    calc k ^ 2 * (L.map (fun pm =>
            pm.1 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u))).sum
        ≤ k ^ 2 * (ε * s ^ 2) := mul_le_mul_of_nonneg_left hL5 (sq_nonneg k)
      _ = (k ^ 2 * ε) * s ^ 2 := by ring
      _ = s ^ 2 := by rw [hk2ε, one_mul]
  have hterm4 : (L.map (fun pm => pm.1 * ((1 / 2 : ℝ) * t ^ 2))).sum = (1 / 2 : ℝ) * t ^ 2 := by
    have : (L.map (fun pm => pm.1 * ((1 / 2 : ℝ) * t ^ 2))).sum =
        ((1 / 2 : ℝ) * t ^ 2) * (L.map Prod.fst).sum := by
      rw [← list_sum_map_mul_left]
      congr 1; refine List.map_congr_left fun pm _ => by ring
    rw [this, hL2, mul_one]
  have hterm5 : (L.map (fun pm => pm.1 * (k *
      ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * pm.2 u * w v else 0))).sum =
      k * crossMass G w S D := by
    have h1 : (L.map (fun pm => pm.1 * (k *
        ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * pm.2 u * w v else 0))).sum =
        k * (L.map (fun pm => ∑ u : S, ∑ v ∈ D,
          if G.Adj u.1 v then (w u.1 * w v) * (pm.1 * pm.2 u) else 0)).sum := by
      rw [← list_sum_map_mul_left]
      congr 1; refine List.map_congr_left fun pm _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    rw [h1, list_sum_finset L Finset.univ]
    congr 1
    unfold crossMass
    rw [← Finset.sum_coe_sort S (fun u => ∑ v ∈ D, if G.Adj u v then w u * w v else 0)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [list_sum_finset L D]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj u.1 v
    · simp only [ite_eq_left hadj]
      rw [list_sum_map_mul_left, hL4 u, mul_one]
    · simp only [ite_eq_right hadj]
      exact list_sum_eq_zero_of_all_zero L _ fun _ _ => rfl
  -- Combine all 5 averaged terms
  have hexpand :
      (L.map (fun pm => pm.1 * (
        (k * Ar * x * (∑ u : S, w u.1 * pm.2 u) + t) +
        (k ^ 2 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u) +
          (1 / 2 : ℝ) * t ^ 2 -
          k * ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * pm.2 u * w v else 0)))).sum =
      (L.map (fun pm => pm.1 * (k * Ar * x * ∑ u : S, w u.1 * pm.2 u))).sum +
      (L.map (fun pm => pm.1 * t)).sum +
      (L.map (fun pm => pm.1 * (k ^ 2 *
        edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u)))).sum +
      (L.map (fun pm => pm.1 * ((1 / 2 : ℝ) * t ^ 2))).sum -
      (L.map (fun pm => pm.1 * (k *
        ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * pm.2 u * w v else 0))).sum := by
    rw [← list_sum_add, ← list_sum_add, ← list_sum_add, ← list_sum_sub]
    congr 1
    refine List.map_congr_left fun pm _ => by ring
  rw [hexpand, hterm1, hterm2, hterm4, hterm5] at havg
  have hmain : k * crossMass G w S D ≤ k * Ar * x * s + t + s ^ 2 + (1 / 2 : ℝ) * t ^ 2 := by
    linarith [hterm3]
  exact crossMass_disjoint_error_bound hx hS_lo hS_hi ht_nn hD_hi hmain

private lemma crossMass_disjoint {r : ℕ} (hr : 2 ≤ r)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree r)
    {w : V → ℝ} (hw : IsMaxPotF G w)
    {x : ℝ} (hx : 1 ≤ x) {S D : Finset V} (hdisj : Disjoint S D)
    (hS_hi : wSum w S ≤ Real.exp x) (hD_hi : wSum w D ≤ Real.exp x) :
    crossMass G w S D ≤ (4 * (r : ℝ) ^ 2) * gx x (wSum w S) := by
  set s : ℝ := wSum w S
  have hw_pos : ∀ v : V, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun v _ => (hw_pos v).le
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hS_empty : S = ∅ := by
      by_contra hne
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have : w v ≤ s := Finset.single_le_sum (fun u _ => (hw_pos u).le) hv
      linarith [hw_pos v]
    simp [hS_empty, crossMass, s, ← hs0, gx]
  · by_cases hlo : Real.exp (-x) ≤ s
    · have hmid := crossMass_disjoint_middle hr G hcf hw hx hdisj hlo hS_hi hD_hi
      have hxs_le : x * s ≤ gx x s := by
        unfold gx
        rw [ite_eq_right (not_le.mpr hs_pos)]
        have : 0 ≤ max 0 (Real.log (1 / s)) := le_max_left _ _
        nlinarith
      calc crossMass G w S D ≤ (4 * (r : ℝ) ^ 2) * x * s := hmid
        _ = (4 * (r : ℝ) ^ 2) * (x * s) := by ring
        _ ≤ (4 * (r : ℝ) ^ 2) * gx x s :=
            mul_le_mul_of_nonneg_left hxs_le (by positivity)
    · push Not at hlo
      set x' : ℝ := Real.log (1 / s)
      have hx'_gt : x < x' := by
        have h1 : Real.exp x < 1 / s := by
          rw [lt_div_iff₀ hs_pos]
          calc Real.exp x * s < Real.exp x * Real.exp (-x) :=
                mul_lt_mul_of_pos_left hlo (Real.exp_pos x)
            _ = 1 := by rw [← Real.exp_add]; simp
        calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
          _ < Real.log (1 / s) := Real.log_lt_log (Real.exp_pos x) h1
      have hx'1 : 1 ≤ x' := by linarith
      have hlo' : Real.exp (-x') ≤ s := by
        have : Real.exp (-x') = s := by
          simp only [x', one_div, Real.log_inv, neg_neg, Real.exp_log hs_pos]
        exact this.le
      have hS_hi' : s ≤ Real.exp x' := hS_hi.trans (Real.exp_le_exp.mpr hx'_gt.le)
      have hD_hi' : wSum w D ≤ Real.exp x' := hD_hi.trans (Real.exp_le_exp.mpr hx'_gt.le)
      have hmid := crossMass_disjoint_middle hr G hcf hw hx'1 hdisj hlo' hS_hi' hD_hi'
      have hx's_le : x' * s ≤ gx x s := by
        unfold gx
        rw [ite_eq_right (not_le.mpr hs_pos)]
        have hmax : x' ≤ max 0 (Real.log (1 / s)) := le_max_right _ _
        nlinarith
      calc crossMass G w S D ≤ (4 * (r : ℝ) ^ 2) * x' * s := hmid
        _ = (4 * (r : ℝ) ^ 2) * (x' * s) := by ring
        _ ≤ (4 * (r : ℝ) ^ 2) * gx x s :=
            mul_le_mul_of_nonneg_left hx's_le (by positivity)

private lemma card_bool_pair_filter {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    4 * (Finset.univ.filter (fun c : V → Bool => c u = true ∧ c v = false)).card =
      Fintype.card (V → Bool) := by
  let fiber (a b : Bool) : Finset (V → Bool) :=
    Finset.univ.filter (fun c : V → Bool => c u = a ∧ c v = b)
  have hcard_eq : ∀ a b : Bool, (fiber a b).card = (fiber true false).card := by
    intro a b
    refine Finset.card_bij (fun c _ => Function.update (Function.update c u true) v false)
      ?_ ?_ ?_
    · intro c _
      simp [fiber, Function.update_of_ne huv]
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      funext z
      by_cases hzu : z = u
      · subst hzu; rw [h1.1, h2.1]
      · by_cases hzv : z = v
        · subst hzv; rw [h1.2, h2.2]
        · have hz := congrFun heq z
          simpa [Function.update_of_ne hzu, Function.update_of_ne hzv] using hz
    · intro c hc
      refine ⟨Function.update (Function.update c u a) v b, ?_, ?_⟩
      · simp [fiber, Function.update_of_ne huv]
      · have hc' := (Finset.mem_filter.mp hc).2
        funext z
        by_cases hzv : z = v
        · subst hzv; simp [hc'.2]
        · by_cases hzu : z = u
          · subst hzu; simp [Function.update_of_ne huv, hc'.1]
          · simp [Function.update_of_ne hzv, Function.update_of_ne hzu]
  have hpart : (Finset.univ : Finset (V → Bool)) =
      (fiber true false ∪ fiber true true) ∪ (fiber false false ∪ fiber false true) := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, fiber, true_iff]
    cases c u <;> cases c v <;> simp
  have hd1 : Disjoint (fiber true false) (fiber true true) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have a := (Finset.mem_filter.mp h1).2.2
    have b := (Finset.mem_filter.mp h2).2.2
    rw [a] at b; exact Bool.false_ne_true b
  have hd2 : Disjoint (fiber false false) (fiber false true) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have a := (Finset.mem_filter.mp h1).2.2
    have b := (Finset.mem_filter.mp h2).2.2
    rw [a] at b; exact Bool.false_ne_true b
  have hd3 : Disjoint (fiber true false ∪ fiber true true) (fiber false false ∪ fiber false true) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have hu1 : c u = true := by
      rcases Finset.mem_union.mp h1 with h | h <;> exact (Finset.mem_filter.mp h).2.1
    have hu2 : c u = false := by
      rcases Finset.mem_union.mp h2 with h | h <;> exact (Finset.mem_filter.mp h).2.1
    rw [hu1] at hu2; exact Bool.false_ne_true hu2.symm
  have htot : Fintype.card (V → Bool) =
      (fiber true false).card + (fiber true true).card +
      (fiber false false).card + (fiber false true).card := by
    rw [← Finset.card_univ, hpart, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
    omega
  change 4 * (fiber true false).card = Fintype.card (V → Bool)
  rw [htot, hcard_eq true true, hcard_eq false false, hcard_eq false true]
  omega

theorem crossMassBound_of_isMaxPotF {r : ℕ} (hr : 2 ≤ r)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree r)
    {w : V → ℝ} (hw : IsMaxPotF G w) :
    CrossMassBound G w (16 * (r : ℝ) ^ 2) := by
  intro x hx S D hS hD
  have hw_nn : ∀ v : V, 0 ≤ w v := hw.1
  let S' (c : V → Bool) : Finset V := S.filter (fun v => c v = true)
  let D' (c : V → Bool) : Finset V := D.filter (fun v => c v = false)
  have hstep : ∀ c : V → Bool,
      crossMass G w (S' c) (D' c) ≤ (4 * (r : ℝ) ^ 2) * gx x (wSum w S) := by
    intro c
    have hdisj : Disjoint (S' c) (D' c) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have a := (Finset.mem_filter.mp hv1).2
      have b := (Finset.mem_filter.mp hv2).2
      rw [a] at b; exact Bool.false_ne_true b.symm
    have hS'le : wSum w (S' c) ≤ wSum w S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => hw_nn v
    have hD'le : wSum w (D' c) ≤ wSum w D :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => hw_nn v
    have hS'nn : 0 ≤ wSum w (S' c) := Finset.sum_nonneg fun v _ => hw_nn v
    calc crossMass G w (S' c) (D' c)
        ≤ (4 * (r : ℝ) ^ 2) * gx x (wSum w (S' c)) :=
          crossMass_disjoint hr G hcf hw hx hdisj (hS'le.trans hS) (hD'le.trans hD)
      _ ≤ (4 * (r : ℝ) ^ 2) * gx x (wSum w S) :=
          mul_le_mul_of_nonneg_left (gx_mono hx hS'nn hS'le) (by positivity)
  have hsum_le :
      ∑ c : V → Bool, crossMass G w (S' c) (D' c) ≤
      (Fintype.card (V → Bool) : ℝ) * ((4 * (r : ℝ) ^ 2) * gx x (wSum w S)) := by
    calc ∑ c : V → Bool, crossMass G w (S' c) (D' c)
        ≤ ∑ _c : V → Bool, ((4 * (r : ℝ) ^ 2) * gx x (wSum w S)) :=
          Finset.sum_le_sum fun c _ => hstep c
      _ = (Fintype.card (V → Bool) : ℝ) * ((4 * (r : ℝ) ^ 2) * gx x (wSum w S)) := by simp
  have hsum_eq :
      4 * ∑ c : V → Bool, crossMass G w (S' c) (D' c) =
      (Fintype.card (V → Bool) : ℝ) * crossMass G w S D := by
    unfold crossMass
    have hrewrite : ∀ c : V → Bool,
        ∑ u ∈ S' c, ∑ v ∈ D' c, (if G.Adj u v then w u * w v else 0) =
        ∑ u ∈ S, ∑ v ∈ D,
          if c u = true ∧ c v = false then (if G.Adj u v then w u * w v else 0) else 0 := by
      intro c
      simp only [S', D', Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : c u = true
      · simp only [hu, ↓reduceIte, true_and]
      · simp [hu]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := D)]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj u v
    · simp only [ite_eq_left hadj]
      have hcard : (∑ c : V → Bool, if c u = true ∧ c v = false then w u * w v else 0) =
          ((Finset.univ.filter (fun c : V → Bool => c u = true ∧ c v = false)).card : ℝ) *
          (w u * w v) := by
        rw [← Finset.sum_filter]
        simp
      rw [hcard]
      have h4 := card_bool_pair_filter (G.ne_of_adj hadj)
      have h4r : (4 : ℝ) *
          ((Finset.univ.filter (fun c : V → Bool => c u = true ∧ c v = false)).card : ℝ) =
          (Fintype.card (V → Bool) : ℝ) := by exact_mod_cast h4
      calc 4 * (((Finset.univ.filter (fun c : V → Bool => c u = true ∧ c v = false)).card : ℝ) *
              (w u * w v))
          = ((4 : ℝ) * ((Finset.univ.filter (fun c : V → Bool => c u = true ∧ c v = false)).card : ℝ)) *
              (w u * w v) := by ring
        _ = (Fintype.card (V → Bool) : ℝ) * (w u * w v) := by rw [h4r]
    · simp [hadj]
  have hcard_pos : (0 : ℝ) < (Fintype.card (V → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  have hmul :
      (Fintype.card (V → Bool) : ℝ) * crossMass G w S D ≤
      (Fintype.card (V → Bool) : ℝ) * ((16 * (r : ℝ) ^ 2) * gx x (wSum w S)) := by
    linarith
  exact le_of_mul_le_mul_left hmul hcard_pos

/-! ### Part 6: Lemma 3.2 (Preservation under Directed-Edge-Injective Homomorphisms) -/

private lemma wSum_image_le {V V' : Type*} [DecidableEq V]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (π : V' → V) (A : Finset V') :
    wSum w (A.image π) ≤ wSum (fun a => w (π a)) A := by
  unfold wSum
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := A.image π)
    (fun a ha => Finset.mem_image_of_mem π ha)]
  refine Finset.sum_le_sum fun v hv => ?_
  obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.single_le_sum (fun b _ => hw (π b)) (Finset.mem_filter.mpr ⟨haA, rfl⟩)

theorem crossMass_le_of_dirEdgeInj {V V' : Type*} [DecidableEq V] [DecidableEq V']
    (G : SimpleGraph V) (H : SimpleGraph V') [DecidableRel G.Adj] [DecidableRel H.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (π : V' → V)
    (hmap : ∀ a b, H.Adj a b → G.Adj (π a) (π b))
    (hinj : ∀ a₁ b₁ a₂ b₂, H.Adj a₁ b₁ → H.Adj a₂ b₂ →
      π a₁ = π a₂ → π b₁ = π b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (A B : Finset V') :
    crossMass H (fun a => w (π a)) A B ≤ crossMass G w (A.image π) (B.image π) := by
  unfold crossMass
  have hLHS : (∑ a ∈ A, ∑ b ∈ B, if H.Adj a b then w (π a) * w (π b) else 0) =
      ∑ p ∈ (A ×ˢ B).filter (fun p => H.Adj p.1 p.2), w (π p.1) * w (π p.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
  have hRHS : (∑ u ∈ A.image π, ∑ v ∈ B.image π, if G.Adj u v then w u * w v else 0) =
      ∑ q ∈ ((A.image π) ×ˢ (B.image π)).filter (fun q => G.Adj q.1 q.2), w q.1 * w q.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hLHS, hRHS]
  let f : V' × V' → V × V := fun p => (π p.1, π p.2)
  have hf_inj : Set.InjOn f (((A ×ˢ B).filter (fun p => H.Adj p.1 p.2)) : Set (V' × V')) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hadj₁ := (Finset.mem_filter.mp hp₁).2
    have hadj₂ := (Finset.mem_filter.mp hp₂).2
    have hpair := Prod.mk.inj heq
    have := hinj p₁.1 p₁.2 p₂.1 p₂.2 hadj₁ hadj₂ hpair.1 hpair.2
    exact Prod.ext this.1 this.2
  have hf_sub : ((A ×ˢ B).filter (fun p => H.Adj p.1 p.2)).image f ⊆
      ((A.image π) ×ˢ (B.image π)).filter (fun q => G.Adj q.1 q.2) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpAB, hadj⟩
    rcases Finset.mem_product.mp hpAB with ⟨ha, hb⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem π ha, Finset.mem_image_of_mem π hb⟩,
        hmap p.1 p.2 hadj⟩
  calc ∑ p ∈ (A ×ˢ B).filter (fun p => H.Adj p.1 p.2), w (π p.1) * w (π p.2)
      = ∑ q ∈ ((A ×ˢ B).filter (fun p => H.Adj p.1 p.2)).image f, w q.1 * w q.2 := by
        rw [Finset.sum_image hf_inj]
    _ ≤ ∑ q ∈ ((A.image π) ×ˢ (B.image π)).filter (fun q => G.Adj q.1 q.2), w q.1 * w q.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun q _ _ => mul_nonneg (hw q.1) (hw q.2)

theorem crossMassBound_of_dirEdgeInj {V V' : Type*} [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V']
    (G : SimpleGraph V) (H : SimpleGraph V') [DecidableRel G.Adj] [DecidableRel H.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (π : V' → V)
    (hmap : ∀ a b, H.Adj a b → G.Adj (π a) (π b))
    (hinj : ∀ a₁ b₁ a₂ b₂, H.Adj a₁ b₁ → H.Adj a₂ b₂ →
      π a₁ = π a₂ → π b₁ = π b₂ → a₁ = a₂ ∧ b₁ = b₂)
    {C : ℝ} (hCB : CrossMassBound G w C) :
    CrossMassBound H (fun a => w (π a)) C := by
  intro x hx A B hA hB
  let w' : V' → ℝ := fun a => w (π a)
  have hw'_nn : ∀ a : V', 0 ≤ w' a := fun a => hw (π a)
  have hA0_le : wSum w (A.image π) ≤ wSum w' A := wSum_image_le w hw π A
  have hB0_le : wSum w (B.image π) ≤ wSum w' B := wSum_image_le w hw π B
  have hA0_nn : 0 ≤ wSum w (A.image π) := Finset.sum_nonneg fun v _ => hw v
  have hA_nn : 0 ≤ wSum w' A := Finset.sum_nonneg fun a _ => hw'_nn a
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · have hzero : ∀ a ∈ A, w' a = 0 := fun a ha => by
      have hle : w' a ≤ wSum w' A := Finset.single_le_sum (fun b _ => hw'_nn b) ha
      linarith [hw'_nn a]
    have hcm0 : crossMass H w' A B = 0 := by
      unfold crossMass
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_
      simp [hzero a ha]
    rw [hcm0, ← hA0]
    simp [gx]
  · have hA0_pos : 0 < wSum w (A.image π) := by
      have hex : ∃ a ∈ A, 0 < w (π a) := by
        by_contra hall
        push Not at hall
        have : wSum w' A ≤ 0 := Finset.sum_nonpos fun a ha => hall a ha
        linarith
      obtain ⟨a, haA, hwa⟩ := hex
      have hle : w (π a) ≤ wSum w (A.image π) :=
        Finset.single_le_sum (fun v _ => hw v) (Finset.mem_image_of_mem π haA)
      linarith
    have hC_nn : 0 ≤ C := by
      have h0 : crossMass G w (A.image π) ∅ ≤ C * gx x (wSum w (A.image π)) :=
        hCB x hx (A.image π) ∅ (hA0_le.trans hA) (by simp [wSum, (Real.exp_pos x).le])
      have hcm0 : crossMass G w (A.image π) ∅ = 0 := by simp [crossMass]
      have hgx_pos : 0 < gx x (wSum w (A.image π)) := by
        unfold gx
        rw [ite_eq_right (not_le.mpr hA0_pos)]
        exact mul_pos hA0_pos (by linarith [le_max_left (0 : ℝ) (Real.log (1 / wSum w (A.image π)))])
      rw [hcm0] at h0
      exact nonneg_of_mul_nonneg_left h0 hgx_pos
    calc crossMass H w' A B
        ≤ crossMass G w (A.image π) (B.image π) :=
          crossMass_le_of_dirEdgeInj G H w hw π hmap hinj A B
      _ ≤ C * gx x (wSum w (A.image π)) :=
          hCB x hx (A.image π) (B.image π) (hA0_le.trans hA) (hB0_le.trans hB)
      _ ≤ C * gx x (wSum w' A) :=
          mul_le_mul_of_nonneg_left (gx_mono hx hA0_nn hA0_le) hC_nn

theorem edgeMass_le_of_dirEdgeInj {V V' : Type*} [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V']
    (G : SimpleGraph V) (H : SimpleGraph V') [DecidableRel G.Adj] [DecidableRel H.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (π : V' → V)
    (hmap : ∀ a b, H.Adj a b → G.Adj (π a) (π b))
    (hinj : ∀ a₁ b₁ a₂ b₂, H.Adj a₁ b₁ → H.Adj a₂ b₂ →
      π a₁ = π a₂ → π b₁ = π b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    edgeMass H (fun a => w (π a)) ≤ edgeMass G w := by
  have h1 := crossMass_le_of_dirEdgeInj G H w hw π hmap hinj Finset.univ Finset.univ
  have h2 : crossMass G w (Finset.univ.image π) (Finset.univ.image π) ≤
      crossMass G w Finset.univ Finset.univ := by
    unfold crossMass
    calc ∑ u ∈ Finset.univ.image π, ∑ v ∈ Finset.univ.image π, (if G.Adj u v then w u * w v else 0)
        ≤ ∑ u ∈ Finset.univ.image π, ∑ v : V, (if G.Adj u v then w u * w v else 0) :=
          Finset.sum_le_sum fun u _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => by
              split_ifs
              · exact mul_nonneg (hw u) (hw v)
              · exact le_rfl
      _ ≤ ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ =>
            Finset.sum_nonneg fun v _ => by
              split_ifs
              · exact mul_nonneg (hw u) (hw v)
              · exact le_rfl
  unfold edgeMass
  have hH : (∑ a : V', ∑ b : V', if H.Adj a b then w (π a) * w (π b) else 0) =
      crossMass H (fun a => w (π a)) Finset.univ Finset.univ := rfl
  have hG : (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0) =
      crossMass G w Finset.univ Finset.univ := rfl
  rw [hH, hG]
  linarith

theorem triMass_le_of_dirEdgeInj {V V' : Type*} [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V']
    (G : SimpleGraph V) (H : SimpleGraph V') [DecidableRel G.Adj] [DecidableRel H.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (π : V' → V)
    (hmap : ∀ a b, H.Adj a b → G.Adj (π a) (π b))
    (hinj : ∀ a₁ b₁ a₂ b₂, H.Adj a₁ b₁ → H.Adj a₂ b₂ →
      π a₁ = π a₂ → π b₁ = π b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    triMass H (fun a => w (π a)) ≤ triMass G w := by
  unfold triMass
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let TH : Finset (V' × V' × V') :=
    Finset.univ.filter (fun t => H.Adj t.1 t.2.1 ∧ H.Adj t.2.1 t.2.2 ∧ H.Adj t.1 t.2.2)
  let TG : Finset (V × V × V) :=
    Finset.univ.filter (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2)
  have hLHS :
      (∑ a : V', ∑ b : V', ∑ c : V',
        if H.Adj a b ∧ H.Adj b c ∧ H.Adj a c then w (π a) * w (π b) * w (π c) else 0) =
      ∑ t ∈ TH, w (π t.1) * w (π t.2.1) * w (π t.2.2) := by
    simp only [TH, Finset.sum_filter, Fintype.sum_prod_type]
  have hRHS :
      (∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) =
      ∑ t ∈ TG, w t.1 * w t.2.1 * w t.2.2 := by
    simp only [TG, Finset.sum_filter, Fintype.sum_prod_type]
  rw [hLHS, hRHS]
  let f : V' × V' × V' → V × V × V := fun t => (π t.1, π t.2.1, π t.2.2)
  have hf_inj : Set.InjOn f (TH : Set (V' × V' × V')) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h₁ := (Finset.mem_filter.mp ht₁).2
    have h₂ := (Finset.mem_filter.mp ht₂).2
    have hp1 : π t₁.1 = π t₂.1 := congrArg Prod.fst heq
    have hp2 : π t₁.2.1 = π t₂.2.1 := congrArg (fun x => x.2.1) heq
    have hp3 : π t₁.2.2 = π t₂.2.2 := congrArg (fun x => x.2.2) heq
    have hab := hinj t₁.1 t₁.2.1 t₂.1 t₂.2.1 h₁.1 h₂.1 hp1 hp2
    have hbc := hinj t₁.2.1 t₁.2.2 t₂.2.1 t₂.2.2 h₁.2.1 h₂.2.1 hp2 hp3
    exact Prod.ext hab.1 (Prod.ext hab.2 hbc.2)
  have hf_sub : TH.image f ⊆ TG := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
    have h := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap _ _ h.1, hmap _ _ h.2.1, hmap _ _ h.2.2⟩
  calc ∑ t ∈ TH, w (π t.1) * w (π t.2.1) * w (π t.2.2)
      = ∑ q ∈ TH.image f, w q.1 * w q.2.1 * w q.2.2 := by rw [Finset.sum_image hf_inj]
    _ ≤ ∑ q ∈ TG, w q.1 * w q.2.1 * w q.2.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun q _ _ =>
          mul_nonneg (mul_nonneg (hw q.1) (hw q.2.1)) (hw q.2.2)

theorem nbhdWeight_le_of_dirEdgeInj {V V' : Type*} [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V']
    (G : SimpleGraph V) (H : SimpleGraph V') [DecidableRel G.Adj] [DecidableRel H.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (π : V' → V)
    (hmap : ∀ a b, H.Adj a b → G.Adj (π a) (π b))
    (hinj : ∀ a₁ b₁ a₂ b₂, H.Adj a₁ b₁ → H.Adj a₂ b₂ →
      π a₁ = π a₂ → π b₁ = π b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (a : V') :
    nbhdWeight H (fun x => w (π x)) a ≤ nbhdWeight G w (π a) := by
  unfold nbhdWeight
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hf_inj : Set.InjOn π ((Finset.univ.filter (fun b => H.Adj a b)) : Set V') := by
    intro b₁ hb₁ b₂ hb₂ heq
    exact (hinj a b₁ a b₂ (Finset.mem_filter.mp hb₁).2 (Finset.mem_filter.mp hb₂).2 rfl heq).2
  have hf_sub : (Finset.univ.filter (fun b => H.Adj a b)).image π ⊆
      Finset.univ.filter (fun v => G.Adj (π a) v) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap a b (Finset.mem_filter.mp hb).2⟩
  calc ∑ b ∈ Finset.univ.filter (fun b => H.Adj a b), w (π b)
      = ∑ v ∈ (Finset.univ.filter (fun b => H.Adj a b)).image π, w v := by
        rw [Finset.sum_image hf_inj]
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v => G.Adj (π a) v), w v :=
        Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun v _ _ => hw v

/-! ### Part 7: Lemma 3.3 (Triangle Mass Identities and Peeling) -/

theorem sum_edge_commonWeight_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      (if G.Adj u v then w u * w v * commonWeight G w u v else 0) =
    3 * triMass G w := by
  unfold commonWeight triMass
  have hsum :
      ∑ u : V, ∑ v : V,
        (if G.Adj u v then w u * w v * (∑ z : V, if G.Adj u z ∧ G.Adj v z then w z else 0) else 0) =
      ∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0 := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : G.Adj u v
    · simp only [ite_eq_left huv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases huz : G.Adj u z <;> by_cases hvz : G.Adj v z <;> simp [huv, huz, hvz]
    · simp [huv]
  rw [hsum]
  ring

theorem sum_nbhdTriSum_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    ∑ u : V, w u * nbhdTriSum G w u = 6 * triMass G w := by
  have h1 : ∑ u : V, w u * nbhdTriSum G w u =
      ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v * commonWeight G w u v else 0) := by
    unfold nbhdTriSum
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have h2 := sum_edge_commonWeight_eq G w
  linarith

theorem triMass_le_of_nbhdWeight_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    {L : ℝ} (hL : ∀ u : V, nbhdWeight G w u ≤ L) :
    triMass G w ≤ (L / 3) * edgeMass G w := by
  have hcomm_le : ∀ u v : V, commonWeight G w u v ≤ L := fun u v => by
    have h1 : commonWeight G w u v ≤ nbhdWeight G w u := by
      unfold commonWeight nbhdWeight
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases huz : G.Adj u z <;> by_cases hvz : G.Adj v z <;> simp [huz, hvz, hw z]
    exact h1.trans (hL u)
  have h3 : 3 * triMass G w ≤ L * edgeMass G w := by
    rw [← sum_edge_commonWeight_eq G w]
    unfold edgeMass
    have hsum :
        ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v * commonWeight G w u v else 0) ≤
        L * ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v else 0) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      split_ifs
      · calc w u * w v * commonWeight G w u v
            ≤ w u * w v * L := mul_le_mul_of_nonneg_left (hcomm_le u v) (mul_nonneg (hw u) (hw v))
          _ = L * (w u * w v) := by ring
      · simp
    linarith
  linarith

private def deleteEdge {V : Type*} (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬(u = a ∧ v = b) ∧ ¬(u = b ∧ v = a)
  symm := ⟨fun _ _ ⟨h, h1, h2⟩ => ⟨h.symm, fun ⟨hu, hv⟩ => h2 ⟨hv, hu⟩, fun ⟨hu, hv⟩ => h1 ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun v ⟨h, _, _⟩ => G.loopless.irrefl v h⟩

private instance deleteEdge_decidableRel {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    DecidableRel (deleteEdge G a b).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ ¬(u = a ∧ v = b) ∧ ¬(u = b ∧ v = a)))

private lemma edgeMass_deleteEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {a b : V} (hab : G.Adj a b) :
    edgeMass G w - edgeMass (deleteEdge G a b) w = w a * w b := by
  unfold edgeMass
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hsum :
      ∑ u : V, ((∑ v : V, if G.Adj u v then w u * w v else 0) -
        (∑ v : V, if (deleteEdge G a b).Adj u v then w u * w v else 0)) =
      2 * (w a * w b) := by
    have hpt : ∀ u v : V,
        (if G.Adj u v then w u * w v else 0) -
        (if (deleteEdge G a b).Adj u v then w u * w v else 0) =
        (if u = a ∧ v = b then w a * w b else 0) +
        (if u = b ∧ v = a then w a * w b else 0) := by
      intro u v
      by_cases h1 : u = a ∧ v = b
      · rcases h1 with ⟨rfl, rfl⟩
        have hba : ¬(u = v ∧ v = u) := fun h => hab_ne h.1
        simp [deleteEdge, hab, hba]
      · by_cases h2 : u = b ∧ v = a
        · rcases h2 with ⟨rfl, rfl⟩
          simp [deleteEdge, hab.symm, hab_ne, hab_ne.symm, mul_comm]
        · have heq : (deleteEdge G a b).Adj u v ↔ G.Adj u v :=
            ⟨fun h => h.1, fun h => ⟨h, h1, h2⟩⟩
          simp [heq, h1, h2]
    have hrew : ∀ u : V,
        (∑ v : V, if G.Adj u v then w u * w v else 0) -
        (∑ v : V, if (deleteEdge G a b).Adj u v then w u * w v else 0) =
        (if u = a then w a * w b else 0) + (if u = b then w a * w b else 0) := by
      intro u
      rw [← Finset.sum_sub_distrib]
      simp_rw [hpt u]
      rw [Finset.sum_add_distrib]
      congr 1
      · by_cases hua : u = a <;> simp [hua]
      · by_cases hub : u = b <;> simp [hub]
    simp_rw [hrew]
    rw [Finset.sum_add_distrib]
    simp
    ring
  rw [hsum]
  ring

private lemma triMass_deleteEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {a b : V} (hab : G.Adj a b) :
    triMass G w - triMass (deleteEdge G a b) w = w a * w b * commonWeight G w a b := by
  unfold triMass commonWeight
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hba : G.Adj b a := hab.symm
  have hpt : ∀ u v z : V,
      (if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
      (if (deleteEdge G a b).Adj u v ∧ (deleteEdge G a b).Adj v z ∧ (deleteEdge G a b).Adj u z
        then w u * w v * w z else 0) =
      (if u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) +
      (if u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) +
      (if v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) +
      (if v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) +
      (if u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) +
      (if u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) := by
    intro u v z
    by_cases htri : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
    · rcases htri with ⟨huv, hvz, huz⟩
      by_cases h1 : u = a ∧ v = b
      · rcases h1 with ⟨rfl, rfl⟩
        simp [deleteEdge, huv, hvz, huz, hab_ne, hab_ne.symm]
      · by_cases h2 : u = b ∧ v = a
        · rcases h2 with ⟨rfl, rfl⟩
          have hlhs :
              (if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
              (if (deleteEdge G v u).Adj u v ∧ (deleteEdge G v u).Adj v z ∧
                (deleteEdge G v u).Adj u z then w u * w v * w z else 0) =
              w u * w v * w z := by
            simp [deleteEdge, huv, hvz, huz]
          have hrhs :
              (if u = v ∧ v = u ∧ G.Adj v z ∧ G.Adj u z then w v * w u * w z else 0) +
              (if u = u ∧ v = v ∧ G.Adj v z ∧ G.Adj u z then w v * w u * w z else 0) +
              (if v = v ∧ z = u ∧ G.Adj v u ∧ G.Adj u u then w v * w u * w u else 0) +
              (if v = u ∧ z = v ∧ G.Adj v u ∧ G.Adj u u then w v * w u * w u else 0) +
              (if u = v ∧ z = u ∧ G.Adj v v ∧ G.Adj u v then w v * w u * w v else 0) +
              (if u = u ∧ z = v ∧ G.Adj v v ∧ G.Adj u v then w v * w u * w v else 0) =
              w v * w u * w z := by
            simp [huv, hvz, huz, hab_ne, hab_ne.symm]
          rw [hlhs, hrhs]; ring
        · by_cases h3 : v = a ∧ z = b
          · rcases h3 with ⟨rfl, rfl⟩
            simp [deleteEdge, huv, hvz, huz, huv.symm, huz.symm, hab_ne, hab_ne.symm]
            ring
          · by_cases h4 : v = b ∧ z = a
            · rcases h4 with ⟨rfl, rfl⟩
              simp [deleteEdge, huv, hvz, huz, huv.symm, huz.symm, hab_ne, hab_ne.symm]
              ring
            · by_cases h5 : u = a ∧ z = b
              · rcases h5 with ⟨rfl, rfl⟩
                simp [deleteEdge, huv, hvz, huz, hvz.symm, hab_ne, hab_ne.symm]
                ring
              · by_cases h6 : u = b ∧ z = a
                · rcases h6 with ⟨rfl, rfl⟩
                  simp [deleteEdge, huv, hvz, huz, hvz.symm, hab_ne, hab_ne.symm]
                  ring
                · have htri' : (deleteEdge G a b).Adj u v ∧ (deleteEdge G a b).Adj v z ∧
                      (deleteEdge G a b).Adj u z :=
                    ⟨⟨huv, h1, h2⟩, ⟨hvz, h3, h4⟩, ⟨huz, h5, h6⟩⟩
                  have hn1 : ¬(u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z) := fun h => h1 ⟨h.1, h.2.1⟩
                  have hn2 : ¬(u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z) := fun h => h2 ⟨h.1, h.2.1⟩
                  have hn3 : ¬(v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u) := fun h => h3 ⟨h.1, h.2.1⟩
                  have hn4 : ¬(v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u) := fun h => h4 ⟨h.1, h.2.1⟩
                  have hn5 : ¬(u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v) := fun h => h5 ⟨h.1, h.2.1⟩
                  have hn6 : ¬(u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v) := fun h => h6 ⟨h.1, h.2.1⟩
                  simp [huv, hvz, huz, htri', hn1, hn2, hn3, hn4, hn5, hn6]
    · have hnot' : ¬((deleteEdge G a b).Adj u v ∧ (deleteEdge G a b).Adj v z ∧
          (deleteEdge G a b).Adj u z) :=
        fun ⟨h1, h2, h3⟩ => htri ⟨h1.1, h2.1, h3.1⟩
      have hnone :
          ¬(u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z) ∧
          ¬(u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z) ∧
          ¬(v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u) ∧
          ¬(v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u) ∧
          ¬(u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v) ∧
          ¬(u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro ⟨rfl, rfl, haz, hbz⟩; exact htri ⟨hab, hbz, haz⟩
        · rintro ⟨rfl, rfl, haz, hbz⟩; exact htri ⟨hba, haz, hbz⟩
        · rintro ⟨rfl, rfl, hau, hbu⟩; exact htri ⟨hau.symm, hab, hbu.symm⟩
        · rintro ⟨rfl, rfl, hau, hbu⟩; exact htri ⟨hbu.symm, hba, hau.symm⟩
        · rintro ⟨rfl, rfl, hav, hbv⟩; exact htri ⟨hav, hbv.symm, hab⟩
        · rintro ⟨rfl, rfl, hav, hbv⟩; exact htri ⟨hbv, hav.symm, hba⟩
      simp [htri, hnot', hnone.1, hnone.2.1, hnone.2.2.1, hnone.2.2.2.1,
        hnone.2.2.2.2.1, hnone.2.2.2.2.2]
  have hsum :
      ∑ u : V, ((∑ v : V, ∑ z : V, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
        (∑ v : V, ∑ z : V, if (deleteEdge G a b).Adj u v ∧ (deleteEdge G a b).Adj v z ∧
          (deleteEdge G a b).Adj u z then w u * w v * w z else 0)) =
      6 * (w a * w b * ∑ z : V, if G.Adj a z ∧ G.Adj b z then w z else 0) := by
    have hinner : ∀ u : V,
        (∑ v : V, ∑ z : V, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
        (∑ v : V, ∑ z : V, if (deleteEdge G a b).Adj u v ∧ (deleteEdge G a b).Adj v z ∧
          (deleteEdge G a b).Adj u z then w u * w v * w z else 0) =
        ∑ v : V, ∑ z : V,
          ((if u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) +
           (if u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) +
           (if v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) +
           (if v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) +
           (if u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) +
           (if u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0)) := by
      intro u
      simp_rw [← Finset.sum_sub_distrib, hpt u]
    simp_rw [hinner, Finset.sum_add_distrib]
    set S := ∑ z : V, if G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0
    have hS : S = w a * w b * ∑ z : V, if G.Adj a z ∧ G.Adj b z then w z else 0 := by
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    have t1 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) = S := by
      have h1 : ∀ u : V, (∑ v : V, ∑ z : V,
          if u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) =
          if u = a then S else 0 := by
        intro u; by_cases hua : u = a
        · subst hua
          simp only [↓reduceIte, true_and]
          have h2 : ∀ v : V, (∑ z : V,
              if v = b ∧ G.Adj u z ∧ G.Adj b z then w u * w b * w z else 0) =
              if v = b then S else 0 := fun v => by by_cases hvb : v = b <;> simp [hvb, S]
          simp_rw [h2]; simp
        · simp [hua]
      simp_rw [h1]; simp
    have t2 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) = S := by
      have h1 : ∀ u : V, (∑ v : V, ∑ z : V,
          if u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) =
          if u = b then S else 0 := by
        intro u; by_cases hub : u = b
        · subst hub
          simp only [↓reduceIte, true_and]
          have h2 : ∀ v : V, (∑ z : V,
              if v = a ∧ G.Adj a z ∧ G.Adj u z then w a * w u * w z else 0) =
              if v = a then S else 0 := fun v => by by_cases hva : v = a <;> simp [hva, S]
          simp_rw [h2]; simp
        · simp [hub]
      simp_rw [h1]; simp
    have t3 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) = S := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : ∀ v : V, (∑ z : V,
          if v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) =
          if v = a then (if G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) else 0 := by
        intro v; by_cases hva : v = a
        · subst hva
          simp only [↓reduceIte, true_and]
          have h2 : ∀ z : V,
              (if z = b ∧ G.Adj v u ∧ G.Adj b u then w v * w b * w u else 0) =
              if z = b then (if G.Adj v u ∧ G.Adj b u then w v * w b * w u else 0) else 0 :=
            fun z => by by_cases hzb : z = b <;> simp [hzb]
          simp_rw [h2]; simp
        · simp [hva]
      simp_rw [h1]; simp
    have t4 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) = S := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : ∀ v : V, (∑ z : V,
          if v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) =
          if v = b then (if G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) else 0 := by
        intro v; by_cases hvb : v = b
        · subst hvb
          simp only [↓reduceIte, true_and]
          have h2 : ∀ z : V,
              (if z = a ∧ G.Adj a u ∧ G.Adj v u then w a * w v * w u else 0) =
              if z = a then (if G.Adj a u ∧ G.Adj v u then w a * w v * w u else 0) else 0 :=
            fun z => by by_cases hza : z = a <;> simp [hza]
          simp_rw [h2]; simp
        · simp [hvb]
      simp_rw [h1]; simp
    have t5 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) = S := by
      have h1 : ∀ u : V, (∑ v : V, ∑ z : V,
          if u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) =
          if u = a then S else 0 := by
        intro u; by_cases hua : u = a
        · subst hua
          simp only [↓reduceIte, true_and]
          refine Finset.sum_congr rfl fun v _ => ?_
          have h2 : ∀ z : V,
              (if z = b ∧ G.Adj u v ∧ G.Adj b v then w u * w b * w v else 0) =
              if z = b then (if G.Adj u v ∧ G.Adj b v then w u * w b * w v else 0) else 0 :=
            fun z => by by_cases hzb : z = b <;> simp [hzb]
          simp_rw [h2]; simp
        · simp [hua]
      simp_rw [h1]; simp
    have t6 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) = S := by
      have h1 : ∀ u : V, (∑ v : V, ∑ z : V,
          if u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) =
          if u = b then S else 0 := by
        intro u; by_cases hub : u = b
        · subst hub
          simp only [↓reduceIte, true_and]
          refine Finset.sum_congr rfl fun v _ => ?_
          have h2 : ∀ z : V,
              (if z = a ∧ G.Adj a v ∧ G.Adj u v then w a * w u * w v else 0) =
              if z = a then (if G.Adj a v ∧ G.Adj u v then w a * w u * w v else 0) else 0 :=
            fun z => by by_cases hza : z = a <;> simp [hza]
          simp_rw [h2]; simp
        · simp [hub]
      simp_rw [h1]; simp
    rw [t1, t2, t3, t4, t5, t6, hS]
    ring
  rw [hsum]
  ring

private lemma exists_peeled_aux {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (τ : ℝ) :
    ∀ (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card = n →
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
        G' ≤ G ∧
        (∀ u v, G'.Adj u v → τ ≤ commonWeight G' w u v) ∧
        triMass G w - τ * edgeMass G w ≤ triMass G' w - τ * edgeMass G' w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G instG hcard
    by_cases hex : ∃ a : V, ∃ b : V, G.Adj a b ∧ commonWeight G w a b < τ
    · obtain ⟨a, b, hab, hlt⟩ := hex
      let G₁ := deleteEdge G a b
      have hG₁_le : G₁ ≤ G := fun _ _ h => h.1
      have hsub : (Finset.univ.filter (fun p : V × V => G₁.Adj p.1 p.2)) ⊂
          (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩, ?_⟩
        intro heq
        have hmem : (a, b) ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
        rw [← heq] at hmem
        exact (Finset.mem_filter.mp hmem).2.2.1 ⟨rfl, rfl⟩
      have hcard_lt : (Finset.univ.filter (fun p : V × V => G₁.Adj p.1 p.2)).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hsub
      obtain ⟨G', instG', hle', hcomm', hinv'⟩ := ih _ hcard_lt G₁ rfl
      have hedge_step : edgeMass G w - edgeMass G₁ w = w a * w b := edgeMass_deleteEdge G w hab
      have htri_step : triMass G w - triMass G₁ w = w a * w b * commonWeight G w a b :=
        triMass_deleteEdge G w hab
      have hinv_step : triMass G w - τ * edgeMass G w ≤ triMass G₁ w - τ * edgeMass G₁ w := by
        have hwab : 0 ≤ w a * w b := mul_nonneg (hw a) (hw b)
        have hmul : w a * w b * commonWeight G w a b ≤ w a * w b * τ :=
          mul_le_mul_of_nonneg_left hlt.le hwab
        have hτe : τ * (edgeMass G w - edgeMass G₁ w) = w a * w b * τ := by rw [hedge_step]; ring
        linarith
      exact ⟨G', instG', hle'.trans hG₁_le, hcomm', hinv_step.trans hinv'⟩
    · push Not at hex
      exact ⟨G, instG, le_rfl, fun u v huv => hex u v huv, le_rfl⟩

theorem exists_peeled_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      G' ≤ G ∧
      (∀ u v, G'.Adj u v → τ ≤ commonWeight G' w u v) ∧
      triMass G w - τ * edgeMass G w ≤ triMass G' w ∧
      (∀ u, (∃ v, G'.Adj u v) →
        τ ≤ nbhdWeight G' w u ∧ τ * nbhdWeight G' w u ≤ nbhdTriSum G' w u) ∧
      (∀ C : ℝ, CrossMassBound G w C → CrossMassBound G' w C) := by
  obtain ⟨G', instG', hle, hcomm, hinv⟩ :=
    exists_peeled_aux w hw τ (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card G rfl
  refine ⟨G', instG', hle, hcomm, ?_, ?_, ?_⟩
  · have hem_nn : 0 ≤ edgeMass G' w := edgeMass_nonneg G' hw
    nlinarith
  · intro u ⟨v, huv⟩
    refine ⟨?_, ?_⟩
    · calc τ ≤ commonWeight G' w u v := hcomm u v huv
        _ ≤ nbhdWeight G' w u := by
            unfold commonWeight nbhdWeight
            refine Finset.sum_le_sum fun z _ => ?_
            by_cases huz : G'.Adj u z <;> by_cases hvz : G'.Adj v z <;> simp [huz, hvz, hw z]
    · unfold nbhdWeight nbhdTriSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v' _ => ?_
      by_cases huv' : G'.Adj u v'
      · simp only [ite_eq_left huv']
        calc τ * w v' = w v' * τ := by ring
          _ ≤ w v' * commonWeight G' w u v' :=
              mul_le_mul_of_nonneg_left (hcomm u v' huv') (hw v')
      · simp [huv']
  · intro C hCB
    exact crossMassBound_of_dirEdgeInj G G' w hw id (fun a b hab => hle hab)
      (fun _ _ _ _ _ _ h1 h2 => ⟨h1, h2⟩) hCB

end Erdos620.AEKS
