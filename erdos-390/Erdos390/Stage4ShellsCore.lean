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
# Stage 4.2 Shell-Decomposition Core Machinery

This self-contained module provides the six core algebraic and combinatorial primitives used by
`Erdos390Stage4Shells`:
1. Ordered strict-max tuple space `strictTuples` (`r ∈ {2, 3, 4, 5}`), shell marginals `marginal`,
   finishing marginals `finMarginal`, multiplicative perturbation `perturbedWeight`, and exact
   tuple Gram operator `tupleGram` / `tupleGramLinear`, plus `marginal_weighted_sum`.
2. Weighted `ℓ_∞` normalization `shellWeight` and positivity/sandwich bounds for perturbed weights.
3. Finite-dimensional preconditioned Neumann solvability `preconditioned_neumann_solve` via pure
   linear algebra (`LinearMap.surjective_of_injective`), with zero spectral theory.
4. Exact closed-form `2 × 2` symmetric-partner block inverse `block2x2` / `block2x2Inv` (and
   `LinearMap` wrappers on symmetric `U'`).
5. Restricted-`TV` shift telescoping (`sum_abs_shift_le_tv` and `sum_abs_shift_two_piece_le`).
6. Exact discrete box-convolution `boxConv` (via the `ℤ`-graded Hockey-Stick identity) and
   cardinal B-spline approximation `cardinalBSpline` with sharp `O(h^{r-2})` bounds for
   `r ∈ {2, 3, 4}`, plus exact uniform-bin piecewise-constant convolution reduction.
-/

@[expose] public section

open scoped Nat BigOperators
open Finset

namespace Erdos390Stage4ShellsCore

/-! ### Section 1: Strict-Max Ordered Tuple Space (`r ∈ {2, 3, 4, 5}`), Marginals, and Gram -/

/-- All ordered lists of length `m` whose elements lie in `U'`. -/
def listsOfLen (U' : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => U'.biUnion fun x => (listsOfLen U' m).image (x :: ·)

lemma mem_listsOfLen {U' : Finset ℕ} {m : ℕ} {l : List ℕ} :
    l ∈ listsOfLen U' m ↔ l.length = m ∧ ∀ s ∈ l, s ∈ U' := by
  induction m generalizing l with
  | zero =>
    simp only [listsOfLen, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, by simp⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ m ih =>
    simp only [listsOfLen, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, tl, htl, rfl⟩
      have ⟨hlen, hmem⟩ := ih.mp htl
      refine ⟨by simp [hlen], fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact hx
      · exact hmem s hs'
    · rintro ⟨hlen, hmem⟩
      cases l with
      | nil => simp at hlen
      | cons x tl =>
        refine ⟨x, hmem x (by simp), tl, ih.mpr ⟨by simpa using hlen, fun s hs =>
          hmem s (by simp [hs])⟩, rfl⟩

/-- Ordered strict-max tuples `(mid, fin)` of length `r = mid.length + 1 ∈ {2, 3, 4, 5}`,
with all entries in `U'`, `∀ s ∈ mid, s < fin`, `25 * T0 / 100 ≤ fin`, and `mid.sum + fin = T`. -/
def strictTuples (T0 T : ℕ) (U' : Finset ℕ) : Finset (List ℕ × ℕ) :=
  ((Finset.Icc 1 4).biUnion (listsOfLen U') ×ˢ U').filter fun t =>
    (∀ s ∈ t.1, s < t.2) ∧ 25 * T0 / 100 ≤ t.2 ∧ t.1.sum + t.2 = T

lemma mem_strictTuples {T0 T : ℕ} {U' : Finset ℕ} {t : List ℕ × ℕ} :
    t ∈ strictTuples T0 T U' ↔
      1 ≤ t.1.length ∧ t.1.length ≤ 4 ∧
      (∀ s ∈ t.1, s ∈ U' ∧ s < t.2) ∧
      t.2 ∈ U' ∧ 25 * T0 / 100 ≤ t.2 ∧ t.1.sum + t.2 = T := by
  unfold strictTuples
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_Icc,
    mem_listsOfLen]
  constructor
  · rintro ⟨⟨⟨m, ⟨hm1, hm4⟩, hlen, hmem⟩, hfin⟩, hlt, h25, hsum⟩
    subst hlen
    exact ⟨hm1, hm4, fun s hs => ⟨hmem s hs, hlt s hs⟩, hfin, h25, hsum⟩
  · rintro ⟨h1, h4, hmid, hfin, h25, hsum⟩
    exact ⟨⟨⟨t.1.length, ⟨h1, h4⟩, rfl, fun s hs => (hmid s hs).1⟩, hfin⟩,
      fun s hs => (hmid s hs).2, h25, hsum⟩

/-- Multiplicity of shell `k` in a tuple `(mid, fin)`. -/
def tupleCount (t : List ℕ × ℕ) (k : ℕ) : ℕ :=
  t.1.count k + if t.2 = k then 1 else 0

/-- Shell-`k` marginal of a tuple weight function `W` on `Ω`. -/
def marginal (Ω : Finset (List ℕ × ℕ)) (W : (List ℕ × ℕ) → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ Ω, ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * W t

/-- Finishing-shell marginal of `W` at shell `j`. -/
def finMarginal (Ω : Finset (List ℕ × ℕ)) (W : (List ℕ × ℕ) → ℝ) (j : ℕ) : ℝ :=
  ∑ t ∈ Ω.filter (fun t => t.2 = j), W t

/-- Multiplicative linear perturbation `W_v(t) = w₀(t) * (1 + (t.1.map v).sum + v t.2)`. -/
def perturbedWeight (w₀ : (List ℕ × ℕ) → ℝ) (v : ℕ → ℝ) (t : List ℕ × ℕ) : ℝ :=
  w₀ t * (1 + (t.1.map v).sum + v t.2)

/-- Exact tuple Gram operator `M_gram(v)(k)` satisfying
`marginal Ω (perturbedWeight w₀ v) k = marginal Ω w₀ k + tupleGram Ω w₀ v k`. -/
def tupleGram (Ω : Finset (List ℕ × ℕ)) (w₀ : (List ℕ × ℕ) → ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ Ω, ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * w₀ t *
    ((t.1.map v).sum + v t.2)

lemma marginal_perturbedWeight (Ω : Finset (List ℕ × ℕ)) (w₀ : (List ℕ × ℕ) → ℝ)
    (v : ℕ → ℝ) (k : ℕ) :
    marginal Ω (perturbedWeight w₀ v) k = marginal Ω w₀ k + tupleGram Ω w₀ v k := by
  unfold marginal perturbedWeight tupleGram
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

lemma list_map_sum_eq_sum_count {S : Finset ℕ} {l : List ℕ}
    (hl : ∀ x ∈ l, x ∈ S) (v : ℕ → ℝ) :
    (l.map v).sum = ∑ k ∈ S, (l.count k : ℝ) * v k := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha : a ∈ S := hl a (by simp)
    have htl : ∀ x ∈ tl, x ∈ S := fun x hx => hl x (by simp [hx])
    rw [List.map_cons, List.sum_cons, ih htl]
    have hcnt : ∀ k, ((a :: tl).count k : ℝ) * v k =
        (tl.count k : ℝ) * v k + (if k = a then v a else 0) := by
      intro k
      rw [List.count_cons]
      by_cases hka : k = a
      · subst hka; simp; ring
      · have hne : (a == k) = false := beq_false_of_ne (Ne.symm hka)
        simp [hne, hka]
    simp_rw [hcnt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' S a (fun _ => v a), ite_eq_left ha]
    ring

lemma tuple_eval_eq_sum_count {S : Finset ℕ} {t : List ℕ × ℕ}
    (hmid : ∀ s ∈ t.1, s ∈ S) (hfin : t.2 ∈ S) (v : ℕ → ℝ) :
    (t.1.map v).sum + v t.2 =
      ∑ k ∈ S, ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * v k := by
  rw [list_map_sum_eq_sum_count hmid v]
  have hrew : ∀ k, ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * v k =
      (t.1.count k : ℝ) * v k + (if t.2 = k then v k else 0) := by
    intro k; split_ifs <;> push_cast <;> ring
  simp_rw [hrew]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq S t.2 v, ite_eq_left hfin]

lemma tupleGram_eq_sum_matrix {Ω : Finset (List ℕ × ℕ)} {S : Finset ℕ}
    (hΩ : ∀ t ∈ Ω, (∀ s ∈ t.1, s ∈ S) ∧ t.2 ∈ S)
    (w₀ : (List ℕ × ℕ) → ℝ) (v : ℕ → ℝ) (k : ℕ) :
    tupleGram Ω w₀ v k =
      ∑ l ∈ S, (∑ t ∈ Ω, (tupleCount t k : ℝ) * (tupleCount t l : ℝ) * w₀ t) * v l := by
  unfold tupleGram tupleCount
  have h1 : ∀ t ∈ Ω, ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * w₀ t *
      ((t.1.map v).sum + v t.2) =
      ∑ l ∈ S, ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) *
        ((t.1.count l + if t.2 = l then 1 else 0 : ℕ) : ℝ) * w₀ t * v l := by
    intro t ht
    rw [tuple_eval_eq_sum_count (hΩ t ht).1 (hΩ t ht).2 v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]

/-- Extension of a vector on `U'` by zero outside `U'`. -/
def extendByZero (U' : Finset ℕ) (v : U' → ℝ) (k : ℕ) : ℝ :=
  if h : k ∈ U' then v ⟨k, h⟩ else 0

lemma extendByZero_add (U' : Finset ℕ) (v₁ v₂ : U' → ℝ) (k : ℕ) :
    extendByZero U' (v₁ + v₂) k = extendByZero U' v₁ k + extendByZero U' v₂ k := by
  unfold extendByZero
  split_ifs <;> simp

lemma extendByZero_smul (U' : Finset ℕ) (c : ℝ) (v : U' → ℝ) (k : ℕ) :
    extendByZero U' (c • v) k = c * extendByZero U' v k := by
  unfold extendByZero
  split_ifs <;> simp

private lemma list_map_sum_add (l : List ℕ) (f g : ℕ → ℝ) :
    (l.map (fun k => f k + g k)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]; ring

private lemma list_map_sum_mul_left (l : List ℕ) (c : ℝ) (f : ℕ → ℝ) :
    (l.map (fun k => c * f k)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]; ring

/-- `tupleGram` packaged as an `ℝ`-linear endomorphism on `U' → ℝ`. -/
def tupleGramLinear (Ω : Finset (List ℕ × ℕ)) (w₀ : (List ℕ × ℕ) → ℝ) (U' : Finset ℕ) :
    (U' → ℝ) →ₗ[ℝ] (U' → ℝ) where
  toFun v k := tupleGram Ω w₀ (extendByZero U' v) k.1
  map_add' v₁ v₂ := by
    ext ⟨k, hk⟩
    simp only [Pi.add_apply, tupleGram]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hmap : t.1.map (extendByZero U' (v₁ + v₂)) =
        t.1.map (fun s => extendByZero U' v₁ s + extendByZero U' v₂ s) :=
      List.map_congr_left fun s _ => extendByZero_add U' v₁ v₂ s
    rw [hmap, list_map_sum_add, extendByZero_add]
    ring
  map_smul' c v := by
    ext ⟨k, hk⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, tupleGram]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hmap : t.1.map (extendByZero U' (c • v)) =
        t.1.map (fun s => c * extendByZero U' v s) :=
      List.map_congr_left fun s _ => extendByZero_smul U' c v s
    rw [hmap, list_map_sum_mul_left, extendByZero_smul]
    ring

/-- Weighted conservation of shell mass: if every `t ∈ Ω` has entries in `S` and `t.1.sum + t.2 = T`,
then `∑ k ∈ S, k * marginal Ω W k = T * ∑ t ∈ Ω, W t`. -/
theorem marginal_weighted_sum {T : ℕ} {Ω : Finset (List ℕ × ℕ)} {S : Finset ℕ}
    (hΩ : ∀ t ∈ Ω, (∀ s ∈ t.1, s ∈ S) ∧ t.2 ∈ S ∧ t.1.sum + t.2 = T)
    (W : (List ℕ × ℕ) → ℝ) :
    ∑ k ∈ S, (k : ℝ) * marginal Ω W k = (T : ℝ) * ∑ t ∈ Ω, W t := by
  unfold marginal
  have h1 : ∑ k ∈ S, (k : ℝ) * ∑ t ∈ Ω, ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * W t =
      ∑ t ∈ Ω, (∑ k ∈ S, ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * (k : ℝ)) * W t := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ⟨hmid, hfin, hsum⟩ := hΩ t ht
  have heval := tuple_eval_eq_sum_count hmid hfin (fun k => (k : ℝ))
  have hlist_cast : ∀ l : List ℕ, (l.map (fun k : ℕ => (k : ℝ))).sum = (l.sum : ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
  rw [← heval, hlist_cast t.1]
  have hT : (t.1.sum : ℝ) + (t.2 : ℝ) = (T : ℝ) := by exact_mod_cast hsum
  rw [hT]

/-! ### Section 2: Weighted `ℓ_∞` Norm and Perturbed-Weight Positivity -/

/-- Positive shell weight `w_T(k) = 0.08 + 0.60 * (k / T)` tailored for `r ≤ 5` tuples. -/
noncomputable def shellWeight (T k : ℕ) : ℝ :=
  (8 / 100 : ℝ) + (60 / 100 : ℝ) * ((k : ℝ) / (T : ℝ))

lemma shellWeight_pos (T k : ℕ) : 0 < shellWeight T k := by
  unfold shellWeight
  have hnn : 0 ≤ (k : ℝ) / (T : ℝ) := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg T)
  linarith

private lemma list_map_shellWeight_sum (T : ℕ) (l : List ℕ) :
    (l.map (shellWeight T)).sum =
      (8 / 100 : ℝ) * (l.length : ℝ) + (60 / 100 : ℝ) * ((l.sum : ℝ) / (T : ℝ)) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, shellWeight]
    push_cast
    ring

lemma shellWeight_tuple_sum_le_one {T0 T : ℕ} {U' : Finset ℕ} {t : List ℕ × ℕ}
    (hT : 0 < T) (ht : t ∈ strictTuples T0 T U') :
    (t.1.map (shellWeight T)).sum + shellWeight T t.2 ≤ 1 := by
  have ⟨_, hlen4, _, _, _, hsum⟩ := mem_strictTuples.mp ht
  rw [list_map_shellWeight_sum, shellWeight]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsumR : (t.1.sum : ℝ) + (t.2 : ℝ) = (T : ℝ) := by exact_mod_cast hsum
  have hdiv : (t.1.sum : ℝ) / (T : ℝ) + (t.2 : ℝ) / (T : ℝ) = 1 := by
    rw [← add_div, hsumR, div_self hT_pos.ne']
  have hlenR : (t.1.length : ℝ) ≤ 4 := by exact_mod_cast hlen4
  nlinarith only [hdiv, hlenR]

private lemma abs_list_map_sum_le (l : List ℕ) (v g : ℕ → ℝ)
    (h : ∀ s ∈ l, |v s| ≤ g s) :
    |(l.map v).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have htl := ih (fun s hs => h s (by simp [hs]))
    exact le_trans (abs_add_le _ _) (add_le_add ha htl)

/-- Pointwise sandwich bounds on `perturbedWeight w₀ v t` whenever `|v k| ≤ η * shellWeight T k`. -/
theorem perturbed_weight_pos_and_le {T0 T : ℕ} {U' : Finset ℕ}
    {w₀ : (List ℕ × ℕ) → ℝ} {v : ℕ → ℝ} {η : ℝ}
    (hT : 0 < T) (hη0 : 0 ≤ η)
    (hv : ∀ k ∈ U', |v k| ≤ η * shellWeight T k)
    {t : List ℕ × ℕ} (ht : t ∈ strictTuples T0 T U') (hw₀ : 0 ≤ w₀ t) :
    (1 - η) * w₀ t ≤ perturbedWeight w₀ v t ∧
    perturbedWeight w₀ v t ≤ (1 + η) * w₀ t := by
  have ⟨_, _, hmid, hfin, _, _⟩ := mem_strictTuples.mp ht
  have habs_mid : |(t.1.map v).sum| ≤ η * (t.1.map (shellWeight T)).sum := by
    have h1 := abs_list_map_sum_le t.1 v (fun k => η * shellWeight T k)
      (fun s hs => hv s (hmid s hs).1)
    rwa [list_map_sum_mul_left] at h1
  have habs_fin : |v t.2| ≤ η * shellWeight T t.2 := hv t.2 hfin
  have hsum_le1 := shellWeight_tuple_sum_le_one hT ht
  have habs_tot : |(t.1.map v).sum + v t.2| ≤ η := by
    calc |(t.1.map v).sum + v t.2|
        ≤ |(t.1.map v).sum| + |v t.2| := abs_add_le _ _
      _ ≤ η * (t.1.map (shellWeight T)).sum + η * shellWeight T t.2 :=
          add_le_add habs_mid habs_fin
      _ = η * ((t.1.map (shellWeight T)).sum + shellWeight T t.2) := by ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hsum_le1 hη0
      _ = η := mul_one η
  have ⟨hlo, hhi⟩ := abs_le.mp habs_tot
  unfold perturbedWeight
  constructor <;> nlinarith only [hlo, hhi, hw₀]

/-- Finishing-shell marginal lower bound under bounded weighted perturbation. -/
theorem finMarginal_perturbedWeight_ge {T0 T : ℕ} {U' : Finset ℕ}
    {w₀ : (List ℕ × ℕ) → ℝ} {v : ℕ → ℝ} {η : ℝ}
    (hT : 0 < T) (hη0 : 0 ≤ η)
    (hv : ∀ k ∈ U', |v k| ≤ η * shellWeight T k)
    (hw₀ : ∀ t ∈ strictTuples T0 T U', 0 ≤ w₀ t) (j : ℕ) :
    (1 - η) * finMarginal (strictTuples T0 T U') w₀ j ≤
      finMarginal (strictTuples T0 T U') (perturbedWeight w₀ v) j := by
  unfold finMarginal
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  have ht_mem := (Finset.mem_filter.mp ht).1
  exact (perturbed_weight_pos_and_le hT hη0 hv ht_mem (hw₀ t ht_mem)).1

/-! ### Section 3: Finite-Dimensional Preconditioned Neumann Solvability -/

/-- Pure linear-algebra solvability and weighted `ℓ_∞` a priori bound for `M_op v = dR`
whenever `‖I - A₂ M_op‖_w ≤ θ₂ < 1` on a finite-dimensional coordinate space `ι → ℝ`. -/
theorem preconditioned_neumann_solve {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (M_op A₂ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (dR : ι → ℝ) {θ₂ v0₂ : ℝ} (_hθ0 : 0 ≤ θ₂) (hθ1 : θ₂ < 1) (_hv0 : 0 ≤ v0₂)
    (hcontract : ∀ (v : ι → ℝ) (C : ℝ), 0 ≤ C → (∀ i, |v i| ≤ C * w i) →
      ∀ i, |(v - A₂ (M_op v)) i| ≤ θ₂ * C * w i)
    (hrhs : ∀ i, |(A₂ dR) i| ≤ v0₂ * w i) :
    ∃ v : ι → ℝ, M_op v = dR ∧ ∀ i, |v i| ≤ (v0₂ / (1 - θ₂)) * w i := by
  by_cases hne : Nonempty ι
  · have huniv : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    let wnorm : (ι → ℝ) → ℝ := fun v => Finset.univ.sup' huniv (fun i => |v i| / w i)
    have hwnorm_nn : ∀ v, 0 ≤ wnorm v := by
      intro v
      rcases hne with ⟨i₀⟩
      exact le_trans (div_nonneg (abs_nonneg _) (hw i₀).le)
        (Finset.le_sup' (f := fun i => |v i| / w i) (Finset.mem_univ i₀))
    have hle_wnorm : ∀ v i, |v i| ≤ wnorm v * w i := by
      intro v i
      have h1 : |v i| / w i ≤ wnorm v :=
        Finset.le_sup' (f := fun j => |v j| / w j) (Finset.mem_univ i)
      exact (div_le_iff₀ (hw i)).mp h1
    have hwnorm_le : ∀ v B, (∀ i, |v i| ≤ B * w i) → wnorm v ≤ B := by
      intro v B hB
      refine Finset.sup'_le huniv _ fun i _ => (div_le_iff₀ (hw i)).mpr (hB i)
    -- Step 1: `M_op` is injective.
    have hinj : Function.Injective M_op := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hsub : v - A₂ (M_op v) = v := by rw [hv, map_zero, sub_zero]
      have hbound : ∀ i, |v i| ≤ (θ₂ * wnorm v) * w i := by
        intro i
        have := hcontract v (wnorm v) (hwnorm_nn v) (hle_wnorm v) i
        rwa [hsub] at this
      have hC_le : wnorm v ≤ θ₂ * wnorm v := hwnorm_le v (θ₂ * wnorm v) hbound
      have hC_zero : wnorm v = 0 := by nlinarith only [hC_le, hθ1, hwnorm_nn v]
      ext i
      have h0 : |v i| ≤ 0 := by
        have := hle_wnorm v i
        rw [hC_zero, zero_mul] at this
        exact this
      exact abs_nonpos_iff.mp h0
    -- Step 2: Finite-dimensional surjectivity gives `M_op v = dR`.
    have hsurj : Function.Surjective M_op := LinearMap.surjective_of_injective hinj
    obtain ⟨v, hv⟩ := hsurj dR
    -- Step 3: Weighted `ℓ_∞` a priori estimate on `v`.
    have hv_bound : ∀ i, |v i| ≤ (θ₂ * wnorm v + v0₂) * w i := by
      intro i
      have hsplit : v i = (v - A₂ (M_op v)) i + (A₂ dR) i := by
        simp [hv]
      have h1 := hcontract v (wnorm v) (hwnorm_nn v) (hle_wnorm v) i
      have h2 := hrhs i
      calc |v i| = |(v - A₂ (M_op v)) i + (A₂ dR) i| := by rw [hsplit]
        _ ≤ |(v - A₂ (M_op v)) i| + |(A₂ dR) i| := abs_add_le _ _
        _ ≤ θ₂ * wnorm v * w i + v0₂ * w i := add_le_add h1 h2
        _ = (θ₂ * wnorm v + v0₂) * w i := by ring
    have hC_le : wnorm v ≤ θ₂ * wnorm v + v0₂ := hwnorm_le v _ hv_bound
    have hC_div : wnorm v ≤ v0₂ / (1 - θ₂) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 - θ₂)]
      linarith
    refine ⟨v, hv, fun i => ?_⟩
    exact le_trans (hle_wnorm v i) (mul_le_mul_of_nonneg_right hC_div (hw i).le)
  · refine ⟨0, ?_, fun i => (hne ⟨i⟩).elim⟩
    ext i
    exact (hne ⟨i⟩).elim

/-- Matrix-row-sum helper for verifying the weighted contraction hypothesis of
`preconditioned_neumann_solve`. -/
lemma weighted_contraction_of_matrix_rows {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (K : ι → ι → ℝ) {θ : ℝ}
    (hrow : ∀ i, ∑ j : ι, |K i j| * w j ≤ θ * w i)
    (v : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hv : ∀ j, |v j| ≤ C * w j) (i : ι) :
    |∑ j : ι, K i j * v j| ≤ θ * C * w i := by
  calc |∑ j : ι, K i j * v j|
      ≤ ∑ j : ι, |K i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : ι, |K i j| * |v j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j : ι, |K i j| * (C * w j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = C * ∑ j : ι, |K i j| * w j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ C * (θ * w i) := mul_le_mul_of_nonneg_left (hrow i) hC
    _ = θ * C * w i := by ring

/-! ### Section 4: Exact `2 × 2` Symmetric-Partner Block Inverse -/

/-- `2 × 2` symmetric-partner block operator `(B_blk x) k = d k * x k + c k * x (T - k)`. -/
def block2x2 (T : ℕ) (d c : ℕ → ℝ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  d k * x k + c k * x (T - k)

/-- Exact closed-form inverse of `block2x2`:
`(block2x2Inv x) k = (d (T - k) * x k - c k * x (T - k)) / (d k * d (T - k) - c k * c (T - k))`. -/
noncomputable def block2x2Inv (T : ℕ) (d c : ℕ → ℝ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (d (T - k) * x k - c k * x (T - k)) / (d k * d (T - k) - c k * c (T - k))

lemma block2x2_block2x2Inv {T k : ℕ} {d c x : ℕ → ℝ} (hk : k ≤ T)
    (hdet : d k * d (T - k) - c k * c (T - k) ≠ 0) :
    block2x2 T d c (block2x2Inv T d c x) k = x k := by
  simp only [block2x2, block2x2Inv]
  have hinv : T - (T - k) = k := Nat.sub_sub_self hk
  rw [hinv]
  have hdet' : d (T - k) * d k - c (T - k) * c k = d k * d (T - k) - c k * c (T - k) := by ring
  rw [hdet']
  field_simp [hdet]
  ring

lemma block2x2Inv_block2x2 {T k : ℕ} {d c x : ℕ → ℝ} (hk : k ≤ T)
    (hdet : d k * d (T - k) - c k * c (T - k) ≠ 0) :
    block2x2Inv T d c (block2x2 T d c x) k = x k := by
  simp only [block2x2, block2x2Inv]
  have hinv : T - (T - k) = k := Nat.sub_sub_self hk
  rw [hinv, div_eq_iff hdet]
  ring

/-- `block2x2` packaged as a `LinearMap` on a symmetric set `U'`. -/
def block2x2Linear (T : ℕ) (U' : Finset ℕ) (hsym : ∀ k ∈ U', T - k ∈ U')
    (d c : ℕ → ℝ) : (U' → ℝ) →ₗ[ℝ] (U' → ℝ) where
  toFun x k := d k.1 * x k + c k.1 * x ⟨T - k.1, hsym k.1 k.2⟩
  map_add' x y := by ext k; simp; ring
  map_smul' r x := by ext k; simp; ring

/-- `block2x2Inv` packaged as a `LinearMap` on a symmetric set `U'`. -/
noncomputable def block2x2InvLinear (T : ℕ) (U' : Finset ℕ) (hsym : ∀ k ∈ U', T - k ∈ U')
    (d c : ℕ → ℝ) : (U' → ℝ) →ₗ[ℝ] (U' → ℝ) where
  toFun x k :=
    (d (T - k.1) * x k - c k.1 * x ⟨T - k.1, hsym k.1 k.2⟩) /
      (d k.1 * d (T - k.1) - c k.1 * c (T - k.1))
  map_add' x y := by ext k; simp only [Pi.add_apply]; ring
  map_smul' r x := by ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem block2x2Linear_comp_inv (T : ℕ) (U' : Finset ℕ)
    (hsym : ∀ k ∈ U', T - k ∈ U') (hle : ∀ k ∈ U', k ≤ T)
    (d c : ℕ → ℝ) (hdet : ∀ k ∈ U', d k * d (T - k) - c k * c (T - k) ≠ 0) :
    (block2x2Linear T U' hsym d c).comp (block2x2InvLinear T U' hsym d c) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext ⟨k, hk⟩
  simp only [LinearMap.comp_apply, LinearMap.id_apply, block2x2Linear, block2x2InvLinear,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hinv : T - (T - k) = k := Nat.sub_sub_self (hle k hk)
  have hsub_eq : (⟨T - (T - k), hsym (T - k) (hsym k hk)⟩ : U') = ⟨k, hk⟩ := Subtype.ext hinv
  rw [hsub_eq, hinv]
  have hdetk := hdet k hk
  have hdet' : d (T - k) * d k - c (T - k) * c k = d k * d (T - k) - c k * c (T - k) := by ring
  rw [hdet']
  field_simp [hdetk]
  ring

theorem block2x2InvLinear_comp (T : ℕ) (U' : Finset ℕ)
    (hsym : ∀ k ∈ U', T - k ∈ U') (hle : ∀ k ∈ U', k ≤ T)
    (d c : ℕ → ℝ) (hdet : ∀ k ∈ U', d k * d (T - k) - c k * c (T - k) ≠ 0) :
    (block2x2InvLinear T U' hsym d c).comp (block2x2Linear T U' hsym d c) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext ⟨k, hk⟩
  simp only [LinearMap.comp_apply, LinearMap.id_apply, block2x2Linear, block2x2InvLinear,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hinv : T - (T - k) = k := Nat.sub_sub_self (hle k hk)
  have hsub_eq : (⟨T - (T - k), hsym (T - k) (hsym k hk)⟩ : U') = ⟨k, hk⟩ := Subtype.ext hinv
  rw [hsub_eq, div_eq_iff (hdet k hk)]
  ring

/-! ### Section 5: Restricted-`TV` Telescoping Lemmas -/

private lemma shift_eq_sum_steps (Φ : ℕ → ℝ) (y Δ : ℕ) :
    Φ (y + Δ) - Φ y = ∑ d ∈ Finset.range Δ, (Φ (y + d + 1) - Φ (y + d)) := by
  induction Δ with
  | zero => simp
  | succ Δ ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hadd : y + (Δ + 1) = y + Δ + 1 := by omega
    rw [hadd]
    ring

/-- Restricted-`TV` telescoping bound:
`∑ y ∈ Icc a b, |Φ (y + Δ) - Φ y| ≤ Δ * ∑ s ∈ Icc a (b + Δ - 1), |Φ (s + 1) - Φ s|`. -/
theorem sum_abs_shift_le_tv (Φ : ℕ → ℝ) {a b : ℕ} (_hab : a ≤ b) (Δ : ℕ) :
    ∑ y ∈ Finset.Icc a b, |Φ (y + Δ) - Φ y| ≤
      (Δ : ℝ) * ∑ s ∈ Finset.Icc a (b + Δ - 1), |Φ (s + 1) - Φ s| := by
  by_cases hΔ : Δ = 0
  · subst hΔ; simp
  · have htri : ∀ y, |Φ (y + Δ) - Φ y| ≤
        ∑ d ∈ Finset.range Δ, |Φ (y + d + 1) - Φ (y + d)| := by
      intro y
      rw [shift_eq_sum_steps]
      exact Finset.abs_sum_le_sum_abs _ _
    calc ∑ y ∈ Finset.Icc a b, |Φ (y + Δ) - Φ y|
        ≤ ∑ y ∈ Finset.Icc a b, ∑ d ∈ Finset.range Δ, |Φ (y + d + 1) - Φ (y + d)| :=
          Finset.sum_le_sum fun y _ => htri y
      _ = ∑ d ∈ Finset.range Δ, ∑ y ∈ Finset.Icc a b, |Φ (y + d + 1) - Φ (y + d)| :=
          Finset.sum_comm
      _ ≤ ∑ _d ∈ Finset.range Δ, ∑ s ∈ Finset.Icc a (b + Δ - 1), |Φ (s + 1) - Φ s| := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_lt : d < Δ := Finset.mem_range.mp hd
          have hshift : ∑ y ∈ Finset.Icc a b, |Φ (y + d + 1) - Φ (y + d)| =
              ∑ s ∈ (Finset.Icc a b).image (· + d), |Φ (s + 1) - Φ s| := by
            rw [Finset.sum_image (fun x₁ _ x₂ _ h => by omega)]
          rw [hshift]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
          intro s hs
          rcases Finset.mem_image.mp hs with ⟨y, hy, rfl⟩
          rw [Finset.mem_Icc] at hy ⊢
          omega
      _ = (Δ : ℝ) * ∑ s ∈ Finset.Icc a (b + Δ - 1), |Φ (s + 1) - Φ s| := by
          simp [Finset.sum_const, nsmul_eq_mul]

/-- Two-piece restricted-`TV` shift bound isolating an interior jump window `[m₁, m₂]`:
splits `Icc a b` into the left smooth zone `Icc a (m₁ - Δ)`, the bridge zone
`Icc (m₁ + 1 - Δ) m₂` (bounded pointwise by `M`), and the right smooth zone `Icc (m₂ + 1) b`. -/
theorem sum_abs_shift_two_piece_le (Φ : ℕ → ℝ) {a m₁ m₂ b Δ : ℕ} {M : ℝ}
    (h1 : a + Δ ≤ m₁) (h2 : m₁ ≤ m₂) (h3 : m₂ + 1 ≤ b) (hM : 0 ≤ M)
    (hbridge : ∀ y ∈ Finset.Icc (m₁ + 1 - Δ) m₂, |Φ (y + Δ) - Φ y| ≤ M) :
    ∑ y ∈ Finset.Icc a b, |Φ (y + Δ) - Φ y| ≤
      (Δ : ℝ) * (∑ s ∈ Finset.Icc a (m₁ - 1), |Φ (s + 1) - Φ s| +
        ∑ s ∈ Finset.Icc (m₂ + 1) (b + Δ - 1), |Φ (s + 1) - Φ s|) +
      ((m₂ - m₁ + Δ : ℕ) : ℝ) * M := by
  set L := Finset.Icc a (m₁ - Δ)
  set B := Finset.Icc (m₁ + 1 - Δ) m₂
  set R := Finset.Icc (m₂ + 1) b
  have hsub : Finset.Icc a b ⊆ L ∪ (B ∪ R) := by
    intro y hy
    simp only [L, B, R, Finset.mem_union, Finset.mem_Icc] at hy ⊢
    omega
  have hle_union : ∑ y ∈ Finset.Icc a b, |Φ (y + Δ) - Φ y| ≤
      (∑ y ∈ L, |Φ (y + Δ) - Φ y| + ∑ y ∈ R, |Φ (y + Δ) - Φ y|) +
      ∑ y ∈ B, |Φ (y + Δ) - Φ y| := by
    have h1u : ∑ y ∈ Finset.Icc a b, |Φ (y + Δ) - Φ y| ≤
        ∑ y ∈ L ∪ (B ∪ R), |Φ (y + Δ) - Φ y| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    have h2u : ∑ y ∈ L ∪ (B ∪ R), |Φ (y + Δ) - Φ y| ≤
        ∑ y ∈ L, |Φ (y + Δ) - Φ y| + ∑ y ∈ B ∪ R, |Φ (y + Δ) - Φ y| := by
      have h := Finset.sum_union_inter (s₁ := L) (s₂ := B ∪ R) (f := fun y => |Φ (y + Δ) - Φ y|)
      have hnn : 0 ≤ ∑ y ∈ L ∩ (B ∪ R), |Φ (y + Δ) - Φ y| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have h3u : ∑ y ∈ B ∪ R, |Φ (y + Δ) - Φ y| ≤
        ∑ y ∈ B, |Φ (y + Δ) - Φ y| + ∑ y ∈ R, |Φ (y + Δ) - Φ y| := by
      have h := Finset.sum_union_inter (s₁ := B) (s₂ := R) (f := fun y => |Φ (y + Δ) - Φ y|)
      have hnn : 0 ≤ ∑ y ∈ B ∩ R, |Φ (y + Δ) - Φ y| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    linarith only [h1u, h2u, h3u]
  have hL : ∑ y ∈ L, |Φ (y + Δ) - Φ y| ≤
      (Δ : ℝ) * ∑ s ∈ Finset.Icc a (m₁ - 1), |Φ (s + 1) - Φ s| := by
    have h := sum_abs_shift_le_tv Φ (show a ≤ m₁ - Δ by omega) Δ
    have hend : m₁ - Δ + Δ - 1 = m₁ - 1 := by omega
    rwa [hend] at h
  have hR : ∑ y ∈ R, |Φ (y + Δ) - Φ y| ≤
      (Δ : ℝ) * ∑ s ∈ Finset.Icc (m₂ + 1) (b + Δ - 1), |Φ (s + 1) - Φ s| :=
    sum_abs_shift_le_tv Φ h3 Δ
  have hB : ∑ y ∈ B, |Φ (y + Δ) - Φ y| ≤ ((m₂ - m₁ + Δ : ℕ) : ℝ) * M := by
    calc ∑ y ∈ B, |Φ (y + Δ) - Φ y|
        ≤ ∑ _y ∈ B, M := Finset.sum_le_sum hbridge
      _ = (B.card : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m₂ - m₁ + Δ : ℕ) : ℝ) * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM
          have hcard : B.card ≤ m₂ - m₁ + Δ := by
            dsimp only [B]; rw [Nat.card_Icc]; omega
          exact_mod_cast hcard
  linarith only [hle_union, hL, hR, hB]

/-! ### Section 6: Discrete Box-Convolution and Cardinal B-Spline Approximation -/

/-- `ℤ`-graded positive binomial coefficient: `C(m + k, k)` for `m ≥ 0`, and `0` for `m < 0`. -/
def posChoose (k : ℕ) (m : ℤ) : ℤ :=
  if 0 ≤ m then (Nat.choose (m.toNat + k) k : ℤ) else 0

private lemma posChoose_step (k : ℕ) (m : ℤ) :
    posChoose (k + 1) m - posChoose (k + 1) (m - 1) = posChoose k m := by
  unfold posChoose
  by_cases hm0 : 0 ≤ m
  · by_cases hm1 : 0 ≤ m - 1
    · rw [ite_eq_left hm0, ite_eq_left hm1, ite_eq_left hm0]
      have hto : m.toNat = (m - 1).toNat + 1 := by omega
      rw [hto]
      have hpas : Nat.choose (((m - 1).toNat + 1) + (k + 1)) (k + 1) =
          Nat.choose ((m - 1).toNat + (k + 1)) k + Nat.choose ((m - 1).toNat + (k + 1)) (k + 1) := by
        have hrew : ((m - 1).toNat + 1) + (k + 1) = ((m - 1).toNat + (k + 1)) + 1 := by omega
        rw [hrew, Nat.choose_succ_succ]
      have hrew2 : (m - 1).toNat + (k + 1) = ((m - 1).toNat + 1) + k := by omega
      rw [hpas, hrew2]
      push_cast
      ring
    · have hmeq : m = 0 := by omega
      subst hmeq
      simp [Nat.choose_self]
  · have hm1 : ¬ 0 ≤ m - 1 := by omega
    rw [ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm0, sub_zero]

private lemma sum_posChoose_range (k h : ℕ) (m : ℤ) :
    ∑ u ∈ Finset.range h, posChoose k (m - (u : ℤ)) =
      posChoose (k + 1) m - posChoose (k + 1) (m - (h : ℤ)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ih, ← posChoose_step k (m - (h : ℤ))]
    have hrew : m - (h : ℤ) - 1 = m - ((h + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hrew]
    ring

/-- Exact discrete `r`-fold convolution of the indicator of `{0, ..., h - 1}` evaluated at `d : ℤ`. -/
def boxConv : ℕ → ℕ → ℤ → ℤ
  | 0, _, d => if d = 0 then 1 else 0
  | r + 1, h, d => ∑ u ∈ Finset.range h, boxConv r h (d - (u : ℤ))

lemma boxConv_eq_card_lists (r h : ℕ) (d : ℤ) :
    boxConv r h d =
      (((listsOfLen (Finset.range h) r).filter (fun l => (l.sum : ℤ) = d)).card : ℤ) := by
  induction r generalizing d with
  | zero =>
    unfold boxConv listsOfLen
    by_cases hd : d = 0
    · subst hd; simp [Finset.filter_singleton]
    · simp [hd, Ne.symm hd, Finset.filter_singleton]
  | succ r ih =>
    unfold boxConv
    simp_rw [ih]
    have hbij : ((listsOfLen (Finset.range h) (r + 1)).filter (fun l => (l.sum : ℤ) = d)).card =
        ∑ u ∈ Finset.range h,
          ((listsOfLen (Finset.range h) r).filter (fun tl => (tl.sum : ℤ) = d - (u : ℤ))).card := by
      have hset : (listsOfLen (Finset.range h) (r + 1)).filter (fun l => (l.sum : ℤ) = d) =
          (Finset.range h).biUnion fun u =>
            ((listsOfLen (Finset.range h) r).filter (fun tl => (tl.sum : ℤ) = d - (u : ℤ))).image
              (u :: ·) := by
        ext l
        simp only [Finset.mem_filter, mem_listsOfLen, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_range]
        constructor
        · rintro ⟨⟨hlen, hmem⟩, hsum⟩
          cases l with
          | nil => simp at hlen
          | cons u tl =>
            refine ⟨u, hmem u (by simp), tl, ⟨⟨by simpa using hlen, fun s hs =>
              hmem s (by simp [hs])⟩, ?_⟩, rfl⟩
            simp only [List.sum_cons, Nat.cast_add] at hsum
            omega
        · rintro ⟨u, hu, tl, ⟨⟨hlen, hmem⟩, hsum⟩, rfl⟩
          refine ⟨⟨by simp [hlen], fun s hs => ?_⟩, ?_⟩
          · rcases List.mem_cons.mp hs with rfl | hs'
            · exact hu
            · exact hmem s hs'
          · simp only [List.sum_cons, Nat.cast_add]; omega
      rw [hset, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        exact Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro l h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (List.cons.inj heq).1.symm
    rw [hbij]
    push_cast
    rfl

theorem boxConv_eq_alt_sum (r h : ℕ) (hr : 1 ≤ r) (d : ℤ) :
    boxConv r h d =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ j * (Nat.choose r j : ℤ) * posChoose (r - 1) (d - (j : ℤ) * (h : ℤ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  clear hr
  induction k generalizing d with
  | zero =>
    simp only [boxConv, Nat.succ_eq_add_one, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.choose_zero_right, Nat.choose_self, pow_zero, pow_one,
      Nat.cast_one, one_mul, neg_mul, Nat.cast_zero, zero_mul, sub_zero]
    have hsum : ∑ u ∈ Finset.range h, (if d - (u : ℤ) = 0 then (1 : ℤ) else 0) =
        if 0 ≤ d ∧ d < (h : ℤ) then 1 else 0 := by
      by_cases hlt : 0 ≤ d ∧ d < (h : ℤ)
      · rw [ite_eq_left hlt]
        have hmem : d.toNat ∈ Finset.range h := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single d.toNat]
        · rw [ite_eq_left (by omega)]
        · intro u _ hne
          rw [ite_eq_right (by omega)]
        · intro hnm; exact (hnm hmem).elim
      · rw [ite_eq_right hlt]
        refine Finset.sum_eq_zero fun u hu => ?_
        have hu' : u < h := Finset.mem_range.mp hu
        rw [ite_eq_right (by omega)]
    rw [hsum]
    unfold posChoose
    by_cases h0 : 0 ≤ d
    · by_cases hh : 0 ≤ d - (h : ℤ)
      · rw [ite_eq_right (by omega), ite_eq_left h0, ite_eq_left hh]; simp
      · rw [ite_eq_left (by omega), ite_eq_left h0, ite_eq_right hh]; simp
    · rw [ite_eq_right (by omega), ite_eq_right h0, ite_eq_right (by omega)]; simp
  | succ k ih =>
    change ∑ u ∈ Finset.range h, boxConv (k + 1) h (d - (u : ℤ)) = _
    simp_rw [ih]
    rw [Finset.sum_comm]
    have hstep : ∑ j ∈ Finset.range (k + 2),
        ∑ u ∈ Finset.range h, (-1 : ℤ) ^ j * (Nat.choose (k + 1) j : ℤ) *
          posChoose k (d - (u : ℤ) - (j : ℤ) * (h : ℤ)) =
        ∑ j ∈ Finset.range (k + 2),
          (-1 : ℤ) ^ j * (Nat.choose (k + 1) j : ℤ) *
            (posChoose (k + 1) (d - (j : ℤ) * (h : ℤ)) -
              posChoose (k + 1) (d - ((j + 1 : ℕ) : ℤ) * (h : ℤ))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      have harg : ∀ u : ℕ, d - (u : ℤ) - (j : ℤ) * (h : ℤ) = (d - (j : ℤ) * (h : ℤ)) - (u : ℤ) :=
        fun u => by ring
      simp_rw [harg]
      rw [sum_posChoose_range k h (d - (j : ℤ) * (h : ℤ))]
      congr 2
      push_cast; ring
    have hsub_idx : (k + 1) + 1 - 1 = k + 1 := by omega
    rw [hsub_idx]
    change ∑ j ∈ Finset.range (k + 2),
      ∑ u ∈ Finset.range h, (-1 : ℤ) ^ j * (Nat.choose (k + 1) j : ℤ) *
        posChoose k (d - (u : ℤ) - (j : ℤ) * (h : ℤ)) = _
    rw [hstep]
    -- Split into two sums and re-index via Pascal's identity.
    have hsplit : ∑ j ∈ Finset.range (k + 2),
        (-1 : ℤ) ^ j * (Nat.choose (k + 1) j : ℤ) *
          (posChoose (k + 1) (d - (j : ℤ) * (h : ℤ)) -
            posChoose (k + 1) (d - ((j + 1 : ℕ) : ℤ) * (h : ℤ))) =
        (∑ j ∈ Finset.range (k + 2),
          (-1 : ℤ) ^ j * (Nat.choose (k + 1) j : ℤ) *
            posChoose (k + 1) (d - (j : ℤ) * (h : ℤ))) +
        (∑ j ∈ Finset.range (k + 2),
          (-1 : ℤ) ^ (j + 1) * (Nat.choose (k + 1) j : ℤ) *
            posChoose (k + 1) (d - ((j + 1 : ℕ) : ℤ) * (h : ℤ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [hsplit]
    -- Pad both sums to `range (k + 3)`.
    have hpad1 : ∑ j ∈ Finset.range (k + 2),
        (-1 : ℤ) ^ j * (Nat.choose (k + 1) j : ℤ) * posChoose (k + 1) (d - (j : ℤ) * (h : ℤ)) =
        ∑ j ∈ Finset.range (k + 3),
          (-1 : ℤ) ^ j * (Nat.choose (k + 1) j : ℤ) * posChoose (k + 1) (d - (j : ℤ) * (h : ℤ)) := by
      symm
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : k + 1 < k + 2)]
      simp
    have hpad2 : ∑ j ∈ Finset.range (k + 2),
        (-1 : ℤ) ^ (j + 1) * (Nat.choose (k + 1) j : ℤ) *
          posChoose (k + 1) (d - ((j + 1 : ℕ) : ℤ) * (h : ℤ)) =
        ∑ j ∈ Finset.range (k + 3),
          (-1 : ℤ) ^ j * (if j = 0 then (0 : ℤ) else (Nat.choose (k + 1) (j - 1) : ℤ)) *
            posChoose (k + 1) (d - (j : ℤ) * (h : ℤ)) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [ite_true, mul_zero, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ite_false, Nat.add_sub_cancel]
    rw [hpad1, hpad2, ← Finset.sum_add_distrib]
    have hidx : k.succ.succ = k + 2 := rfl
    rw [hidx]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      have hpas : Nat.choose (k + 2) (j + 1) =
          Nat.choose (k + 1) j + Nat.choose (k + 1) (j + 1) := Nat.choose_succ_succ (k + 1) j
      rw [hpas]
      push_cast
      ring

/-- Continuous cardinal B-spline of order `r` (`r`-fold convolution of `1_{[0, 1)}`). -/
noncomputable def cardinalBSpline (r : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (r + 1),
    (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * (max 0 (x - (j : ℝ))) ^ (r - 1)) /
      ((Nat.factorial (r - 1) : ℕ) : ℝ)

private lemma cardinalBSpline_scaled_eq (r h : ℕ) (hh : 1 ≤ h) (d : ℤ) :
    (h : ℝ) ^ (r - 1) * cardinalBSpline r ((d : ℝ) / (h : ℝ)) =
      (∑ j ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) *
          (max (0 : ℝ) ((d : ℝ) - (j : ℝ) * (h : ℝ))) ^ (r - 1)) /
        ((Nat.factorial (r - 1) : ℕ) : ℝ) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  unfold cardinalBSpline
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmax : (h : ℝ) * max (0 : ℝ) ((d : ℝ) / (h : ℝ) - (j : ℝ)) =
      max (0 : ℝ) ((d : ℝ) - (j : ℝ) * (h : ℝ)) := by
    rw [mul_max_of_nonneg _ _ hh_pos.le, mul_zero]
    congr 1
    field_simp [hh_pos.ne']
  rw [← hmax, mul_pow]
  ring

private lemma posChoose_cast_1 (m : ℤ) :
    (posChoose 1 m : ℝ) = if 0 ≤ m then (m : ℝ) + 1 else 0 := by
  unfold posChoose
  split_ifs with h
  · have hto : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [Int.cast_natCast, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, hto]
  · simp

private lemma posChoose_cast_2 (m : ℤ) :
    (posChoose 2 m : ℝ) = if 0 ≤ m then ((m : ℝ) + 2) * ((m : ℝ) + 1) / 2 else 0 := by
  unfold posChoose
  split_ifs with h
  · have hnat : 2 * Nat.choose (m.toNat + 2) 2 = (m.toNat + 2) * (m.toNat + 1) := by
      have := Nat.choose_two_right (m.toNat + 2)
      rw [this]
      have hdiv : 2 ∣ (m.toNat + 2) * (m.toNat + 1) := by
        rcases Nat.even_or_odd m.toNat with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨(k + 1) * (2 * k + 1), by rw [hk]; ring⟩
        · exact ⟨(2 * k + 3) * (k + 1), by rw [hk]; ring⟩
      have hsub : m.toNat + 2 - 1 = m.toNat + 1 := by omega
      rw [hsub]
      exact Nat.mul_div_cancel' hdiv
    have hR : (2 : ℝ) * (Nat.choose (m.toNat + 2) 2 : ℝ) =
        ((m.toNat : ℝ) + 2) * ((m.toNat : ℝ) + 1) := by exact_mod_cast hnat
    have hto : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [hto] at hR
    rw [Int.cast_natCast]
    linarith [hR]
  · simp

private lemma posChoose_cast_3 (m : ℤ) :
    (posChoose 3 m : ℝ) =
      if 0 ≤ m then ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) / 6 else 0 := by
  unfold posChoose
  split_ifs with h
  · have hnat : 6 * Nat.choose (m.toNat + 3) 3 =
        (m.toNat + 3) * (m.toNat + 2) * (m.toNat + 1) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (m.toNat + 3) 3
      have h3 : Nat.factorial 3 = 6 := by decide
      rw [h3] at hdesc
      rw [← hdesc]
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    have hR : (6 : ℝ) * (Nat.choose (m.toNat + 3) 3 : ℝ) =
        ((m.toNat : ℝ) + 3) * ((m.toNat : ℝ) + 2) * ((m.toNat : ℝ) + 1) := by exact_mod_cast hnat
    have hto : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [hto] at hR
    rw [Int.cast_natCast]
    linarith [hR]
  · simp

/-- Sharp `O(1)` bound for `r = 2` discrete box convolution vs linear cardinal B-spline `M₂`. -/
theorem boxConv_approx_cardinalBSpline_two {h : ℕ} (hh : 1 ≤ h) (d : ℤ) :
    |(boxConv 2 h d : ℝ) - (h : ℝ) * cardinalBSpline 2 ((d : ℝ) / (h : ℝ))| ≤ 1 := by
  have h1 : (h : ℝ) * cardinalBSpline 2 ((d : ℝ) / (h : ℝ)) =
      (h : ℝ) ^ (2 - 1) * cardinalBSpline 2 ((d : ℝ) / (h : ℝ)) := by simp
  rw [h1, cardinalBSpline_scaled_eq 2 h hh d, boxConv_eq_alt_sum 2 h (by decide) d]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.factorial, pow_zero, pow_one, one_mul, Nat.choose, Nat.reduceAdd,
    Nat.cast_one, Nat.cast_zero, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, Int.cast_ofNat, Nat.cast_ofNat, zero_mul, sub_zero,
    posChoose_cast_1, Int.cast_sub]
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  by_cases h0 : d < 0
  · have h0R : (d : ℝ) < 0 := by exact_mod_cast h0
    simp only [ite_eq_right (by omega : ¬ 0 ≤ d), ite_eq_right (by omega : ¬ 0 ≤ d - (h : ℤ)),
      ite_eq_right (by omega : ¬ 0 ≤ d - 2 * (h : ℤ)), max_eq_left (by linarith : (d : ℝ) ≤ 0),
      max_eq_left (by linarith : (d : ℝ) - (h : ℝ) ≤ 0),
      max_eq_left (by linarith : (d : ℝ) - 2 * (h : ℝ) ≤ 0)]
    norm_num
  · by_cases h1c : d < (h : ℤ)
    · have h0R : 0 ≤ (d : ℝ) := by exact_mod_cast (show 0 ≤ d by omega)
      have h1R : (d : ℝ) < (h : ℝ) := by exact_mod_cast h1c
      simp only [ite_eq_left (by omega : 0 ≤ d), ite_eq_right (by omega : ¬ 0 ≤ d - (h : ℤ)),
        ite_eq_right (by omega : ¬ 0 ≤ d - 2 * (h : ℤ)), max_eq_right h0R,
        max_eq_left (by linarith : (d : ℝ) - (h : ℝ) ≤ 0),
        max_eq_left (by linarith : (d : ℝ) - 2 * (h : ℝ) ≤ 0)]
      rw [abs_le]; constructor <;> linarith
    · by_cases h2c : d < 2 * (h : ℤ)
      · have h0R : 0 ≤ (d : ℝ) := by exact_mod_cast (show 0 ≤ d by omega)
        have h1R : (h : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show (h : ℤ) ≤ d by omega)
        have h2R : (d : ℝ) < 2 * (h : ℝ) := by exact_mod_cast h2c
        simp only [ite_eq_left (by omega : 0 ≤ d), ite_eq_left (by omega : 0 ≤ d - (h : ℤ)),
          ite_eq_right (by omega : ¬ 0 ≤ d - 2 * (h : ℤ)), max_eq_right h0R,
          max_eq_right (by linarith : 0 ≤ (d : ℝ) - (h : ℝ)),
          max_eq_left (by linarith : (d : ℝ) - 2 * (h : ℝ) ≤ 0)]
        rw [abs_le]; constructor <;> linarith
      · have h0R : 0 ≤ (d : ℝ) := by exact_mod_cast (show 0 ≤ d by omega)
        have h2R : 2 * (h : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 * (h : ℤ) ≤ d by omega)
        simp only [ite_eq_left (by omega : 0 ≤ d), ite_eq_left (by omega : 0 ≤ d - (h : ℤ)),
          ite_eq_left (by omega : 0 ≤ d - 2 * (h : ℤ)), max_eq_right h0R,
          max_eq_right (by linarith : 0 ≤ (d : ℝ) - (h : ℝ)),
          max_eq_right (by linarith : 0 ≤ (d : ℝ) - 2 * (h : ℝ))]
        rw [abs_le]; constructor <;> linarith

/-- Sharp `O(h)` bound for `r = 3` discrete box convolution vs quadratic cardinal B-spline `M₃`. -/
theorem boxConv_approx_cardinalBSpline_three {h : ℕ} (hh : 1 ≤ h) (d : ℤ) :
    |(boxConv 3 h d : ℝ) - (h : ℝ) ^ (2 : ℕ) * cardinalBSpline 3 ((d : ℝ) / (h : ℝ))| ≤
      (3 / 2 : ℝ) * (h : ℝ) := by
  have h1 : (h : ℝ) ^ (2 : ℕ) * cardinalBSpline 3 ((d : ℝ) / (h : ℝ)) =
      (h : ℝ) ^ (3 - 1) * cardinalBSpline 3 ((d : ℝ) / (h : ℝ)) := by simp
  rw [h1, cardinalBSpline_scaled_eq 3 h hh d, boxConv_eq_alt_sum 3 h (by decide) d]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.factorial, pow_zero, pow_one, one_mul, Nat.choose, Nat.reduceAdd,
    Nat.cast_one, Nat.cast_zero, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, Int.cast_ofNat, Nat.cast_ofNat, zero_mul, sub_zero,
    posChoose_cast_2, Int.cast_sub]
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  by_cases h0 : d < 0
  · have h0R : (d : ℝ) < 0 := by exact_mod_cast h0
    simp only [ite_eq_right (by omega : ¬ 0 ≤ d), ite_eq_right (by omega : ¬ 0 ≤ d - (h : ℤ)),
      ite_eq_right (by omega : ¬ 0 ≤ d - 2 * (h : ℤ)), ite_eq_right (by omega : ¬ 0 ≤ d - 3 * (h : ℤ)),
      max_eq_left (by linarith : (d : ℝ) ≤ 0), max_eq_left (by linarith : (d : ℝ) - (h : ℝ) ≤ 0),
      max_eq_left (by linarith : (d : ℝ) - 2 * (h : ℝ) ≤ 0),
      max_eq_left (by linarith : (d : ℝ) - 3 * (h : ℝ) ≤ 0)]
    rw [abs_le]; constructor <;> linarith
  · by_cases h1c : d < (h : ℤ)
    · have h0R : 0 ≤ (d : ℝ) := by exact_mod_cast (show 0 ≤ d by omega)
      have hd_le : (d : ℝ) ≤ (h : ℝ) - 1 := by exact_mod_cast (show d ≤ (h : ℤ) - 1 by omega)
      simp only [ite_eq_left (by omega : 0 ≤ d), ite_eq_right (by omega : ¬ 0 ≤ d - (h : ℤ)),
        ite_eq_right (by omega : ¬ 0 ≤ d - 2 * (h : ℤ)), ite_eq_right (by omega : ¬ 0 ≤ d - 3 * (h : ℤ)),
        max_eq_right h0R, max_eq_left (by linarith : (d : ℝ) - (h : ℝ) ≤ 0),
        max_eq_left (by linarith : (d : ℝ) - 2 * (h : ℝ) ≤ 0),
        max_eq_left (by linarith : (d : ℝ) - 3 * (h : ℝ) ≤ 0)]
      rw [abs_le]; constructor <;> linarith
    · by_cases h2c : d < 2 * (h : ℤ)
      · have h0R : 0 ≤ (d : ℝ) := by exact_mod_cast (show 0 ≤ d by omega)
        have h1R : (h : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show (h : ℤ) ≤ d by omega)
        have hd_le : (d : ℝ) ≤ 2 * (h : ℝ) - 1 := by
          exact_mod_cast (show d ≤ 2 * (h : ℤ) - 1 by omega)
        simp only [ite_eq_left (by omega : 0 ≤ d), ite_eq_left (by omega : 0 ≤ d - (h : ℤ)),
          ite_eq_right (by omega : ¬ 0 ≤ d - 2 * (h : ℤ)), ite_eq_right (by omega : ¬ 0 ≤ d - 3 * (h : ℤ)),
          max_eq_right h0R, max_eq_right (by linarith : 0 ≤ (d : ℝ) - (h : ℝ)),
          max_eq_left (by linarith : (d : ℝ) - 2 * (h : ℝ) ≤ 0),
          max_eq_left (by linarith : (d : ℝ) - 3 * (h : ℝ) ≤ 0)]
        rw [abs_le]; constructor <;> linarith
      · by_cases h3c : d < 3 * (h : ℤ)
        · have h0R : 0 ≤ (d : ℝ) := by exact_mod_cast (show 0 ≤ d by omega)
          have h2R : 2 * (h : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 * (h : ℤ) ≤ d by omega)
          have hd_le : (d : ℝ) ≤ 3 * (h : ℝ) - 1 := by
            exact_mod_cast (show d ≤ 3 * (h : ℤ) - 1 by omega)
          simp only [ite_eq_left (by omega : 0 ≤ d), ite_eq_left (by omega : 0 ≤ d - (h : ℤ)),
            ite_eq_left (by omega : 0 ≤ d - 2 * (h : ℤ)), ite_eq_right (by omega : ¬ 0 ≤ d - 3 * (h : ℤ)),
            max_eq_right h0R, max_eq_right (by linarith : 0 ≤ (d : ℝ) - (h : ℝ)),
            max_eq_right (by linarith : 0 ≤ (d : ℝ) - 2 * (h : ℝ)),
            max_eq_left (by linarith : (d : ℝ) - 3 * (h : ℝ) ≤ 0)]
          rw [abs_le]; constructor <;> linarith
        · have h0R : 0 ≤ (d : ℝ) := by exact_mod_cast (show 0 ≤ d by omega)
          have h3R : 3 * (h : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 * (h : ℤ) ≤ d by omega)
          simp only [ite_eq_left (by omega : 0 ≤ d), ite_eq_left (by omega : 0 ≤ d - (h : ℤ)),
            ite_eq_left (by omega : 0 ≤ d - 2 * (h : ℤ)), ite_eq_left (by omega : 0 ≤ d - 3 * (h : ℤ)),
            max_eq_right h0R, max_eq_right (by linarith : 0 ≤ (d : ℝ) - (h : ℝ)),
            max_eq_right (by linarith : 0 ≤ (d : ℝ) - 2 * (h : ℝ)),
            max_eq_right (by linarith : 0 ≤ (d : ℝ) - 3 * (h : ℝ))]
          rw [abs_le]; constructor <;> linarith

/-- Sharp `O(h²)` bound for `r = 4` discrete box convolution vs cubic cardinal B-spline `M₄`. -/
theorem boxConv_approx_cardinalBSpline_four {h : ℕ} (hh : 1 ≤ h) (d : ℤ) :
    |(boxConv 4 h d : ℝ) - (h : ℝ) ^ (3 : ℕ) * cardinalBSpline 4 ((d : ℝ) / (h : ℝ))| ≤
      2 * (h : ℝ) ^ (2 : ℕ) := by
  have h1 : (h : ℝ) ^ (3 : ℕ) * cardinalBSpline 4 ((d : ℝ) / (h : ℝ)) =
      (h : ℝ) ^ (4 - 1) * cardinalBSpline 4 ((d : ℝ) / (h : ℝ)) := by simp
  rw [h1, cardinalBSpline_scaled_eq 4 h hh d, boxConv_eq_alt_sum 4 h (by decide) d]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.factorial, pow_zero, pow_one, one_mul, Nat.choose, Nat.reduceAdd,
    Nat.cast_one, Nat.cast_zero, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, Int.cast_ofNat, Nat.cast_ofNat, zero_mul, sub_zero,
    posChoose_cast_3, Int.cast_sub]
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  by_cases h0 : d < 0
  · have h0R : (d : ℝ) < 0 := by exact_mod_cast h0
    simp only [ite_eq_right (by omega : ¬ 0 ≤ d), ite_eq_right (by omega : ¬ 0 ≤ d - (h : ℤ)),
      ite_eq_right (by omega : ¬ 0 ≤ d - 2 * (h : ℤ)), ite_eq_right (by omega : ¬ 0 ≤ d - 3 * (h : ℤ)),
      ite_eq_right (by omega : ¬ 0 ≤ d - 4 * (h : ℤ)),
      max_eq_left (by linarith : (d : ℝ) ≤ 0), max_eq_left (by linarith : (d : ℝ) - (h : ℝ) ≤ 0),
      max_eq_left (by linarith : (d : ℝ) - 2 * (h : ℝ) ≤ 0),
      max_eq_left (by linarith : (d : ℝ) - 3 * (h : ℝ) ≤ 0),
      max_eq_left (by linarith : (d : ℝ) - 4 * (h : ℝ) ≤ 0)]
    rw [abs_le]; constructor <;> nlinarith
  · by_cases h1c : d < (h : ℤ)
    · have h0R : 0 ≤ (d : ℝ) := by exact_mod_cast (show 0 ≤ d by omega)
      have hd_le : (d : ℝ) ≤ (h : ℝ) - 1 := by exact_mod_cast (show d ≤ (h : ℤ) - 1 by omega)
      simp only [ite_eq_left (by omega : 0 ≤ d), ite_eq_right (by omega : ¬ 0 ≤ d - (h : ℤ)),
        ite_eq_right (by omega : ¬ 0 ≤ d - 2 * (h : ℤ)), ite_eq_right (by omega : ¬ 0 ≤ d - 3 * (h : ℤ)),
        ite_eq_right (by omega : ¬ 0 ≤ d - 4 * (h : ℤ)),
        max_eq_right h0R, max_eq_left (by linarith : (d : ℝ) - (h : ℝ) ≤ 0),
        max_eq_left (by linarith : (d : ℝ) - 2 * (h : ℝ) ≤ 0),
        max_eq_left (by linarith : (d : ℝ) - 3 * (h : ℝ) ≤ 0),
        max_eq_left (by linarith : (d : ℝ) - 4 * (h : ℝ) ≤ 0)]
      rw [abs_le]; constructor <;> nlinarith
    · by_cases h2c : d < 2 * (h : ℤ)
      · have h0R : 0 ≤ (d : ℝ) := by exact_mod_cast (show 0 ≤ d by omega)
        have h1R : (h : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show (h : ℤ) ≤ d by omega)
        have hd_le : (d : ℝ) ≤ 2 * (h : ℝ) - 1 := by
          exact_mod_cast (show d ≤ 2 * (h : ℤ) - 1 by omega)
        simp only [ite_eq_left (by omega : 0 ≤ d), ite_eq_left (by omega : 0 ≤ d - (h : ℤ)),
          ite_eq_right (by omega : ¬ 0 ≤ d - 2 * (h : ℤ)), ite_eq_right (by omega : ¬ 0 ≤ d - 3 * (h : ℤ)),
          ite_eq_right (by omega : ¬ 0 ≤ d - 4 * (h : ℤ)),
          max_eq_right h0R, max_eq_right (by linarith : 0 ≤ (d : ℝ) - (h : ℝ)),
          max_eq_left (by linarith : (d : ℝ) - 2 * (h : ℝ) ≤ 0),
          max_eq_left (by linarith : (d : ℝ) - 3 * (h : ℝ) ≤ 0),
          max_eq_left (by linarith : (d : ℝ) - 4 * (h : ℝ) ≤ 0)]
        have hsq1 : 0 ≤ (3 * ((d : ℝ) - (h : ℝ)) - (h : ℝ)) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ ((h : ℝ) - 1) ^ 2 := sq_nonneg _
        rw [abs_le]; constructor <;> nlinarith
      · by_cases h3c : d < 3 * (h : ℤ)
        · have h0R : 0 ≤ (d : ℝ) := by exact_mod_cast (show 0 ≤ d by omega)
          have h2R : 2 * (h : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 * (h : ℤ) ≤ d by omega)
          have hd_le : (d : ℝ) ≤ 3 * (h : ℝ) - 1 := by
            exact_mod_cast (show d ≤ 3 * (h : ℤ) - 1 by omega)
          simp only [ite_eq_left (by omega : 0 ≤ d), ite_eq_left (by omega : 0 ≤ d - (h : ℤ)),
            ite_eq_left (by omega : 0 ≤ d - 2 * (h : ℤ)), ite_eq_right (by omega : ¬ 0 ≤ d - 3 * (h : ℤ)),
            ite_eq_right (by omega : ¬ 0 ≤ d - 4 * (h : ℤ)),
            max_eq_right h0R, max_eq_right (by linarith : 0 ≤ (d : ℝ) - (h : ℝ)),
            max_eq_right (by linarith : 0 ≤ (d : ℝ) - 2 * (h : ℝ)),
            max_eq_left (by linarith : (d : ℝ) - 3 * (h : ℝ) ≤ 0),
            max_eq_left (by linarith : (d : ℝ) - 4 * (h : ℝ) ≤ 0)]
          have hsq1 : 0 ≤ (3 * ((d : ℝ) - 2 * (h : ℝ)) - 2 * (h : ℝ)) ^ 2 := sq_nonneg _
          have hsq2 : 0 ≤ ((h : ℝ) - 1) ^ 2 := sq_nonneg _
          rw [abs_le]; constructor <;> nlinarith
        · by_cases h4c : d < 4 * (h : ℤ)
          · have h0R : 0 ≤ (d : ℝ) := by exact_mod_cast (show 0 ≤ d by omega)
            have h3R : 3 * (h : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 * (h : ℤ) ≤ d by omega)
            have hd_le : (d : ℝ) ≤ 4 * (h : ℝ) - 1 := by
              exact_mod_cast (show d ≤ 4 * (h : ℤ) - 1 by omega)
            simp only [ite_eq_left (by omega : 0 ≤ d), ite_eq_left (by omega : 0 ≤ d - (h : ℤ)),
              ite_eq_left (by omega : 0 ≤ d - 2 * (h : ℤ)), ite_eq_left (by omega : 0 ≤ d - 3 * (h : ℤ)),
              ite_eq_right (by omega : ¬ 0 ≤ d - 4 * (h : ℤ)),
              max_eq_right h0R, max_eq_right (by linarith : 0 ≤ (d : ℝ) - (h : ℝ)),
              max_eq_right (by linarith : 0 ≤ (d : ℝ) - 2 * (h : ℝ)),
              max_eq_right (by linarith : 0 ≤ (d : ℝ) - 3 * (h : ℝ)),
              max_eq_left (by linarith : (d : ℝ) - 4 * (h : ℝ) ≤ 0)]
            rw [abs_le]; constructor <;> nlinarith
          · have h0R : 0 ≤ (d : ℝ) := by exact_mod_cast (show 0 ≤ d by omega)
            have h4R : 4 * (h : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 4 * (h : ℤ) ≤ d by omega)
            simp only [ite_eq_left (by omega : 0 ≤ d), ite_eq_left (by omega : 0 ≤ d - (h : ℤ)),
              ite_eq_left (by omega : 0 ≤ d - 2 * (h : ℤ)), ite_eq_left (by omega : 0 ≤ d - 3 * (h : ℤ)),
              ite_eq_left (by omega : 0 ≤ d - 4 * (h : ℤ)),
              max_eq_right h0R, max_eq_right (by linarith : 0 ≤ (d : ℝ) - (h : ℝ)),
              max_eq_right (by linarith : 0 ≤ (d : ℝ) - 2 * (h : ℝ)),
              max_eq_right (by linarith : 0 ≤ (d : ℝ) - 3 * (h : ℝ)),
              max_eq_right (by linarith : 0 ≤ (d : ℝ) - 4 * (h : ℝ))]
            rw [abs_le]; constructor <;> nlinarith

/-- Piecewise-constant function taking value `c i` on uniform bin `[A₀ + i * h, A₀ + (i + 1) * h)`
for `i < N_g`, and `0` elsewhere. -/
def binPiecewise (A₀ h N_g : ℕ) (c : ℕ → ℝ) (x : ℕ) : ℝ :=
  if A₀ ≤ x ∧ x < A₀ + N_g * h then c ((x - A₀) / h) else 0

/-- Discrete `r`-fold convolution on `[A₀, A₀ + N_g * h)` summed over ordered `r`-tuples. -/
def discreteConv (r A₀ h N_g : ℕ) (a : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ l ∈ (listsOfLen (Finset.Ico A₀ (A₀ + N_g * h)) r).filter (fun l => l.sum = s),
    (l.map a).prod

private lemma zipWith_bin_sum (A₀ h : ℕ) (idx off : List ℕ) (hlen : idx.length = off.length) :
    (List.zipWith (fun i u => A₀ + i * h + u) idx off).sum =
      idx.length * A₀ + idx.sum * h + off.sum := by
  induction idx generalizing off with
  | nil =>
    cases off with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons i itl ih =>
    cases off with
    | nil => simp at hlen
    | cons u otl =>
      simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, ih otl (by simpa using hlen)]
      ring

private lemma map_binPiecewise_zipWith {A₀ h N_g : ℕ} (hh : 1 ≤ h) (c : ℕ → ℝ)
    (idx off : List ℕ) (hlen : idx.length = off.length)
    (hidx : ∀ i ∈ idx, i < N_g) (hoff : ∀ u ∈ off, u < h) :
    (List.zipWith (fun i u => A₀ + i * h + u) idx off).map (binPiecewise A₀ h N_g c) =
      idx.map c := by
  induction idx generalizing off with
  | nil =>
    cases off with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons i itl ih =>
    cases off with
    | nil => simp at hlen
    | cons u otl =>
      simp only [List.zipWith_cons_cons, List.map_cons]
      have hi : i < N_g := hidx i (by simp)
      have hu : u < h := hoff u (by simp)
      have hhead : binPiecewise A₀ h N_g c (A₀ + i * h + u) = c i := by
        unfold binPiecewise
        have hlt : A₀ + i * h + u < A₀ + N_g * h := by
          have h1 : (i + 1) * h ≤ N_g * h := Nat.mul_le_mul_right h (by omega)
          have h2 : i * h + u < (i + 1) * h := by rw [add_mul, one_mul]; omega
          omega
        rw [ite_eq_left ⟨by omega, hlt⟩]
        congr 1
        have hsub : A₀ + i * h + u - A₀ = u + i * h := by omega
        rw [hsub, Nat.add_mul_div_right _ _ (by omega : 0 < h), Nat.div_eq_of_lt hu, zero_add]
      rw [hhead, ih otl (by simpa using hlen)
        (fun x hx => hidx x (by simp [hx])) (fun x hx => hoff x (by simp [hx]))]

/-- Exact reduction of `discreteConv` of a piecewise-constant bin function to `boxConv`. -/
theorem discreteConv_binPiecewise_eq_boxConv {r A₀ h N_g : ℕ} (hh : 1 ≤ h)
    (c : ℕ → ℝ) (s : ℕ) :
    discreteConv r A₀ h N_g (binPiecewise A₀ h N_g c) s =
      ∑ idx ∈ listsOfLen (Finset.range N_g) r,
        (idx.map c).prod *
          (boxConv r h ((s : ℤ) - (r : ℤ) * (A₀ : ℤ) - (idx.sum : ℤ) * (h : ℤ)) : ℝ) := by
  unfold discreteConv
  set I := Finset.Ico A₀ (A₀ + N_g * h)
  -- Partition `listsOfLen I r` filtered by `l.sum = s` according to `idx = l.map (fun x => (x - A₀) / h)`.
  have hpart : (listsOfLen I r).filter (fun l => l.sum = s) =
      (listsOfLen (Finset.range N_g) r).biUnion fun idx =>
        ((listsOfLen (Finset.range h) r).filter
          (fun off => (off.sum : ℤ) = (s : ℤ) - (r : ℤ) * (A₀ : ℤ) - (idx.sum : ℤ) * (h : ℤ))).image
          (fun off => List.zipWith (fun i u => A₀ + i * h + u) idx off) := by
    ext l
    simp only [Finset.mem_filter, mem_listsOfLen, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_Ico, Finset.mem_range, I]
    constructor
    · rintro ⟨⟨hlen, hmem⟩, hsum⟩
      let idx := l.map (fun x => (x - A₀) / h)
      let off := l.map (fun x => (x - A₀) % h)
      have hidx_len : idx.length = r := by simp [idx, hlen]
      have hoff_len : off.length = r := by simp [off, hlen]
      have hidx_mem : ∀ i ∈ idx, i < N_g := by
        intro i hi
        rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩
        have ⟨hlo, hhi⟩ := hmem x hx
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < h)).mpr (by omega)
      have hoff_mem : ∀ u ∈ off, u < h := by
        intro u hu
        rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
        exact Nat.mod_lt _ (by omega)
      have hzip : List.zipWith (fun i u => A₀ + i * h + u) idx off = l := by
        dsimp only [idx, off]
        clear hidx_len hoff_len hidx_mem hoff_mem hsum hlen
        induction l with
        | nil => simp
        | cons x tl ih =>
          simp only [List.map_cons, List.zipWith_cons_cons]
          have ⟨hlo, _⟩ := hmem x (by simp)
          have hx_eq : A₀ + (x - A₀) / h * h + (x - A₀) % h = x := by
            have hdm := Nat.div_add_mod (x - A₀) h
            rw [mul_comm] at hdm
            omega
          rw [hx_eq, ih (fun y hy => hmem y (by simp [hy]))]
      refine ⟨idx, ⟨hidx_len, hidx_mem⟩, off, ⟨⟨hoff_len, hoff_mem⟩, ?_⟩, hzip⟩
      have hzsum := zipWith_bin_sum A₀ h idx off (by omega)
      rw [hzip, hidx_len] at hzsum
      omega
    · rintro ⟨idx, ⟨hidx_len, hidx_mem⟩, off, ⟨⟨hoff_len, hoff_mem⟩, hoff_sum⟩, rfl⟩
      have hlen_zip : (List.zipWith (fun i u => A₀ + i * h + u) idx off).length = r := by
        simp [hidx_len, hoff_len]
      refine ⟨⟨hlen_zip, ?_⟩, ?_⟩
      · intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨p, hp, rfl⟩
        rw [List.getElem_zipWith]
        have hi : idx[p] < N_g := hidx_mem idx[p] (List.getElem_mem _)
        have hu : off[p] < h := hoff_mem off[p] (List.getElem_mem _)
        have h1 : (idx[p] + 1) * h ≤ N_g * h := Nat.mul_le_mul_right h (by omega)
        have h2 : idx[p] * h + off[p] < (idx[p] + 1) * h := by rw [add_mul, one_mul]; omega
        omega
      · have hzsum := zipWith_bin_sum A₀ h idx off (by omega)
        rw [hidx_len] at hzsum
        omega
  have hdisj : Set.PairwiseDisjoint (listsOfLen (Finset.range N_g) r : Set (List ℕ))
      (fun idx => ((listsOfLen (Finset.range h) r).filter
        (fun off => (off.sum : ℤ) = (s : ℤ) - (r : ℤ) * (A₀ : ℤ) - (idx.sum : ℤ) * (h : ℤ))).image
        (fun off => List.zipWith (fun i u => A₀ + i * h + u) idx off)) := by
    intro idx₁ h1 idx₂ h2 hne
    have ⟨hl1, _⟩ := mem_listsOfLen.mp h1
    have ⟨hl2, _⟩ := mem_listsOfLen.mp h2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hm1 hm2
    rcases Finset.mem_image.mp hm1 with ⟨off₁, ho1, rfl⟩
    rcases Finset.mem_image.mp hm2 with ⟨off₂, ho2, heq⟩
    have ⟨hol1, hom1⟩ := mem_listsOfLen.mp (Finset.mem_filter.mp ho1).1
    have ⟨hol2, hom2⟩ := mem_listsOfLen.mp (Finset.mem_filter.mp ho2).1
    apply hne
    refine List.ext_getElem (by omega) fun p hp1 hp2 => ?_
    have hget := congrArg (fun ll => ll[p]?) heq
    have hlp1 : p < (List.zipWith (fun i u => A₀ + i * h + u) idx₁ off₁).length := by simp; omega
    have hlp2 : p < (List.zipWith (fun i u => A₀ + i * h + u) idx₂ off₂).length := by simp; omega
    rw [List.getElem?_eq_getElem hlp1, List.getElem?_eq_getElem hlp2] at hget
    simp only [Option.some.injEq, List.getElem_zipWith] at hget
    have hu1 : off₁[p] < h := Finset.mem_range.mp (hom1 off₁[p] (List.getElem_mem _))
    have hu2 : off₂[p] < h := Finset.mem_range.mp (hom2 off₂[p] (List.getElem_mem _))
    have hdiv1 : (A₀ + idx₁[p] * h + off₁[p] - A₀) / h = idx₁[p] := by
      have hsub : A₀ + idx₁[p] * h + off₁[p] - A₀ = off₁[p] + idx₁[p] * h := by omega
      rw [hsub, Nat.add_mul_div_right _ _ (by omega : 0 < h), Nat.div_eq_of_lt hu1, zero_add]
    have hdiv2 : (A₀ + idx₂[p] * h + off₂[p] - A₀) / h = idx₂[p] := by
      have hsub : A₀ + idx₂[p] * h + off₂[p] - A₀ = off₂[p] + idx₂[p] * h := by omega
      rw [hsub, Nat.add_mul_div_right _ _ (by omega : 0 < h), Nat.div_eq_of_lt hu2, zero_add]
    rw [← hdiv1, ← hdiv2, hget]
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun idx hidx => ?_
  have ⟨hidx_len, hidx_mem⟩ := mem_listsOfLen.mp hidx
  have hinj : Set.InjOn (fun off => List.zipWith (fun i u => A₀ + i * h + u) idx off)
      (((listsOfLen (Finset.range h) r).filter
        (fun off => (off.sum : ℤ) = (s : ℤ) - (r : ℤ) * (A₀ : ℤ) - (idx.sum : ℤ) * (h : ℤ))) :
        Set (List ℕ)) := by
    intro off₁ ho1 off₂ ho2 heq
    have ⟨hol1, _⟩ := mem_listsOfLen.mp (Finset.mem_filter.mp ho1).1
    have ⟨hol2, _⟩ := mem_listsOfLen.mp (Finset.mem_filter.mp ho2).1
    refine List.ext_getElem (by omega) fun p hp1 hp2 => ?_
    have hget := congrArg (fun ll => ll[p]?) heq
    have hlp1 : p < (List.zipWith (fun i u => A₀ + i * h + u) idx off₁).length := by simp; omega
    have hlp2 : p < (List.zipWith (fun i u => A₀ + i * h + u) idx off₂).length := by simp; omega
    rw [List.getElem?_eq_getElem hlp1, List.getElem?_eq_getElem hlp2] at hget
    simp only [Option.some.injEq, List.getElem_zipWith] at hget
    omega
  rw [Finset.sum_image hinj]
  have hconst : ∀ off ∈ (listsOfLen (Finset.range h) r).filter
      (fun off => (off.sum : ℤ) = (s : ℤ) - (r : ℤ) * (A₀ : ℤ) - (idx.sum : ℤ) * (h : ℤ)),
      ((List.zipWith (fun i u => A₀ + i * h + u) idx off).map (binPiecewise A₀ h N_g c)).prod =
        (idx.map c).prod := by
    intro off hoff
    have ⟨hol, hom⟩ := mem_listsOfLen.mp (Finset.mem_filter.mp hoff).1
    rw [map_binPiecewise_zipWith hh c idx off (by omega)
      (fun i hi => Finset.mem_range.mp (hidx_mem i hi))
      (fun u hu => Finset.mem_range.mp (hom u hu))]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, boxConv_eq_card_lists]
  simp

private lemma sum_abs_prod_listsOfLen (N_g r : ℕ) (c : ℕ → ℝ) :
    ∑ idx ∈ listsOfLen (Finset.range N_g) r, |(idx.map c).prod| =
      (∑ i ∈ Finset.range N_g, |c i|) ^ r := by
  induction r with
  | zero => simp [listsOfLen]
  | succ r ih =>
    unfold listsOfLen
    rw [Finset.sum_biUnion]
    · simp_rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
      simp only [List.map_cons, List.prod_cons, abs_mul, ← Finset.mul_sum, ih]
      rw [← Finset.sum_mul, pow_succ']
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro l h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

/-- Master discrete-to-cardinal-B-spline convolution approximation for uniform bins of width `h ≥ 1`
and any order `r ∈ {2, 3, 4}` (with sharp constant `C = 2`):
error is bounded by `2 * h^(r - 2) * (∑_{i < N_g} |c i|)^r`. -/
theorem discreteConv_binPiecewise_approx_bspline {r A₀ h N_g : ℕ} (hh : 1 ≤ h)
    (hr : r = 2 ∨ r = 3 ∨ r = 4) (c : ℕ → ℝ) (s : ℕ) :
    |discreteConv r A₀ h N_g (binPiecewise A₀ h N_g c) s -
        (h : ℝ) ^ (r - 1) *
          ∑ idx ∈ listsOfLen (Finset.range N_g) r,
            (idx.map c).prod *
              cardinalBSpline r
                (((s : ℝ) - (r : ℝ) * (A₀ : ℝ) - (idx.sum : ℝ) * (h : ℝ)) / (h : ℝ))| ≤
      2 * (h : ℝ) ^ (r - 2) * (∑ i ∈ Finset.range N_g, |c i|) ^ r := by
  rw [discreteConv_binPiecewise_eq_boxConv hh c s, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hpoint : ∀ d : ℤ,
      |(boxConv r h d : ℝ) - (h : ℝ) ^ (r - 1) * cardinalBSpline r ((d : ℝ) / (h : ℝ))| ≤
        2 * (h : ℝ) ^ (r - 2) := by
    intro d
    rcases hr with rfl | rfl | rfl
    · have h2 := boxConv_approx_cardinalBSpline_two hh d
      simpa using le_trans h2 (by norm_num : (1 : ℝ) ≤ 2)
    · have h3 := boxConv_approx_cardinalBSpline_three hh d
      have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      simpa using le_trans h3 (by linarith : (3 / 2 : ℝ) * (h : ℝ) ≤ 2 * (h : ℝ))
    · simpa using boxConv_approx_cardinalBSpline_four hh d
  calc |∑ idx ∈ listsOfLen (Finset.range N_g) r,
          ((idx.map c).prod *
            (boxConv r h ((s : ℤ) - (r : ℤ) * (A₀ : ℤ) - (idx.sum : ℤ) * (h : ℤ)) : ℝ) -
          (h : ℝ) ^ (r - 1) * ((idx.map c).prod *
            cardinalBSpline r
              (((s : ℝ) - (r : ℝ) * (A₀ : ℝ) - (idx.sum : ℝ) * (h : ℝ)) / (h : ℝ))))|
      ≤ ∑ idx ∈ listsOfLen (Finset.range N_g) r,
          |(idx.map c).prod *
            ((boxConv r h ((s : ℤ) - (r : ℤ) * (A₀ : ℤ) - (idx.sum : ℤ) * (h : ℤ)) : ℝ) -
              (h : ℝ) ^ (r - 1) * cardinalBSpline r
                (((s : ℝ) - (r : ℝ) * (A₀ : ℝ) - (idx.sum : ℝ) * (h : ℝ)) / (h : ℝ)))| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun idx _ => ?_)
        exact le_of_eq (congrArg abs (by ring))
    _ = ∑ idx ∈ listsOfLen (Finset.range N_g) r,
          |(idx.map c).prod| *
            |(boxConv r h ((s : ℤ) - (r : ℤ) * (A₀ : ℤ) - (idx.sum : ℤ) * (h : ℤ)) : ℝ) -
              (h : ℝ) ^ (r - 1) * cardinalBSpline r
                ((((((s : ℤ) - (r : ℤ) * (A₀ : ℤ) - (idx.sum : ℤ) * (h : ℤ)) : ℤ) : ℝ)) / (h : ℝ))| := by
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [abs_mul]
        congr 3
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    _ ≤ ∑ idx ∈ listsOfLen (Finset.range N_g) r,
          |(idx.map c).prod| * (2 * (h : ℝ) ^ (r - 2)) :=
        Finset.sum_le_sum fun idx _ =>
          mul_le_mul_of_nonneg_left (hpoint _) (abs_nonneg _)
    _ = 2 * (h : ℝ) ^ (r - 2) * ∑ idx ∈ listsOfLen (Finset.range N_g) r, |(idx.map c).prod| := by
        rw [← Finset.sum_mul, mul_comm]
    _ = 2 * (h : ℝ) ^ (r - 2) * (∑ i ∈ Finset.range N_g, |c i|) ^ r := by
        rw [sum_abs_prod_listsOfLen]

end Erdos390Stage4ShellsCore
