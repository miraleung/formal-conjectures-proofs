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
public import Erdos390.Stage4ShellsCore
public import Erdos390.Stage4ShellsBin
public import Erdos390.Stage4ShellsBridge
public import Erdos390.Stage4ShellsPeel

@[expose] public section

/-!
# Stage 4.2 Micro-Shell Certificate Machinery (`Erdos390Stage4ShellsCertCommon`)

Shared analytical, algebraic, and kernel-decidable verification infrastructure for the
continuous-`τ` micro-shell certificates covering `τ = T / T0 ∈ [0.750, 1.00025]`:

1. **Per-cell linear weight `linWeight` & Ordered-Tuple Unsorting (`ordStrictTuples`)**:
   Unsorting `sortedStrictTuples` over `permClass` cancels `|permClass l|` in `permWeight`,
   reducing the pointwise baseline weight to `(1 / m!) * (∏ a) * b` while preserving
   `finMarginal`, `marginal`, and `tupleGram` identically, paired with exponential tilting
   (`ordBaselineWeight_bounds_exp`) so all cells stay well below `19400 * T0^(-m)`.
2. **M-Matrix Super-Solution Solver (`solve_of_super_solution`, `solve_bin_of_super_solution`)**:
   Sharp coordinate-wise `|v i| ≤ z i` solvability whenever `b_tot i + Kz i ≤ z i` and
   `Kz i ≤ ρ * z i` (`ρ < 1`).
3. **Elementary Discrete Hermite-Hadamard & Exact B-Spline Interval Enclosure**:
   Zero-calculus discrete midpoint/secant convexity bounds for `R_1*(b) = 1/b - 1/(1-b)` and
   `R_3*(b) = c / b`, plus exact knot-wise linear/quadratic/cubic B-spline enclosures for
   `M₂, M₃, M₄` over arbitrary intervals `[x_lo, x_hi]`.
4. **Finite-`T0` Preconditioner Decomposition & Kernel-Decidable `CellCert` Verifier** (added next).
-/

namespace Erdos390Stage4ShellsCertCommon

open Erdos390Stage4ShellsCore
open Erdos390Stage4ShellsBin
open Erdos390Stage4ShellsBridge
open Erdos390Stage4ShellsPeel

/-! ### Section 1: Per-Cell Linear Weight, Ordered-Tuple Unsorting, and Exponential Tilting -/

/-- General per-cell linear shell weight `w(k) = c0 + c1 * (k / T)` for `r ≤ 5` tuples
satisfying `0 < c0`, `0 ≤ c1`, and `5 * c0 + c1 ≤ 1`. -/
noncomputable def linWeight (c0 c1 : ℝ) (T k : ℕ) : ℝ :=
  c0 + c1 * ((k : ℝ) / (T : ℝ))

lemma linWeight_pos {c0 c1 : ℝ} (hc0 : 0 < c0) (hc1 : 0 ≤ c1) (T k : ℕ) :
    0 < linWeight c0 c1 T k := by
  unfold linWeight
  have hnn : 0 ≤ (k : ℝ) / (T : ℝ) := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg T)
  nlinarith

private lemma list_map_linWeight_sum (c0 c1 : ℝ) (T : ℕ) (l : List ℕ) :
    (l.map (linWeight c0 c1 T)).sum =
      c0 * (l.length : ℝ) + c1 * ((l.sum : ℝ) / (T : ℝ)) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, linWeight]
    push_cast
    ring

lemma linWeight_tuple_sum_le_one {T0 T : ℕ} {U' : Finset ℕ} {c0 c1 : ℝ} {t : List ℕ × ℕ}
    (hT : 0 < T) (hc0 : 0 ≤ c0) (hc5 : 5 * c0 + c1 ≤ 1)
    (ht : t ∈ strictTuples T0 T U') :
    (t.1.map (linWeight c0 c1 T)).sum + linWeight c0 c1 T t.2 ≤ 1 := by
  have ⟨_, hlen4, _, _, _, hsum⟩ := mem_strictTuples.mp ht
  rw [list_map_linWeight_sum, linWeight]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsumR : (t.1.sum : ℝ) + (t.2 : ℝ) = (T : ℝ) := by exact_mod_cast hsum
  have hdiv : (t.1.sum : ℝ) / (T : ℝ) + (t.2 : ℝ) / (T : ℝ) = 1 := by
    rw [← add_div, hsumR, div_self hT_pos.ne']
  have hlenR : (t.1.length : ℝ) ≤ 4 := by exact_mod_cast hlen4
  have hmul : c0 * (t.1.length : ℝ) ≤ 4 * c0 := by nlinarith
  have hcomb : c1 * ((t.1.sum : ℝ) / (T : ℝ)) + c1 * ((t.2 : ℝ) / (T : ℝ)) = c1 := by
    rw [← mul_add, hdiv, mul_one]
  linarith only [hcomb, hmul, hc5]

private lemma abs_list_map_sum_le' (l : List ℕ) (v g : ℕ → ℝ)
    (h : ∀ s ∈ l, |v s| ≤ g s) :
    |(l.map v).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact le_trans (abs_add_le _ _) (add_le_add (h a (by simp)) (ih (fun s hs => h s (by simp [hs]))))

private lemma list_map_sum_mul_left' (l : List ℕ) (c : ℝ) (f : ℕ → ℝ) :
    (l.map (fun k => c * f k)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]; ring

/-- Pointwise sandwich bounds on `perturbedWeight w₀ v t` under `linWeight c0 c1 T`. -/
theorem perturbed_weight_pos_and_le_linWeight {T0 T : ℕ} {U' : Finset ℕ}
    {w₀ : (List ℕ × ℕ) → ℝ} {v : ℕ → ℝ} {c0 c1 η : ℝ}
    (hT : 0 < T) (hc0 : 0 ≤ c0) (hc5 : 5 * c0 + c1 ≤ 1) (hη0 : 0 ≤ η)
    (hv : ∀ k ∈ U', |v k| ≤ η * linWeight c0 c1 T k)
    {t : List ℕ × ℕ} (ht : t ∈ strictTuples T0 T U') (hw₀ : 0 ≤ w₀ t) :
    (1 - η) * w₀ t ≤ perturbedWeight w₀ v t ∧
    perturbedWeight w₀ v t ≤ (1 + η) * w₀ t := by
  have ⟨_, _, hmid, hfin, _, _⟩ := mem_strictTuples.mp ht
  have habs_mid : |(t.1.map v).sum| ≤ η * (t.1.map (linWeight c0 c1 T)).sum := by
    have h1 := abs_list_map_sum_le' t.1 v (fun k => η * linWeight c0 c1 T k)
      (fun s hs => hv s (hmid s hs).1)
    rwa [list_map_sum_mul_left'] at h1
  have habs_fin : |v t.2| ≤ η * linWeight c0 c1 T t.2 := hv t.2 hfin
  have hsum_le1 := linWeight_tuple_sum_le_one hT hc0 hc5 ht
  have habs_tot : |(t.1.map v).sum + v t.2| ≤ η := by
    calc |(t.1.map v).sum + v t.2|
        ≤ |(t.1.map v).sum| + |v t.2| := abs_add_le _ _
      _ ≤ η * (t.1.map (linWeight c0 c1 T)).sum + η * linWeight c0 c1 T t.2 :=
          add_le_add habs_mid habs_fin
      _ = η * ((t.1.map (linWeight c0 c1 T)).sum + linWeight c0 c1 T t.2) := by ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hsum_le1 hη0
      _ = η := mul_one η
  have ⟨hlo, hhi⟩ := abs_le.mp habs_tot
  unfold perturbedWeight
  constructor <;> nlinarith only [hlo, hhi, hw₀]

/-- Finishing-shell marginal lower bound under `linWeight c0 c1 T`. -/
theorem finMarginal_perturbedWeight_ge_linWeight {T0 T : ℕ} {U' : Finset ℕ}
    {Ω_bin : Finset (List ℕ × ℕ)} {w₀ : (List ℕ × ℕ) → ℝ} {v : ℕ → ℝ} {c0 c1 η : ℝ}
    (hsub : Ω_bin ⊆ strictTuples T0 T U')
    (hT : 0 < T) (hc0 : 0 ≤ c0) (hc5 : 5 * c0 + c1 ≤ 1) (hη0 : 0 ≤ η)
    (hv : ∀ k ∈ U', |v k| ≤ η * linWeight c0 c1 T k)
    (hw₀ : ∀ t ∈ Ω_bin, 0 ≤ w₀ t) (j : ℕ) :
    (1 - η) * finMarginal Ω_bin w₀ j ≤
      finMarginal Ω_bin (perturbedWeight w₀ v) j := by
  unfold finMarginal
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  have ht_mem := (Finset.mem_filter.mp ht).1
  exact (perturbed_weight_pos_and_le_linWeight hT hc0 hc5 hη0 hv (hsub ht_mem) (hw₀ t ht_mem)).1

/-- Ordered strict-max tuple family `(l, fin)` with `fin ∈ U'`, `fin_cut ≤ fin ≤ T`,
`l.length ∈ {1, 2, 3, 4}`, `l ∈ ordLists (U'.filter (· < cutoff fin)) m (T - fin)`. -/
def ordStrictTuples (T fin_cut : ℕ) (U' : Finset ℕ) (cutoff : ℕ → ℕ) :
    Finset (List ℕ × ℕ) :=
  (U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T)).biUnion fun fin =>
    ((Finset.Icc 1 4).biUnion fun m =>
      ordLists (U'.filter (· < cutoff fin)) m (T - fin)).map
      ⟨fun l => (l, fin), fun _ _ h => congrArg Prod.fst h⟩

/-- Ordered baseline weight `(1 / m!) * (∏ a) * b` on `ordStrictTuples`. -/
noncomputable def ordBaselineWeight (a b : ℕ → ℕ → ℝ) (t : List ℕ × ℕ) : ℝ :=
  (1 / ((t.1.length.factorial : ℕ) : ℝ)) * (t.1.map (a t.1.length)).prod * b t.1.length t.2

lemma mem_ordStrictTuples {T fin_cut : ℕ} {U' : Finset ℕ} {cutoff : ℕ → ℕ}
    {t : List ℕ × ℕ} :
    t ∈ ordStrictTuples T fin_cut U' cutoff ↔
      t.2 ∈ U' ∧ fin_cut ≤ t.2 ∧ t.2 ≤ T ∧
      1 ≤ t.1.length ∧ t.1.length ≤ 4 ∧
      t.1 ∈ ordLists (U'.filter (· < cutoff t.2)) t.1.length (T - t.2) := by
  unfold ordStrictTuples
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_map, Finset.mem_Icc]
  constructor
  · rintro ⟨fin, ⟨hfinU, hge, hle⟩, l, ⟨m, ⟨hm1, hm4⟩, hl⟩, hpair⟩
    have hlen : l.length = m := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).1
    rcases t with ⟨l', fin'⟩
    have hpair' : l = l' ∧ fin = fin' := Prod.mk.inj hpair
    rcases hpair' with ⟨rfl, rfl⟩
    subst hlen
    exact ⟨hfinU, hge, hle, hm1, hm4, hl⟩
  · rintro ⟨hfinU, hge, hle, h1, h4, hl⟩
    exact ⟨t.2, ⟨hfinU, hge, hle⟩, t.1, ⟨t.1.length, ⟨h1, h4⟩, hl⟩, Prod.eta t⟩

lemma ordStrictTuples_subset_strictTuples {T0 T fin_cut : ℕ} {U' : Finset ℕ}
    {cutoff : ℕ → ℕ} (hfin_cut : 25 * T0 / 100 ≤ fin_cut)
    (hcutoff : ∀ fin ∈ U', cutoff fin ≤ fin) :
    ordStrictTuples T fin_cut U' cutoff ⊆ strictTuples T0 T U' := by
  intro t ht
  rcases mem_ordStrictTuples.mp ht with ⟨hfinU, hge, hle, h1, h4, hl⟩
  have hmem := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2
  have hsum := (Finset.mem_filter.mp hl).2
  rw [mem_strictTuples]
  refine ⟨h1, h4, fun s hs => ?_, hfinU, le_trans hfin_cut hge, by omega⟩
  have ⟨hsU, hsc⟩ := Finset.mem_filter.mp (hmem s hs)
  exact ⟨hsU, lt_of_lt_of_le hsc (hcutoff t.2 hfinU)⟩

lemma ordStrictTuples_fin_ge {T fin_cut : ℕ} {U' : Finset ℕ} {cutoff : ℕ → ℕ}
    {t : List ℕ × ℕ} (ht : t ∈ ordStrictTuples T fin_cut U' cutoff) :
    fin_cut ≤ t.2 :=
  (mem_ordStrictTuples.mp ht).2.1

lemma sum_ordStrictTuples (T fin_cut : ℕ) (U' : Finset ℕ) (cutoff : ℕ → ℕ)
    (F : (List ℕ × ℕ) → ℝ) :
    ∑ t ∈ ordStrictTuples T fin_cut U' cutoff, F t =
      ∑ fin ∈ U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T),
        ∑ m ∈ Finset.Icc 1 4,
          ∑ l ∈ ordLists (U'.filter (· < cutoff fin)) m (T - fin), F (l, fin) := by
  unfold ordStrictTuples
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun fin _ => ?_
    rw [Finset.sum_map, Finset.sum_biUnion]
    · rfl
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      have h1 : l.length = m₁ := (mem_listsOfLen.mp (Finset.mem_filter.mp hl₁).1).1
      have h2 : l.length = m₂ := (mem_listsOfLen.mp (Finset.mem_filter.mp hl₂).1).1
      exact hne (h1.symm.trans h2)
  · intro fin₁ _ fin₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Finset.mem_map] at ht₁ ht₂
    rcases ht₁ with ⟨l₁, _, rfl⟩
    rcases ht₂ with ⟨l₂, _, hpair⟩
    exact hne (congrArg Prod.snd hpair).symm

/-- Exact equivalence between `ordStrictTuples` with `ordBaselineWeight` (`1/m!`) and
`sortedStrictTuples` with `sortedBaselineWeight` (`permWeight`) for every permutation-invariant
tuple functional `F`. -/
theorem sum_ordStrictTuples_ordBaselineWeight (T fin_cut : ℕ) (U' : Finset ℕ) (cutoff : ℕ → ℕ)
    (a b : ℕ → ℕ → ℝ) (F : (List ℕ × ℕ) → ℝ)
    (hF : ∀ l l' fin, l'.Perm l → F (l', fin) = F (l, fin)) :
    ∑ t ∈ ordStrictTuples T fin_cut U' cutoff, F t * ordBaselineWeight a b t =
      ∑ t ∈ sortedStrictTuples T fin_cut U' cutoff, F t * sortedBaselineWeight a b t := by
  rw [sum_ordStrictTuples, sum_sortedStrictTuples]
  refine Finset.sum_congr rfl fun fin _ => Finset.sum_congr rfl fun m _ => ?_
  have hperm := sum_sortedLists_permWeight_mul (U'.filter (· < cutoff fin)) m (T - fin)
    (fun l => F (l, fin) * (l.map (a m)).prod * b m fin)
    (fun l l' hp => by
      rw [← hF l' l fin hp, (hp.map (a m)).prod_eq])
  have hLHS :
      ∑ l ∈ ordLists (U'.filter (· < cutoff fin)) m (T - fin),
        F (l, fin) * ordBaselineWeight a b (l, fin) =
      (1 / ((m.factorial : ℕ) : ℝ)) *
        ∑ l ∈ ordLists (U'.filter (· < cutoff fin)) m (T - fin),
          F (l, fin) * (l.map (a m)).prod * b m fin := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlen : l.length = m := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).1
    unfold ordBaselineWeight
    rw [hlen]
    ring
  have hRHS :
      ∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
        F (l, fin) * sortedBaselineWeight a b (l, fin) =
      ∑ l ∈ sortedLists (U'.filter (· < cutoff fin)) m (T - fin),
        permWeight l * (F (l, fin) * (l.map (a m)).prod * b m fin) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlen : l.length = m := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).1
    unfold sortedBaselineWeight
    rw [hlen]
    ring
  rw [hLHS, hRHS, hperm]

theorem finMarginal_ordStrictTuples (T fin_cut : ℕ) (U' : Finset ℕ) (cutoff : ℕ → ℕ)
    (a b : ℕ → ℕ → ℝ) (j : ℕ) :
    finMarginal (ordStrictTuples T fin_cut U' cutoff) (ordBaselineWeight a b) j =
      finMarginal (sortedStrictTuples T fin_cut U' cutoff) (sortedBaselineWeight a b) j := by
  unfold finMarginal
  rw [Finset.sum_filter, Finset.sum_filter]
  have h1 : ∀ Ω : Finset (List ℕ × ℕ), ∀ w : (List ℕ × ℕ) → ℝ,
      (∑ t ∈ Ω, if t.2 = j then w t else 0) =
        ∑ t ∈ Ω, (if t.2 = j then (1 : ℝ) else 0) * w t := fun Ω w =>
    Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  rw [h1, h1]
  exact sum_ordStrictTuples_ordBaselineWeight T fin_cut U' cutoff a b
    (fun t => if t.2 = j then 1 else 0) (fun _ _ _ _ => rfl)

theorem marginal_ordStrictTuples (T fin_cut : ℕ) (U' : Finset ℕ) (cutoff : ℕ → ℕ)
    (a b : ℕ → ℕ → ℝ) (k : ℕ) :
    marginal (ordStrictTuples T fin_cut U' cutoff) (ordBaselineWeight a b) k =
      marginal (sortedStrictTuples T fin_cut U' cutoff) (sortedBaselineWeight a b) k := by
  unfold marginal
  exact sum_ordStrictTuples_ordBaselineWeight T fin_cut U' cutoff a b
    (fun t => ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ))
    (fun l l' fin hp => by rw [hp.count_eq])

theorem tupleGram_ordStrictTuples (T fin_cut : ℕ) (U' : Finset ℕ) (cutoff : ℕ → ℕ)
    (a b : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (k : ℕ) :
    tupleGram (ordStrictTuples T fin_cut U' cutoff) (ordBaselineWeight a b) v k =
      tupleGram (sortedStrictTuples T fin_cut U' cutoff) (sortedBaselineWeight a b) v k := by
  unfold tupleGram
  have h1 : ∀ Ω : Finset (List ℕ × ℕ), ∀ w : (List ℕ × ℕ) → ℝ,
      (∑ t ∈ Ω, ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * w t *
        ((t.1.map v).sum + v t.2)) =
      ∑ t ∈ Ω, (((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) *
        ((t.1.map v).sum + v t.2)) * w t := fun Ω w =>
    Finset.sum_congr rfl fun t _ => by ring
  rw [h1, h1]
  exact sum_ordStrictTuples_ordBaselineWeight T fin_cut U' cutoff a b
    (fun t => ((t.1.count k + if t.2 = k then 1 else 0 : ℕ) : ℝ) * ((t.1.map v).sum + v t.2))
    (fun l l' fin hp => by rw [hp.count_eq, (hp.map v).sum_eq])

theorem ordBaselineWeight_bounds_exp {T0 T fin_cut : ℕ} {U' : Finset ℕ} {cutoff : ℕ → ℕ}
    {a b : ℕ → ℕ → ℝ} {M_a M_b : ℕ → ℝ} {α C_w0 : ℝ}
    (hT0_pos : 0 < T0)
    (ha_nn : ∀ m ∈ Finset.Icc 1 4, ∀ s ∈ U', 0 ≤ a m s)
    (ha_le : ∀ m ∈ Finset.Icc 1 4, ∀ s ∈ U',
      a m s * Real.exp (α * (s : ℝ) / (T0 : ℝ)) ≤ M_a m / (T0 : ℝ))
    (hb_nn : ∀ m ∈ Finset.Icc 1 4, ∀ fin ∈ U', fin_cut ≤ fin → 0 ≤ b m fin)
    (hb_le : ∀ m ∈ Finset.Icc 1 4, ∀ fin ∈ U', fin_cut ≤ fin →
      b m fin * Real.exp (α * (fin : ℝ) / (T0 : ℝ)) ≤ M_b m)
    (hMa_nn : ∀ m ∈ Finset.Icc 1 4, 0 ≤ M_a m)
    (hcap : ∀ m ∈ Finset.Icc 1 4,
      (1 / ((m.factorial : ℕ) : ℝ)) * Real.exp (-(α * (T : ℝ) / (T0 : ℝ))) *
        (M_a m) ^ m * M_b m ≤ C_w0)
    {t : List ℕ × ℕ} (ht : t ∈ ordStrictTuples T fin_cut U' cutoff) :
    0 ≤ ordBaselineWeight a b t ∧
      ordBaselineWeight a b t ≤ C_w0 * (T0 : ℝ) ^ (-(t.1.length : ℤ)) := by
  rcases mem_ordStrictTuples.mp ht with ⟨hfinU, hge, hle, h1, h4, hl⟩
  set m := t.1.length
  have hm : m ∈ Finset.Icc 1 4 := Finset.mem_Icc.mpr ⟨h1, h4⟩
  have hmem_l : ∀ s ∈ t.1, s ∈ U' := fun s hs =>
    (Finset.mem_filter.mp ((mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2 s hs)).1
  have hsum_l : t.1.sum = T - t.2 := (Finset.mem_filter.mp hl).2
  have hsum_T : t.1.sum + t.2 = T := by omega
  have hT0_rpos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr hT0_pos
  have hfac_pos : (0 : ℝ) < ((m.factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hprod_nn : 0 ≤ (t.1.map (a m)).prod :=
    List.prod_nonneg fun y hy => by
      rcases List.mem_map.mp hy with ⟨s, hs, rfl⟩
      exact ha_nn m hm s (hmem_l s hs)
  have hb0 := hb_nn m hm t.2 hfinU hge
  unfold ordBaselineWeight
  refine ⟨mul_nonneg (mul_nonneg (div_nonneg zero_le_one hfac_pos.le) hprod_nn) hb0, ?_⟩
  -- Tilt product bound: `(l.map a).prod * exp(α * l.sum / T0) ≤ (M_a / T0)^m`.
  have htilt_prod :
      (t.1.map (a m)).prod * Real.exp (α * (t.1.sum : ℝ) / (T0 : ℝ)) ≤
        (M_a m / (T0 : ℝ)) ^ m := by
    have haux : ∀ l : List ℕ, (∀ s ∈ l, s ∈ U') →
        (l.map (a m)).prod * Real.exp (α * (l.sum : ℝ) / (T0 : ℝ)) ≤
          (M_a m / (T0 : ℝ)) ^ l.length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x tl ih =>
        intro hl'
        have hxU : x ∈ U' := hl' x (by simp)
        have htlU : ∀ s ∈ tl, s ∈ U' := fun s hs => hl' s (by simp [hs])
        have htl_nn : 0 ≤ (tl.map (a m)).prod * Real.exp (α * (tl.sum : ℝ) / (T0 : ℝ)) :=
          mul_nonneg (List.prod_nonneg fun y hy => by
            rcases List.mem_map.mp hy with ⟨s, hs, rfl⟩
            exact ha_nn m hm s (htlU s hs)) (Real.exp_pos _).le
        have hsplit : ((x :: tl).map (a m)).prod * Real.exp (α * ((x :: tl).sum : ℝ) / (T0 : ℝ)) =
            (a m x * Real.exp (α * (x : ℝ) / (T0 : ℝ))) *
              ((tl.map (a m)).prod * Real.exp (α * (tl.sum : ℝ) / (T0 : ℝ))) := by
          simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_add]
          have he : α * ((x : ℝ) + (tl.sum : ℝ)) / (T0 : ℝ) =
              α * (x : ℝ) / (T0 : ℝ) + α * (tl.sum : ℝ) / (T0 : ℝ) := by ring
          rw [he, Real.exp_add]
          ring
        rw [hsplit, List.length_cons, pow_succ']
        exact mul_le_mul (ha_le m hm x hxU) (ih htlU) htl_nn
          (div_nonneg (hMa_nn m hm) hT0_rpos.le)
    exact haux t.1 hmem_l
  have hexp_T :
      Real.exp (α * (t.1.sum : ℝ) / (T0 : ℝ)) * Real.exp (α * (t.2 : ℝ) / (T0 : ℝ)) =
        Real.exp (α * (T : ℝ) / (T0 : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    have hsumR : (t.1.sum : ℝ) + (t.2 : ℝ) = (T : ℝ) := by exact_mod_cast hsum_T
    rw [← hsumR]
    ring
  have hprod_fin_tilt :
      ((t.1.map (a m)).prod * b m t.2) * Real.exp (α * (T : ℝ) / (T0 : ℝ)) ≤
        (M_a m / (T0 : ℝ)) ^ m * M_b m := by
    have hrew : ((t.1.map (a m)).prod * b m t.2) * Real.exp (α * (T : ℝ) / (T0 : ℝ)) =
        ((t.1.map (a m)).prod * Real.exp (α * (t.1.sum : ℝ) / (T0 : ℝ))) *
          (b m t.2 * Real.exp (α * (t.2 : ℝ) / (T0 : ℝ))) := by
      rw [← hexp_T]; ring
    rw [hrew]
    exact mul_le_mul htilt_prod (hb_le m hm t.2 hfinU hge)
      (mul_nonneg hb0 (Real.exp_pos _).le)
      (pow_nonneg (div_nonneg (hMa_nn m hm) hT0_rpos.le) m)
  have hpow_eq : (M_a m / (T0 : ℝ)) ^ m = (M_a m) ^ m * (T0 : ℝ) ^ (-(m : ℤ)) := by
    rw [div_pow, div_eq_mul_inv, zpow_neg, zpow_natCast]
  have hcancel : Real.exp (α * (T : ℝ) / (T0 : ℝ)) *
      Real.exp (-(α * (T : ℝ) / (T0 : ℝ))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfac_nn : 0 ≤ (1 / ((m.factorial : ℕ) : ℝ)) * Real.exp (-(α * (T : ℝ) / (T0 : ℝ))) :=
    mul_nonneg (div_nonneg zero_le_one hfac_pos.le) (Real.exp_pos _).le
  have hstep := mul_le_mul_of_nonneg_left hprod_fin_tilt hfac_nn
  have hL : (1 / ((m.factorial : ℕ) : ℝ)) * Real.exp (-(α * (T : ℝ) / (T0 : ℝ))) *
      (((t.1.map (a m)).prod * b m t.2) * Real.exp (α * (T : ℝ) / (T0 : ℝ))) =
      (1 / ((m.factorial : ℕ) : ℝ)) * (t.1.map (a m)).prod * b m t.2 := by
    calc (1 / ((m.factorial : ℕ) : ℝ)) * Real.exp (-(α * (T : ℝ) / (T0 : ℝ))) *
          (((t.1.map (a m)).prod * b m t.2) * Real.exp (α * (T : ℝ) / (T0 : ℝ)))
        = (1 / ((m.factorial : ℕ) : ℝ)) * (t.1.map (a m)).prod * b m t.2 *
            (Real.exp (α * (T : ℝ) / (T0 : ℝ)) * Real.exp (-(α * (T : ℝ) / (T0 : ℝ)))) := by ring
      _ = (1 / ((m.factorial : ℕ) : ℝ)) * (t.1.map (a m)).prod * b m t.2 := by rw [hcancel, mul_one]
  rw [hL, hpow_eq] at hstep
  have hR : (1 / ((m.factorial : ℕ) : ℝ)) * Real.exp (-(α * (T : ℝ) / (T0 : ℝ))) *
      ((M_a m) ^ m * (T0 : ℝ) ^ (-(m : ℤ)) * M_b m) =
      ((1 / ((m.factorial : ℕ) : ℝ)) * Real.exp (-(α * (T : ℝ) / (T0 : ℝ))) *
        (M_a m) ^ m * M_b m) * (T0 : ℝ) ^ (-(m : ℤ)) := by ring
  rw [hR] at hstep
  exact le_trans hstep
    (mul_le_mul_of_nonneg_right (hcap m hm) (zpow_nonneg hT0_rpos.le _))

/-- Rational lower/upper exponential bounds via `Real.add_one_le_exp` (`N = 1024` squarings). -/
lemma exp_ge_pow_add_one {x : ℝ} (N : ℕ) (hN : 0 < N) (hx : 0 ≤ x) :
    (1 + x / (N : ℝ)) ^ N ≤ Real.exp x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : 1 + x / (N : ℝ) ≤ Real.exp (x / (N : ℝ)) := by
    have := Real.add_one_le_exp (x / (N : ℝ))
    linarith
  have h2 : 0 ≤ 1 + x / (N : ℝ) := by
    have := div_nonneg hx hNpos.le
    linarith
  calc (1 + x / (N : ℝ)) ^ N
      ≤ (Real.exp (x / (N : ℝ))) ^ N := pow_le_pow_left₀ h2 h1 N
    _ = Real.exp ((N : ℝ) * (x / (N : ℝ))) := (Real.exp_nat_mul _ N).symm
    _ = Real.exp x := by rw [mul_div_cancel₀ _ hNpos.ne']

lemma exp_le_inv_pow_sub_one {x : ℝ} (N : ℕ) (hN : 0 < N) (hx_lt : x < (N : ℝ)) :
    Real.exp x ≤ ((1 - x / (N : ℝ))⁻¹) ^ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpos : 0 < 1 - x / (N : ℝ) := by
    rw [sub_pos, div_lt_one hNpos]
    exact hx_lt
  have h1 : 1 - x / (N : ℝ) ≤ Real.exp (-(x / (N : ℝ))) := by
    have := Real.add_one_le_exp (-(x / (N : ℝ)))
    linarith
  have h2 : Real.exp (x / (N : ℝ)) ≤ (1 - x / (N : ℝ))⁻¹ := by
    have hinv := inv_anti₀ hpos h1
    rwa [Real.exp_neg, inv_inv] at hinv
  calc Real.exp x
      = Real.exp ((N : ℝ) * (x / (N : ℝ))) := by rw [mul_div_cancel₀ _ hNpos.ne']
    _ = (Real.exp (x / (N : ℝ))) ^ N := Real.exp_nat_mul _ N
    _ ≤ ((1 - x / (N : ℝ))⁻¹) ^ N := pow_le_pow_left₀ (Real.exp_pos _).le h2 N

/-! ### Section 2: M-Matrix Super-Solution Solver -/

/-- Sharp coordinate-wise super-solution solver on a finite index space `ι`:
if `z > 0`, `ρ < 1`, `Kz i ≤ ρ * z i`, `b_tot i + Kz i ≤ z i`, `|(A_op dR) i| ≤ b_tot i`, and
`|(v - A_op (M_op v)) i| ≤ C * Kz i` whenever `∀ j, |v j| ≤ C * z j`,
then there exists `v : ι → ℝ` with `M_op v = dR` and `∀ i, |v i| ≤ z i`. -/
theorem solve_of_super_solution {ι : Type*} [Fintype ι]
    (M_op A_op : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (dR : ι → ℝ)
    (z Kz b_tot : ι → ℝ) {ρ : ℝ}
    (hz : ∀ i, 0 < z i) (hρ : ρ < 1)
    (hKz_le : ∀ i, Kz i ≤ ρ * z i)
    (hsuper : ∀ i, b_tot i + Kz i ≤ z i)
    (hcontract : ∀ (v : ι → ℝ) (C : ℝ), 0 ≤ C → (∀ j, |v j| ≤ C * z j) →
      ∀ i, |(v - A_op (M_op v)) i| ≤ C * Kz i)
    (hrhs : ∀ i, |(A_op dR) i| ≤ b_tot i) :
    ∃ v : ι → ℝ, M_op v = dR ∧ ∀ i, |v i| ≤ z i := by
  by_cases hne : Nonempty ι
  · have huniv : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    let wnorm : (ι → ℝ) → ℝ := fun v => Finset.univ.sup' huniv (fun i => |v i| / z i)
    have hwnorm_nn : ∀ v, 0 ≤ wnorm v := by
      intro v
      rcases hne with ⟨i₀⟩
      exact le_trans (div_nonneg (abs_nonneg _) (hz i₀).le)
        (Finset.le_sup' (f := fun i => |v i| / z i) (Finset.mem_univ i₀))
    have hle_wnorm : ∀ v i, |v i| ≤ wnorm v * z i := by
      intro v i
      exact (div_le_iff₀ (hz i)).mp
        (Finset.le_sup' (f := fun j => |v j| / z j) (Finset.mem_univ i))
    have hwnorm_le : ∀ v B, (∀ i, |v i| ≤ B * z i) → wnorm v ≤ B := by
      intro v B hB
      refine Finset.sup'_le huniv _ fun i _ => (div_le_iff₀ (hz i)).mpr (hB i)
    -- Step 1: Injectivity of `M_op`.
    have hinj : Function.Injective M_op := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hsub : v - A_op (M_op v) = v := by rw [hv, map_zero, sub_zero]
      have hbound : ∀ i, |v i| ≤ (ρ * wnorm v) * z i := by
        intro i
        have h1 := hcontract v (wnorm v) (hwnorm_nn v) (hle_wnorm v) i
        rw [hsub] at h1
        have h2 : wnorm v * Kz i ≤ wnorm v * (ρ * z i) :=
          mul_le_mul_of_nonneg_left (hKz_le i) (hwnorm_nn v)
        linarith
      have hC_le : wnorm v ≤ ρ * wnorm v := hwnorm_le v (ρ * wnorm v) hbound
      have hC_zero : wnorm v = 0 := by nlinarith only [hC_le, hρ, hwnorm_nn v]
      ext i
      have h0 : |v i| ≤ 0 := by
        have := hle_wnorm v i
        rw [hC_zero, zero_mul] at this
        exact this
      exact abs_nonpos_iff.mp h0
    -- Step 2: Surjectivity gives `M_op v = dR`.
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hinj dR
    -- Step 3: Sharp super-solution bound `wnorm v ≤ 1`.
    have hC_le_one : wnorm v ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hbound : ∀ i, |v i| ≤ (1 + (wnorm v - 1) * ρ) * z i := by
        intro i
        have hsplit : v i = (v - A_op (M_op v)) i + (A_op dR) i := by simp [hv]
        have h1 := hcontract v (wnorm v) (hwnorm_nn v) (hle_wnorm v) i
        have h2 := hrhs i
        have h3 := hsuper i
        have h4 : (wnorm v - 1) * Kz i ≤ (wnorm v - 1) * (ρ * z i) :=
          mul_le_mul_of_nonneg_left (hKz_le i) (by linarith)
        have htri : |v i| ≤ wnorm v * Kz i + b_tot i := by
          rw [hsplit]
          exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
        nlinarith only [htri, h3, h4]
      have hle' : wnorm v ≤ 1 + (wnorm v - 1) * ρ := hwnorm_le v _ hbound
      nlinarith only [hle', hgt, hρ]
    refine ⟨v, hv, fun i => ?_⟩
    have h1 := hle_wnorm v i
    have h2 : wnorm v * z i ≤ 1 * z i := mul_le_mul_of_nonneg_right hC_le_one (hz i).le
    linarith
  · refine ⟨0, ?_, fun i => (hne ⟨i⟩).elim⟩
    ext i
    exact (hne ⟨i⟩).elim

/-- Convert a super-solution on `ordStrictTuples` into a solved bin weight function `W_bin`
meeting the `19400` weight cap, exact residual marginal `R'`, and `(1/1000) * R j` finishing
marginal lower bound on `U'`. -/
theorem solve_bin_of_super_solution {T0 T fin_cut : ℕ} {U' : Finset ℕ} {R R' : ℕ → ℝ}
    {Ω_bin : Finset (List ℕ × ℕ)} {w₀ : (List ℕ × ℕ) → ℝ}
    (A_op : (U' → ℝ) →ₗ[ℝ] (U' → ℝ))
    (z Kz b_tot : U' → ℝ) {c0 c1 ρ η C_w0 : ℝ}
    (hT : 0 < T) (_hT0 : 0 < T0)
    (hc0 : 0 ≤ c0) (hc5 : 5 * c0 + c1 ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hρ : ρ < 1)
    (hC_cap : (1 + η) * C_w0 ≤ 19400)
    (hsub : Ω_bin ⊆ strictTuples T0 T U')
    (hw₀ : ∀ t ∈ Ω_bin, 0 ≤ w₀ t ∧ w₀ t ≤ C_w0 * (T0 : ℝ) ^ (-(t.1.length : ℤ)))
    (hz : ∀ i, 0 < z i)
    (hz_le : ∀ i : U', z i ≤ η * linWeight c0 c1 T i.1)
    (hKz_le : ∀ i, Kz i ≤ ρ * z i)
    (hsuper : ∀ i, b_tot i + Kz i ≤ z i)
    (hcontract : ∀ (v : U' → ℝ) (C : ℝ), 0 ≤ C → (∀ j, |v j| ≤ C * z j) →
      ∀ i, |(v - A_op (tupleGramLinear Ω_bin w₀ U' v)) i| ≤ C * Kz i)
    (hrhs : ∀ i : U', |(A_op (fun j : U' => R' j.1 - marginal Ω_bin w₀ j.1)) i| ≤ b_tot i)
    (hfin_margin : ∀ j ∈ U', fin_cut ≤ j →
      (1 / 1000 : ℝ) * R j ≤ (1 - η) * finMarginal Ω_bin w₀ j) :
    ∃ W_bin : (List ℕ × ℕ) → ℝ,
      (∀ t ∈ Ω_bin, 0 ≤ W_bin t ∧ W_bin t ≤ 19400 * (T0 : ℝ) ^ (-(t.1.length : ℤ))) ∧
      (∀ k ∈ U', marginal Ω_bin W_bin k = R' k) ∧
      (∀ j ∈ U', fin_cut ≤ j → (1 / 1000 : ℝ) * R j ≤ finMarginal Ω_bin W_bin j) := by
  obtain ⟨v, hv_eq, hv_bd⟩ := solve_of_super_solution
    (tupleGramLinear Ω_bin w₀ U') A_op
    (fun j : U' => R' j.1 - marginal Ω_bin w₀ j.1)
    z Kz b_tot hz hρ hKz_le hsuper hcontract hrhs
  have hv_ext : ∀ k ∈ U', |extendByZero U' v k| ≤ η * linWeight c0 c1 T k := by
    intro k hk
    simp only [extendByZero, dite_eq_left hk]
    exact le_trans (hv_bd ⟨k, hk⟩) (hz_le ⟨k, hk⟩)
  refine ⟨perturbedWeight w₀ (extendByZero U' v), ?_, ?_, ?_⟩
  · intro t ht
    have ⟨hlo, hhi⟩ := perturbed_weight_pos_and_le_linWeight hT hc0 hc5 hη0 hv_ext
      (hsub ht) (hw₀ t ht).1
    have hpow_nn : (0 : ℝ) ≤ (T0 : ℝ) ^ (-(t.1.length : ℤ)) :=
      zpow_nonneg (Nat.cast_nonneg T0) _
    refine ⟨le_trans (mul_nonneg (by linarith) (hw₀ t ht).1) hlo, ?_⟩
    calc perturbedWeight w₀ (extendByZero U' v) t
        ≤ (1 + η) * w₀ t := hhi
      _ ≤ (1 + η) * (C_w0 * (T0 : ℝ) ^ (-(t.1.length : ℤ))) :=
          mul_le_mul_of_nonneg_left (hw₀ t ht).2 (by linarith)
      _ = ((1 + η) * C_w0) * (T0 : ℝ) ^ (-(t.1.length : ℤ)) := by ring
      _ ≤ 19400 * (T0 : ℝ) ^ (-(t.1.length : ℤ)) :=
          mul_le_mul_of_nonneg_right hC_cap hpow_nn
  · intro k hk
    rw [marginal_perturbedWeight]
    have hgram : tupleGram Ω_bin w₀ (extendByZero U' v) k = R' k - marginal Ω_bin w₀ k :=
      congrFun hv_eq ⟨k, hk⟩
    rw [hgram]
    ring
  · intro j hj hge
    exact le_trans (hfin_margin j hj hge)
      (finMarginal_perturbedWeight_ge_linWeight hsub hT hc0 hc5 hη0 hv_ext
        (fun t ht => (hw₀ t ht).1) j)

/-! ### Section 3: Discrete Hermite-Hadamard Convexity & Exact B-Spline Interval Enclosure -/

/-- Target shell profile `R₁*(b) = 1 / b - 1 / (1 - b)` on Band 1 (`0 < b < 1/2`). -/
noncomputable def Rstar1 (b : ℝ) : ℝ := 1 / b - 1 / (1 - b)

/-- Target shell profile `R₃*(b) = (9875 / 10000) / b` on Band 3 (`b > 0`). -/
noncomputable def Rstar3 (b : ℝ) : ℝ := (9875 / 10000 : ℝ) / b

lemma Rstar1_eq_band1 (b : ℝ) (hb : b ≠ 0) :
    Rstar1 b = (1 - b / (1 - b)) / b := by
  unfold Rstar1
  field_simp [hb]

lemma Rstar1_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b < 1) :
    Rstar1 b ≤ Rstar1 a := by
  unfold Rstar1
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have h1 : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hab
  have h2 : 1 / (1 - a) ≤ 1 / (1 - b) := one_div_le_one_div_of_le h1b (by linarith)
  linarith

lemma Rstar3_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Rstar3 b ≤ Rstar3 a := by
  unfold Rstar3
  have h1 : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hab
  have heq1 : (9875 / 10000 : ℝ) / b = (9875 / 10000 : ℝ) * (1 / b) := by ring
  have heq2 : (9875 / 10000 : ℝ) / a = (9875 / 10000 : ℝ) * (1 / a) := by ring
  rw [heq1, heq2]
  nlinarith

lemma Rstar1_midpoint_le {x y : ℝ} (hx0 : 0 < x) (hy0 : 0 < y) (hx5 : x < 1 / 2) (hy5 : y < 1 / 2) :
    2 * Rstar1 ((x + y) / 2) ≤ Rstar1 x + Rstar1 y := by
  unfold Rstar1
  set m := (x + y) / 2 with hm_def
  have hm0 : 0 < m := by rw [hm_def]; linarith
  have hm5 : m < 1 / 2 := by rw [hm_def]; linarith
  have h1x : 0 < 1 - x := by linarith
  have h1y : 0 < 1 - y := by linarith
  have h1m : 0 < 1 - m := by linarith
  have hdiff1 : 1 / x + 1 / y - 2 / m = (x - y) ^ 2 / (2 * x * y * m) := by
    have hxy : x + y = 2 * m := by rw [hm_def]; ring
    field_simp [hx0.ne', hy0.ne', hm0.ne']
    nlinarith [hxy]
  have hdiff2 : 1 / (1 - x) + 1 / (1 - y) - 2 / (1 - m) =
      (x - y) ^ 2 / (2 * (1 - x) * (1 - y) * (1 - m)) := by
    have hxy : (1 - x) + (1 - y) = 2 * (1 - m) := by rw [hm_def]; ring
    field_simp [h1x.ne', h1y.ne', h1m.ne']
    nlinarith [hxy]
  have hprod_lt : 2 * x * y * m ≤ 2 * (1 - x) * (1 - y) * (1 - m) := by
    have h1 : x * y ≤ (1 - x) * (1 - y) := by nlinarith
    have h2 : 0 ≤ x * y := by positivity
    nlinarith
  have hden_pos : 0 < 2 * x * y * m := by positivity
  have hcmp : (x - y) ^ 2 / (2 * (1 - x) * (1 - y) * (1 - m)) ≤
      (x - y) ^ 2 / (2 * x * y * m) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hprod_lt
  have h2m : 2 * (1 / m) = 2 / m := by ring
  have h2m' : 2 * (1 / (1 - m)) = 2 / (1 - m) := by ring
  linarith only [hdiff1, hdiff2, hcmp, h2m, h2m']

lemma Rstar1_secant_le {a x b : ℝ} (ha0 : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (hb5 : b < 1 / 2) :
    (b - a) * Rstar1 x ≤ (b - x) * Rstar1 a + (x - a) * Rstar1 b := by
  unfold Rstar1
  have hx0 : 0 < x := lt_of_lt_of_le ha0 hax
  have hb0 : 0 < b := lt_of_lt_of_le hx0 hxb
  have h1a : 0 < 1 - a := by linarith
  have h1x : 0 < 1 - x := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hdiff1 : (b - x) * (1 / a) + (x - a) * (1 / b) - (b - a) * (1 / x) =
      (b - a) * (x - a) * (b - x) / (a * b * x) := by
    field_simp [ha0.ne', hx0.ne', hb0.ne']
    ring
  have hdiff2 : (b - x) * (1 / (1 - a)) + (x - a) * (1 / (1 - b)) - (b - a) * (1 / (1 - x)) =
      (b - a) * (x - a) * (b - x) / ((1 - a) * (1 - b) * (1 - x)) := by
    field_simp [h1a.ne', h1x.ne', h1b.ne']
    ring
  have hnum_nn : 0 ≤ (b - a) * (x - a) * (b - x) := by
    have h1 : 0 ≤ b - a := by linarith
    have h2 : 0 ≤ x - a := by linarith
    have h3 : 0 ≤ b - x := by linarith
    positivity
  have hprod_le : a * b * x ≤ (1 - a) * (1 - b) * (1 - x) := by
    have h1 : a * b ≤ (1 - a) * (1 - b) := by nlinarith
    have h2 : 0 ≤ a * b := by positivity
    nlinarith
  have hden_pos : 0 < a * b * x := by positivity
  have hcmp : (b - a) * (x - a) * (b - x) / ((1 - a) * (1 - b) * (1 - x)) ≤
      (b - a) * (x - a) * (b - x) / (a * b * x) :=
    div_le_div_of_nonneg_left hnum_nn hden_pos hprod_le
  linarith

lemma Rstar3_midpoint_le {x y : ℝ} (hx0 : 0 < x) (hy0 : 0 < y) :
    2 * Rstar3 ((x + y) / 2) ≤ Rstar3 x + Rstar3 y := by
  unfold Rstar3
  have hm0 : 0 < (x + y) / 2 := by linarith
  have hinv : 2 / ((x + y) / 2) ≤ 1 / x + 1 / y := by
    have heq : 1 / x + 1 / y - 2 / ((x + y) / 2) = (x - y) ^ 2 / (x * y * (x + y)) := by
      field_simp [hx0.ne', hy0.ne', hm0.ne']
      ring
    have hnn : 0 ≤ 1 / x + 1 / y - 2 / ((x + y) / 2) := by
      rw [heq]; positivity
    linarith
  have h1 : 2 * ((9875 / 10000 : ℝ) / ((x + y) / 2)) = (9875 / 10000 : ℝ) * (2 / ((x + y) / 2)) := by
    ring
  have h2 : (9875 / 10000 : ℝ) / x + (9875 / 10000 : ℝ) / y =
      (9875 / 10000 : ℝ) * (1 / x + 1 / y) := by ring
  rw [h1, h2]
  nlinarith

lemma Rstar3_secant_le {a x b : ℝ} (ha0 : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    (b - a) * Rstar3 x ≤ (b - x) * Rstar3 a + (x - a) * Rstar3 b := by
  unfold Rstar3
  have hx0 : 0 < x := lt_of_lt_of_le ha0 hax
  have hb0 : 0 < b := lt_of_lt_of_le hx0 hxb
  have hdiff : (b - x) * (1 / a) + (x - a) * (1 / b) - (b - a) * (1 / x) =
      (b - a) * (x - a) * (b - x) / (a * b * x) := by
    field_simp [ha0.ne', hx0.ne', hb0.ne']
    ring
  have hnn : 0 ≤ (b - a) * (x - a) * (b - x) / (a * b * x) := by
    have h1 : 0 ≤ b - a := by linarith
    have h2 : 0 ≤ x - a := by linarith
    have h3 : 0 ≤ b - x := by linarith
    positivity
  have hinv : (b - a) * (1 / x) ≤ (b - x) * (1 / a) + (x - a) * (1 / b) := by linarith
  have he1 : (b - a) * ((9875 / 10000 : ℝ) / x) = (9875 / 10000 : ℝ) * ((b - a) * (1 / x)) := by ring
  have he2 : (b - x) * ((9875 / 10000 : ℝ) / a) + (x - a) * ((9875 / 10000 : ℝ) / b) =
      (9875 / 10000 : ℝ) * ((b - x) * (1 / a) + (x - a) * (1 / b)) := by ring
  rw [he1, he2]
  nlinarith

/-- Discrete Hermite-Hadamard inequality on any arithmetic grid `r ∈ range h`, `x r = L + r * d`:
for any midpoint- and secant-convex `f`,
`h * f (L + ((h - 1)/2) * d) ≤ ∑ r ∈ range h, f (L + r * d) ≤ (h / 2) * (f L + f (L + (h - 1) * d))`. -/
theorem discrete_hermite_hadamard (f : ℝ → ℝ) (L d : ℝ) (h : ℕ) (hh : 1 ≤ h) (hd : 0 < d)
    (hmid : ∀ r < h, 2 * f (L + (((h - 1 : ℕ) : ℝ) / 2) * d) ≤
      f (L + (r : ℝ) * d) + f (L + (((h - 1 - r : ℕ) : ℝ)) * d))
    (hsec : ∀ r < h, (((h - 1 : ℕ) : ℝ) * d) * f (L + (r : ℝ) * d) ≤
      (((h - 1 - r : ℕ) : ℝ) * d) * f L +
        ((r : ℝ) * d) * f (L + ((h - 1 : ℕ) : ℝ) * d)) :
    (h : ℝ) * f (L + (((h - 1 : ℕ) : ℝ) / 2) * d) ≤
      ∑ r ∈ Finset.range h, f (L + (r : ℝ) * d) ∧
    ∑ r ∈ Finset.range h, f (L + (r : ℝ) * d) ≤
      ((h : ℝ) / 2) * (f L + f (L + ((h - 1 : ℕ) : ℝ) * d)) := by
  constructor
  · -- Lower bound via pairing `r` with `h - 1 - r`.
    have hrev : ∑ r ∈ Finset.range h, f (L + ((h - 1 - r : ℕ) : ℝ) * d) =
        ∑ r ∈ Finset.range h, f (L + (r : ℝ) * d) := by
      refine Finset.sum_bij (fun r _ => h - 1 - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_range] at hr₁ hr₂; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨h - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have h2sum : 2 * (h : ℝ) * f (L + (((h - 1 : ℕ) : ℝ) / 2) * d) ≤
        2 * ∑ r ∈ Finset.range h, f (L + (r : ℝ) * d) := by
      calc 2 * (h : ℝ) * f (L + (((h - 1 : ℕ) : ℝ) / 2) * d)
          = ∑ _r ∈ Finset.range h, (2 * f (L + (((h - 1 : ℕ) : ℝ) / 2) * d)) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ r ∈ Finset.range h,
              (f (L + (r : ℝ) * d) + f (L + ((h - 1 - r : ℕ) : ℝ) * d)) :=
              Finset.sum_le_sum fun r hr => hmid r (Finset.mem_range.mp hr)
        _ = (∑ r ∈ Finset.range h, f (L + (r : ℝ) * d)) +
            (∑ r ∈ Finset.range h, f (L + ((h - 1 - r : ℕ) : ℝ) * d)) :=
              Finset.sum_add_distrib
        _ = 2 * ∑ r ∈ Finset.range h, f (L + (r : ℝ) * d) := by rw [hrev]; ring
    linarith
  · -- Upper bound via secant inequality.
    by_cases hh1 : h = 1
    · subst hh1; simp; linarith
    · have hm1_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) * d :=
        mul_pos (Nat.cast_pos.mpr (by omega)) hd
      have hsum_r : ∑ r ∈ Finset.range h, (r : ℝ) = (h : ℝ) * ((h - 1 : ℕ) : ℝ) / 2 := by
        have hnat : 2 * ∑ r ∈ Finset.range h, r = h * (h - 1) := by
          have := Finset.sum_range_id_mul_two h
          linarith
        have hR : ((2 * ∑ r ∈ Finset.range h, r : ℕ) : ℝ) = ((h * (h - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hR
        linarith
      have hsum_rev : ∑ r ∈ Finset.range h, ((h - 1 - r : ℕ) : ℝ) =
          (h : ℝ) * ((h - 1 : ℕ) : ℝ) / 2 := by
        have hrev : ∑ r ∈ Finset.range h, ((h - 1 - r : ℕ) : ℝ) =
            ∑ r ∈ Finset.range h, (r : ℝ) := by
          refine Finset.sum_bij (fun r _ => h - 1 - r) ?_ ?_ ?_ ?_
          · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
          · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_range] at hr₁ hr₂; omega
          · intro r hr; rw [Finset.mem_range] at hr
            exact ⟨h - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        rw [hrev, hsum_r]
      have hmul_le : (((h - 1 : ℕ) : ℝ) * d) * ∑ r ∈ Finset.range h, f (L + (r : ℝ) * d) ≤
          (((h - 1 : ℕ) : ℝ) * d) * (((h : ℝ) / 2) * (f L + f (L + ((h - 1 : ℕ) : ℝ) * d))) := by
        calc (((h - 1 : ℕ) : ℝ) * d) * ∑ r ∈ Finset.range h, f (L + (r : ℝ) * d)
            = ∑ r ∈ Finset.range h, (((h - 1 : ℕ) : ℝ) * d) * f (L + (r : ℝ) * d) :=
                Finset.mul_sum ..
          _ ≤ ∑ r ∈ Finset.range h,
                ((((h - 1 - r : ℕ) : ℝ) * d) * f L +
                  ((r : ℝ) * d) * f (L + ((h - 1 : ℕ) : ℝ) * d)) :=
                Finset.sum_le_sum fun r hr => hsec r (Finset.mem_range.mp hr)
          _ = (∑ r ∈ Finset.range h, ((h - 1 - r : ℕ) : ℝ)) * (d * f L) +
              (∑ r ∈ Finset.range h, (r : ℝ)) * (d * f (L + ((h - 1 : ℕ) : ℝ) * d)) := by
                rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
                congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
          _ = (((h - 1 : ℕ) : ℝ) * d) *
                (((h : ℝ) / 2) * (f L + f (L + ((h - 1 : ℕ) : ℝ) * d))) := by
                rw [hsum_rev, hsum_r]; ring
      exact le_of_mul_le_mul_left hmul_le hm1_pos

/-- Exact polynomial chord error for any cubic `g(s) = p*s^3 + q*s^2 + r*s + u` on `s ∈ [a, b]`:
`|g s - L s| ≤ (D2 / 8) * (b - a)^2` whenever `|6*p*t + 2*q| ≤ D2` for `t ∈ {a, b, s}`. -/
theorem cubic_chord_error_le {p q r u a b s D2 : ℝ}
    (has : a ≤ s) (hsb : s ≤ b) (_hD2 : 0 ≤ D2)
    (ha2 : |6 * p * a + 2 * q| ≤ D2)
    (hb2 : |6 * p * b + 2 * q| ≤ D2)
    (hs2 : |6 * p * s + 2 * q| ≤ D2) :
    let g := fun t => p * t ^ 3 + q * t ^ 2 + r * t + u
    min (g a) (g b) - (D2 / 8) * (b - a) ^ 2 ≤ g s ∧
    g s ≤ max (g a) (g b) + (D2 / 8) * (b - a) ^ 2 := by
  intro g
  by_cases hab : a = b
  · have hsa : s = a := by linarith
    subst hab; subst hsa
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, add_zero, min_self,
      max_self, le_refl, and_self]
  · have hba_pos : 0 < b - a := by
      have : a ≤ b := le_trans has hsb
      exact lt_of_le_of_ne (sub_nonneg.mpr this) (Ne.symm (sub_ne_zero.mpr (Ne.symm hab)))
    set L := ((b - s) * g a + (s - a) * g b) / (b - a)
    have hL_ge : min (g a) (g b) ≤ L := by
      rw [le_div_iff₀ hba_pos]
      have h1 : (b - s) * min (g a) (g b) ≤ (b - s) * g a :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      have h2 : (s - a) * min (g a) (g b) ≤ (s - a) * g b :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      linarith
    have hL_le : L ≤ max (g a) (g b) := by
      rw [div_le_iff₀ hba_pos]
      have h1 : (b - s) * g a ≤ (b - s) * max (g a) (g b) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      have h2 : (s - a) * g b ≤ (s - a) * max (g a) (g b) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
      linarith
    have hid : g s - L = (s - a) * (s - b) * (p * (s + a + b) + q) := by
      dsimp only [L, g]
      field_simp [hba_pos.ne']
      ring
    have hmid_bd : |p * (s + a + b) + q| ≤ D2 / 2 := by
      have h6 : 6 * (p * (s + a + b) + q) =
          (6 * p * s + 2 * q) + (6 * p * a + 2 * q) + (6 * p * b + 2 * q) := by ring
      have htri : |6 * (p * (s + a + b) + q)| ≤ 3 * D2 := by
        rw [h6]
        have t1 := abs_add_le ((6 * p * s + 2 * q) + (6 * p * a + 2 * q)) (6 * p * b + 2 * q)
        have t2 := abs_add_le (6 * p * s + 2 * q) (6 * p * a + 2 * q)
        linarith
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at htri
      linarith
    have hprod_bd : |(s - a) * (s - b)| ≤ (b - a) ^ 2 / 4 := by
      have hneg : (s - a) * (s - b) = -((s - a) * (b - s)) := by ring
      rw [hneg, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
      nlinarith [sq_nonneg ((s - a) - (b - s))]
    have herr : |g s - L| ≤ (D2 / 8) * (b - a) ^ 2 := by
      rw [hid, abs_mul]
      calc |(s - a) * (s - b)| * |p * (s + a + b) + q|
          ≤ ((b - a) ^ 2 / 4) * (D2 / 2) :=
            mul_le_mul hprod_bd hmid_bd (abs_nonneg _) (by positivity)
        _ = (D2 / 8) * (b - a) ^ 2 := by ring
    have ⟨hlo, hhi⟩ := abs_le.mp herr
    constructor <;> linarith

/-- Explicit local polynomial representation of a finite B-spline combination
`∑ t ∈ range M, c t * M_r (x - t)` on any unit cell `x = n + s` with `s ∈ [0, 1]`:
- `r = 2`: affine in `s` (`D2 = 0`),
- `r = 3`: quadratic in `s` with constant `g''(s) = c(n-2) - 2*c(n-1) + c(n)`,
- `r = 4`: cubic in `s` with `g''(s) = (1-s)*(c(n-3)-2*c(n-2)+c(n-1)) + s*(c(n-2)-2*c(n-1)+c(n))`.
Here `c` is extended by `0` on `ℤ \ [0, M)`. -/
def coeffZ (M : ℕ) (c : ℕ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k ∧ k < M then c k.toNat else 0

lemma bspline_sum_unit_two (M : ℕ) (c : ℕ → ℝ) (n : ℤ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ t ∈ Finset.range M, c t * cardinalBSpline 2 ((n : ℝ) + s - (t : ℝ)) =
      coeffZ M c (n - 1) * (1 - s) + coeffZ M c n * s := by
  -- Helper: evaluate `cardinalBSpline 2` on `[0, 1]` and `[1, 2]`.
  have hM2_01 : cardinalBSpline 2 s = s := by
    unfold cardinalBSpline
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      Nat.factorial, Nat.choose, Nat.reduceAdd, pow_zero, pow_one, one_mul, Nat.cast_one,
      Nat.cast_zero, Nat.cast_ofNat, sub_zero]
    rw [max_eq_right hs0, max_eq_left (by linarith : s - 1 ≤ 0),
      max_eq_left (by linarith : s - 2 ≤ 0)]
    ring
  have hM2_12 : cardinalBSpline 2 (1 + s) = 1 - s := by
    unfold cardinalBSpline
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      Nat.factorial, Nat.choose, Nat.reduceAdd, pow_zero, pow_one, one_mul, Nat.cast_one,
      Nat.cast_zero, Nat.cast_ofNat, sub_zero]
    rw [max_eq_right (by linarith : 0 ≤ 1 + s), max_eq_right (by linarith : 0 ≤ 1 + s - 1),
      max_eq_left (by linarith : 1 + s - 2 ≤ 0)]
    ring
  have hzero : ∀ t : ℕ, (t : ℤ) ≠ n → (t : ℤ) ≠ n - 1 →
      cardinalBSpline 2 ((n : ℝ) + s - (t : ℝ)) = 0 := by
    intro t ht0 ht1
    apply cardinalBSpline_eq_zero_of_not_mem (Or.inl rfl)
    by_cases hgt : n + 1 ≤ (t : ℤ)
    · left
      have : (n : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hgt
      linarith
    · right
      have hle : (t : ℤ) ≤ n - 2 := by omega
      have : (t : ℝ) ≤ (n : ℝ) - 2 := by exact_mod_cast hle
      norm_num; linarith
  -- Rewrite sum over `range M` into the two potential active indices `n - 1` and `n`.
  have hterm : ∀ k : ℤ,
      (if 0 ≤ k ∧ k < M then c k.toNat * cardinalBSpline 2 ((n : ℝ) + s - (k : ℝ)) else 0) =
      coeffZ M c k * cardinalBSpline 2 ((n : ℝ) + s - (k : ℝ)) := by
    intro k; unfold coeffZ; split_ifs <;> simp
  have hsum_eq :
      ∑ t ∈ Finset.range M, c t * cardinalBSpline 2 ((n : ℝ) + s - (t : ℝ)) =
      coeffZ M c (n - 1) * cardinalBSpline 2 ((n : ℝ) + s - ((n - 1 : ℤ) : ℝ)) +
      coeffZ M c n * cardinalBSpline 2 ((n : ℝ) + s - (n : ℝ)) := by
    have hsplit :
        ∑ t ∈ Finset.range M, c t * cardinalBSpline 2 ((n : ℝ) + s - (t : ℝ)) =
        (∑ t ∈ Finset.range M,
          if (t : ℤ) = n - 1 then c t * cardinalBSpline 2 ((n : ℝ) + s - (t : ℝ)) else 0) +
        (∑ t ∈ Finset.range M,
          if (t : ℤ) = n then c t * cardinalBSpline 2 ((n : ℝ) + s - (t : ℝ)) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h1 : (t : ℤ) = n - 1
      · have h2 : (t : ℤ) ≠ n := by omega
        rw [ite_eq_left h1, ite_eq_right h2, add_zero]
      · by_cases h2 : (t : ℤ) = n
        · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
        · rw [ite_eq_right h1, ite_eq_right h2, hzero t h2 h1, mul_zero, add_zero]
    rw [hsplit]
    have heval_k : ∀ k : ℤ,
        (∑ t ∈ Finset.range M,
          if (t : ℤ) = k then c t * cardinalBSpline 2 ((n : ℝ) + s - (t : ℝ)) else 0) =
        coeffZ M c k * cardinalBSpline 2 ((n : ℝ) + s - (k : ℝ)) := by
      intro k
      by_cases hk : 0 ≤ k ∧ k < M
      · have hk_mem : k.toNat ∈ Finset.range M := Finset.mem_range.mpr (by omega)
        have hk_cast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.1
        have hrew : ∀ t ∈ Finset.range M,
            (if (t : ℤ) = k then c t * cardinalBSpline 2 ((n : ℝ) + s - (t : ℝ)) else 0) =
            (if t = k.toNat then c t * cardinalBSpline 2 ((n : ℝ) + s - (t : ℝ)) else 0) := by
          intro t _
          have hiff : (t : ℤ) = k ↔ t = k.toNat := by omega
          simp only [hiff]
        rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' (Finset.range M) k.toNat, ite_eq_left hk_mem,
          coeffZ, ite_eq_left hk]
        have hkR : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast hk_cast
        rw [hkR]
      · rw [coeffZ, ite_eq_right hk, zero_mul]
        refine Finset.sum_eq_zero fun t ht => ?_
        have ht_lt : t < M := Finset.mem_range.mp ht
        rw [ite_eq_right (by omega)]
    rw [heval_k (n - 1), heval_k n]
  rw [hsum_eq]
  have h1 : (n : ℝ) + s - ((n - 1 : ℤ) : ℝ) = 1 + s := by push_cast; ring
  have h2 : (n : ℝ) + s - (n : ℝ) = s := by ring
  rw [h1, h2, hM2_12, hM2_01]

lemma bspline_sum_unit_three (M : ℕ) (c : ℕ → ℝ) (n : ℤ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ t ∈ Finset.range M, c t * cardinalBSpline 3 ((n : ℝ) + s - (t : ℝ)) =
      coeffZ M c (n - 2) * ((1 - s) ^ 2 / 2) +
      coeffZ M c (n - 1) * (3 / 4 - (s - 1 / 2) ^ 2) +
      coeffZ M c n * (s ^ 2 / 2) := by
  have hM3_01 : cardinalBSpline 3 s = s ^ 2 / 2 := by
    unfold cardinalBSpline
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      Nat.factorial, Nat.choose, Nat.reduceAdd, pow_zero, pow_one, one_mul, Nat.cast_one,
      Nat.cast_zero, Nat.cast_ofNat, sub_zero]
    rw [max_eq_right hs0, max_eq_left (by linarith : s - 1 ≤ 0),
      max_eq_left (by linarith : s - 2 ≤ 0), max_eq_left (by linarith : s - 3 ≤ 0)]
    ring
  have hM3_12 : cardinalBSpline 3 (1 + s) = 3 / 4 - (s - 1 / 2) ^ 2 := by
    unfold cardinalBSpline
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      Nat.factorial, Nat.choose, Nat.reduceAdd, pow_zero, pow_one, one_mul, Nat.cast_one,
      Nat.cast_zero, Nat.cast_ofNat, sub_zero]
    rw [max_eq_right (by linarith : 0 ≤ 1 + s), max_eq_right (by linarith : 0 ≤ 1 + s - 1),
      max_eq_left (by linarith : 1 + s - 2 ≤ 0), max_eq_left (by linarith : 1 + s - 3 ≤ 0)]
    ring
  have hM3_23 : cardinalBSpline 3 (2 + s) = (1 - s) ^ 2 / 2 := by
    unfold cardinalBSpline
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      Nat.factorial, Nat.choose, Nat.reduceAdd, pow_zero, pow_one, one_mul, Nat.cast_one,
      Nat.cast_zero, Nat.cast_ofNat, sub_zero]
    rw [max_eq_right (by linarith : 0 ≤ 2 + s), max_eq_right (by linarith : 0 ≤ 2 + s - 1),
      max_eq_right (by linarith : 0 ≤ 2 + s - 2), max_eq_left (by linarith : 2 + s - 3 ≤ 0)]
    ring
  have hzero : ∀ t : ℕ, (t : ℤ) ≠ n → (t : ℤ) ≠ n - 1 → (t : ℤ) ≠ n - 2 →
      cardinalBSpline 3 ((n : ℝ) + s - (t : ℝ)) = 0 := by
    intro t ht0 ht1 ht2
    apply cardinalBSpline_eq_zero_of_not_mem (Or.inr (Or.inl rfl))
    by_cases hgt : n + 1 ≤ (t : ℤ)
    · left
      have : (n : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hgt
      linarith
    · right
      have hle : (t : ℤ) ≤ n - 3 := by omega
      have : (t : ℝ) ≤ (n : ℝ) - 3 := by exact_mod_cast hle
      norm_num; linarith
  have heval_k : ∀ k : ℤ,
      (∑ t ∈ Finset.range M,
        if (t : ℤ) = k then c t * cardinalBSpline 3 ((n : ℝ) + s - (t : ℝ)) else 0) =
      coeffZ M c k * cardinalBSpline 3 ((n : ℝ) + s - (k : ℝ)) := by
    intro k
    by_cases hk : 0 ≤ k ∧ k < M
    · have hk_mem : k.toNat ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      have hk_cast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.1
      have hrew : ∀ t ∈ Finset.range M,
          (if (t : ℤ) = k then c t * cardinalBSpline 3 ((n : ℝ) + s - (t : ℝ)) else 0) =
          (if t = k.toNat then c t * cardinalBSpline 3 ((n : ℝ) + s - (t : ℝ)) else 0) := by
        intro t _
        have hiff : (t : ℤ) = k ↔ t = k.toNat := by omega
        simp only [hiff]
      rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' (Finset.range M) k.toNat, ite_eq_left hk_mem,
        coeffZ, ite_eq_left hk]
      have hkR : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast hk_cast
      rw [hkR]
    · rw [coeffZ, ite_eq_right hk, zero_mul]
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht_lt : t < M := Finset.mem_range.mp ht
      rw [ite_eq_right (by omega)]
  have hsplit :
      ∑ t ∈ Finset.range M, c t * cardinalBSpline 3 ((n : ℝ) + s - (t : ℝ)) =
      (∑ t ∈ Finset.range M,
        if (t : ℤ) = n - 2 then c t * cardinalBSpline 3 ((n : ℝ) + s - (t : ℝ)) else 0) +
      (∑ t ∈ Finset.range M,
        if (t : ℤ) = n - 1 then c t * cardinalBSpline 3 ((n : ℝ) + s - (t : ℝ)) else 0) +
      (∑ t ∈ Finset.range M,
        if (t : ℤ) = n then c t * cardinalBSpline 3 ((n : ℝ) + s - (t : ℝ)) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h2 : (t : ℤ) = n - 2
    · rw [ite_eq_left h2, ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
    · by_cases h1 : (t : ℤ) = n - 1
      · rw [ite_eq_right h2, ite_eq_left h1, ite_eq_right (by omega), zero_add, add_zero]
      · by_cases h0 : (t : ℤ) = n
        · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_left h0, zero_add, zero_add]
        · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h0, hzero t h0 h1 h2, mul_zero, add_zero, add_zero]
  rw [hsplit, heval_k (n - 2), heval_k (n - 1), heval_k n]
  have e2 : (n : ℝ) + s - ((n - 2 : ℤ) : ℝ) = 2 + s := by push_cast; ring
  have e1 : (n : ℝ) + s - ((n - 1 : ℤ) : ℝ) = 1 + s := by push_cast; ring
  have e0 : (n : ℝ) + s - (n : ℝ) = s := by ring
  rw [e2, e1, e0, hM3_23, hM3_12, hM3_01]

lemma bspline_sum_unit_four (M : ℕ) (c : ℕ → ℝ) (n : ℤ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ t ∈ Finset.range M, c t * cardinalBSpline 4 ((n : ℝ) + s - (t : ℝ)) =
      coeffZ M c (n - 3) * ((1 - s) ^ 3 / 6) +
      coeffZ M c (n - 2) * ((3 * s ^ 3 - 6 * s ^ 2 + 4) / 6) +
      coeffZ M c (n - 1) * ((-3 * s ^ 3 + 3 * s ^ 2 + 3 * s + 1) / 6) +
      coeffZ M c n * (s ^ 3 / 6) := by
  have hM4_01 : cardinalBSpline 4 s = s ^ 3 / 6 := by
    unfold cardinalBSpline
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      Nat.factorial, Nat.choose, Nat.reduceAdd, pow_zero, pow_one, one_mul, Nat.cast_one,
      Nat.cast_zero, Nat.cast_ofNat, sub_zero]
    rw [max_eq_right hs0, max_eq_left (by linarith : s - 1 ≤ 0),
      max_eq_left (by linarith : s - 2 ≤ 0), max_eq_left (by linarith : s - 3 ≤ 0),
      max_eq_left (by linarith : s - 4 ≤ 0)]
    ring
  have hM4_12 : cardinalBSpline 4 (1 + s) = (-3 * s ^ 3 + 3 * s ^ 2 + 3 * s + 1) / 6 := by
    unfold cardinalBSpline
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      Nat.factorial, Nat.choose, Nat.reduceAdd, pow_zero, pow_one, one_mul, Nat.cast_one,
      Nat.cast_zero, Nat.cast_ofNat, sub_zero]
    rw [max_eq_right (by linarith : 0 ≤ 1 + s), max_eq_right (by linarith : 0 ≤ 1 + s - 1),
      max_eq_left (by linarith : 1 + s - 2 ≤ 0), max_eq_left (by linarith : 1 + s - 3 ≤ 0),
      max_eq_left (by linarith : 1 + s - 4 ≤ 0)]
    ring
  have hM4_23 : cardinalBSpline 4 (2 + s) = (3 * s ^ 3 - 6 * s ^ 2 + 4) / 6 := by
    unfold cardinalBSpline
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      Nat.factorial, Nat.choose, Nat.reduceAdd, pow_zero, pow_one, one_mul, Nat.cast_one,
      Nat.cast_zero, Nat.cast_ofNat, sub_zero]
    rw [max_eq_right (by linarith : 0 ≤ 2 + s), max_eq_right (by linarith : 0 ≤ 2 + s - 1),
      max_eq_right (by linarith : 0 ≤ 2 + s - 2), max_eq_left (by linarith : 2 + s - 3 ≤ 0),
      max_eq_left (by linarith : 2 + s - 4 ≤ 0)]
    ring
  have hM4_34 : cardinalBSpline 4 (3 + s) = (1 - s) ^ 3 / 6 := by
    unfold cardinalBSpline
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      Nat.factorial, Nat.choose, Nat.reduceAdd, pow_zero, pow_one, one_mul, Nat.cast_one,
      Nat.cast_zero, Nat.cast_ofNat, sub_zero]
    rw [max_eq_right (by linarith : 0 ≤ 3 + s), max_eq_right (by linarith : 0 ≤ 3 + s - 1),
      max_eq_right (by linarith : 0 ≤ 3 + s - 2), max_eq_right (by linarith : 0 ≤ 3 + s - 3),
      max_eq_left (by linarith : 3 + s - 4 ≤ 0)]
    ring
  have hzero : ∀ t : ℕ, (t : ℤ) ≠ n → (t : ℤ) ≠ n - 1 → (t : ℤ) ≠ n - 2 → (t : ℤ) ≠ n - 3 →
      cardinalBSpline 4 ((n : ℝ) + s - (t : ℝ)) = 0 := by
    intro t ht0 ht1 ht2 ht3
    apply cardinalBSpline_eq_zero_of_not_mem (Or.inr (Or.inr rfl))
    by_cases hgt : n + 1 ≤ (t : ℤ)
    · left
      have : (n : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hgt
      linarith
    · right
      have hle : (t : ℤ) ≤ n - 4 := by omega
      have : (t : ℝ) ≤ (n : ℝ) - 4 := by exact_mod_cast hle
      norm_num; linarith
  have heval_k : ∀ k : ℤ,
      (∑ t ∈ Finset.range M,
        if (t : ℤ) = k then c t * cardinalBSpline 4 ((n : ℝ) + s - (t : ℝ)) else 0) =
      coeffZ M c k * cardinalBSpline 4 ((n : ℝ) + s - (k : ℝ)) := by
    intro k
    by_cases hk : 0 ≤ k ∧ k < M
    · have hk_mem : k.toNat ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      have hk_cast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.1
      have hrew : ∀ t ∈ Finset.range M,
          (if (t : ℤ) = k then c t * cardinalBSpline 4 ((n : ℝ) + s - (t : ℝ)) else 0) =
          (if t = k.toNat then c t * cardinalBSpline 4 ((n : ℝ) + s - (t : ℝ)) else 0) := by
        intro t _
        have hiff : (t : ℤ) = k ↔ t = k.toNat := by omega
        simp only [hiff]
      rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' (Finset.range M) k.toNat, ite_eq_left hk_mem,
        coeffZ, ite_eq_left hk]
      have hkR : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast hk_cast
      rw [hkR]
    · rw [coeffZ, ite_eq_right hk, zero_mul]
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht_lt : t < M := Finset.mem_range.mp ht
      rw [ite_eq_right (by omega)]
  have hsplit :
      ∑ t ∈ Finset.range M, c t * cardinalBSpline 4 ((n : ℝ) + s - (t : ℝ)) =
      (∑ t ∈ Finset.range M,
        if (t : ℤ) = n - 3 then c t * cardinalBSpline 4 ((n : ℝ) + s - (t : ℝ)) else 0) +
      (∑ t ∈ Finset.range M,
        if (t : ℤ) = n - 2 then c t * cardinalBSpline 4 ((n : ℝ) + s - (t : ℝ)) else 0) +
      (∑ t ∈ Finset.range M,
        if (t : ℤ) = n - 1 then c t * cardinalBSpline 4 ((n : ℝ) + s - (t : ℝ)) else 0) +
      (∑ t ∈ Finset.range M,
        if (t : ℤ) = n then c t * cardinalBSpline 4 ((n : ℝ) + s - (t : ℝ)) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h3 : (t : ℤ) = n - 3
    · rw [ite_eq_left h3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
    · by_cases h2 : (t : ℤ) = n - 2
      · rw [ite_eq_right h3, ite_eq_left h2, ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
      · by_cases h1 : (t : ℤ) = n - 1
        · rw [ite_eq_right h3, ite_eq_right h2, ite_eq_left h1, ite_eq_right (by omega)]
          simp
        · by_cases h0 : (t : ℤ) = n
          · rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h1, ite_eq_left h0]
            simp
          · rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h1, ite_eq_right h0, hzero t h0 h1 h2 h3, mul_zero]
            simp
  rw [hsplit, heval_k (n - 3), heval_k (n - 2), heval_k (n - 1), heval_k n]
  have e3 : (n : ℝ) + s - ((n - 3 : ℤ) : ℝ) = 3 + s := by push_cast; ring
  have e2 : (n : ℝ) + s - ((n - 2 : ℤ) : ℝ) = 2 + s := by push_cast; ring
  have e1 : (n : ℝ) + s - ((n - 1 : ℤ) : ℝ) = 1 + s := by push_cast; ring
  have e0 : (n : ℝ) + s - (n : ℝ) = s := by ring
  rw [e3, e2, e1, e0, hM4_34, hM4_23, hM4_12, hM4_01]

/-- Second-difference curvature bound on unit cell `[n, n + 1]` for order `r ∈ {2, 3, 4}`. -/
def bsplineCellD2 (r M : ℕ) (c : ℕ → ℝ) (n : ℤ) : ℝ :=
  if r = 2 then 0
  else if r = 3 then |coeffZ M c (n - 2) - 2 * coeffZ M c (n - 1) + coeffZ M c n|
  else max |coeffZ M c (n - 3) - 2 * coeffZ M c (n - 2) + coeffZ M c (n - 1)|
           |coeffZ M c (n - 2) - 2 * coeffZ M c (n - 1) + coeffZ M c n|

/-- Exact chord enclosure for `F(x) = ∑ t < M, c t * M_r (x - t)` on any subinterval
`[u, v] ⊆ [n, n + 1]` (`r ∈ {2, 3, 4}`). -/
theorem bspline_sum_unit_cell_bounds {r M : ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 4)
    (c : ℕ → ℝ) (n : ℤ) {u v x : ℝ}
    (hu0 : (n : ℝ) ≤ u) (hux : u ≤ x) (hxv : x ≤ v) (hv1 : v ≤ (n : ℝ) + 1) :
    let F := fun y => ∑ t ∈ Finset.range M, c t * cardinalBSpline r (y - (t : ℝ))
    let err := (bsplineCellD2 r M c n / 8) * (v - u) ^ 2
    min (F u) (F v) - err ≤ F x ∧ F x ≤ max (F u) (F v) + err := by
  intro F err
  set a := u - (n : ℝ)
  set b := v - (n : ℝ)
  set s := x - (n : ℝ)
  have ha0 : 0 ≤ a := by linarith
  have has : a ≤ s := by linarith
  have hsb : s ≤ b := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hs0 : 0 ≤ s := le_trans ha0 has
  have hs1 : s ≤ 1 := le_trans hsb hb1
  have hu_eq : u = (n : ℝ) + a := by ring
  have hv_eq : v = (n : ℝ) + b := by ring
  have hx_eq : x = (n : ℝ) + s := by ring
  have hba_eq : b - a = v - u := by ring
  rcases hr with rfl | rfl | rfl
  · -- `r = 2` (affine, `D2 = 0`).
    have hD2 : bsplineCellD2 2 M c n = 0 := by simp [bsplineCellD2]
    have hspec : ∀ t, 0 ≤ t → t ≤ 1 →
        F ((n : ℝ) + t) = 0 * t ^ 3 + 0 * t ^ 2 +
          (coeffZ M c n - coeffZ M c (n - 1)) * t + coeffZ M c (n - 1) := by
      intro t ht0 ht1
      dsimp only [F]
      rw [bspline_sum_unit_two M c n ht0 ht1]
      ring
    have hc := cubic_chord_error_le (p := 0) (q := 0)
      (r := coeffZ M c n - coeffZ M c (n - 1)) (u := coeffZ M c (n - 1))
      (D2 := 0) has hsb (le_refl 0) (by simp) (by simp) (by simp)
    dsimp only at hc
    rw [← hspec a ha0 (le_trans has hs1), ← hspec b (le_trans hs0 hsb) hb1, ← hspec s hs0 hs1,
      ← hu_eq, ← hv_eq, ← hx_eq, hba_eq] at hc
    simpa only [err, hD2] using hc
  · -- `r = 3` (quadratic).
    set d2 := coeffZ M c (n - 2) - 2 * coeffZ M c (n - 1) + coeffZ M c n
    have hD2 : bsplineCellD2 3 M c n = |d2| := by simp [bsplineCellD2, d2]
    have hspec : ∀ t, 0 ≤ t → t ≤ 1 →
        F ((n : ℝ) + t) = 0 * t ^ 3 + (d2 / 2) * t ^ 2 +
          (coeffZ M c (n - 1) - coeffZ M c (n - 2)) * t +
          (coeffZ M c (n - 2) / 2 + coeffZ M c (n - 1) / 2) := by
      intro t ht0 ht1
      dsimp only [F, d2]
      rw [bspline_sum_unit_three M c n ht0 ht1]
      ring
    have hc := cubic_chord_error_le (p := 0) (q := d2 / 2)
      (r := coeffZ M c (n - 1) - coeffZ M c (n - 2))
      (u := coeffZ M c (n - 2) / 2 + coeffZ M c (n - 1) / 2)
      (D2 := |d2|) has hsb (abs_nonneg d2) (by ring_nf; exact le_refl _)
      (by ring_nf; exact le_refl _) (by ring_nf; exact le_refl _)
    dsimp only at hc
    rw [← hspec a ha0 (le_trans has hs1), ← hspec b (le_trans hs0 hsb) hb1, ← hspec s hs0 hs1,
      ← hu_eq, ← hv_eq, ← hx_eq, hba_eq] at hc
    simpa only [err, hD2] using hc
  · -- `r = 4` (cubic).
    set d2a := coeffZ M c (n - 3) - 2 * coeffZ M c (n - 2) + coeffZ M c (n - 1)
    set d2b := coeffZ M c (n - 2) - 2 * coeffZ M c (n - 1) + coeffZ M c n
    have hD2 : bsplineCellD2 4 M c n = max |d2a| |d2b| := by simp [bsplineCellD2, d2a, d2b]
    set p := (d2b - d2a) / 6
    set q := d2a / 2
    set rr := (coeffZ M c (n - 1) - coeffZ M c (n - 3)) / 2
    set uu := (coeffZ M c (n - 3) + 4 * coeffZ M c (n - 2) + coeffZ M c (n - 1)) / 6
    have hspec : ∀ t, 0 ≤ t → t ≤ 1 →
        F ((n : ℝ) + t) = p * t ^ 3 + q * t ^ 2 + rr * t + uu := by
      intro t ht0 ht1
      dsimp only [F, p, q, rr, uu, d2a, d2b]
      rw [bspline_sum_unit_four M c n ht0 ht1]
      ring
    have hconv : ∀ t, 0 ≤ t → t ≤ 1 → |6 * p * t + 2 * q| ≤ max |d2a| |d2b| := by
      intro t ht0 ht1
      have heq : 6 * p * t + 2 * q = (1 - t) * d2a + t * d2b := by dsimp only [p, q]; ring
      rw [heq]
      calc |(1 - t) * d2a + t * d2b|
          ≤ |(1 - t) * d2a| + |t * d2b| := abs_add_le _ _
        _ = (1 - t) * |d2a| + t * |d2b| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        _ ≤ (1 - t) * max |d2a| |d2b| + t * max |d2a| |d2b| :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
        _ = max |d2a| |d2b| := by ring
    have hc := cubic_chord_error_le (p := p) (q := q) (r := rr) (u := uu)
      (D2 := max |d2a| |d2b|) has hsb (le_trans (abs_nonneg d2a) (le_max_left _ _))
      (hconv a ha0 (le_trans has hs1)) (hconv b (le_trans hs0 hsb) hb1) (hconv s hs0 hs1)
    dsimp only at hc
    rw [← hspec a ha0 (le_trans has hs1), ← hspec b (le_trans hs0 hsb) hb1, ← hspec s hs0 hs1,
      ← hu_eq, ← hv_eq, ← hx_eq, hba_eq] at hc
    simpa only [err, hD2] using hc

/-! ### Section 4: Finite-`T0` Grid Geometry & Fredholm Preconditioner Residual Decomposition -/

/-- Fine bin width `h_f = T0 / 1200 + 2` (covers `[A, B]` strictly inside `708` fine bins). -/
def hf (T0 : ℕ) : ℕ := T0 / 1200 + 2

/-- Coarse bin width `h_c = 6 * h_f` (`118` coarse bins). -/
def hc (T0 : ℕ) : ℕ := 6 * hf T0

/-- Left grid origin pinned so `A0 + 348 * hf = k_split` identically. -/
def A0 (T0 k_split : ℕ) : ℕ := k_split - 348 * hf T0

/-- Fine bin index `q ∈ [0, 708)` for shell `k`. -/
def fineBin (T0 k_split k : ℕ) : ℕ := (k - A0 T0 k_split) / hf T0

/-- Coarse bin index `i ∈ [0, 118)` for shell `k`. -/
def coarseBin (T0 k_split k : ℕ) : ℕ := fineBin T0 k_split k / 6

lemma A0_add_348_hf {T0 k_split : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) :
    A0 T0 k_split + 348 * hf T0 = k_split := by
  unfold A0 hf
  omega

lemma A0_bounds {T0 k_split : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2) :
    6 * T0 / 100 - 700 ≤ A0 T0 k_split ∧ A0 T0 k_split ≤ 6 * T0 / 100 - 340 := by
  unfold A0 hf
  omega

lemma A0_lt_A {T0 A k_split : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hks_hi : k_split ≤ 35 * T0 / 100 + 2) :
    A0 T0 k_split < A := by
  unfold A0 hf
  omega

lemma B_lt_gridEnd {T0 B k_split : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hB_hi : B ≤ 65 * T0 / 100 + 2) (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) :
    B < A0 T0 k_split + 708 * hf T0 := by
  unfold A0 hf
  omega

lemma A0_add_228_lt_finCut {T0 k_split : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hks_hi : k_split ≤ 35 * T0 / 100 + 2) :
    A0 T0 k_split + 228 * hf T0 < 25 * T0 / 100 + 5 := by
  unfold A0 hf
  omega

lemma fineBin_lt_708 {T0 B k_split k : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hB_hi : B ≤ 65 * T0 / 100 + 2) (hks_lo : 35 * T0 / 100 - 2 ≤ k_split)
    (hkB : k ≤ B) :
    fineBin T0 k_split k < 708 := by
  have hEnd := B_lt_gridEnd hT0 hB_hi hks_lo
  have hhf : 0 < hf T0 := by unfold hf; omega
  unfold fineBin
  exact Nat.div_lt_of_lt_mul (by omega)

lemma coarseBin_lt_118 {T0 B k_split k : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hB_hi : B ≤ 65 * T0 / 100 + 2) (hks_lo : 35 * T0 / 100 - 2 ≤ k_split)
    (hkB : k ≤ B) :
    coarseBin T0 k_split k < 118 := by
  have hq := fineBin_lt_708 hT0 hB_hi hks_lo hkB
  unfold coarseBin
  omega

lemma fineBin_lt_348_iff {T0 A k_split k : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hks_lo : 35 * T0 / 100 - 2 ≤ k_split)
    (hks_hi : k_split ≤ 35 * T0 / 100 + 2) (hAk : A ≤ k) :
    fineBin T0 k_split k < 348 ↔ k < k_split := by
  have hA0 := A0_lt_A hT0 hA_lo hks_hi
  have h348 := A0_add_348_hf hT0 hks_lo
  have hhf : 0 < hf T0 := by unfold hf; omega
  unfold fineBin
  rw [Nat.div_lt_iff_lt_mul hhf]
  omega

lemma fineBin_ge_228_of_finCut {T0 A k_split k : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hge : 25 * T0 / 100 + 5 ≤ k) :
    228 ≤ fineBin T0 k_split k := by
  have hA0 := A0_lt_A hT0 hA_lo hks_hi
  have h228 := A0_add_228_lt_finCut hT0 hks_hi
  have hhf : 0 < hf T0 := by unfold hf; omega
  unfold fineBin
  exact (Nat.le_div_iff_mul_le hhf).mpr (by omega)

/-- Every shell in fine bins `0..47` has `T - k > B` strictly for all `T ≥ 75 * T0 / 100`. -/
lemma partner_gt_B_of_fineBin_lt_48 {T0 T B k_split k : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hT_lo : 75 * T0 / 100 ≤ T) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_hi : k_split ≤ 35 * T0 / 100 + 2) (hq : fineBin T0 k_split k < 48) :
    B < T - k := by
  have hhf : 0 < hf T0 := by unfold hf; omega
  have hlt : k - A0 T0 k_split < 48 * hf T0 := (Nat.div_lt_iff_lt_mul hhf).mp hq
  unfold A0 hf at hlt
  omega

/-- Fine-bin coordinate sandwich: `k / T0 ∈ [(72 + q)/1200 - 2000/T0, (72 + q + 1)/1200 + 2000/T0]`. -/
lemma fineBin_coord_bounds {T0 A B k_split k : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hAk : A ≤ k) (hkB : k ≤ B) :
    let q := fineBin T0 k_split k
    ((72 + (q : ℝ)) / 1200) - 2000 / (T0 : ℝ) ≤ (k : ℝ) / (T0 : ℝ) ∧
    (k : ℝ) / (T0 : ℝ) ≤ ((72 + (q : ℝ) + 1) / 1200) + 2000 / (T0 : ℝ) := by
  intro q
  have hq_lt : q < 708 := fineBin_lt_708 hT0 hB_hi hks_lo hkB
  have hA0_lt := A0_lt_A hT0 hA_lo hks_hi
  have hA0_bd := A0_bounds hT0 hks_lo hks_hi
  have hhf : 0 < hf T0 := by unfold hf; omega
  have hk_lo_nat : A0 T0 k_split + q * hf T0 ≤ k := by
    have := Nat.div_mul_le_self (k - A0 T0 k_split) (hf T0)
    dsimp only [q, fineBin] at this ⊢
    omega
  have hk_hi_nat : k < A0 T0 k_split + (q + 1) * hf T0 := by
    have := Nat.lt_mul_div_succ (k - A0 T0 k_split) hhf
    dsimp only [q, fineBin] at this ⊢
    rw [Nat.mul_comm] at this
    omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhf_lo : (T0 : ℝ) / 1200 ≤ (hf T0 : ℝ) := by
    unfold hf
    have hnat : T0 ≤ 1200 * (T0 / 1200 + 2) := by omega
    have hR : (T0 : ℝ) ≤ 1200 * ((T0 / 1200 + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hhf_hi : (hf T0 : ℝ) ≤ (T0 : ℝ) / 1200 + 2 := by
    unfold hf
    have hnat : 1200 * (T0 / 1200) ≤ T0 := Nat.mul_div_le T0 1200
    have hR : 1200 * ((T0 / 1200 : ℕ) : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hnat
    push_cast
    linarith
  have hA0_loR : (72 : ℝ) / 1200 * (T0 : ℝ) - 701 ≤ (A0 T0 k_split : ℝ) := by
    have h1 := hA0_bd.1
    have hnat : 6 * T0 ≤ 100 * (A0 T0 k_split + 701) := by omega
    have hR : 6 * (T0 : ℝ) ≤ 100 * ((A0 T0 k_split : ℝ) + 701) := by exact_mod_cast hnat
    linarith
  have hA0_hiR : (A0 T0 k_split : ℝ) ≤ (72 : ℝ) / 1200 * (T0 : ℝ) - 340 := by
    have h2 : A0 T0 k_split ≤ 6 * T0 / 100 - 340 := hA0_bd.2
    have hdiv : 100 * (6 * T0 / 100) ≤ 6 * T0 := Nat.mul_div_le (6 * T0) 100
    have hnat : 100 * (A0 T0 k_split + 340) ≤ 6 * T0 := by
      have h340 : 340 ≤ 6 * T0 / 100 := by
        have : 34000 ≤ 6 * T0 := by
          have : 10 ^ 12 ≤ T0 := hT0
          omega
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr (by omega)
      have hadd : A0 T0 k_split + 340 ≤ 6 * T0 / 100 := by omega
      exact le_trans (Nat.mul_le_mul_left 100 hadd) hdiv
    have hR : 100 * ((A0 T0 k_split : ℝ) + 340) ≤ 6 * (T0 : ℝ) := by exact_mod_cast hnat
    linarith
  have hqR_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hqR_le : (q : ℝ) ≤ 708 := by exact_mod_cast hq_lt.le
  constructor
  · rw [le_div_iff₀ hT0_pos]
    have hk_loR : (A0 T0 k_split : ℝ) + (q : ℝ) * (hf T0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo_nat
    have hq_mul : (q : ℝ) * ((T0 : ℝ) / 1200) ≤ (q : ℝ) * (hf T0 : ℝ) :=
      mul_le_mul_of_nonneg_left hhf_lo hqR_nn
    have hmul : (((72 + (q : ℝ)) / 1200) - 2000 / (T0 : ℝ)) * (T0 : ℝ) =
        (72 : ℝ) / 1200 * (T0 : ℝ) + (q : ℝ) * ((T0 : ℝ) / 1200) - 2000 := by
      field_simp [hT0_pos.ne']
    rw [hmul]
    linarith
  · rw [div_le_iff₀ hT0_pos]
    have hk_hiR : (k : ℝ) ≤ (A0 T0 k_split : ℝ) + ((q : ℝ) + 1) * (hf T0 : ℝ) := by
      have : k ≤ A0 T0 k_split + (q + 1) * hf T0 := hk_hi_nat.le
      exact_mod_cast this
    have hq_mul : ((q : ℝ) + 1) * (hf T0 : ℝ) ≤ ((q : ℝ) + 1) * ((T0 : ℝ) / 1200 + 2) :=
      mul_le_mul_of_nonneg_left hhf_hi (by linarith)
    have hmul : (((72 + (q : ℝ) + 1) / 1200) + 2000 / (T0 : ℝ)) * (T0 : ℝ) =
        (72 : ℝ) / 1200 * (T0 : ℝ) + ((q : ℝ) + 1) * ((T0 : ℝ) / 1200) + 2000 := by
      field_simp [hT0_pos.ne']
      ring
    rw [hmul]
    linarith only [hk_hiR, hq_mul, hA0_hiR, hqR_le]

/-- Coarse-bin resolvent operator `(R_op x) k = (1 / T0) * ∑_{u ∈ U'} R_mat (cbin k) (cbin u) * a u * x u`. -/
noncomputable def coarseKernelLinear (T0 : ℕ) (U' : Finset ℕ) (cbin : ℕ → ℕ)
    (a : ℕ → ℝ) (M : ℕ → ℕ → ℝ) : (U' → ℝ) →ₗ[ℝ] (U' → ℝ) where
  toFun x k := (1 / (T0 : ℝ)) * ∑ u : U', M (cbin k.1) (cbin u.1) * a u.1 * x u
  map_add' x y := by
    ext k
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring

/-- Exact Fredholm resolvent composition identity:
for `A_op = (I + R_op) ∘ B0_inv`, if `B0_inv (M_op v) = v + F_op v`, then
`v - A_op (M_op v) = -(Eq_op v + ΔF v + R_op (ΔF v) + R_op (δA F_piece v))` where
`Eq i j = R_mat i j + F_mid i j + ∑ u < N_c, R_mat i u * A_mid u * F_mid u j` and
`δA u = (1/T0) * (∑_{k ∈ U', cbin k = u} a k) - A_mid u`. -/
theorem fredholm_precond_identity {T0 N_c : ℕ} {U' : Finset ℕ}
    (cbin : ℕ → ℕ) (hcbin : ∀ k ∈ U', cbin k < N_c)
    (a : ℕ → ℝ) (R_mat F_mid : ℕ → ℕ → ℝ) (A_mid : ℕ → ℝ)
    (F_ker : ℕ → ℕ → ℝ) (v : U' → ℝ) (k : U') :
    let R_op := coarseKernelLinear T0 U' cbin a R_mat
    let F_op : (U' → ℝ) →ₗ[ℝ] (U' → ℝ) :=
      { toFun := fun x p => (1 / (T0 : ℝ)) * ∑ l : U', F_ker p.1 l.1 * a l.1 * x l
        map_add' := fun x y => by ext p; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x => by
          ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring }
    let Eq_mat := fun i j =>
      R_mat i j + F_mid i j + ∑ u ∈ Finset.range N_c, R_mat i u * A_mid u * F_mid u j
    let A_act := fun u =>
      (1 / (T0 : ℝ)) * ∑ p : U', if cbin p.1 = u then a p.1 else 0
    ((R_op v + F_op v + R_op (F_op v)) k) =
      ((1 / (T0 : ℝ)) * ∑ l : U', Eq_mat (cbin k.1) (cbin l.1) * a l.1 * v l) +
      ((1 / (T0 : ℝ)) * ∑ l : U', (F_ker k.1 l.1 - F_mid (cbin k.1) (cbin l.1)) * a l.1 * v l) +
      (∑ u ∈ Finset.range N_c, R_mat (cbin k.1) u *
        ((1 / (T0 : ℝ)) * ∑ l : U',
          ((1 / (T0 : ℝ)) * ∑ p : U',
            if cbin p.1 = u then a p.1 * (F_ker p.1 l.1 - F_mid u (cbin l.1)) else 0) *
            a l.1 * v l)) +
      (∑ u ∈ Finset.range N_c, R_mat (cbin k.1) u * (A_act u - A_mid u) *
        ((1 / (T0 : ℝ)) * ∑ l : U', F_mid u (cbin l.1) * a l.1 * v l)) := by
  intro R_op F_op Eq_mat A_act
  -- Expand `(R_op (F_op v)) k` by grouping `p : U'` by `u = cbin p.1 ∈ range N_c`.
  have hgroup : ∀ f : U' → ℝ,
      ∑ p : U', f p = ∑ u ∈ Finset.range N_c, ∑ p : U', if cbin p.1 = u then f p else 0 := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_ite_eq (Finset.range N_c) (cbin p.1) (fun _ => f p),
      ite_eq_left (Finset.mem_range.mpr (hcbin p.1 p.2))]
  have hRF : (R_op (F_op v)) k =
      ∑ u ∈ Finset.range N_c, R_mat (cbin k.1) u *
        ((1 / (T0 : ℝ)) * ∑ p : U',
          if cbin p.1 = u then
            a p.1 * ((1 / (T0 : ℝ)) * ∑ l : U', F_ker p.1 l.1 * a l.1 * v l)
          else 0) := by
    dsimp only [R_op, F_op, coarseKernelLinear, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hgroup (fun p => R_mat (cbin k.1) (cbin p.1) * a p.1 *
      ((1 / (T0 : ℝ)) * ∑ l : U', F_ker p.1 l.1 * a l.1 * v l)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hpu
    · rw [hpu]; ring
    · simp
  -- Split `F_ker p.1 l.1 = F_mid u (cbin l.1) + (F_ker p.1 l.1 - F_mid u (cbin l.1))` inside each `u`.
  have hRF_split : ∀ u ∈ Finset.range N_c,
      (1 / (T0 : ℝ)) * ∑ p : U',
        (if cbin p.1 = u then
          a p.1 * ((1 / (T0 : ℝ)) * ∑ l : U', F_ker p.1 l.1 * a l.1 * v l)
        else 0) =
      A_act u * ((1 / (T0 : ℝ)) * ∑ l : U', F_mid u (cbin l.1) * a l.1 * v l) +
      (1 / (T0 : ℝ)) * ∑ l : U',
        ((1 / (T0 : ℝ)) * ∑ p : U',
          if cbin p.1 = u then a p.1 * (F_ker p.1 l.1 - F_mid u (cbin l.1)) else 0) *
          a l.1 * v l := by
    intro u _
    have hlin : ∀ p : U',
        (if cbin p.1 = u then
          a p.1 * ((1 / (T0 : ℝ)) * ∑ l : U', F_ker p.1 l.1 * a l.1 * v l)
        else 0) =
        (if cbin p.1 = u then a p.1 else 0) *
          ((1 / (T0 : ℝ)) * ∑ l : U', F_mid u (cbin l.1) * a l.1 * v l) +
        (1 / (T0 : ℝ)) * ∑ l : U',
          (if cbin p.1 = u then a p.1 * (F_ker p.1 l.1 - F_mid u (cbin l.1)) else 0) *
            a l.1 * v l := by
      intro p
      by_cases hpu : cbin p.1 = u
      · rw [ite_eq_left hpu, ite_eq_left hpu]
        have hif : ∀ l : U',
            (if cbin p.1 = u then a p.1 * (F_ker p.1 l.1 - F_mid u (cbin l.1)) else 0) *
              a l.1 * v l =
            a p.1 * (F_ker p.1 l.1 - F_mid u (cbin l.1)) * a l.1 * v l := fun l => by
          rw [ite_eq_left hpu]
        simp_rw [hif]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      · rw [ite_eq_right hpu, ite_eq_right hpu, zero_mul, zero_add]
        have hzero : ∑ l : U',
            (if cbin p.1 = u then a p.1 * (F_ker p.1 l.1 - F_mid u (cbin l.1)) else 0) *
              a l.1 * v l = 0 :=
          Finset.sum_eq_zero fun l _ => by rw [ite_eq_right hpu]; simp
        rw [hzero, mul_zero]
    simp_rw [hlin]
    rw [Finset.sum_add_distrib, mul_add, ← Finset.sum_mul]
    congr 1
    · dsimp only [A_act]; ring
    · rw [← Finset.mul_sum, Finset.sum_comm]
      have hcomm : (1 / (T0 : ℝ)) * ((1 / (T0 : ℝ)) *
          ∑ l : U', ∑ p : U',
            (if cbin p.1 = u then a p.1 * (F_ker p.1 l.1 - F_mid u (cbin l.1)) else 0) *
              a l.1 * v l) =
          (1 / (T0 : ℝ)) * ∑ l : U',
            ((1 / (T0 : ℝ)) * ∑ p : U',
              if cbin p.1 = u then a p.1 * (F_ker p.1 l.1 - F_mid u (cbin l.1)) else 0) *
              a l.1 * v l := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        ring
      exact hcomm
  -- Combine `R_op v + F_op v + R_op (F_op v)`.
  simp only [Pi.add_apply]
  rw [hRF]
  have hRF2 :
      ∑ u ∈ Finset.range N_c, R_mat (cbin k.1) u *
        ((1 / (T0 : ℝ)) * ∑ p : U',
          if cbin p.1 = u then
            a p.1 * ((1 / (T0 : ℝ)) * ∑ l : U', F_ker p.1 l.1 * a l.1 * v l)
          else 0) =
      (∑ u ∈ Finset.range N_c, R_mat (cbin k.1) u * A_mid u *
        ((1 / (T0 : ℝ)) * ∑ l : U', F_mid u (cbin l.1) * a l.1 * v l)) +
      (∑ u ∈ Finset.range N_c, R_mat (cbin k.1) u * (A_act u - A_mid u) *
        ((1 / (T0 : ℝ)) * ∑ l : U', F_mid u (cbin l.1) * a l.1 * v l)) +
      (∑ u ∈ Finset.range N_c, R_mat (cbin k.1) u *
        ((1 / (T0 : ℝ)) * ∑ l : U',
          ((1 / (T0 : ℝ)) * ∑ p : U',
            if cbin p.1 = u then a p.1 * (F_ker p.1 l.1 - F_mid u (cbin l.1)) else 0) *
            a l.1 * v l)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hRF_split u hu]
    ring
  rw [hRF2]
  have hEq_expand :
      (1 / (T0 : ℝ)) * ∑ l : U', Eq_mat (cbin k.1) (cbin l.1) * a l.1 * v l =
      R_op v k +
      ((1 / (T0 : ℝ)) * ∑ l : U', F_mid (cbin k.1) (cbin l.1) * a l.1 * v l) +
      (∑ u ∈ Finset.range N_c, R_mat (cbin k.1) u * A_mid u *
        ((1 / (T0 : ℝ)) * ∑ l : U', F_mid u (cbin l.1) * a l.1 * v l)) := by
    dsimp only [Eq_mat, R_op, coarseKernelLinear, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum3 :
        (1 / (T0 : ℝ)) * ∑ l : U',
          (R_mat (cbin k.1) (cbin l.1) + F_mid (cbin k.1) (cbin l.1) +
            ∑ u ∈ Finset.range N_c, R_mat (cbin k.1) u * A_mid u * F_mid u (cbin l.1)) *
            a l.1 * v l =
        ((1 / (T0 : ℝ)) * ∑ l : U', R_mat (cbin k.1) (cbin l.1) * a l.1 * v l) +
        ((1 / (T0 : ℝ)) * ∑ l : U', F_mid (cbin k.1) (cbin l.1) * a l.1 * v l) +
        ((1 / (T0 : ℝ)) * ∑ l : U',
          (∑ u ∈ Finset.range N_c, R_mat (cbin k.1) u * A_mid u * F_mid u (cbin l.1)) *
            a l.1 * v l) := by
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsum3]
    congr 1
    have hswap :
        (1 / (T0 : ℝ)) * ∑ l : U',
          (∑ u ∈ Finset.range N_c, R_mat (cbin k.1) u * A_mid u * F_mid u (cbin l.1)) *
            a l.1 * v l =
        ∑ u ∈ Finset.range N_c, R_mat (cbin k.1) u * A_mid u *
          ((1 / (T0 : ℝ)) * ∑ l : U', F_mid u (cbin l.1) * a l.1 * v l) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    exact hswap
  have hF_split : F_op v k =
      ((1 / (T0 : ℝ)) * ∑ l : U', F_mid (cbin k.1) (cbin l.1) * a l.1 * v l) +
      ((1 / (T0 : ℝ)) * ∑ l : U', (F_ker k.1 l.1 - F_mid (cbin k.1) (cbin l.1)) * a l.1 * v l) := by
    dsimp only [F_op, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hEq_expand, hF_split]
  ring

end Erdos390Stage4ShellsCertCommon
