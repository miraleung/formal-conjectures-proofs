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

public import Erdos643PartsI.Defs
public import Mathlib

/-!
# Matrix Rounding, Baranyai Partitioning, and Intersecting Tail
-/

@[expose] public section

namespace Erdos643

open Filter Asymptotics

/- === Module: Baranyai === -/
section Mod_Baranyai
namespace Erdos643Baranyai

open scoped Classical

/- ### Section 1: Bipartite Matrix Rounding -/

section MatrixRounding

private def IsIntVal (x : ℝ) : Prop := ∃ z : ℤ, x = (z : ℝ)

private noncomputable def fracSet {I J : Type*} [Fintype I] [Fintype J]
    (f : I → J → ℝ) : Finset (I × J) :=
  Finset.univ.filter fun p => ¬ IsIntVal (f p.1 p.2)

private lemma exists_other_in_row {I J : Type*} [Fintype I] [Fintype J]
    {f : I → J → ℝ} {r : I → ℕ} (hrow : ∀ i, ∑ j, f i j = (r i : ℝ))
    {i : I} {j₀ : J} (hf : ¬ IsIntVal (f i j₀)) :
    ∃ j₁ : J, j₁ ≠ j₀ ∧ ¬ IsIntVal (f i j₁) := by
  by_contra hall
  push Not at hall
  choose z hz using fun (j : {j : J // j ≠ j₀}) => hall j.1 j.2
  have h1 : f i j₀ + ∑ j ∈ Finset.univ.erase j₀, f i j = (r i : ℝ) := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    exact hrow i
  have h2 : ∑ j ∈ Finset.univ.erase j₀, f i j =
      ((∑ j ∈ (Finset.univ.erase j₀).attach, z ⟨j.1, Finset.ne_of_mem_erase j.2⟩ : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    rw [← Finset.sum_attach (Finset.univ.erase j₀) (fun j => f i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact hz ⟨j.1, Finset.ne_of_mem_erase j.2⟩
  refine hf ⟨(r i : ℤ) - ∑ j ∈ (Finset.univ.erase j₀).attach,
    z ⟨j.1, Finset.ne_of_mem_erase j.2⟩, ?_⟩
  rw [Int.cast_sub, Int.cast_natCast, ← h2]
  linarith

private lemma exists_other_in_col {I J : Type*} [Fintype I] [Fintype J]
    {f : I → J → ℝ} {c : J → ℕ} (hcol : ∀ j, ∑ i, f i j = (c j : ℝ))
    {i₀ : I} {j : J} (hf : ¬ IsIntVal (f i₀ j)) :
    ∃ i₁ : I, i₁ ≠ i₀ ∧ ¬ IsIntVal (f i₁ j) :=
  exists_other_in_row (f := fun j i => f i j) hcol hf

/-- Build an infinite alternating walk in the bipartite graph of fractional entries
with no immediate backtracking (`i_{k+1} ≠ i_k` and `j_{k+1} ≠ j_k`). -/
private lemma exists_alt_walk {I J : Type*} [Fintype I] [Fintype J]
    {f : I → J → ℝ} {r : I → ℕ} {c : J → ℕ}
    (hrow : ∀ i, ∑ j, f i j = (r i : ℝ))
    (hcol : ∀ j, ∑ i, f i j = (c j : ℝ))
    (hne : (fracSet f).Nonempty) :
    ∃ (u : ℕ → I) (v : ℕ → J),
      (∀ k, (u k, v k) ∈ fracSet f) ∧
      (∀ k, (u (k + 1), v k) ∈ fracSet f) ∧
      (∀ k, u (k + 1) ≠ u k) ∧
      (∀ k, v (k + 1) ≠ v k) := by
  obtain ⟨⟨i₀, j₀⟩, h₀⟩ := hne
  let step : {p : I × J // p ∈ fracSet f} → {p : I × J // p ∈ fracSet f} := fun ⟨⟨i, j⟩, hij⟩ =>
    let hij' : ¬ IsIntVal (f i j) := (Finset.mem_filter.mp hij).2
    let i' := Classical.choose (exists_other_in_col hcol hij')
    have hi' : i' ≠ i ∧ ¬ IsIntVal (f i' j) :=
      Classical.choose_spec (exists_other_in_col hcol hij')
    let j' := Classical.choose (exists_other_in_row hrow hi'.2)
    have hj' : j' ≠ j ∧ ¬ IsIntVal (f i' j') :=
      Classical.choose_spec (exists_other_in_row hrow hi'.2)
    ⟨(i', j'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'.2⟩⟩
  let seq : ℕ → {p : I × J // p ∈ fracSet f} := fun k => step^[k] ⟨(i₀, j₀), h₀⟩
  have hseq_succ : ∀ k, seq (k + 1) = step (seq k) := fun k => Function.iterate_succ_apply' step k _
  refine ⟨fun k => (seq k).1.1, fun k => (seq k).1.2, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (seq k).2
  · intro k
    dsimp only
    rw [hseq_succ k]
    rcases seq k with ⟨⟨i, j⟩, hij⟩
    simp only [step]
    have hi' := Classical.choose_spec (exists_other_in_col hcol (Finset.mem_filter.mp hij).2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2⟩
  · intro k
    dsimp only
    rw [hseq_succ k]
    rcases seq k with ⟨⟨i, j⟩, hij⟩
    simp only [step]
    exact (Classical.choose_spec (exists_other_in_col hcol (Finset.mem_filter.mp hij).2)).1
  · intro k
    dsimp only
    rw [hseq_succ k]
    rcases seq k with ⟨⟨i, j⟩, hij⟩
    simp only [step]
    have hi' := Classical.choose_spec (exists_other_in_col hcol (Finset.mem_filter.mp hij).2)
    exact (Classical.choose_spec (exists_other_in_row hrow hi'.2)).1

/-- Extract a simple alternating cycle from an alternating walk in a finite bipartite graph. -/
private lemma exists_alt_cycle {I J : Type*} [Fintype I] [Fintype J]
    {f : I → J → ℝ} {r : I → ℕ} {c : J → ℕ}
    (hrow : ∀ i, ∑ j, f i j = (r i : ℝ))
    (hcol : ∀ j, ∑ i, f i j = (c j : ℝ))
    (hne : (fracSet f).Nonempty) :
    ∃ (Epos Eneg : Finset (I × J)),
      Epos.Nonempty ∧
      Epos ⊆ fracSet f ∧
      Eneg ⊆ fracSet f ∧
      Disjoint Epos Eneg ∧
      (∀ i, (Epos.filter (fun p => p.1 = i)).card = (Eneg.filter (fun p => p.1 = i)).card) ∧
      (∀ j, (Epos.filter (fun p => p.2 = j)).card = (Eneg.filter (fun p => p.2 = j)).card) := by
  obtain ⟨u, v, huv, huv', hu_ne, hv_ne⟩ := exists_alt_walk hrow hcol hne
  let w : ℕ → I ⊕ J := fun m => if m % 2 = 0 then Sum.inl (u (m / 2)) else Sum.inr (v (m / 2))
  have hw_even : ∀ k, w (2 * k) = Sum.inl (u k) := by
    intro k; simp [w]
  have hw_odd : ∀ k, w (2 * k + 1) = Sum.inr (v k) := by
    intro k; simp [w, Nat.mul_add_div]
  have hw_ne1 : ∀ m, w (m + 1) ≠ w m := by
    intro m
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, hw_even, hw_odd]; simp
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hw_even, hw_odd]; simp
  have hw_ne2 : ∀ m, w (m + 2) ≠ w m := by
    intro m
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, show 2 * k + 2 = 2 * (k + 1) by omega,
          hw_even, hw_even]
      simp [hu_ne k]
    · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega, hw_odd, hw_odd]
      simp [hv_ne k]
  have hex : ∃ b, ∃ a < b, w a = w b := by
    have hcard : Fintype.card (I ⊕ J) < Fintype.card (Fin (Fintype.card (I ⊕ J) + 1)) := by
      simp
    obtain ⟨x, y, hxy, hEq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card (I ⊕ J) + 1) => w k.1) hcard
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
    · exact ⟨y.1, x.1, hlt, hEq⟩
    · exact ⟨x.1, y.1, hgt, hEq.symm⟩
  let b := Nat.find hex
  have hb_spec : ∃ a < b, w a = w b := Nat.find_spec hex
  obtain ⟨a, hab, hwab⟩ := hb_spec
  have hmin : ∀ p q, a ≤ p → p < q → q < b → w p ≠ w q := by
    intro p q _ hpq hqb heq
    exact Nat.find_min hex hqb ⟨p, hpq, heq⟩
  have hpar : a % 2 = b % 2 := by
    by_contra hne_par
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · omega
    · simp only [w, ha, hb, ↓reduceIte, one_ne_zero] at hwab
      cases hwab
    · simp only [w, ha, hb, ↓reduceIte, one_ne_zero] at hwab
      cases hwab
    · omega
  have hlen : a + 4 ≤ b := by
    have h1 : b ≠ a + 1 := by intro h; rw [h] at hwab; exact hw_ne1 a hwab.symm
    have h2 : b ≠ a + 2 := by intro h; rw [h] at hwab; exact hw_ne2 a hwab.symm
    omega
  let idxEven := (Finset.Ico a b).filter (fun m => m % 2 = 0)
  let idxOdd := (Finset.Ico a b).filter (fun m => m % 2 = 1)
  let ePos : ℕ → I × J := fun m => (u (m / 2), v (m / 2))
  let eNeg : ℕ → I × J := fun m => (u (m / 2 + 1), v (m / 2))
  let Epos := idxEven.image ePos
  let Eneg := idxOdd.image eNeg
  have hw_inj : ∀ p ∈ Finset.Ico a b, ∀ q ∈ Finset.Ico a b, w p = w q → p = q := by
    intro p hp q hq heq
    rw [Finset.mem_Ico] at hp hq
    by_contra hne_pq
    rcases lt_or_gt_of_ne hne_pq with hlt | hgt
    · exact hmin p q hp.1 hlt hq.2 heq
    · exact hmin q p hq.1 hgt hp.2 heq.symm
  have hePos_inj : Set.InjOn ePos idxEven := by
    intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_coe, idxEven, Finset.mem_filter, Finset.mem_Ico] at hm₁ hm₂
    have hu_eq : u (m₁ / 2) = u (m₂ / 2) := congrArg Prod.fst heq
    have hw_eq : w m₁ = w m₂ := by simp [w, hm₁.2, hm₂.2, hu_eq]
    exact hw_inj m₁ (Finset.mem_Ico.mpr hm₁.1) m₂ (Finset.mem_Ico.mpr hm₂.1) hw_eq
  have heNeg_inj : Set.InjOn eNeg idxOdd := by
    intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_coe, idxOdd, Finset.mem_filter, Finset.mem_Ico] at hm₁ hm₂
    have hv_eq : v (m₁ / 2) = v (m₂ / 2) := congrArg Prod.snd heq
    have hw_eq : w m₁ = w m₂ := by simp [w, hm₁.2, hm₂.2, hv_eq]
    exact hw_inj m₁ (Finset.mem_Ico.mpr hm₁.1) m₂ (Finset.mem_Ico.mpr hm₂.1) hw_eq
  let cycNext (m : ℕ) : ℕ := if m + 1 < b then m + 1 else a
  let cycPrev (m : ℕ) : ℕ := if a < m then m - 1 else b - 1
  have hw_cycNext : ∀ m ∈ Finset.Ico a b, w (cycNext m) = w (m + 1) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    by_cases hlt : m + 1 < b
    · simp [cycNext, hlt]
    · have hmb : m + 1 = b := by omega
      simp [cycNext, hmb, hwab]
  have hcycNext_mem : ∀ m ∈ Finset.Ico a b, cycNext m ∈ Finset.Ico a b := by
    intro m hm; rw [Finset.mem_Ico] at hm ⊢
    by_cases hlt : m + 1 < b <;> simp [cycNext, hlt] <;> omega
  have hcycPrev_mem : ∀ m ∈ Finset.Ico a b, cycPrev m ∈ Finset.Ico a b := by
    intro m hm; rw [Finset.mem_Ico] at hm ⊢
    by_cases hlt : a < m <;> simp [cycPrev, hlt] <;> omega
  have hcycNext_prev : ∀ m ∈ Finset.Ico a b, cycNext (cycPrev m) = m := by
    intro m hm; rw [Finset.mem_Ico] at hm
    by_cases hlt : a < m
    · simp only [cycPrev, hlt, ↓reduceIte, cycNext]
      have : m - 1 + 1 < b := by omega
      simp [this]; omega
    · have hma : m = a := by omega
      simp only [cycPrev, hlt, ↓reduceIte, cycNext]
      have : ¬ (b - 1 + 1 < b) := by omega
      simp [this, hma]
  have hcycPrev_next : ∀ m ∈ Finset.Ico a b, cycPrev (cycNext m) = m := by
    intro m hm; rw [Finset.mem_Ico] at hm
    by_cases hlt : m + 1 < b
    · simp only [cycNext, hlt, ↓reduceIte, cycPrev]
      have : a < m + 1 := by omega
      simp [this]
    · have hmb : m + 1 = b := by omega
      simp only [cycNext, hlt, ↓reduceIte, cycPrev, lt_irrefl, ↓reduceIte]
      omega
  have hcycNext_par : ∀ m ∈ Finset.Ico a b, cycNext m % 2 = 1 - m % 2 := by
    intro m hm; rw [Finset.mem_Ico] at hm
    by_cases hlt : m + 1 < b
    · simp [cycNext, hlt]; omega
    · have hmb : m + 1 = b := by omega
      simp [cycNext, hlt]; omega
  have hcycPrev_par : ∀ m ∈ Finset.Ico a b, cycPrev m % 2 = 1 - m % 2 := by
    intro m hm; rw [Finset.mem_Ico] at hm
    by_cases hlt : a < m
    · simp [cycPrev, hlt]; omega
    · have hma : m = a := by omega
      simp [cycPrev, hlt]; omega
  have hePos_fst : ∀ m ∈ idxEven, w m = Sum.inl (ePos m).1 := by
    intro m hm
    have hp := (Finset.mem_filter.mp hm).2
    simp [w, hp, ePos]
  have hePos_snd : ∀ m ∈ idxEven, w (cycNext m) = Sum.inr (ePos m).2 := by
    intro m hm
    have hm' := (Finset.mem_filter.mp hm).1
    have hp := (Finset.mem_filter.mp hm).2
    rw [hw_cycNext m hm']
    have hodd : (m + 1) % 2 = 1 := by omega
    have hdiv : (m + 1) / 2 = m / 2 := by omega
    simp [w, hodd, hdiv, ePos]
  have heNeg_snd : ∀ m ∈ idxOdd, w m = Sum.inr (eNeg m).2 := by
    intro m hm
    have hp := (Finset.mem_filter.mp hm).2
    simp [w, hp, eNeg]
  have heNeg_fst : ∀ m ∈ idxOdd, w (cycNext m) = Sum.inl (eNeg m).1 := by
    intro m hm
    have hm' := (Finset.mem_filter.mp hm).1
    have hp := (Finset.mem_filter.mp hm).2
    rw [hw_cycNext m hm']
    have hev : (m + 1) % 2 = 0 := by omega
    have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
    simp [w, hev, hdiv, eNeg]
  refine ⟨Epos, Eneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hne_ev : idxEven.Nonempty := by
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha
      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ha⟩⟩
      · exact ⟨a + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩⟩
    exact hne_ev.image ePos
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨m, _, rfl⟩
    exact huv (m / 2)
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨m, _, rfl⟩
    exact huv' (m / 2)
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨m₁, hm₁, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨m₂, hm₂, hEq⟩
    have hm₁_ico := (Finset.mem_filter.mp hm₁).1
    have hm₂_ico := (Finset.mem_filter.mp hm₂).1
    have hw1 : w m₁ = w (cycNext m₂) := by
      rw [hePos_fst m₁ hm₁, heNeg_fst m₂ hm₂, hEq]
    have hw2 : w (cycNext m₁) = w m₂ := by
      rw [hePos_snd m₁ hm₁, heNeg_snd m₂ hm₂, hEq]
    have h1 : m₁ = cycNext m₂ := hw_inj m₁ hm₁_ico (cycNext m₂) (hcycNext_mem m₂ hm₂_ico) hw1
    have h2 : cycNext m₁ = m₂ := hw_inj (cycNext m₁) (hcycNext_mem m₁ hm₁_ico) m₂ hm₂_ico hw2
    rw [Finset.mem_Ico] at hm₁_ico hm₂_ico
    by_cases hlt1 : m₁ + 1 < b <;> by_cases hlt2 : m₂ + 1 < b <;>
      simp only [cycNext, hlt1, hlt2, ↓reduceIte] at h1 h2 <;> omega
  · intro i
    have hL : (Epos.filter (fun p => p.1 = i)).card =
        (idxEven.filter (fun m => (ePos m).1 = i)).card := by
      rw [← Finset.card_image_of_injOn (hePos_inj.mono (Finset.filter_subset _ _))]
      congr 1
      ext p
      simp only [Epos, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨m, hm, rfl⟩, hi⟩; exact ⟨m, ⟨hm, hi⟩, rfl⟩
      · rintro ⟨m, ⟨hm, hi⟩, rfl⟩; exact ⟨⟨m, hm, rfl⟩, hi⟩
    have hR : (Eneg.filter (fun p => p.1 = i)).card =
        (idxOdd.filter (fun m => (eNeg m).1 = i)).card := by
      rw [← Finset.card_image_of_injOn (heNeg_inj.mono (Finset.filter_subset _ _))]
      congr 1
      ext p
      simp only [Eneg, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨m, hm, rfl⟩, hi⟩; exact ⟨m, ⟨hm, hi⟩, rfl⟩
      · rintro ⟨m, ⟨hm, hi⟩, rfl⟩; exact ⟨⟨m, hm, rfl⟩, hi⟩
    rw [hL, hR]
    refine Finset.card_bij (fun m _ => cycPrev m) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, idxEven, idxOdd] at hm ⊢
      have hm_ico := hm.1.1
      have hprev_ico := hcycPrev_mem m hm_ico
      have hprev_odd : cycPrev m % 2 = 1 := by rw [hcycPrev_par m hm_ico, hm.1.2]
      have hprev_mem : cycPrev m ∈ idxOdd := Finset.mem_filter.mpr ⟨hprev_ico, hprev_odd⟩
      refine ⟨⟨hprev_ico, hprev_odd⟩, ?_⟩
      have h1 := heNeg_fst (cycPrev m) hprev_mem
      rw [hcycNext_prev m hm_ico, hePos_fst m (Finset.mem_filter.mpr hm.1), hm.2] at h1
      exact (Sum.inl.inj h1).symm
    · intro m₁ hm₁ m₂ hm₂ heq
      have hm₁_ico := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).1
      have hm₂_ico := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1).1
      rw [← hcycNext_prev m₁ hm₁_ico, ← hcycNext_prev m₂ hm₂_ico, heq]
    · intro m hm
      simp only [Finset.mem_filter, idxOdd] at hm
      have hm_ico := hm.1.1
      have hnext_ico := hcycNext_mem m hm_ico
      have hnext_ev : cycNext m % 2 = 0 := by rw [hcycNext_par m hm_ico, hm.1.2]
      refine ⟨cycNext m, ?_, hcycPrev_next m hm_ico⟩
      simp only [Finset.mem_filter, idxEven]
      refine ⟨⟨hnext_ico, hnext_ev⟩, ?_⟩
      have h1 := hePos_fst (cycNext m) (Finset.mem_filter.mpr ⟨hnext_ico, hnext_ev⟩)
      rw [heNeg_fst m (Finset.mem_filter.mpr hm.1), hm.2] at h1
      exact (Sum.inl.inj h1).symm
  · intro j
    have hL : (Epos.filter (fun p => p.2 = j)).card =
        (idxEven.filter (fun m => (ePos m).2 = j)).card := by
      rw [← Finset.card_image_of_injOn (hePos_inj.mono (Finset.filter_subset _ _))]
      congr 1
      ext p
      simp only [Epos, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨m, hm, rfl⟩, hj⟩; exact ⟨m, ⟨hm, hj⟩, rfl⟩
      · rintro ⟨m, ⟨hm, hj⟩, rfl⟩; exact ⟨⟨m, hm, rfl⟩, hj⟩
    have hR : (Eneg.filter (fun p => p.2 = j)).card =
        (idxOdd.filter (fun m => (eNeg m).2 = j)).card := by
      rw [← Finset.card_image_of_injOn (heNeg_inj.mono (Finset.filter_subset _ _))]
      congr 1
      ext p
      simp only [Eneg, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨m, hm, rfl⟩, hj⟩; exact ⟨m, ⟨hm, hj⟩, rfl⟩
      · rintro ⟨m, ⟨hm, hj⟩, rfl⟩; exact ⟨⟨m, hm, rfl⟩, hj⟩
    rw [hL, hR]
    refine Finset.card_bij (fun m _ => cycNext m) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, idxEven, idxOdd] at hm ⊢
      have hm_ico := hm.1.1
      have hnext_ico := hcycNext_mem m hm_ico
      have hnext_odd : cycNext m % 2 = 1 := by rw [hcycNext_par m hm_ico, hm.1.2]
      have hnext_mem : cycNext m ∈ idxOdd := Finset.mem_filter.mpr ⟨hnext_ico, hnext_odd⟩
      refine ⟨⟨hnext_ico, hnext_odd⟩, ?_⟩
      have h1 := heNeg_snd (cycNext m) hnext_mem
      rw [hePos_snd m (Finset.mem_filter.mpr hm.1), hm.2] at h1
      exact (Sum.inr.inj h1).symm
    · intro m₁ hm₁ m₂ hm₂ heq
      have hm₁_ico := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).1
      have hm₂_ico := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1).1
      rw [← hcycPrev_next m₁ hm₁_ico, ← hcycPrev_next m₂ hm₂_ico, heq]
    · intro m hm
      simp only [Finset.mem_filter, idxOdd] at hm
      have hm_ico := hm.1.1
      have hprev_ico := hcycPrev_mem m hm_ico
      have hprev_ev : cycPrev m % 2 = 0 := by rw [hcycPrev_par m hm_ico, hm.1.2]
      refine ⟨cycPrev m, ?_, hcycNext_prev m hm_ico⟩
      simp only [Finset.mem_filter, idxEven]
      refine ⟨⟨hprev_ico, hprev_ev⟩, ?_⟩
      have h1 := hePos_snd (cycPrev m) (Finset.mem_filter.mpr ⟨hprev_ico, hprev_ev⟩)
      rw [hcycNext_prev m hm_ico, heNeg_snd m (Finset.mem_filter.mpr hm.1), hm.2] at h1
      exact (Sum.inr.inj h1).symm

/-- **Bipartite Matrix Rounding Theorem**: Any real matrix `f : I → J → ℝ` with
`0 ≤ f i j ≤ cap i j` (`cap i j : ℕ`) and natural-number row and column sums can be rounded
to a natural-number matrix `e : I → J → ℕ` with the exact same row sums, column sums, and
capacity bounds. -/
theorem bipartite_matrix_rounding {I J : Type*} [Fintype I] [Fintype J]
    (f : I → J → ℝ) (cap : I → J → ℕ) (r : I → ℕ) (c : J → ℕ)
    (hnonneg : ∀ i j, 0 ≤ f i j)
    (hcap : ∀ i j, f i j ≤ (cap i j : ℝ))
    (hrow : ∀ i, ∑ j, f i j = (r i : ℝ))
    (hcol : ∀ j, ∑ i, f i j = (c j : ℝ)) :
    ∃ e : I → J → ℕ,
      (∀ i j, e i j ≤ cap i j) ∧
      (∀ i, ∑ j, e i j = r i) ∧
      (∀ j, ∑ i, e i j = c j) := by
  suffices h : ∀ k : ℕ, ∀ f : I → J → ℝ,
      (fracSet f).card = k →
      (∀ i j, 0 ≤ f i j) →
      (∀ i j, f i j ≤ (cap i j : ℝ)) →
      (∀ i, ∑ j, f i j = (r i : ℝ)) →
      (∀ j, ∑ i, f i j = (c j : ℝ)) →
      ∃ e : I → J → ℕ,
        (∀ i j, e i j ≤ cap i j) ∧
        (∀ i, ∑ j, e i j = r i) ∧
        (∀ j, ∑ i, e i j = c j) from
    h (fracSet f).card f rfl hnonneg hcap hrow hcol
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro f hcard hnonneg hcap hrow hcol
    by_cases hempty : fracSet f = ∅
    · have hint : ∀ i j, ∃ n : ℕ, f i j = (n : ℝ) := by
        intro i j
        have hmem : (i, j) ∉ fracSet f := by rw [hempty]; simp
        simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
        rcases hmem with ⟨z, hz⟩
        have hz0 : 0 ≤ z := by
          have := hnonneg i j
          rw [hz] at this
          exact_mod_cast this
        refine ⟨z.toNat, ?_⟩
        rw [hz]
        exact_mod_cast (Int.toNat_of_nonneg hz0).symm
      choose e he using hint
      refine ⟨e, ?_, ?_, ?_⟩
      · intro i j
        have := hcap i j
        rw [he i j] at this
        exact_mod_cast this
      · intro i
        have := hrow i
        simp_rw [he] at this
        exact_mod_cast this
      · intro j
        have := hcol j
        simp_rw [he] at this
        exact_mod_cast this
    · have hne : (fracSet f).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨Epos, Eneg, hEpos_ne, hEpos_sub, hEneg_sub, hdisj, hrow_bal, hcol_bal⟩ :=
        exists_alt_cycle hrow hcol hne
      let E := Epos ∪ Eneg
      have hE_ne : E.Nonempty := hEpos_ne.mono Finset.subset_union_left
      let slack : I × J → ℝ := fun p =>
        if p ∈ Epos then (⌈f p.1 p.2⌉ : ℝ) - f p.1 p.2 else f p.1 p.2 - (⌊f p.1 p.2⌋ : ℝ)
      have hslack_pos : ∀ p ∈ E, 0 < slack p := by
        intro p hp
        by_cases hpos : p ∈ Epos
        · simp only [slack, hpos, ↓reduceIte, sub_pos]
          have hnf : ¬ IsIntVal (f p.1 p.2) := (Finset.mem_filter.mp (hEpos_sub hpos)).2
          have hle : f p.1 p.2 ≤ (⌈f p.1 p.2⌉ : ℝ) := Int.le_ceil _
          exact lt_of_le_of_ne hle (fun heq => hnf ⟨⌈f p.1 p.2⌉, heq⟩)
        · have hneg : p ∈ Eneg := by
            rcases Finset.mem_union.mp hp with h | h
            · exact (hpos h).elim
            · exact h
          simp only [slack, hpos, ↓reduceIte, sub_pos]
          have hnf : ¬ IsIntVal (f p.1 p.2) := (Finset.mem_filter.mp (hEneg_sub hneg)).2
          have hle : (⌊f p.1 p.2⌋ : ℝ) ≤ f p.1 p.2 := Int.floor_le _
          exact lt_of_le_of_ne hle (fun heq => hnf ⟨⌊f p.1 p.2⌋, heq.symm⟩)
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := Finset.exists_min_image E slack hE_ne
      let ε : ℝ := slack p₀
      have hε_pos : 0 < ε := hslack_pos p₀ hp₀_mem
      let f' : I → J → ℝ := fun i j =>
        f i j + (if (i, j) ∈ Epos then ε else 0) - (if (i, j) ∈ Eneg then ε else 0)
      have hf'_nonneg : ∀ i j, 0 ≤ f' i j := by
        intro i j
        by_cases hpos : (i, j) ∈ Epos
        · have hnotneg : (i, j) ∉ Eneg := Finset.disjoint_left.mp hdisj hpos
          simp only [f', hpos, hnotneg, ↓reduceIte, sub_zero]
          linarith [hnonneg i j]
        · by_cases hneg : (i, j) ∈ Eneg
          · simp only [f', hpos, hneg, ↓reduceIte, add_zero]
            have hle : ε ≤ slack (i, j) := hp₀_min (i, j) (Finset.mem_union_right _ hneg)
            simp only [slack, hpos, ↓reduceIte] at hle
            have hfl : (0 : ℝ) ≤ (⌊f i j⌋ : ℝ) := by
              have : (0 : ℤ) ≤ ⌊f i j⌋ := Int.floor_nonneg.mpr (hnonneg i j)
              exact_mod_cast this
            linarith
          · simp only [f', hpos, hneg, ↓reduceIte, add_zero, sub_zero]
            exact hnonneg i j
      have hf'_cap : ∀ i j, f' i j ≤ (cap i j : ℝ) := by
        intro i j
        by_cases hpos : (i, j) ∈ Epos
        · have hnotneg : (i, j) ∉ Eneg := Finset.disjoint_left.mp hdisj hpos
          simp only [f', hpos, hnotneg, ↓reduceIte, sub_zero]
          have hle : ε ≤ slack (i, j) := hp₀_min (i, j) (Finset.mem_union_left _ hpos)
          simp only [slack, hpos, ↓reduceIte] at hle
          have hcl : (⌈f i j⌉ : ℝ) ≤ (cap i j : ℝ) := by
            have : ⌈f i j⌉ ≤ (cap i j : ℤ) := Int.ceil_le.mpr (by exact_mod_cast hcap i j)
            exact_mod_cast this
          linarith
        · by_cases hneg : (i, j) ∈ Eneg
          · simp only [f', hpos, hneg, ↓reduceIte, add_zero]
            linarith [hcap i j]
          · simp only [f', hpos, hneg, ↓reduceIte, add_zero, sub_zero]
            exact hcap i j
      have hcard_row : ∀ (S : Finset (I × J)) (i : I),
          (∑ j : J, if (i, j) ∈ S then ε else 0) = ((S.filter (fun p => p.1 = i)).card : ℝ) * ε := by
        intro S i
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 2
        refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩
        · intro j₁ _ j₂ _ h; exact congrArg Prod.snd h
        · intro p hp
          obtain ⟨hpS, hpi⟩ := Finset.mem_filter.mp hp
          refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hpi.symm rfl⟩
          rw [← hpi]
          exact hpS
      have hcard_col : ∀ (S : Finset (I × J)) (j : J),
          (∑ i : I, if (i, j) ∈ S then ε else 0) = ((S.filter (fun p => p.2 = j)).card : ℝ) * ε := by
        intro S j
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 2
        refine Finset.card_bij (fun i _ => (i, j)) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩
        · intro i₁ _ i₂ _ h; exact congrArg Prod.fst h
        · intro p hp
          obtain ⟨hpS, hpj⟩ := Finset.mem_filter.mp hp
          refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext rfl hpj.symm⟩
          rw [← hpj]
          exact hpS
      have hf'_row : ∀ i, ∑ j, f' i j = (r i : ℝ) := by
        intro i
        have hsum : ∑ j, f' i j =
            (∑ j, f i j) + (∑ j, if (i, j) ∈ Epos then ε else 0) -
            (∑ j, if (i, j) ∈ Eneg then ε else 0) := by
          simp only [f', Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [hsum, hrow i, hcard_row Epos i, hcard_row Eneg i, hrow_bal i]
        ring
      have hf'_col : ∀ j, ∑ i, f' i j = (c j : ℝ) := by
        intro j
        have hsum : ∑ i, f' i j =
            (∑ i, f i j) + (∑ i, if (i, j) ∈ Epos then ε else 0) -
            (∑ i, if (i, j) ∈ Eneg then ε else 0) := by
          simp only [f', Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [hsum, hcol j, hcard_col Epos j, hcard_col Eneg j, hcol_bal j]
        ring
      have hsub : fracSet f' ⊆ fracSet f := by
        intro p hp
        by_contra hnot
        simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp hnot
        have hp_not_pos : p ∉ Epos := fun h => hnot (hEpos_sub h |> Finset.mem_filter.mp |>.2)
        have hp_not_neg : p ∉ Eneg := fun h => hnot (hEneg_sub h |> Finset.mem_filter.mp |>.2)
        have hfeq : f' p.1 p.2 = f p.1 p.2 := by
          simp [f', hp_not_pos, hp_not_neg]
        rw [hfeq] at hp
        exact hp (not_not.mp hnot)
      have hp₀_in : p₀ ∈ fracSet f := by
        rcases Finset.mem_union.mp hp₀_mem with h | h
        · exact hEpos_sub h
        · exact hEneg_sub h
      have hp₀_out : p₀ ∉ fracSet f' := by
        simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        by_cases hpos : p₀ ∈ Epos
        · have hnotneg : p₀ ∉ Eneg := Finset.disjoint_left.mp hdisj hpos
          refine ⟨⌈f p₀.1 p₀.2⌉, ?_⟩
          simp only [f', hpos, hnotneg, ↓reduceIte, sub_zero, ε, slack]
          ring
        · have hneg : p₀ ∈ Eneg := by
            rcases Finset.mem_union.mp hp₀_mem with h | h
            · exact (hpos h).elim
            · exact h
          refine ⟨⌊f p₀.1 p₀.2⌋, ?_⟩
          simp only [f', hpos, hneg, ↓reduceIte, add_zero, ε, slack]
          ring
      have hlt : (fracSet f').card < k := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq => hp₀_out (heq ▸ hp₀_in)⟩)
      exact ih (fracSet f').card hlt f' rfl hf'_nonneg hf'_cap hf'_row hf'_col

end MatrixRounding

/- ### Section 2: Baranyai's Theorem (1975) and Balanced Partition -/

section Baranyai

private def restrictFin {m : ℕ} (T : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun v : Fin m => v.castSucc ∈ T

private lemma card_restrictFin_of_mem {m : ℕ} {T : Finset (Fin (m + 1))}
    (h : Fin.last m ∈ T) : (restrictFin T).card + 1 = T.card := by
  have h1 : (restrictFin T).card = (T.erase (Fin.last m)).card := by
    refine Finset.card_bij (fun v _ => v.castSucc) ?_ ?_ ?_
    · intro v hv
      simp only [restrictFin, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last v, hv⟩
    · intro v₁ _ v₂ _ heq; exact Fin.castSucc_injective m heq
    · intro w hw
      obtain ⟨hne, hwT⟩ := Finset.mem_erase.mp hw
      obtain ⟨v, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      exact ⟨v, by simp [restrictFin, hwT], rfl⟩
  rw [h1, Finset.card_erase_add_one h]

private lemma card_restrictFin_of_not_mem {m : ℕ} {T : Finset (Fin (m + 1))}
    (h : Fin.last m ∉ T) : (restrictFin T).card = T.card := by
  refine Finset.card_bij (fun v _ => v.castSucc) ?_ ?_ ?_
  · intro v hv
    simp only [restrictFin, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hv
  · intro v₁ _ v₂ _ heq; exact Fin.castSucc_injective m heq
  · intro w hw
    have hne : w ≠ Fin.last m := fun heq => h (heq ▸ hw)
    obtain ⟨v, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    exact ⟨v, by simp [restrictFin, hw], rfl⟩

private lemma restrictFin_map_castSucc {m : ℕ} (S : Finset (Fin m)) :
    restrictFin (S.map Fin.castSuccEmb) = S := by
  ext v
  simp [restrictFin]

private lemma restrictFin_insert_last {m : ℕ} (S : Finset (Fin m)) :
    restrictFin (insert (Fin.last m) (S.map Fin.castSuccEmb)) = S := by
  ext v
  simp [restrictFin, Fin.castSucc_ne_last]

private lemma map_castSucc_restrictFin {m : ℕ} {T : Finset (Fin (m + 1))}
    (h : Fin.last m ∉ T) : (restrictFin T).map Fin.castSuccEmb = T := by
  ext w
  simp only [Finset.mem_map, Fin.castSuccEmb_apply, restrictFin, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact hv
  · intro hw
    have hne : w ≠ Fin.last m := fun heq => h (heq ▸ hw)
    obtain ⟨v, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    exact ⟨v, hw, rfl⟩

private lemma insert_last_map_castSucc_restrictFin {m : ℕ} {T : Finset (Fin (m + 1))}
    (h : Fin.last m ∈ T) : insert (Fin.last m) ((restrictFin T).map Fin.castSuccEmb) = T := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply, restrictFin,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · exact h
    · exact hv
  · intro hw
    by_cases hlast : w = Fin.last m
    · left; exact hlast
    · right
      obtain ⟨v, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
      exact ⟨v, hw, rfl⟩

private lemma baranyai_induction {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hdvd : k ∣ n) :
    ∀ m ≤ n,
      ∃ mult : Fin ((n - 1).choose (k - 1)) → Finset (Fin m) → ℕ,
        (∀ S : Finset (Fin m),
          ∑ l, mult l S = if S.card ≤ k then (n - m).choose (k - S.card) else 0) ∧
        (∀ l, ∑ S : Finset (Fin m), mult l S = n / k) ∧
        (∀ l (v : Fin m), ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => v ∈ S),
          mult l S = 1) := by
  set L := (n - 1).choose (k - 1)
  have hkq : k * (n / k) = n := Nat.mul_div_cancel' hdvd
  have hLn : L * (n / k) = n.choose k := by
    have h1 : n * L = n.choose k * k := by
      have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      have hn1 : n - 1 + 1 = n := by omega
      have hk1 : k - 1 + 1 = k := by omega
      rw [hn1, hk1] at this
      simpa [L, mul_comm] using this
    have h2 : L * (n / k) * k = n.choose k * k := by
      calc
        L * (n / k) * k = (k * (n / k)) * L := by ring
        _ = n * L := by rw [hkq]
        _ = n.choose k * k := h1
    exact Nat.eq_of_mul_eq_mul_right (by omega) h2
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun _ _ => n / k, ?_, ?_, ?_⟩
    · intro S
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      subst hS
      simp only [Finset.card_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact hLn
    · intro l
      have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext S
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Finset.eq_empty_of_isEmpty S
      rw [huniv, Finset.sum_singleton]
    · intro _ v
      exact Fin.elim0 v
  | succ m ih =>
    intro hm1
    have hmn : m < n := by omega
    obtain ⟨mult, hsum, htot, hcov⟩ := ih (by omega)
    have hpos_bounds : ∀ l (S : Finset (Fin m)), 0 < mult l S →
        S.card ≤ k ∧ k - S.card ≤ n - m := by
      intro l S hpos
      have hsum_pos : 0 < ∑ l', mult l' S :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun l' => mult l' S)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
      rw [hsum S] at hsum_pos
      by_cases hle : S.card ≤ k
      · simp only [hle, ↓reduceIte] at hsum_pos
        refine ⟨hle, ?_⟩
        by_contra hgt
        push Not at hgt
        rw [Nat.choose_eq_zero_of_lt hgt] at hsum_pos
        omega
      · simp only [hle, ↓reduceIte] at hsum_pos
        omega
    let f : Fin L → Finset (Fin m) → ℝ := fun l S =>
      (mult l S : ℝ) * ((k - S.card : ℕ) : ℝ) / ((n - m : ℕ) : ℝ)
    let colSum : Finset (Fin m) → ℕ := fun S =>
      if S.card < k then (n - (m + 1)).choose (k - (S.card + 1)) else 0
    have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - m by omega)
    have hf_nonneg : ∀ l S, 0 ≤ f l S := by
      intro l S
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt hnm_pos)
    have hf_cap : ∀ l S, f l S ≤ (mult l S : ℝ) := by
      intro l S
      by_cases h0 : mult l S = 0
      · simp [f, h0]
      · have hb := hpos_bounds l S (Nat.pos_of_ne_zero h0)
        have hfrac : ((k - S.card : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hnm_pos]
          exact_mod_cast hb.2
        calc
          f l S = (mult l S : ℝ) * (((k - S.card : ℕ) : ℝ) / ((n - m : ℕ) : ℝ)) := by
            simp only [f, mul_div_assoc]
          _ ≤ (mult l S : ℝ) * 1 := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
          _ = (mult l S : ℝ) := mul_one _
    have hf_row : ∀ l, ∑ S : Finset (Fin m), f l S = ((1 : ℕ) : ℝ) := by
      intro l
      have hcard_sum : ∑ S : Finset (Fin m), mult l S * S.card = m := by
        calc
          ∑ S : Finset (Fin m), mult l S * S.card
              = ∑ S : Finset (Fin m), ∑ _v ∈ S, mult l S := by
                refine Finset.sum_congr rfl fun S _ => ?_
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ S : Finset (Fin m), ∑ v : Fin m, if v ∈ S then mult l S else 0 := by
                refine Finset.sum_congr rfl fun S _ => ?_
                rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ v : Fin m, ∑ S : Finset (Fin m), if v ∈ S then mult l S else 0 :=
                Finset.sum_comm
          _ = ∑ v : Fin m, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => v ∈ S),
                mult l S := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.sum_filter]
          _ = ∑ _v : Fin m, 1 := Finset.sum_congr rfl fun v _ => hcov l v
          _ = m := by simp
      have hrem_sum : ∑ S : Finset (Fin m), mult l S * (k - S.card) = n - m := by
        have hadd : (∑ S : Finset (Fin m), mult l S * (k - S.card)) +
            (∑ S : Finset (Fin m), mult l S * S.card) = n := by
          rw [← Finset.sum_add_distrib]
          calc
            ∑ S : Finset (Fin m), (mult l S * (k - S.card) + mult l S * S.card)
                = ∑ S : Finset (Fin m), mult l S * k := by
                  refine Finset.sum_congr rfl fun S _ => ?_
                  by_cases h0 : mult l S = 0
                  · simp [h0]
                  · have hle := (hpos_bounds l S (Nat.pos_of_ne_zero h0)).1
                    rw [← mul_add, Nat.sub_add_cancel hle]
            _ = (∑ S : Finset (Fin m), mult l S) * k := (Finset.sum_mul _ _ _).symm
            _ = (n / k) * k := by rw [htot l]
            _ = n := by rw [mul_comm]; exact hkq
        omega
      calc
        ∑ S : Finset (Fin m), f l S
            = (∑ S : Finset (Fin m), ((mult l S * (k - S.card) : ℕ) : ℝ)) /
                ((n - m : ℕ) : ℝ) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun S _ => ?_
              simp [f, Nat.cast_mul]
        _ = ((∑ S : Finset (Fin m), mult l S * (k - S.card) : ℕ) : ℝ) /
              ((n - m : ℕ) : ℝ) := by rw [Nat.cast_sum]
        _ = ((n - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) := by rw [hrem_sum]
        _ = ((1 : ℕ) : ℝ) := by simp [div_self (ne_of_gt hnm_pos)]
    have hf_col : ∀ S : Finset (Fin m), ∑ l : Fin L, f l S = (colSum S : ℝ) := by
      intro S
      have hfactor : ∑ l : Fin L, f l S =
          ((∑ l : Fin L, mult l S : ℕ) : ℝ) * ((k - S.card : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
      rw [hfactor, hsum S]
      by_cases hlt : S.card < k
      · have hle : S.card ≤ k := le_of_lt hlt
        simp only [hle, hlt, colSum, ↓reduceIte]
        have hch : (n - m) * (n - (m + 1)).choose (k - (S.card + 1)) =
            (n - m).choose (k - S.card) * (k - S.card) := by
          have := Nat.add_one_mul_choose_eq (n - (m + 1)) (k - (S.card + 1))
          have h1 : n - (m + 1) + 1 = n - m := by omega
          have h2 : k - (S.card + 1) + 1 = k - S.card := by omega
          rw [h1, h2] at this
          simpa [mul_comm] using this
        rw [div_eq_iff (ne_of_gt hnm_pos)]
        have hchR : ((n - m : ℕ) : ℝ) * ((n - (m + 1)).choose (k - (S.card + 1)) : ℝ) =
            ((n - m).choose (k - S.card) : ℝ) * ((k - S.card : ℕ) : ℝ) := by
          exact_mod_cast hch
        linarith
      · have hsub0 : k - S.card = 0 := by omega
        simp [colSum, hlt, hsub0]
    obtain ⟨e, he_cap, he_row, he_col⟩ :=
      bipartite_matrix_rounding f mult (fun _ => 1) colSum hf_nonneg hf_cap hf_row hf_col
    let mult' : Fin L → Finset (Fin (m + 1)) → ℕ := fun l T =>
      if Fin.last m ∈ T then e l (restrictFin T) else mult l (restrictFin T) - e l (restrictFin T)
    have hsplit : ∀ (P : Finset (Fin m) → Prop) [DecidablePred P] (g : Finset (Fin (m + 1)) → ℕ),
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (m + 1)) => P (restrictFin T)), g T) =
        (∑ S ∈ Finset.univ.filter P, g (insert (Fin.last m) (S.map Fin.castSuccEmb))) +
        (∑ S ∈ Finset.univ.filter P, g (S.map Fin.castSuccEmb)) := by
      intro P _ g
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun T : Finset (Fin (m + 1)) => Fin.last m ∈ T)]
      congr 1
      · refine Finset.sum_bij (fun T _ => restrictFin T) ?_ ?_ ?_ ?_
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
          exact hT.1
        · intro T₁ hT₁ T₂ hT₂ heq
          have h1 : Fin.last m ∈ T₁ := (Finset.mem_filter.mp hT₁).2
          have h2 : Fin.last m ∈ T₂ := (Finset.mem_filter.mp hT₂).2
          rw [← insert_last_map_castSucc_restrictFin h1,
              ← insert_last_map_castSucc_restrictFin h2, heq]
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          refine ⟨insert (Fin.last m) (S.map Fin.castSuccEmb), ?_, restrictFin_insert_last S⟩
          simp [restrictFin_insert_last, hS]
        · intro T hT
          have h1 : Fin.last m ∈ T := (Finset.mem_filter.mp hT).2
          rw [insert_last_map_castSucc_restrictFin h1]
      · refine Finset.sum_bij (fun T _ => restrictFin T) ?_ ?_ ?_ ?_
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
          exact hT.1
        · intro T₁ hT₁ T₂ hT₂ heq
          have h1 : Fin.last m ∉ T₁ := (Finset.mem_filter.mp hT₁).2
          have h2 : Fin.last m ∉ T₂ := (Finset.mem_filter.mp hT₂).2
          rw [← map_castSucc_restrictFin h1, ← map_castSucc_restrictFin h2, heq]
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          refine ⟨S.map Fin.castSuccEmb, ?_, restrictFin_map_castSucc S⟩
          simp [restrictFin_map_castSucc, hS, Fin.castSucc_ne_last]
        · intro T hT
          have h1 : Fin.last m ∉ T := (Finset.mem_filter.mp hT).2
          rw [map_castSucc_restrictFin h1]
    refine ⟨mult', ?_, ?_, ?_⟩
    · intro T
      by_cases hlast : Fin.last m ∈ T
      · have hcardT : (restrictFin T).card + 1 = T.card := card_restrictFin_of_mem hlast
        simp only [mult', hlast, ↓reduceIte]
        rw [he_col (restrictFin T)]
        simp only [colSum]
        by_cases hlt : (restrictFin T).card < k
        · have hle : T.card ≤ k := by omega
          simp only [hlt, hle, ↓reduceIte, hcardT]
        · have hle : ¬ T.card ≤ k := by omega
          simp only [hlt, hle, ↓reduceIte]
      · have hcardT : (restrictFin T).card = T.card := card_restrictFin_of_not_mem hlast
        simp only [mult', hlast, ↓reduceIte]
        have hsub_sum : ∑ l : Fin L, (mult l (restrictFin T) - e l (restrictFin T)) =
            (∑ l : Fin L, mult l (restrictFin T)) - (∑ l : Fin L, e l (restrictFin T)) := by
          have hadd : (∑ l : Fin L, (mult l (restrictFin T) - e l (restrictFin T))) +
              (∑ l : Fin L, e l (restrictFin T)) = ∑ l : Fin L, mult l (restrictFin T) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => Nat.sub_add_cancel (he_cap l (restrictFin T))
          omega
        rw [hsub_sum, hsum (restrictFin T), he_col (restrictFin T), hcardT]
        simp only [colSum, hcardT]
        by_cases hlt : T.card < k
        · have hle : T.card ≤ k := le_of_lt hlt
          simp only [hlt, hle, ↓reduceIte]
          have hpascal : (n - m).choose (k - T.card) =
              (n - (m + 1)).choose (k - (T.card + 1)) + (n - (m + 1)).choose (k - T.card) := by
            have h1 : n - m = (n - (m + 1)) + 1 := by omega
            have h2 : k - T.card = (k - (T.card + 1)) + 1 := by omega
            rw [h1, h2, Nat.choose_succ_succ]
          omega
        · by_cases heq : T.card = k
          · simp [heq]
          · have hgt : ¬ T.card ≤ k := by omega
            simp [hlt, hgt]
    · intro l
      have h := hsplit (fun _ => True) (mult' l)
      simp only [Finset.filter_true] at h
      rw [h]
      have h1 : ∑ S : Finset (Fin m), mult' l (insert (Fin.last m) (S.map Fin.castSuccEmb)) =
          ∑ S : Finset (Fin m), e l S := by
        refine Finset.sum_congr rfl fun S _ => ?_
        simp [mult', restrictFin_insert_last]
      have h2 : ∑ S : Finset (Fin m), mult' l (S.map Fin.castSuccEmb) =
          ∑ S : Finset (Fin m), (mult l S - e l S) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        have hnot : Fin.last m ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
        simp [mult', hnot, restrictFin_map_castSucc]
      rw [h1, h2, ← Finset.sum_add_distrib]
      calc
        ∑ S : Finset (Fin m), (e l S + (mult l S - e l S))
            = ∑ S : Finset (Fin m), mult l S :=
              Finset.sum_congr rfl fun S _ => Nat.add_sub_of_le (he_cap l S)
        _ = n / k := htot l
    · intro l w
      by_cases hw : w = Fin.last m
      · subst hw
        have hbij : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (m + 1)) => Fin.last m ∈ T),
            mult' l T = ∑ S : Finset (Fin m), e l S := by
          refine Finset.sum_bij (fun T _ => restrictFin T) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro T₁ hT₁ T₂ hT₂ heq
            have h1 : Fin.last m ∈ T₁ := (Finset.mem_filter.mp hT₁).2
            have h2 : Fin.last m ∈ T₂ := (Finset.mem_filter.mp hT₂).2
            rw [← insert_last_map_castSucc_restrictFin h1,
                ← insert_last_map_castSucc_restrictFin h2, heq]
          · intro S _
            refine ⟨insert (Fin.last m) (S.map Fin.castSuccEmb), ?_, restrictFin_insert_last S⟩
            simp
          · intro T hT
            have h1 : Fin.last m ∈ T := (Finset.mem_filter.mp hT).2
            simp [mult', h1]
        rw [hbij, he_row l]
      · obtain ⟨v, rfl⟩ := Fin.exists_castSucc_eq.mpr hw
        have hpred : ∑ S ∈ Finset.univ.filter (fun T : Finset (Fin (m + 1)) => v.castSucc ∈ T),
            mult' l S =
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (m + 1)) => v ∈ restrictFin T),
            mult' l T :=
          Finset.sum_congr (by ext T; simp [restrictFin]) (fun _ _ => rfl)
        rw [hpred, hsplit (fun S => v ∈ S) (mult' l)]
        have h1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => v ∈ S),
            mult' l (insert (Fin.last m) (S.map Fin.castSuccEmb)) =
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => v ∈ S), e l S := by
          refine Finset.sum_congr rfl fun S _ => ?_
          simp [mult', restrictFin_insert_last]
        have h2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => v ∈ S),
            mult' l (S.map Fin.castSuccEmb) =
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => v ∈ S),
              (mult l S - e l S) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          have hnot : Fin.last m ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
          simp [mult', hnot, restrictFin_map_castSucc]
        rw [h1, h2, ← Finset.sum_add_distrib]
        calc
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => v ∈ S),
              (e l S + (mult l S - e l S))
              = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => v ∈ S), mult l S :=
                Finset.sum_congr rfl fun S _ => Nat.add_sub_of_le (he_cap l S)
          _ = 1 := hcov l v

/-- A `Finset` of `Finset`s is a matching if its elements are pairwise disjoint. -/
def IsMatching {α : Type*} [DecidableEq α] (M : Finset (Finset α)) : Prop :=
  ∀ S ∈ M, ∀ T ∈ M, S ≠ T → Disjoint S T

/-- **Baranyai's Theorem (1975)**: For `k ≥ 1`, `n ≥ 1`, and `k ∣ n`, the complete `k`-uniform
hypergraph on `Fin n` can be partitioned into `L = n.choose k * k / n` pairwise-disjoint
perfect matchings (each of size `n / k`, covering every vertex of `Fin n` exactly once). -/
theorem baranyai_theorem {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hdvd : k ∣ n) :
    ∃ M : Fin (n.choose k * k / n) → Finset (Finset (Fin n)),
      (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      Finset.univ.biUnion M = (Finset.univ : Finset (Fin n)).powersetCard k ∧
      (∀ l, IsMatching (M l)) ∧
      (∀ l, (M l).card = n / k) ∧
      (∀ l (v : Fin n), ((M l).filter (fun S => v ∈ S)).card = 1) := by
  have hL_eq : (n - 1).choose (k - 1) = n.choose k * k / n := by
    have h1 : n * (n - 1).choose (k - 1) = n.choose k * k := by
      have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      have hn1 : n - 1 + 1 = n := by omega
      have hk1 : k - 1 + 1 = k := by omega
      rw [hn1, hk1] at this
      simpa [mul_comm] using this
    rw [← h1, Nat.mul_div_cancel_left _ (by omega)]
  obtain ⟨mult, hsum, htot, hcov⟩ := baranyai_induction hk hn hdvd n le_rfl
  let M₀ : Fin ((n - 1).choose (k - 1)) → Finset (Finset (Fin n)) := fun l =>
    Finset.univ.filter fun S : Finset (Fin n) => mult l S = 1
  have hsum' : ∀ S : Finset (Fin n),
      ∑ l, mult l S = if S.card = k then 1 else 0 := by
    intro S
    rw [hsum S, Nat.sub_self]
    by_cases hle : S.card ≤ k
    · simp only [hle, ↓reduceIte]
      by_cases heq : S.card = k
      · simp [heq]
      · have hpos : 0 < k - S.card := by omega
        simp [heq, Nat.choose_eq_zero_of_lt hpos]
    · have hne : S.card ≠ k := by omega
      simp [hle, hne]
  have hmult_le1 : ∀ l S, mult l S ≤ 1 := by
    intro l S
    calc
      mult l S ≤ ∑ l', mult l' S :=
        Finset.single_le_sum (f := fun l' => mult l' S) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      _ ≤ 1 := by rw [hsum' S]; split_ifs <;> omega
  have hmult_eq_ite : ∀ l S, mult l S = if S ∈ M₀ l then 1 else 0 := by
    intro l S
    have hle := hmult_le1 l S
    simp only [M₀, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  let eFin : Fin (n.choose k * k / n) ≃ Fin ((n - 1).choose (k - 1)) := finCongr hL_eq.symm
  let M : Fin (n.choose k * k / n) → Finset (Finset (Fin n)) := fun l => M₀ (eFin l)
  have hdisj : ∀ i j, i ≠ j → Disjoint (M i) (M j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro S hi hj
    have hene : eFin i ≠ eFin j := fun h => hij (eFin.injective h)
    have h2 : mult (eFin i) S + mult (eFin j) S ≤ ∑ l, mult l S := by
      rw [← Finset.sum_pair (f := fun l => mult l S) hene]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hmi : mult (eFin i) S = 1 := (Finset.mem_filter.mp hi).2
    have hmj : mult (eFin j) S = 1 := (Finset.mem_filter.mp hj).2
    have hs1 : ∑ l, mult l S ≤ 1 := by rw [hsum' S]; split_ifs <;> omega
    omega
  have hcov_one : ∀ l (v : Fin n), ((M l).filter (fun S => v ∈ S)).card = 1 := by
    intro l v
    have h1 := hcov (eFin l) v
    have h2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => v ∈ S), mult (eFin l) S =
        ((M l).filter (fun S => v ∈ S)).card := by
      calc
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => v ∈ S), mult (eFin l) S
            = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => v ∈ S),
                if S ∈ M l then 1 else 0 :=
              Finset.sum_congr rfl fun S _ => hmult_eq_ite (eFin l) S
        _ = ((Finset.univ.filter (fun S : Finset (Fin n) => v ∈ S)).filter (fun S => S ∈ M l)).card := by
              rw [Finset.sum_boole, Nat.cast_id]
        _ = ((M l).filter (fun S => v ∈ S)).card := by
              congr 1; ext S; simp [and_comm]
    omega
  refine ⟨M, hdisj, ?_, ?_, ?_, hcov_one⟩
  · ext S
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · rintro ⟨l, hl⟩
      have hm1 : mult (eFin l) S = 1 := (Finset.mem_filter.mp hl).2
      have hpos : 0 < ∑ l', mult l' S :=
        lt_of_lt_of_le (by omega)
          (Finset.single_le_sum (f := fun l' => mult l' S) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ (eFin l)))
      rw [hsum' S] at hpos
      by_contra hne
      simp [hne] at hpos
    · intro hcard
      have hsum1 : ∑ l, mult l S = 1 := by rw [hsum' S]; simp [hcard]
      have hex : ∃ l, mult l S ≠ 0 := by
        by_contra hall
        push Not at hall
        simp [hall] at hsum1
      obtain ⟨l, hl⟩ := hex
      have hl1 : mult l S = 1 := by have := hmult_le1 l S; omega
      refine ⟨eFin.symm l, ?_⟩
      simp [M, M₀, hl1]
  · intro l S hS T hT hne
    rw [Finset.disjoint_left]
    intro v hvS hvT
    have hsub : ({S, T} : Finset (Finset (Fin n))) ⊆ (M l).filter (fun A => v ∈ A) := by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      simp only [Finset.mem_filter]
      rcases hA with rfl | rfl
      · exact ⟨hS, hvS⟩
      · exact ⟨hT, hvT⟩
    have h2 : 2 ≤ ((M l).filter (fun A => v ∈ A)).card := by
      calc
        2 = ({S, T} : Finset (Finset (Fin n))).card := (Finset.card_pair hne).symm
        _ ≤ ((M l).filter (fun A => v ∈ A)).card := Finset.card_le_card hsub
    have h1 := hcov_one l v
    omega
  · intro l
    have h1 := htot (eFin l)
    have h2 : ∑ S : Finset (Fin n), mult (eFin l) S = (M l).card := by
      calc
        ∑ S : Finset (Fin n), mult (eFin l) S
            = ∑ S : Finset (Fin n), if S ∈ M l then 1 else 0 :=
              Finset.sum_congr rfl fun S _ => hmult_eq_ite (eFin l) S
        _ = (M l).card := by simp
    omega

/-- The padded ground set size `n' = k * ⌈n / k⌉`. -/
def baranyaiPad (n k : ℕ) : ℕ := k * ((n + k - 1) / k)

/-- The number of matching-blocks `m = ⌈(n'.choose k * k / n') / k⌉` for `n' = baranyaiPad n k`. -/
def baranyaiNumBlocks (n k : ℕ) : ℕ :=
  let n' := baranyaiPad n k
  if n = 0 then 0 else ((n'.choose k * k / n') + k - 1) / k

lemma le_baranyaiPad {n k : ℕ} (hk : 1 ≤ k) : n ≤ baranyaiPad n k := by
  unfold baranyaiPad
  have h := Nat.div_add_mod (n + k - 1) k
  have hmod : (n + k - 1) % k < k := Nat.mod_lt _ (by omega)
  omega

lemma baranyaiPad_le {n k : ℕ} : baranyaiPad n k ≤ n + k - 1 := by
  unfold baranyaiPad
  exact Nat.mul_div_le (n + k - 1) k

lemma dvd_baranyaiPad (n k : ℕ) : k ∣ baranyaiPad n k := ⟨(n + k - 1) / k, rfl⟩

lemma baranyaiNumBlocks_pos {n k : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n) :
    1 ≤ baranyaiNumBlocks n k := by
  have hn0 : n ≠ 0 := by omega
  simp only [baranyaiNumBlocks, hn0, ↓reduceIte]
  set n' := baranyaiPad n k
  have hn' : k ≤ n' := le_trans hnk (le_baranyaiPad hk)
  have h1 : n' * (n' - 1).choose (k - 1) = n'.choose k * k := by
    have := Nat.add_one_mul_choose_eq (n' - 1) (k - 1)
    have ha : n' - 1 + 1 = n' := by omega
    have hb : k - 1 + 1 = k := by omega
    rw [ha, hb] at this
    simpa [mul_comm] using this
  have hL : n'.choose k * k / n' = (n' - 1).choose (k - 1) := by
    rw [← h1, Nat.mul_div_cancel_left _ (by omega)]
  have hL_pos : 1 ≤ (n' - 1).choose (k - 1) := Nat.choose_pos (by omega)
  rw [hL]
  exact Nat.div_pos (by omega) (by omega)

lemma baranyaiNumBlocks_mul_pad_le {n k : ℕ} (hk : 1 ≤ k) :
    baranyaiNumBlocks n k * baranyaiPad n k ≤ (baranyaiPad n k).choose k + baranyaiPad n k := by
  by_cases hn0 : n = 0
  · simp [baranyaiNumBlocks, hn0]
  · simp only [baranyaiNumBlocks, hn0, ↓reduceIte]
    set n' := baranyaiPad n k
    have hn' : 1 ≤ n' := by have := le_baranyaiPad (n := n) hk; omega
    set L := n'.choose k * k / n'
    have hLn' : L * n' = n'.choose k * k := by
      have h1 : n' * (n' - 1).choose (k - 1) = n'.choose k * k := by
        have := Nat.add_one_mul_choose_eq (n' - 1) (k - 1)
        have ha : n' - 1 + 1 = n' := by omega
        have hb : k - 1 + 1 = k := by omega
        rw [ha, hb] at this
        simpa [mul_comm] using this
      have hL : L = (n' - 1).choose (k - 1) := by
        rw [show L = n'.choose k * k / n' from rfl, ← h1, Nat.mul_div_cancel_left _ (by omega)]
      rw [hL, mul_comm, h1]
    have hm_le : ((L + k - 1) / k) * k ≤ L + k - 1 := by
      rw [mul_comm]; exact Nat.mul_div_le (L + k - 1) k
    have hmul : (((L + k - 1) / k) * n') * k ≤ (n'.choose k + n') * k := by
      calc
        (((L + k - 1) / k) * n') * k = (((L + k - 1) / k) * k) * n' := by ring
        _ ≤ (L + k - 1) * n' := Nat.mul_le_mul_right n' hm_le
        _ = (L + (k - 1)) * n' := by rw [Nat.add_sub_assoc hk]
        _ = L * n' + (k - 1) * n' := add_mul L (k - 1) n'
        _ = n'.choose k * k + (k - 1) * n' := by rw [hLn']
        _ ≤ n'.choose k * k + k * n' := by
              have : k - 1 ≤ k := Nat.sub_le k 1
              exact Nat.add_le_add_left (Nat.mul_le_mul_right n' this) _
        _ = (n'.choose k + n') * k := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

lemma baranyaiNumBlocks_mul_le {n k : ℕ} (hk : 1 ≤ k) :
    baranyaiNumBlocks n k * n ≤ (baranyaiPad n k).choose k + baranyaiPad n k :=
  le_trans (Nat.mul_le_mul_left _ (le_baranyaiPad hk)) (baranyaiNumBlocks_mul_pad_le hk)

/-- **Balanced Matching-Block Partition (Corollary of Baranyai's Theorem)**:
For any `k ≥ 1` and `n : ℕ`, `(Finset.univ : Finset (Fin n)).powersetCard k` can be
partitioned into `m = baranyaiNumBlocks n k` pairwise-disjoint blocks `A : Fin m → Finset (Finset (Fin n))`
such that each `A i` is a union of at most `k` pairwise-disjoint matchings, hence:
- every vertex `v : Fin n` has degree `≤ k` in `A i`,
- `(A i).card ≤ n`,
- every pairwise-intersecting subfamily `S ⊆ A i` has `S.card ≤ k`. -/
theorem baranyai_balanced_partition (n k : ℕ) (hk : 1 ≤ k) :
    ∃ A : Fin (baranyaiNumBlocks n k) → Finset (Finset (Fin n)),
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      Finset.univ.biUnion A = (Finset.univ : Finset (Fin n)).powersetCard k ∧
      (∀ i, ∃ (t : ℕ) (M : Fin t → Finset (Finset (Fin n))),
        t ≤ k ∧ (∀ a b, a ≠ b → Disjoint (M a) (M b)) ∧
        (∀ a, IsMatching (M a)) ∧ Finset.univ.biUnion M = A i) ∧
      (∀ i (v : Fin n), ((A i).filter (fun S => v ∈ S)).card ≤ k) ∧
      (∀ i, (A i).card ≤ n) ∧
      (∀ i (S : Finset (Finset (Fin n))), S ⊆ A i →
        (∀ e₁ ∈ S, ∀ e₂ ∈ S, (e₁ ∩ e₂).Nonempty) → S.card ≤ k) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hm0 : baranyaiNumBlocks 0 k = 0 := by simp [baranyaiNumBlocks]
    refine ⟨fun i => (hm0 ▸ i).elim0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact (hm0 ▸ i).elim0
    · ext S
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      constructor
      · rintro ⟨i, _⟩; exact (hm0 ▸ i).elim0
      · intro hcard
        have : S = ∅ := Finset.eq_empty_of_isEmpty S
        subst this
        simp at hcard
        omega
    · intro i; exact (hm0 ▸ i).elim0
    · intro i; exact (hm0 ▸ i).elim0
    · intro i; exact (hm0 ▸ i).elim0
    · intro i; exact (hm0 ▸ i).elim0
  · set n' := baranyaiPad n k
    have hn_le : n ≤ n' := le_baranyaiPad hk
    have hn'_pos : 1 ≤ n' := by omega
    have hdvd : k ∣ n' := dvd_baranyaiPad n k
    set L := n'.choose k * k / n'
    set m := baranyaiNumBlocks n k
    have hm_eq : m = (L + k - 1) / k := by simp [m, baranyaiNumBlocks, hn0, L, n']
    obtain ⟨M', hM'_disj, hM'_union, hM'_match, _, _⟩ := baranyai_theorem hk hn'_pos hdvd
    let emb : Fin n ↪ Fin n' := Fin.castLEEmb hn_le
    let M : Fin L → Finset (Finset (Fin n)) := fun l =>
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S => S.map emb ∈ M' l
    have hM_disj : ∀ a b, a ≠ b → Disjoint (M a) (M b) := by
      intro a b hab
      rw [Finset.disjoint_left]
      intro S ha hb
      exact Finset.disjoint_left.mp (hM'_disj a b hab)
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hM_union : Finset.univ.biUnion M = (Finset.univ : Finset (Fin n)).powersetCard k := by
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, M, Finset.mem_filter]
      constructor
      · rintro ⟨_, hS, _⟩; exact hS
      · intro hS
        have hS' : S.map emb ∈ (Finset.univ : Finset (Fin n')).powersetCard k := by
          rw [Finset.mem_powersetCard] at hS ⊢
          exact ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hS.2⟩
        rw [← hM'_union, Finset.mem_biUnion] at hS'
        rcases hS' with ⟨l, _, hl⟩
        exact ⟨l, hS, hl⟩
    have hM_match : ∀ l, IsMatching (M l) := by
      intro l S hS T hT hne
      have hS' := (Finset.mem_filter.mp hS).2
      have hT' := (Finset.mem_filter.mp hT).2
      have hne' : S.map emb ≠ T.map emb := fun heq =>
        hne (Finset.map_injective emb heq)
      have hd := hM'_match l _ hS' _ hT' hne'
      rw [Finset.disjoint_left] at hd ⊢
      intro v hvS hvT
      exact hd (Finset.mem_map_of_mem emb hvS) (Finset.mem_map_of_mem emb hvT)
    let idx : Fin m → Finset (Fin L) := fun i =>
      Finset.univ.filter fun l : Fin L => l.1 / k = i.1
    let A : Fin m → Finset (Finset (Fin n)) := fun i => (idx i).biUnion M
    have hidx_card : ∀ i, (idx i).card ≤ k := by
      intro i
      have hcard : (idx i).card ≤ (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_le_card_of_injOn (fun l : Fin L => ⟨l.1 % k, Nat.mod_lt _ (by omega)⟩)
          (fun _ _ => Finset.mem_univ _) ?_
        intro l₁ hl₁ l₂ hl₂ heq
        simp only [Finset.mem_coe, idx, Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
        have hmod : l₁.1 % k = l₂.1 % k := congrArg Fin.val heq
        ext
        have h1 := Nat.div_add_mod l₁.1 k
        have h2 := Nat.div_add_mod l₂.1 k
        rw [← h1, ← h2, hl₁, hl₂, hmod]
      simpa using hcard
    have hA_disj : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro S hi hj
      rcases Finset.mem_biUnion.mp hi with ⟨l₁, hl₁, hSl₁⟩
      rcases Finset.mem_biUnion.mp hj with ⟨l₂, hl₂, hSl₂⟩
      have hlne : l₁ ≠ l₂ := by
        intro heq
        subst heq
        simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
        exact hij (Fin.ext (by omega))
      exact Finset.disjoint_left.mp (hM_disj l₁ l₂ hlne) hSl₁ hSl₂
    have hA_union : Finset.univ.biUnion A = (Finset.univ : Finset (Fin n)).powersetCard k := by
      rw [← hM_union]
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A, idx, Finset.mem_filter]
      constructor
      · rintro ⟨_, l, _, hSl⟩; exact ⟨l, hSl⟩
      · rintro ⟨l, hSl⟩
        have hdiv : l.1 / k < m := by
          rw [hm_eq]
          have hl : l.1 < L := l.2
          have h1 : l.1 + k ≤ L + k - 1 := by omega
          have h2 : (l.1 + k) / k ≤ (L + k - 1) / k := Nat.div_le_div_right h1
          rw [Nat.add_div_right _ (by omega)] at h2
          omega
        exact ⟨⟨l.1 / k, hdiv⟩, l, rfl, hSl⟩
    have hA_decomp : ∀ i, ∃ (t : ℕ) (M_i : Fin t → Finset (Finset (Fin n))),
        t ≤ k ∧ (∀ a b, a ≠ b → Disjoint (M_i a) (M_i b)) ∧
        (∀ a, IsMatching (M_i a)) ∧ Finset.univ.biUnion M_i = A i := by
      intro i
      let e := (idx i).equivFin
      refine ⟨(idx i).card, fun a => M (e.symm a).1, hidx_card i, ?_, ?_, ?_⟩
      · intro a b hab
        exact hM_disj _ _ (fun heq => hab (e.symm.injective (Subtype.ext heq)))
      · intro a; exact hM_match _
      · ext S
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A]
        constructor
        · rintro ⟨a, ha⟩; exact ⟨(e.symm a).1, (e.symm a).2, ha⟩
        · rintro ⟨l, hl, hSl⟩
          refine ⟨e ⟨l, hl⟩, ?_⟩
          simpa using hSl
    have hA_deg : ∀ i (v : Fin n), ((A i).filter (fun S => v ∈ S)).card ≤ k := by
      intro i v
      have hsub : (A i).filter (fun S => v ∈ S) ⊆
          (idx i).biUnion (fun l => (M l).filter (fun S => v ∈ S)) := by
        intro S hS
        obtain ⟨hSA, hv⟩ := Finset.mem_filter.mp hS
        rcases Finset.mem_biUnion.mp hSA with ⟨l, hl, hSl⟩
        exact Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_filter.mpr ⟨hSl, hv⟩⟩
      calc
        ((A i).filter (fun S => v ∈ S)).card
            ≤ ((idx i).biUnion (fun l => (M l).filter (fun S => v ∈ S))).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ l ∈ idx i, ((M l).filter (fun S => v ∈ S)).card := Finset.card_biUnion_le
        _ ≤ ∑ _l ∈ idx i, 1 := by
              refine Finset.sum_le_sum fun l _ => ?_
              refine Finset.card_le_one.mpr fun S hS T hT => ?_
              by_contra hne
              obtain ⟨hSM, hvS⟩ := Finset.mem_filter.mp hS
              obtain ⟨hTM, hvT⟩ := Finset.mem_filter.mp hT
              exact Finset.disjoint_left.mp (hM_match l S hSM T hTM hne) hvS hvT
        _ = (idx i).card := by simp
        _ ≤ k := hidx_card i
    have hA_card : ∀ i, (A i).card ≤ n := by
      intro i
      have hsum : (A i).card * k ≤ n * k := by
        calc
          (A i).card * k = ∑ _S ∈ A i, k := by rw [Finset.sum_const, smul_eq_mul]
          _ = ∑ S ∈ A i, S.card := by
            refine Finset.sum_congr rfl fun S hS => ?_
            have hmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k := by
              rw [← hA_union]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hS⟩
            exact (Finset.mem_powersetCard.mp hmem).2.symm
          _ = ∑ S ∈ A i, ∑ v : Fin n, if v ∈ S then 1 else 0 := by
            refine Finset.sum_congr rfl fun S _ => ?_
            simp
          _ = ∑ v : Fin n, ∑ S ∈ A i, if v ∈ S then 1 else 0 := Finset.sum_comm
          _ = ∑ v : Fin n, ((A i).filter (fun S => v ∈ S)).card := by
            refine Finset.sum_congr rfl fun v _ => ?_
            simp
          _ ≤ ∑ _v : Fin n, k := Finset.sum_le_sum fun v _ => hA_deg i v
          _ = n * k := by simp
      exact Nat.le_of_mul_le_mul_right hsum (by omega)
    have hA_inter : ∀ i (S : Finset (Finset (Fin n))), S ⊆ A i →
        (∀ e₁ ∈ S, ∀ e₂ ∈ S, (e₁ ∩ e₂).Nonempty) → S.card ≤ k := by
      intro i S hS_sub hS_int
      have hsub : S ⊆ (idx i).biUnion (fun l => S ∩ M l) := by
        intro e he
        rcases Finset.mem_biUnion.mp (hS_sub he) with ⟨l, hl, heM⟩
        exact Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_inter.mpr ⟨he, heM⟩⟩
      calc
        S.card ≤ ((idx i).biUnion (fun l => S ∩ M l)).card := Finset.card_le_card hsub
        _ ≤ ∑ l ∈ idx i, (S ∩ M l).card := Finset.card_biUnion_le
        _ ≤ ∑ _l ∈ idx i, 1 := by
              refine Finset.sum_le_sum fun l _ => ?_
              refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
              by_contra hne
              obtain ⟨he₁S, he₁M⟩ := Finset.mem_inter.mp he₁
              obtain ⟨he₂S, he₂M⟩ := Finset.mem_inter.mp he₂
              obtain ⟨v, hv⟩ := hS_int e₁ he₁S e₂ he₂S
              obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp hv
              exact Finset.disjoint_left.mp (hM_match l e₁ he₁M e₂ he₂M hne) hv₁ hv₂
        _ = (idx i).card := by simp
        _ ≤ k := hidx_card i
    exact ⟨A, hA_disj, hA_union, hA_decomp, hA_deg, hA_card, hA_inter⟩

end Baranyai

/- ### Section 3: Non-Star Tail Bound for Intersecting Families -/

section IntersectingTail

/-- A set family is a star if it is empty or all its sets contain a common vertex. -/
def IsStar {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  F = ∅ ∨ ∃ v : α, ∀ e ∈ F, v ∈ e

/-- A set family is intersecting if every pair of members has nonempty intersection. -/
def IsIntersecting {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ e₁ ∈ F, ∀ e₂ ∈ F, (e₁ ∩ e₂).Nonempty

/-- **Non-Star Tail Bound**: For `m ≥ 2` and an `m`-uniform intersecting family `F` on `Fin n`
(`n ≥ 1`), there exists a vertex `v : Fin n` avoiding at most `m ^ 2 * n.choose (m - 2)` sets
in `F`. -/
theorem intersecting_tail_bound {n m : ℕ} (hn : 1 ≤ n) (_hm : 2 ≤ m)
    (F : Finset (Finset (Fin n))) (hunif : F.IsUniform m) (hint : IsIntersecting F) :
    ∃ v : Fin n, (F.filter fun T => v ∉ T).card ≤ m ^ 2 * n.choose (m - 2) := by
  by_cases hstar : IsStar F
  · rcases hstar with rfl | ⟨v, hv⟩
    · exact ⟨⟨0, hn⟩, by simp⟩
    · refine ⟨v, ?_⟩
      have hemp : F.filter (fun T => v ∉ T) = ∅ := by
        ext T; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
        exact hv T
      simp [hemp]
  · have hne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hstar (Or.inl h))
    obtain ⟨E₀, hE₀⟩ := hne
    have havoid : ∀ x : Fin n, ∃ E ∈ F, x ∉ E := by
      intro x
      by_contra hall
      push Not at hall
      exact hstar (Or.inr ⟨x, hall⟩)
    choose avoid havoid_mem havoid_not using havoid
    have hpair_bound : ∀ x y : Fin n, x ≠ y →
        (F.filter fun T => x ∈ T ∧ y ∈ T).card ≤ n.choose (m - 2) := by
      intro x y hxy
      have hcard : (F.filter fun T => x ∈ T ∧ y ∈ T).card ≤
          ((Finset.univ : Finset (Fin n)).powersetCard (m - 2)).card := by
        refine Finset.card_le_card_of_injOn (fun T => T \ {x, y}) ?_ ?_
        · intro T hT
          simp only [Finset.mem_coe, Finset.mem_filter] at hT
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have hsub : ({x, y} : Finset (Fin n)) ⊆ T := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hT.2.1
            · exact hT.2.2
          rw [Finset.card_sdiff_of_subset hsub, hunif T hT.1, Finset.card_pair hxy]
        · intro T₁ hT₁ T₂ hT₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hT₁ hT₂
          have hsub₁ : ({x, y} : Finset (Fin n)) ⊆ T₁ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> [exact hT₁.2.1; exact hT₁.2.2]
          have hsub₂ : ({x, y} : Finset (Fin n)) ⊆ T₂ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> [exact hT₂.2.1; exact hT₂.2.2]
          rw [← Finset.sdiff_union_of_subset hsub₁, ← Finset.sdiff_union_of_subset hsub₂, heq]
      simpa using hcard
    have hcover : F ⊆ E₀.biUnion fun x => (avoid x).biUnion fun y =>
        if x ≠ y then F.filter (fun T => x ∈ T ∧ y ∈ T) else ∅ := by
      intro T hT
      obtain ⟨x, hx⟩ := hint T hT E₀ hE₀
      obtain ⟨hxT, hxE₀⟩ := Finset.mem_inter.mp hx
      obtain ⟨y, hy⟩ := hint T hT (avoid x) (havoid_mem x)
      obtain ⟨hyT, hyA⟩ := Finset.mem_inter.mp hy
      have hxy : x ≠ y := fun heq => havoid_not x (heq ▸ hyA)
      refine Finset.mem_biUnion.mpr ⟨x, hxE₀, Finset.mem_biUnion.mpr ⟨y, hyA, ?_⟩⟩
      simp [hxy, hT, hxT, hyT]
    have hF_le : F.card ≤ m ^ 2 * n.choose (m - 2) := by
      calc
        F.card ≤ (E₀.biUnion fun x => (avoid x).biUnion fun y =>
            if x ≠ y then F.filter (fun T => x ∈ T ∧ y ∈ T) else ∅).card :=
          Finset.card_le_card hcover
        _ ≤ ∑ x ∈ E₀, ((avoid x).biUnion fun y =>
            if x ≠ y then F.filter (fun T => x ∈ T ∧ y ∈ T) else ∅).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ x ∈ E₀, ∑ y ∈ avoid x,
            (if x ≠ y then F.filter (fun T => x ∈ T ∧ y ∈ T) else ∅).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ x ∈ E₀, ∑ _y ∈ avoid x, n.choose (m - 2) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          split_ifs with hxy
          · exact hpair_bound x y hxy
          · simp
        _ = ∑ x ∈ E₀, (avoid x).card * n.choose (m - 2) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ _x ∈ E₀, m * n.choose (m - 2) := by
          refine Finset.sum_congr rfl fun x _ => by rw [hunif (avoid x) (havoid_mem x)]
        _ = E₀.card * (m * n.choose (m - 2)) := by rw [Finset.sum_const, smul_eq_mul]
        _ = m ^ 2 * n.choose (m - 2) := by rw [hunif E₀ hE₀]; ring
    exact ⟨⟨0, hn⟩, le_trans (Finset.card_filter_le _ _) hF_le⟩

/-- Canonical vertex minimizing the number of members of `F` avoiding it. -/
noncomputable def starCenter {n : ℕ} (hn : 1 ≤ n) (F : Finset (Finset (Fin n))) : Fin n :=
  Classical.choose
    (Finset.exists_min_image Finset.univ
      (fun v : Fin n => (F.filter fun T => v ∉ T).card)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩)

lemma starCenter_card_le {n : ℕ} (hn : 1 ≤ n) (F : Finset (Finset (Fin n))) (v : Fin n) :
    (F.filter fun T => starCenter hn F ∉ T).card ≤ (F.filter fun T => v ∉ T).card :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ
      (fun w : Fin n => (F.filter fun T => w ∉ T).card)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩)).2 v (Finset.mem_univ v)

lemma starCenter_card_eq_zero_of_isStar {n : ℕ} (hn : 1 ≤ n) {F : Finset (Finset (Fin n))}
    (hs : IsStar F) : (F.filter fun T => starCenter hn F ∉ T).card = 0 := by
  rcases hs with rfl | ⟨v, hv⟩
  · simp
  · have hle := starCenter_card_le hn F v
    have h0 : (F.filter fun T => v ∉ T).card = 0 := by
      rw [Finset.card_eq_zero]
      ext T; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
      exact hv T
    omega

lemma starCenter_card_le_of_intersecting {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    {F : Finset (Finset (Fin n))} (hunif : F.IsUniform m) (hint : IsIntersecting F) :
    (F.filter fun T => starCenter hn F ∉ T).card ≤ m ^ 2 * n.choose (m - 2) := by
  obtain ⟨v, hv⟩ := intersecting_tail_bound hn hm F hunif hint
  exact le_trans (starCenter_card_le hn F v) hv

end IntersectingTail

/- ### Section 4: Lemma 5.3 (`lem:partition-H`) of `[HMY26]` -/

section PartitionH

/-- Common link `CN_G(S, S')` of two vertex sets `S, S'` in a hypergraph `G`. -/
def commonLink {n : ℕ} (G : Finset (Finset (Fin n))) (S S' : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter fun T => Disjoint S T ∧ Disjoint S' T ∧ S ∪ T ∈ G ∧ S' ∪ T ∈ G

lemma commonLink_comm {n : ℕ} (G : Finset (Finset (Fin n))) (S S' : Finset (Fin n)) :
    commonLink G S S' = commonLink G S' S := by
  ext T
  simp only [commonLink, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

lemma commonLink_isUniform {n r k : ℕ} {G : Finset (Finset (Fin n))} (hG : G.IsUniform r)
    {S S' : Finset (Fin n)} (hS : S.card = k) :
    (commonLink G S S').IsUniform (r - k) := by
  intro T hT
  simp only [commonLink, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  have hu := hG (S ∪ T) hT.2.2.1
  rw [Finset.card_union_of_disjoint hT.1, hS] at hu
  omega

lemma commonLink_isIntersecting {n r : ℕ} {G : Finset (Finset (Fin n))}
    (hG : G.IsUniform r) (hfree : ¬ G.HasRepeatedDisjointUnion)
    {S S' : Finset (Fin n)} (hdisj : Disjoint S S')
    (hSne : S.Nonempty) (hS'ne : S'.Nonempty) (hSlt : S.card < r) (hS'lt : S'.card < r) :
    IsIntersecting (commonLink G S S') := by
  intro T₁ hT₁ T₂ hT₂
  by_contra hnot
  have hdT : Disjoint T₁ T₂ := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.not_nonempty_iff_eq_empty.mp hnot)
  simp only [commonLink, Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
  have hT₁ne : T₁.Nonempty := by
    have hu := hG (S ∪ T₁) hT₁.2.2.1
    rw [Finset.card_union_of_disjoint hT₁.1] at hu
    exact Finset.card_pos.mp (by omega)
  have hT₂ne : T₂.Nonempty := by
    have hu := hG (S' ∪ T₂) hT₂.2.2.2
    rw [Finset.card_union_of_disjoint hT₂.2.1] at hu
    exact Finset.card_pos.mp (by omega)
  refine hfree ⟨S ∪ T₁, hT₁.2.2.1, S' ∪ T₂, hT₂.2.2.2, S ∪ T₂, hT₂.2.2.1, S' ∪ T₁, hT₁.2.2.2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hdisj, hT₂.1⟩,
       Finset.disjoint_union_right.mpr ⟨hT₁.2.1.symm, hdT⟩⟩
  · exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hdisj, hT₁.1⟩,
       Finset.disjoint_union_right.mpr ⟨hT₂.2.1.symm, hdT.symm⟩⟩
  · ext x; simp only [Finset.mem_union]; tauto
  · intro heq
    obtain ⟨x, hx⟩ := hSne
    have hx' : x ∈ S' ∪ T₂ := heq ▸ Finset.mem_union_left _ hx
    rcases Finset.mem_union.mp hx' with hxS' | hxT₂
    · exact Finset.disjoint_left.mp hdisj hx hxS'
    · exact Finset.disjoint_left.mp hT₂.1 hx hxT₂
  · intro heq
    obtain ⟨x, hx⟩ := hSne
    have hx' : x ∈ S' ∪ T₁ := heq ▸ Finset.mem_union_left _ hx
    rcases Finset.mem_union.mp hx' with hxS' | hxT₁
    · exact Finset.disjoint_left.mp hdisj hx hxS'
    · exact Finset.disjoint_left.mp hT₁.1 hx hxT₁
  · intro heq
    obtain ⟨x, hx⟩ := hT₁ne
    have hx' : x ∈ S ∪ T₂ := heq ▸ Finset.mem_union_right _ hx
    rcases Finset.mem_union.mp hx' with hxS | hxT₂
    · exact Finset.disjoint_left.mp hT₁.1 hxS hx
    · exact Finset.disjoint_left.mp hdT hx hxT₂
  · intro heq
    obtain ⟨x, hx⟩ := hSne
    have hx' : x ∈ S' ∪ T₁ := heq ▸ Finset.mem_union_left _ hx
    rcases Finset.mem_union.mp hx' with hxS' | hxT₁
    · exact Finset.disjoint_left.mp hdisj hx hxS'
    · exact Finset.disjoint_left.mp hT₁.1 hx hxT₁
  · intro heq
    obtain ⟨x, hx⟩ := hS'ne
    have hx' : x ∈ S ∪ T₂ := heq ▸ Finset.mem_union_left _ hx
    rcases Finset.mem_union.mp hx' with hxS | hxT₂
    · exact Finset.disjoint_left.mp hdisj hxS hx
    · exact Finset.disjoint_left.mp hT₂.2.1 hx hxT₂
  · intro heq
    obtain ⟨x, hx⟩ := hT₂ne
    have hx' : x ∈ S' ∪ T₁ := heq ▸ Finset.mem_union_right _ hx
    rcases Finset.mem_union.mp hx' with hxS' | hxT₁
    · exact Finset.disjoint_left.mp hT₂.2.1 hxS' hx
    · exact Finset.disjoint_left.mp hdT hxT₁ hx

/-- Projected bipartite 3-graph `H_proj(G)` with `X = powersetCard (r - 2) univ` and `Y = Fin n`.
An edge `(A, p)` satisfies `A ∈ powersetCard (r - 2) univ`, `p ∈ powersetCard 2 univ`,
`Disjoint A p`, and `A ∪ p ∈ G`. -/
def H_proj {n : ℕ} (r : ℕ) (G : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  (((Finset.univ : Finset (Fin n)).powersetCard (r - 2)) ×ˢ
    ((Finset.univ : Finset (Fin n)).powersetCard 2)).filter fun e =>
    Disjoint e.1 e.2 ∧ e.1 ∪ e.2 ∈ G

lemma card_H_proj {n r : ℕ} {G : Finset (Finset (Fin n))} (hG : G.IsUniform r) :
    (H_proj r G).card = r.choose 2 * G.card := by
  have hbij : (H_proj r G).card = (G.sigma fun e => e.powersetCard 2).card := by
    refine Finset.card_bij (fun ep _ => ⟨ep.1 ∪ ep.2, ep.2⟩) ?_ ?_ ?_
    · intro ep hep
      simp only [H_proj, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hep
      rw [Finset.mem_sigma, Finset.mem_powersetCard]
      exact ⟨hep.2.2, Finset.subset_union_right, hep.1.2⟩
    · intro ep₁ hep₁ ep₂ hep₂ heq
      simp only [H_proj, Finset.mem_filter] at hep₁ hep₂
      have hu : ep₁.1 ∪ ep₁.2 = ep₂.1 ∪ ep₂.2 := congrArg Sigma.fst heq
      have hp : ep₁.2 = ep₂.2 := by simpa using congrArg Sigma.snd heq
      have h1 : ep₁.1 = (ep₁.1 ∪ ep₁.2) \ ep₁.2 :=
        (Finset.union_sdiff_cancel_right hep₁.2.1).symm
      have h2 : ep₂.1 = (ep₂.1 ∪ ep₂.2) \ ep₂.2 :=
        (Finset.union_sdiff_cancel_right hep₂.2.1).symm
      exact Prod.ext (by rw [h1, h2, hu, hp]) hp
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_powersetCard] at hx
      refine ⟨(x.1 \ x.2, x.2), ?_, ?_⟩
      · simp only [H_proj, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        refine ⟨⟨?_, hx.2.2⟩, Finset.sdiff_disjoint, ?_⟩
        · rw [Finset.card_sdiff_of_subset hx.2.1, hG x.1 hx.1, hx.2.2]
        · rw [Finset.sdiff_union_of_subset hx.2.1]; exact hx.1
      · ext <;> simp [Finset.sdiff_union_of_subset hx.2.1]
  rw [hbij, Finset.card_sigma]
  calc
    ∑ e ∈ G, (e.powersetCard 2).card = ∑ e ∈ G, e.card.choose 2 :=
      Finset.sum_congr rfl fun e _ => Finset.card_powersetCard 2 e
    _ = ∑ _e ∈ G, r.choose 2 := Finset.sum_congr rfl fun e he => by rw [hG e he]
    _ = r.choose 2 * G.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Restriction of a bipartite 3-graph `F` to `X`-subset `B`. -/
def H_restrict {n : ℕ} (F : Finset (Finset (Fin n) × Finset (Fin n)))
    (B : Finset (Finset (Fin n))) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  F.filter fun e => e.1 ∈ B

/-- Common neighborhood `CN_F(B, B')` of two `X`-vertices in `F`. -/
def commonNbr {n : ℕ} (F : Finset (Finset (Fin n) × Finset (Fin n)))
    (B B' : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 2).filter fun p =>
    (B, p) ∈ F ∧ (B', p) ∈ F

/-- Unordered intersecting pairs `{B, B'}` whose common neighborhood in `F` is not a star. -/
noncomputable def alphaSet {n : ℕ} (F : Finset (Finset (Fin n) × Finset (Fin n))) :
    Finset (Finset (Finset (Fin n))) :=
  ((F.image Prod.fst).powersetCard 2).filter fun pair =>
    ∃ B B', pair = {B, B'} ∧ B ≠ B' ∧ (B ∩ B').Nonempty ∧ ¬ IsStar (commonNbr F B B')

/-- Number of unordered intersecting non-star pairs in `F`. -/
noncomputable def alphaCount {n : ℕ} (F : Finset (Finset (Fin n) × Finset (Fin n))) : ℕ :=
  (alphaSet F).card

/-- Uniformity of `φ(I₀)` conditioned on `(φ(D₁), φ(D₂)) = (S, S')` over `Equiv.Perm (Fin n)`. -/
private lemma perm_uniformity {n : ℕ}
    {D₁ D₂ I₀ S S' : Finset (Fin n)}
    (hD₁I : Disjoint D₁ I₀) (hD₂I : Disjoint D₂ I₀)
    (g : Finset (Fin n) → ℕ) :
    let V' := Finset.univ \ (S ∪ S')
    let P := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun φ =>
      D₁.map φ.toEmbedding = S ∧ D₂.map φ.toEmbedding = S'
    (V'.powersetCard I₀.card).card * ∑ φ ∈ P, g (I₀.map φ.toEmbedding) =
      P.card * ∑ J ∈ V'.powersetCard I₀.card, g J := by
  intro V' P
  -- Every `φ ∈ P` sends `I₀` into `V'.powersetCard I₀.card`.
  have hmap_mem : ∀ φ ∈ P, I₀.map φ.toEmbedding ∈ V'.powersetCard I₀.card := by
    intro φ hφ
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hφ).2
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_map _⟩
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hxI, rfl⟩
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hSS' => ?_⟩
    rcases Finset.mem_union.mp hSS' with hS | hS'
    · rw [← h1, Finset.mem_map] at hS
      rcases hS with ⟨z, hz, hzx⟩
      have : z = x := φ.injective hzx
      exact Finset.disjoint_left.mp hD₁I (this ▸ hz) hxI
    · rw [← h2, Finset.mem_map] at hS'
      rcases hS' with ⟨z, hz, hzx⟩
      have : z = x := φ.injective hzx
      exact Finset.disjoint_left.mp hD₂I (this ▸ hz) hxI
  -- All fibers `{φ ∈ P | I₀.map φ.toEmbedding = J}` over `J ∈ V'.powersetCard I₀.card` have equal size.
  have hfiber_eq : ∀ J₁ ∈ V'.powersetCard I₀.card, ∀ J₂ ∈ V'.powersetCard I₀.card,
      (P.filter fun φ => I₀.map φ.toEmbedding = J₁).card =
      (P.filter fun φ => I₀.map φ.toEmbedding = J₂).card := by
    intro J₁ hJ₁ J₂ hJ₂
    rw [Finset.mem_powersetCard] at hJ₁ hJ₂
    have hcard₁ : Fintype.card {x : Fin n // x ∈ J₁} = Fintype.card {x : Fin n // x ∈ J₂} := by
      rw [Fintype.card_coe, Fintype.card_coe, hJ₁.2, hJ₂.2]
    have hcard₂ : Fintype.card {x : Fin n // x ∈ V' \ J₁} = Fintype.card {x : Fin n // x ∈ V' \ J₂} := by
      rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset hJ₁.1,
          Finset.card_sdiff_of_subset hJ₂.1, hJ₁.2, hJ₂.2]
    let e₁ : {x : Fin n // x ∈ J₁} ≃ {x : Fin n // x ∈ J₂} := Fintype.equivOfCardEq hcard₁
    let e₂ : {x : Fin n // x ∈ V' \ J₁} ≃ {x : Fin n // x ∈ V' \ J₂} := Fintype.equivOfCardEq hcard₂
    let fFun : Fin n → Fin n := fun x =>
      if hx₁ : x ∈ J₁ then (e₁ ⟨x, hx₁⟩).1
      else if hx₂ : x ∈ V' \ J₁ then (e₂ ⟨x, hx₂⟩).1
      else x
    let fInv : Fin n → Fin n := fun y =>
      if hy₁ : y ∈ J₂ then (e₁.symm ⟨y, hy₁⟩).1
      else if hy₂ : y ∈ V' \ J₂ then (e₂.symm ⟨y, hy₂⟩).1
      else y
    have hleft : Function.LeftInverse fInv fFun := by
      intro x
      by_cases hx₁ : x ∈ J₁
      · have hy₁ : (e₁ ⟨x, hx₁⟩).1 ∈ J₂ := (e₁ ⟨x, hx₁⟩).2
        simp only [fFun, fInv, hx₁, hy₁, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      · by_cases hx₂ : x ∈ V' \ J₁
        · have hy₂ : (e₂ ⟨x, hx₂⟩).1 ∈ V' \ J₂ := (e₂ ⟨x, hx₂⟩).2
          have hnot₁ : (e₂ ⟨x, hx₂⟩).1 ∉ J₂ := (Finset.mem_sdiff.mp hy₂).2
          simp only [fFun, fInv, hx₁, hx₂, hnot₁, hy₂, ↓reduceDIte, Subtype.coe_eta,
            Equiv.symm_apply_apply]
        · have hxV : x ∉ V' := fun hV => hx₂ (Finset.mem_sdiff.mpr ⟨hV, hx₁⟩)
          have hnot₁ : x ∉ J₂ := fun h => hxV (hJ₂.1 h)
          have hnot₂ : x ∉ V' \ J₂ := fun h => hxV (Finset.mem_sdiff.mp h).1
          simp only [fFun, fInv, hx₁, hx₂, hnot₁, hnot₂, ↓reduceDIte]
    have hright : Function.RightInverse fInv fFun := by
      intro y
      by_cases hy₁ : y ∈ J₂
      · have hx₁ : (e₁.symm ⟨y, hy₁⟩).1 ∈ J₁ := (e₁.symm ⟨y, hy₁⟩).2
        simp only [fFun, fInv, hy₁, hx₁, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
      · by_cases hy₂ : y ∈ V' \ J₂
        · have hx₂ : (e₂.symm ⟨y, hy₂⟩).1 ∈ V' \ J₁ := (e₂.symm ⟨y, hy₂⟩).2
          have hnot₁ : (e₂.symm ⟨y, hy₂⟩).1 ∉ J₁ := (Finset.mem_sdiff.mp hx₂).2
          simp only [fFun, fInv, hy₁, hy₂, hnot₁, hx₂, ↓reduceDIte, Subtype.coe_eta,
            Equiv.apply_symm_apply]
        · have hyV : y ∉ V' := fun hV => hy₂ (Finset.mem_sdiff.mpr ⟨hV, hy₁⟩)
          have hnot₁ : y ∉ J₁ := fun h => hyV (hJ₁.1 h)
          have hnot₂ : y ∉ V' \ J₁ := fun h => hyV (Finset.mem_sdiff.mp h).1
          simp only [fFun, fInv, hy₁, hy₂, hnot₁, hnot₂, ↓reduceDIte]
    let σ : Equiv.Perm (Fin n) := ⟨fFun, fInv, hleft, hright⟩
    have hσ_fix : ∀ x ∈ S ∪ S', σ x = x := by
      intro x hx
      have hxV : x ∉ V' := by simp [V', hx]
      have hnot₁ : x ∉ J₁ := fun h => hxV (hJ₁.1 h)
      have hnot₂ : x ∉ V' \ J₁ := fun h => hxV (Finset.mem_sdiff.mp h).1
      simp only [σ, Equiv.coe_fn_mk, fFun, hnot₁, hnot₂, ↓reduceDIte]
    have hσ_J : J₁.map σ.toEmbedding = J₂ := by
      ext y
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp only [σ, Equiv.coe_fn_mk, fFun, hx, ↓reduceDIte]
        exact (e₁ ⟨x, hx⟩).2
      · intro hy
        refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
        simp [σ, fFun, (e₁.symm ⟨y, hy⟩).2]
    have hσ_S : S.map σ.toEmbedding = S := by
      ext y
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; rw [hσ_fix x (Finset.mem_union_left _ hx)]; exact hx
      · intro hy; exact ⟨y, hy, hσ_fix y (Finset.mem_union_left _ hy)⟩
    have hσ_S' : S'.map σ.toEmbedding = S' := by
      ext y
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; rw [hσ_fix x (Finset.mem_union_right _ hx)]; exact hx
      · intro hy; exact ⟨y, hy, hσ_fix y (Finset.mem_union_right _ hy)⟩
    have hmap_comp : ∀ (A : Finset (Fin n)) (φ : Equiv.Perm (Fin n)),
        A.map (σ * φ).toEmbedding = (A.map φ.toEmbedding).map σ.toEmbedding := by
      intro A φ
      ext y
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨φ x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    refine Finset.card_bij (fun φ _ => σ * φ) ?_ ?_ ?_
    · intro φ hφ
      simp only [Finset.mem_filter, P, Finset.mem_univ, true_and] at hφ ⊢
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hmap_comp, hφ.1.1, hσ_S]
      · rw [hmap_comp, hφ.1.2, hσ_S']
      · rw [hmap_comp, hφ.2, hσ_J]
    · intro φ₁ _ φ₂ _ heq
      exact mul_left_cancel heq
    · intro ψ hψ
      simp only [Finset.mem_filter, P, Finset.mem_univ, true_and] at hψ
      refine ⟨σ⁻¹ * ψ, ?_, by simp⟩
      simp only [Finset.mem_filter, P, Finset.mem_univ, true_and]
      have h1 : (D₁.map (σ⁻¹ * ψ).toEmbedding).map σ.toEmbedding = S.map σ.toEmbedding := by
        rw [← hmap_comp, mul_inv_cancel_left, hψ.1.1, hσ_S]
      have h2 : (D₂.map (σ⁻¹ * ψ).toEmbedding).map σ.toEmbedding = S'.map σ.toEmbedding := by
        rw [← hmap_comp, mul_inv_cancel_left, hψ.1.2, hσ_S']
      have h3 : (I₀.map (σ⁻¹ * ψ).toEmbedding).map σ.toEmbedding = J₁.map σ.toEmbedding := by
        rw [← hmap_comp, mul_inv_cancel_left, hψ.2, hσ_J]
      exact ⟨⟨Finset.map_injective _ h1, Finset.map_injective _ h2⟩, Finset.map_injective _ h3⟩
  -- Finish by fiberwise summation.
  by_cases hne : (V'.powersetCard I₀.card).Nonempty
  · obtain ⟨J₀, hJ₀⟩ := hne
    set c := (P.filter fun φ => I₀.map φ.toEmbedding = J₀).card
    have hsum_g : ∑ φ ∈ P, g (I₀.map φ.toEmbedding) =
        c * ∑ J ∈ V'.powersetCard I₀.card, g J := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap_mem]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J hJ => ?_
      have hconst : ∑ φ ∈ P.filter (fun φ => I₀.map φ.toEmbedding = J),
          g (I₀.map φ.toEmbedding) =
          ∑ _φ ∈ P.filter (fun φ => I₀.map φ.toEmbedding = J), g J :=
        Finset.sum_congr rfl fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]
      rw [hconst, Finset.sum_const, smul_eq_mul, hfiber_eq J hJ J₀ hJ₀]
    have hP_card : P.card = c * (V'.powersetCard I₀.card).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise hmap_mem
      rw [h1]
      calc
        ∑ J ∈ V'.powersetCard I₀.card, (P.filter fun φ => I₀.map φ.toEmbedding = J).card
            = ∑ _J ∈ V'.powersetCard I₀.card, c :=
              Finset.sum_congr rfl fun J hJ => hfiber_eq J hJ J₀ hJ₀
        _ = c * (V'.powersetCard I₀.card).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum_g, hP_card]
    ring
  · have hempV : V'.powersetCard I₀.card = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hempP : P = ∅ := by
      ext φ
      simp only [Finset.notMem_empty, iff_false]
      intro hφ
      exact Finset.notMem_empty _ (hempV ▸ hmap_mem φ hφ)
    simp [hempV, hempP]

/-- Elementary binomial comparison `n.choose j ≤ r ^ j * (n - 2 * k).choose j` for `n ≥ 2 * r`. -/
private lemma choose_le_pow_mul_choose_sub {r n k : ℕ}
    (hr : 4 ≤ r) (hn : 2 * r ≤ n) (_hk1 : 1 ≤ k) (hk2 : k ≤ r - 3) :
    let j := r - k - 2
    j ≤ n - 2 * k ∧ n ≤ r * (n - 2 * k) ∧ n.choose j ≤ r ^ j * (n - 2 * k).choose j := by
  intro j
  have hj_le : j ≤ n - 2 * k := by omega
  have hlin : ∀ t < j, n - t ≤ r * (n - 2 * k - t) := by
    intro t ht
    have hbase : n ≤ r * (n - 2 * r + 5) := by
      have h1 : (r - 1) * (2 * r) ≤ (r - 1) * n := Nat.mul_le_mul_left (r - 1) hn
      have h2 : r * (n - 2 * r + 5) + 2 * r ^ 2 = r * n + 5 * r := by
        have hsub : 2 * r ≤ n := hn
        have : n - 2 * r + 5 + 2 * r = n + 5 := by omega
        calc
          r * (n - 2 * r + 5) + 2 * r ^ 2 = r * (n - 2 * r + 5 + 2 * r) := by ring
          _ = r * (n + 5) := by rw [this]
          _ = r * n + 5 * r := by ring
      have h3 : (r - 1) * n + n = r * n := by
        calc
          (r - 1) * n + n = (r - 1 + 1) * n := by ring
          _ = r * n := by rw [Nat.sub_add_cancel (by omega)]
      have h4 : (r - 1) * (2 * r) + 2 * r = 2 * r ^ 2 := by
        calc
          (r - 1) * (2 * r) + 2 * r = (r - 1 + 1) * (2 * r) := by ring
          _ = r * (2 * r) := by rw [Nat.sub_add_cancel (by omega)]
          _ = 2 * r ^ 2 := by ring
      omega
    have hmono : n - 2 * r + 5 ≤ n - 2 * k - t := by omega
    exact le_trans (Nat.sub_le n t) (le_trans hbase (Nat.mul_le_mul_left r hmono))
  have hn_le : n ≤ r * (n - 2 * k) := by
    have := hlin 0 (by omega)
    simpa using this
  have hdesc : n.descFactorial j ≤ r ^ j * (n - 2 * k).descFactorial j := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    calc
      ∏ t ∈ Finset.range j, (n - t)
          ≤ ∏ t ∈ Finset.range j, (r * (n - 2 * k - t)) :=
            Finset.prod_le_prod' fun t ht => hlin t (Finset.mem_range.mp ht)
      _ = (∏ _t ∈ Finset.range j, r) * ∏ t ∈ Finset.range j, (n - 2 * k - t) :=
            Finset.prod_mul_distrib
      _ = r ^ j * ∏ t ∈ Finset.range j, (n - 2 * k - t) := by
            rw [Finset.prod_const, Finset.card_range]
  have hch : n.choose j * j.factorial ≤ (r ^ j * (n - 2 * k).choose j) * j.factorial := by
    rw [mul_comm (n.choose j)]
    calc
      j.factorial * n.choose j = n.descFactorial j :=
        (Nat.descFactorial_eq_factorial_mul_choose n j).symm
      _ ≤ r ^ j * (n - 2 * k).descFactorial j := hdesc
      _ = r ^ j * (j.factorial * (n - 2 * k).choose j) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = (r ^ j * (n - 2 * k).choose j) * j.factorial := by ring
  exact ⟨hj_le, hn_le, Nat.le_of_mul_le_mul_right hch (Nat.factorial_pos j)⟩

/-- Simultaneous finite averaging in `ℕ`: two nonnegative functions bounded in average admit a
single witness within `2 * (A + 1)` and `2 * (B + 1)` simultaneously. -/
private lemma exists_witness_two_bounds {α : Type*} [Fintype α] [Nonempty α]
    (X Y : α → ℕ) (A B : ℕ)
    (hX : ∑ a : α, X a ≤ Fintype.card α * A)
    (hY : ∑ a : α, Y a ≤ Fintype.card α * B) :
    ∃ a : α, X a ≤ 2 * (A + 1) ∧ Y a ≤ 2 * (B + 1) := by
  set A' := A + 1
  set B' := B + 1
  have hsum : ∑ a : α, (B' * X a + A' * Y a) ≤ Fintype.card α * (2 * A' * B') := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      B' * (∑ a : α, X a) + A' * (∑ a : α, Y a)
          ≤ B' * (Fintype.card α * A) + A' * (Fintype.card α * B) :=
            Nat.add_le_add (Nat.mul_le_mul_left B' hX) (Nat.mul_le_mul_left A' hY)
      _ = Fintype.card α * (B' * A + A' * B) := by ring
      _ ≤ Fintype.card α * (2 * A' * B') := by
            refine Nat.mul_le_mul_left _ ?_
            have h1 : B' * A ≤ B' * A' := Nat.mul_le_mul_left B' (Nat.le_succ A)
            have h2 : A' * B ≤ A' * B' := Nat.mul_le_mul_left A' (Nat.le_succ B)
            linarith
  have hex : ∃ a : α, B' * X a + A' * Y a ≤ 2 * A' * B' := by
    by_contra hall
    push Not at hall
    have hgt : Fintype.card α * (2 * A' * B' + 1) ≤ ∑ a : α, (B' * X a + A' * Y a) := by
      calc
        Fintype.card α * (2 * A' * B' + 1) = ∑ _a : α, (2 * A' * B' + 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ ∑ a : α, (B' * X a + A' * Y a) := Finset.sum_le_sum fun a _ => hall a
    have hpos : 0 < Fintype.card α := Fintype.card_pos
    have : Fintype.card α * (2 * A' * B') < Fintype.card α * (2 * A' * B' + 1) := by
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpos
    omega
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ?_, ?_⟩
  · have h1 : B' * X a ≤ B' * (2 * A') := by
      calc
        B' * X a ≤ B' * X a + A' * Y a := Nat.le_add_right _ _
        _ ≤ 2 * A' * B' := ha
        _ = B' * (2 * A') := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  · have h2 : A' * Y a ≤ A' * (2 * B') := by
      calc
        A' * Y a ≤ B' * X a + A' * Y a := Nat.le_add_left _ _
        _ ≤ 2 * A' * B' := ha
        _ = A' * (2 * B') := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- Explicit constant `C₁(r)` for the deleted-edge bound in Lemma 5.3. -/
def partitionHC1 (r : ℕ) : ℕ := 2 * (r ^ (r + 6) * (2 ^ (r - 2) + 2) + 1)

/-- Explicit constant `C₂(r)` for the non-star-pair bound in Lemma 5.3. -/
def partitionHC2 (r : ℕ) : ℕ := 2 * (r ^ 4 + 1)

/-- Canonical root vertex for a pair of subsets `S, S'` in `G`. -/
private noncomputable def rootFun {n : ℕ} (hn : 1 ≤ n) (G : Finset (Finset (Fin n)))
    (S S' : Finset (Fin n)) : Fin n :=
  starCenter hn (commonLink G S S')

/-- Non-star common link edges `Γ_G(S, S')`. -/
private noncomputable def gammaG {n : ℕ} (hn : 1 ≤ n) (G : Finset (Finset (Fin n)))
    (S S' : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (commonLink G S S').filter fun T => rootFun hn G S S' ∉ T

/-- Non-star common neighbors `Γ(B, B')` inside `H_proj r G`. -/
private noncomputable def gammaBlock {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (G : Finset (Finset (Fin n)))
    (B B' : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (commonNbr (H_proj r G) B B').filter fun p => rootFun hn G (B \ B') (B' \ B) ∉ p ∪ (B ∩ B')

private lemma disjoint_map_of_disjoint {α β : Type*}
    {s t : Finset α} (f : α ↪ β) (h : Disjoint s t) : Disjoint (s.map f) (t.map f) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  rcases Finset.mem_map.mp hy1 with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_map.mp hy2 with ⟨x₂, hx₂, heq⟩
  exact Finset.disjoint_left.mp h hx₁ (f.injective heq ▸ hx₂)

/-- Non-star common link bound for disjoint `k`-sets `S, S'`. -/
private lemma gammaG_card_bound {r n k : ℕ} (hn1 : 1 ≤ n)
    (G : Finset (Finset (Fin n))) (hG_unif : G.IsUniform r)
    (hG_free : ¬ G.HasRepeatedDisjointUnion)
    (hG_star : ∀ x y : Fin n, x ≠ y → IsStar (commonLink G {x} {y}))
    {S S' : Finset (Fin n)} (hk1 : 1 ≤ k) (hk2 : k ≤ r - 3)
    (hSc : S.card = k) (hS'c : S'.card = k) (hdisj : Disjoint S S') :
    (gammaG hn1 G S S').card ≤ (r - k) ^ 2 * n.choose (r - k - 2) := by
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hSc
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hS'c
    have hxy : x ≠ y := by
      intro heq; subst heq
      exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self x) (Finset.mem_singleton_self x)
    have h0 := starCenter_card_eq_zero_of_isStar hn1 (hG_star x y hxy)
    have h1 : (gammaG hn1 G {x} {y}).card = 0 := by
      unfold gammaG rootFun
      convert h0
    rw [h1]
    exact Nat.zero_le _
  · have hrm : 2 ≤ r - k := by omega
    have hunif := commonLink_isUniform hG_unif (S' := S') hSc
    have hint := commonLink_isIntersecting hG_unif hG_free hdisj
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) (by omega) (by omega)
    exact starCenter_card_le_of_intersecting hn1 hrm hunif hint

/-- Per-fiber averaging bound for fixed disjoint `k`-sets `S, S'`. -/
private lemma partition_H_fiber_bound {r n : ℕ} (hr : 4 ≤ r) (hn : 2 * r ≤ n) (hn1 : 1 ≤ n)
    (G : Finset (Finset (Fin n))) (hG_unif : G.IsUniform r)
    (hG_free : ¬ G.HasRepeatedDisjointUnion)
    (hG_star : ∀ x y : Fin n, x ≠ y → IsStar (commonLink G {x} {y}))
    {A A' S S' : Finset (Fin n)}
    (hAc : A.card = r - 2) (hA'c : A'.card = r - 2)
    (hne : A ≠ A') (hinter : (A ∩ A').Nonempty)
    (hSc : S.card = (A \ A').card) (hS'c : S'.card = (A \ A').card) (hSS' : Disjoint S S') :
    let P := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun φ =>
      (A \ A').map φ.toEmbedding = S ∧ (A' \ A).map φ.toEmbedding = S'
    (∑ φ ∈ P,
      (gammaBlock hn1 r G (A.map φ.toEmbedding) (A'.map φ.toEmbedding)).card
      ≤ P.card * r ^ (r + 4)) ∧
    (n * ∑ φ ∈ P,
      (if rootFun hn1 G ((A \ A').map φ.toEmbedding) ((A' \ A).map φ.toEmbedding) ∈
          (A ∩ A').map φ.toEmbedding then 1 else 0)
      ≤ P.card * r ^ 2) := by
  intro P
  let D₁ := A \ A'
  let D₂ := A' \ A
  let I₀ := A ∩ A'
  let k := D₁.card
  let j := I₀.card
  change S.card = k at hSc
  change S'.card = k at hS'c
  have hkj : k + j = r - 2 := by
    have h1 : (A \ A').card + (A ∩ A').card = A.card := Finset.card_sdiff_add_card_inter A A'
    change k + j = A.card at h1
    omega
  have hj_pos : 1 ≤ j := Finset.card_pos.mpr hinter
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hD1e : A \ A' = ∅ := Finset.card_eq_zero.mp (show (A \ A').card = 0 by change k = 0; omega)
    have hsub : A ⊆ A' := Finset.sdiff_eq_empty_iff_subset.mp hD1e
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  have hk_le : k ≤ r - 3 := by omega
  have hj_eq : j = r - k - 2 := by omega
  have hD₁I : Disjoint D₁ I₀ := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have hD₂I : Disjoint D₂ I₀ := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).1
  obtain ⟨hj_le_sub, hn_le_rsub, hch_le⟩ := choose_le_pow_mul_choose_sub hr hn hk_pos hk_le
  rw [← hj_eq] at hj_le_sub hch_le
  set V' := (Finset.univ : Finset (Fin n)) \ (S ∪ S')
  have hV'_card : V'.card = n - 2 * k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hSS', hSc, hS'c]
    omega
  have hV'ch : (V'.powersetCard j).card = (n - 2 * k).choose j := by
    rw [Finset.card_powersetCard, hV'_card]
  have hV'ch_pos : 0 < (n - 2 * k).choose j := Nat.choose_pos hj_le_sub
  constructor
  · let g₁ : Finset (Fin n) → ℕ := fun J =>
      ((V'.powersetCard 2).filter fun p => Disjoint p J ∧ p ∪ J ∈ gammaG hn1 G S S').card
    have hle_g₁ : ∀ φ ∈ P,
        (gammaBlock hn1 r G (A.map φ.toEmbedding) (A'.map φ.toEmbedding)).card ≤
          g₁ (I₀.map φ.toEmbedding) := by
      intro φ hφ
      obtain ⟨hD1φ, hD2φ⟩ := (Finset.mem_filter.mp hφ).2
      refine Finset.card_le_card ?_
      intro p hp
      simp only [gammaBlock, commonNbr, H_proj, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
      obtain ⟨⟨hp2, ⟨_, hBp_disj, hBp_G⟩, ⟨_, hB'p_disj, hB'p_G⟩⟩, hroot_not⟩ := hp
      have hBsdiff : A.map φ.toEmbedding \ A'.map φ.toEmbedding = S := by
        rw [← Finset.map_sdiff, hD1φ]
      have hB'sdiff : A'.map φ.toEmbedding \ A.map φ.toEmbedding = S' := by
        rw [← Finset.map_sdiff, hD2φ]
      have hBinter : A.map φ.toEmbedding ∩ A'.map φ.toEmbedding = I₀.map φ.toEmbedding := by
        rw [← Finset.map_inter]
      rw [hBsdiff, hB'sdiff, hBinter] at hroot_not
      have hS_sub : S ⊆ A.map φ.toEmbedding := by
        rw [← hBsdiff]; exact Finset.sdiff_subset
      have hS'_sub : S' ⊆ A'.map φ.toEmbedding := by
        rw [← hB'sdiff]; exact Finset.sdiff_subset
      have hI_subA : I₀.map φ.toEmbedding ⊆ A.map φ.toEmbedding := by
        rw [← hBinter]; exact Finset.inter_subset_left
      have hp_sub_V' : p ⊆ V' := by
        intro v hv
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, fun hU => ?_⟩
        rcases Finset.mem_union.mp hU with hvS | hvS'
        · exact Finset.disjoint_left.mp hBp_disj (hS_sub hvS) hv
        · exact Finset.disjoint_left.mp hB'p_disj (hS'_sub hvS') hv
      have hp_disj_I : Disjoint p (I₀.map φ.toEmbedding) :=
        (Finset.disjoint_of_subset_left hI_subA hBp_disj).symm
      have hS_disj_pI : Disjoint S (p ∪ I₀.map φ.toEmbedding) := by
        refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_left hS_sub hBp_disj, ?_⟩
        rw [← hD1φ]
        exact disjoint_map_of_disjoint φ.toEmbedding hD₁I
      have hS'_disj_pI : Disjoint S' (p ∪ I₀.map φ.toEmbedding) := by
        refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_left hS'_sub hB'p_disj, ?_⟩
        rw [← hD2φ]
        exact disjoint_map_of_disjoint φ.toEmbedding hD₂I
      have hSU : S ∪ (p ∪ I₀.map φ.toEmbedding) = A.map φ.toEmbedding ∪ p := by
        rw [← hBsdiff, ← hBinter]
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hS'U : S' ∪ (p ∪ I₀.map φ.toEmbedding) = A'.map φ.toEmbedding ∪ p := by
        rw [← hB'sdiff, ← hBinter]
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      simp only [Finset.mem_filter, Finset.mem_powersetCard, gammaG, commonLink,
        Finset.mem_univ, true_and]
      exact ⟨⟨hp_sub_V', hp2⟩, hp_disj_I,
        ⟨hS_disj_pI, hS'_disj_pI, hSU.symm ▸ hBp_G, hS'U.symm ▸ hB'p_G⟩, hroot_not⟩
    have hsum_g₁ : ∑ J ∈ V'.powersetCard j, g₁ J ≤ (gammaG hn1 G S S').card * (r - k).choose 2 := by
      have hsig : ∑ J ∈ V'.powersetCard j, g₁ J =
          ((V'.powersetCard j).sigma fun J =>
            (V'.powersetCard 2).filter fun p => Disjoint p J ∧ p ∪ J ∈ gammaG hn1 G S S').card := by
        rw [Finset.card_sigma]
      rw [hsig]
      have hinj : ((V'.powersetCard j).sigma fun J =>
            (V'.powersetCard 2).filter fun p => Disjoint p J ∧ p ∪ J ∈ gammaG hn1 G S S').card ≤
          ((gammaG hn1 G S S').sigma fun R => R.powersetCard 2).card := by
        refine Finset.card_le_card_of_injOn (fun x => ⟨x.2 ∪ x.1, x.2⟩) ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
            Finset.mem_powersetCard] at hx ⊢
          exact ⟨hx.2.2.2, Finset.subset_union_left, hx.2.1.2⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hx₁ hx₂
          have hu : x₁.2 ∪ x₁.1 = x₂.2 ∪ x₂.1 := congrArg Sigma.fst heq
          have hp : x₁.2 = x₂.2 := by simpa using congrArg Sigma.snd heq
          have h1 : x₁.1 = (x₁.2 ∪ x₁.1) \ x₁.2 :=
            (Finset.union_sdiff_cancel_left hx₁.2.2.1).symm
          have h2 : x₂.1 = (x₂.2 ∪ x₂.1) \ x₂.2 :=
            (Finset.union_sdiff_cancel_left hx₂.2.2.1).symm
          exact Sigma.ext (by rw [h1, h2, hu, hp]) (by simp [hp])
      calc
        ((V'.powersetCard j).sigma fun J =>
            (V'.powersetCard 2).filter fun p => Disjoint p J ∧ p ∪ J ∈ gammaG hn1 G S S').card
            ≤ ((gammaG hn1 G S S').sigma fun R => R.powersetCard 2).card := hinj
        _ = ∑ R ∈ gammaG hn1 G S S', (R.powersetCard 2).card := Finset.card_sigma _ _
        _ = ∑ R ∈ gammaG hn1 G S S', R.card.choose 2 :=
              Finset.sum_congr rfl fun R _ => Finset.card_powersetCard 2 R
        _ = ∑ _R ∈ gammaG hn1 G S S', (r - k).choose 2 := by
              refine Finset.sum_congr rfl fun R hR => ?_
              have hR_link := (Finset.mem_filter.mp hR).1
              rw [commonLink_isUniform hG_unif hSc R hR_link]
        _ = (gammaG hn1 G S S').card * (r - k).choose 2 := by rw [Finset.sum_const, smul_eq_mul]
    have hG_tail := gammaG_card_bound hn1 G hG_unif hG_free hG_star hk_pos hk_le hSc hS'c hSS'
    rw [← hj_eq] at hG_tail
    have hch2_le : (r - k).choose 2 ≤ r ^ 2 := by
      calc
        (r - k).choose 2 ≤ (r - k) ^ 2 := by
          rw [Nat.choose_two_right, sq]
          exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
        _ ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.sub_le r k) 2
    have hrk2_le : (r - k) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.sub_le r k) 2
    have hrj_le : r ^ j ≤ r ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    have hsum_bound : ∑ J ∈ V'.powersetCard j, g₁ J ≤ r ^ (r + 4) * (n - 2 * k).choose j := by
      calc
        ∑ J ∈ V'.powersetCard j, g₁ J
            ≤ (gammaG hn1 G S S').card * (r - k).choose 2 := hsum_g₁
        _ ≤ ((r - k) ^ 2 * n.choose j) * r ^ 2 :=
              Nat.mul_le_mul hG_tail hch2_le
        _ ≤ (r ^ 2 * (r ^ j * (n - 2 * k).choose j)) * r ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hrk2_le hch_le)
        _ = (r ^ j * r ^ 4) * (n - 2 * k).choose j := by ring
        _ ≤ (r ^ r * r ^ 4) * (n - 2 * k).choose j :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrj_le)
        _ = r ^ (r + 4) * (n - 2 * k).choose j := by rw [pow_add]
    have hunif := perm_uniformity hD₁I hD₂I g₁ (S := S) (S' := S')
    dsimp only at hunif
    rw [hV'ch] at hunif
    have hmul_le : (n - 2 * k).choose j *
        ∑ φ ∈ P, (gammaBlock hn1 r G (A.map φ.toEmbedding) (A'.map φ.toEmbedding)).card
        ≤ (n - 2 * k).choose j * (P.card * r ^ (r + 4)) := by
      calc
        (n - 2 * k).choose j *
            ∑ φ ∈ P, (gammaBlock hn1 r G (A.map φ.toEmbedding) (A'.map φ.toEmbedding)).card
            ≤ (n - 2 * k).choose j * ∑ φ ∈ P, g₁ (I₀.map φ.toEmbedding) :=
              Nat.mul_le_mul_left _ (Finset.sum_le_sum hle_g₁)
        _ = P.card * ∑ J ∈ V'.powersetCard j, g₁ J := hunif
        _ ≤ P.card * (r ^ (r + 4) * (n - 2 * k).choose j) :=
              Nat.mul_le_mul_left _ hsum_bound
        _ = (n - 2 * k).choose j * (P.card * r ^ (r + 4)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_le hV'ch_pos
  · set w := rootFun hn1 G S S'
    let g₂ : Finset (Fin n) → ℕ := fun J => if w ∈ J then 1 else 0
    have heq_g₂ : ∑ φ ∈ P,
        (if rootFun hn1 G ((A \ A').map φ.toEmbedding) ((A' \ A).map φ.toEmbedding) ∈
            (A ∩ A').map φ.toEmbedding then 1 else 0) =
        ∑ φ ∈ P, g₂ (I₀.map φ.toEmbedding) := by
      refine Finset.sum_congr rfl fun φ hφ => ?_
      obtain ⟨hD1φ, hD2φ⟩ := (Finset.mem_filter.mp hφ).2
      simp only [g₂, w, I₀]
      rw [hD1φ, hD2φ]
    have hsum_g₂ : (n - 2 * k) * (∑ J ∈ V'.powersetCard j, g₂ J) ≤
        (n - 2 * k).choose j * j := by
      have hcard_w : ∑ J ∈ V'.powersetCard j, g₂ J ≤ (n - 2 * k - 1).choose (j - 1) := by
        have h1 : ∑ J ∈ V'.powersetCard j, g₂ J =
            ((V'.powersetCard j).filter fun J => w ∈ J).card := by
          simp [g₂]
        rw [h1]
        by_cases hwV : w ∈ V'
        · have hcard : ((V'.powersetCard j).filter fun J => w ∈ J).card ≤
              ((V'.erase w).powersetCard (j - 1)).card := by
            refine Finset.card_le_card_of_injOn (fun J => J.erase w) ?_ ?_
            · intro J hJ
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hJ ⊢
              refine ⟨Finset.erase_subset_erase w hJ.1.1, ?_⟩
              rw [Finset.card_erase_of_mem hJ.2, hJ.1.2]
            · intro J₁ hJ₁ J₂ hJ₂ heq
              dsimp only at heq
              simp only [Finset.mem_coe, Finset.mem_filter] at hJ₁ hJ₂
              rw [← Finset.insert_erase hJ₁.2, ← Finset.insert_erase hJ₂.2, heq]
          rw [Finset.card_powersetCard, Finset.card_erase_of_mem hwV, hV'_card] at hcard
          exact hcard
        · have hemp : (V'.powersetCard j).filter (fun J => w ∈ J) = ∅ := by
            ext J
            simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty,
              iff_false, not_and]
            intro hJ hwJ
            exact hwV (hJ.1 hwJ)
          simp [hemp]
      have hid : (n - 2 * k) * (n - 2 * k - 1).choose (j - 1) = (n - 2 * k).choose j * j := by
        have := Nat.add_one_mul_choose_eq (n - 2 * k - 1) (j - 1)
        have ha : n - 2 * k - 1 + 1 = n - 2 * k := by omega
        have hb : j - 1 + 1 = j := by omega
        rw [ha, hb] at this
        simpa [mul_comm] using this
      calc
        (n - 2 * k) * ∑ J ∈ V'.powersetCard j, g₂ J
            ≤ (n - 2 * k) * (n - 2 * k - 1).choose (j - 1) :=
              Nat.mul_le_mul_left _ hcard_w
        _ = (n - 2 * k).choose j * j := hid
    have hunif := perm_uniformity hD₁I hD₂I g₂ (S := S) (S' := S')
    dsimp only at hunif
    rw [hV'ch] at hunif
    have hstep : (n - 2 * k).choose j * ((n - 2 * k) * ∑ φ ∈ P, g₂ (I₀.map φ.toEmbedding)) ≤
        (n - 2 * k).choose j * (P.card * j) := by
      calc
        (n - 2 * k).choose j * ((n - 2 * k) * ∑ φ ∈ P, g₂ (I₀.map φ.toEmbedding))
            = (n - 2 * k) * ((n - 2 * k).choose j * ∑ φ ∈ P, g₂ (I₀.map φ.toEmbedding)) := by ring
        _ = (n - 2 * k) * (P.card * ∑ J ∈ V'.powersetCard j, g₂ J) := by rw [hunif]
        _ = P.card * ((n - 2 * k) * ∑ J ∈ V'.powersetCard j, g₂ J) := by ring
        _ ≤ P.card * ((n - 2 * k).choose j * j) := Nat.mul_le_mul_left _ hsum_g₂
        _ = (n - 2 * k).choose j * (P.card * j) := by ring
    have hstep' : (n - 2 * k) * ∑ φ ∈ P, g₂ (I₀.map φ.toEmbedding) ≤ P.card * j :=
      Nat.le_of_mul_le_mul_left hstep hV'ch_pos
    rw [heq_g₂]
    calc
      n * ∑ φ ∈ P, g₂ (I₀.map φ.toEmbedding)
          ≤ (r * (n - 2 * k)) * ∑ φ ∈ P, g₂ (I₀.map φ.toEmbedding) :=
            Nat.mul_le_mul_right _ hn_le_rsub
      _ = r * ((n - 2 * k) * ∑ φ ∈ P, g₂ (I₀.map φ.toEmbedding)) := by ring
      _ ≤ r * (P.card * j) := Nat.mul_le_mul_left r hstep'
      _ = P.card * (r * j) := by ring
      _ ≤ P.card * r ^ 2 := by
            refine Nat.mul_le_mul_left _ ?_
            rw [sq]; exact Nat.mul_le_mul_left r (by omega)

/-- Per-pair averaging over `Equiv.Perm (Fin n)` for both `gammaBlock` and `rootFun ∈ φ(A ∩ A')`. -/
private lemma partition_H_pair_avg {r n : ℕ} (hr : 4 ≤ r) (hn : 2 * r ≤ n)
    (G : Finset (Finset (Fin n))) (hG_unif : G.IsUniform r)
    (hG_free : ¬ G.HasRepeatedDisjointUnion)
    (hG_star : ∀ x y : Fin n, x ≠ y → IsStar (commonLink G {x} {y}))
    (A A' : Finset (Fin n)) (hAc : A.card = r - 2) (hA'c : A'.card = r - 2)
    (hne : A ≠ A') (hinter : (A ∩ A').Nonempty) :
    have hn1 : 1 ≤ n := by omega
    (∑ φ : Equiv.Perm (Fin n),
      (gammaBlock hn1 r G (A.map φ.toEmbedding) (A'.map φ.toEmbedding)).card
      ≤ Fintype.card (Equiv.Perm (Fin n)) * r ^ (r + 4)) ∧
    (n * ∑ φ : Equiv.Perm (Fin n),
      (if rootFun hn1 G ((A \ A').map φ.toEmbedding) ((A' \ A).map φ.toEmbedding) ∈
          (A ∩ A').map φ.toEmbedding then 1 else 0)
      ≤ Fintype.card (Equiv.Perm (Fin n)) * r ^ 2) := by
  have hn1 : 1 ≤ n := by omega
  let D₁ := A \ A'
  let D₂ := A' \ A
  let k := D₁.card
  have hD₂c : D₂.card = k := by
    have h1 : (A \ A').card + (A ∩ A').card = A.card := Finset.card_sdiff_add_card_inter A A'
    have h2 : (A' \ A).card + (A' ∩ A).card = A'.card := Finset.card_sdiff_add_card_inter A' A
    rw [Finset.inter_comm] at h2
    change k + (A ∩ A').card = A.card at h1
    change D₂.card + (A ∩ A').card = A'.card at h2
    omega
  have hD₁D₂ : Disjoint D₁ D₂ := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  let DP := (((Finset.univ : Finset (Fin n)).powersetCard k) ×ˢ
    ((Finset.univ : Finset (Fin n)).powersetCard k)).filter fun q => Disjoint q.1 q.2
  have hmaps_DP : ∀ φ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      (D₁.map φ.toEmbedding, D₂.map φ.toEmbedding) ∈ DP := by
    intro φ _
    simp only [DP, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, Finset.card_map, true_and]
    exact ⟨⟨rfl, hD₂c⟩, disjoint_map_of_disjoint φ.toEmbedding hD₁D₂⟩
  let fib : Finset (Fin n) × Finset (Fin n) → Finset (Equiv.Perm (Fin n)) := fun q =>
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun φ =>
      (D₁.map φ.toEmbedding, D₂.map φ.toEmbedding) = q
  have hP_sum_card : ∑ q ∈ DP, (fib q).card = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← Finset.card_eq_sum_card_fiberwise hmaps_DP, Finset.card_univ]
  have hfilter_eq : ∀ q : Finset (Fin n) × Finset (Fin n),
      fib q = ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun φ =>
        D₁.map φ.toEmbedding = q.1 ∧ D₂.map φ.toEmbedding = q.2) := by
    intro ⟨S, S'⟩; ext φ; simp [fib, Prod.ext_iff]
  have hfiber : ∀ q ∈ DP,
      (∑ φ ∈ fib q,
        (gammaBlock hn1 r G (A.map φ.toEmbedding) (A'.map φ.toEmbedding)).card
        ≤ (fib q).card * r ^ (r + 4)) ∧
      (n * ∑ φ ∈ fib q,
        (if rootFun hn1 G ((A \ A').map φ.toEmbedding) ((A' \ A).map φ.toEmbedding) ∈
            (A ∩ A').map φ.toEmbedding then 1 else 0)
        ≤ (fib q).card * r ^ 2) := by
    intro ⟨S, S'⟩ hq
    simp only [DP, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hq
    obtain ⟨⟨hSc, hS'c⟩, hSS'⟩ := hq
    rw [hfilter_eq (S, S')]
    exact partition_H_fiber_bound hr hn hn1 G hG_unif hG_free hG_star hAc hA'c hne hinter hSc hS'c hSS'
  constructor
  · rw [← Finset.sum_fiberwise_of_maps_to hmaps_DP]
    calc
      ∑ q ∈ DP, ∑ φ ∈ fib q,
          (gammaBlock hn1 r G (A.map φ.toEmbedding) (A'.map φ.toEmbedding)).card
          ≤ ∑ q ∈ DP, ((fib q).card * r ^ (r + 4)) :=
            Finset.sum_le_sum fun q hq => (hfiber q hq).1
      _ = (∑ q ∈ DP, (fib q).card) * r ^ (r + 4) := by rw [Finset.sum_mul]
      _ = Fintype.card (Equiv.Perm (Fin n)) * r ^ (r + 4) := by rw [hP_sum_card]
  · rw [← Finset.sum_fiberwise_of_maps_to hmaps_DP, Finset.mul_sum]
    calc
      ∑ q ∈ DP, n * ∑ φ ∈ fib q,
          (if rootFun hn1 G ((A \ A').map φ.toEmbedding) ((A' \ A).map φ.toEmbedding) ∈
              (A ∩ A').map φ.toEmbedding then 1 else 0)
          ≤ ∑ q ∈ DP, ((fib q).card * r ^ 2) :=
            Finset.sum_le_sum fun q hq => (hfiber q hq).2
      _ = (∑ q ∈ DP, (fib q).card) * r ^ 2 := by rw [Finset.sum_mul]
      _ = Fintype.card (Equiv.Perm (Fin n)) * r ^ 2 := by rw [hP_sum_card]

/-- **Lemma 5.3 (`lem:partition-H`) of Huang–Ma–Yang (`[HMY26]`)**:
Given `r ≥ 4`, `n ≥ 2 * r`, and an `r`-uniform `C_4^r`-free hypergraph `G` on `Fin n` whose
pair common links `commonLink G {x} {y}` are all stars, there exists a partition
`A : Fin m → Finset (Finset (Fin n))` of `(Finset.univ : Finset (Fin n)).powersetCard (r - 2)`
with `m = baranyaiNumBlocks n (r - 2)` (each `A i` a union of `≤ r - 2` matchings, hence
degree `≤ r - 2`, `(A i).card ≤ n`, compatibility degree `≤ (r - 2) * (r - 2)`, and every
intersecting subfamily of size `≤ r - 2`) and subgraphs `H_sub i ⊆ H_restrict (H_proj r G) (A i)`
such that:
- `∑ i, (H_sub i).card + partitionHC1 r * n ^ (r - 2) ≥ (H_proj r G).card`,
- `∑ i, alphaCount (H_sub i) ≤ partitionHC2 r * m`. -/
theorem lem_partition_H {r n : ℕ} (hr : 4 ≤ r) (hn : 2 * r ≤ n)
    (G : Finset (Finset (Fin n))) (hG_unif : G.IsUniform r)
    (hG_free : ¬ G.HasRepeatedDisjointUnion)
    (hG_star : ∀ x y : Fin n, x ≠ y → IsStar (commonLink G {x} {y})) :
    let m := baranyaiNumBlocks n (r - 2)
    ∃ (A : Fin m → Finset (Finset (Fin n)))
      (H_sub : Fin m → Finset (Finset (Fin n) × Finset (Fin n))),
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      Finset.univ.biUnion A = (Finset.univ : Finset (Fin n)).powersetCard (r - 2) ∧
      (∀ i, ∃ (t : ℕ) (M : Fin t → Finset (Finset (Fin n))),
        t ≤ r - 2 ∧ (∀ a b, a ≠ b → Disjoint (M a) (M b)) ∧
        (∀ a, IsMatching (M a)) ∧ Finset.univ.biUnion M = A i) ∧
      (∀ i (v : Fin n), ((A i).filter (fun S => v ∈ S)).card ≤ r - 2) ∧
      (∀ i, (A i).card ≤ n) ∧
      (∀ i (B : Finset (Fin n)), B ∈ A i →
        ((A i).filter (fun B' => B ≠ B' ∧ (B ∩ B').Nonempty)).card ≤ (r - 2) * (r - 2)) ∧
      (∀ i (S : Finset (Finset (Fin n))), S ⊆ A i →
        (∀ e₁ ∈ S, ∀ e₂ ∈ S, (e₁ ∩ e₂).Nonempty) → S.card ≤ r - 2) ∧
      (∀ i, H_sub i ⊆ H_restrict (H_proj r G) (A i)) ∧
      (H_proj r G).card ≤ (∑ i, (H_sub i).card) + partitionHC1 r * n ^ (r - 2) ∧
      ∑ i, alphaCount (H_sub i) ≤ partitionHC2 r * m := by
  intro m
  have hn1 : 1 ≤ n := by omega
  have hr2 : 1 ≤ r - 2 := by omega
  have hm_pos : 1 ≤ m := baranyaiNumBlocks_pos hr2 (by omega)
  obtain ⟨A₀, hA₀_disj, hA₀_union, hA₀_decomp, hA₀_deg, hA₀_card, hA₀_inter⟩ :=
    baranyai_balanced_partition n (r - 2) hr2
  let compatPairs : Fin m → Finset (Finset (Fin n) × Finset (Fin n)) := fun i =>
    (A₀ i ×ˢ A₀ i).filter fun q => q.1 ≠ q.2 ∧ (q.1 ∩ q.2).Nonempty
  have hcompat_card_le : ∀ i, (compatPairs i).card ≤ n * (r - 2) ^ 2 := by
    intro i
    have hdeg_compat : ∀ A ∈ A₀ i,
        ((A₀ i).filter fun A' => A ≠ A' ∧ (A ∩ A').Nonempty).card ≤ (r - 2) ^ 2 := by
      intro A hA
      have hA_card : A.card = r - 2 := by
        have hmem : A ∈ (Finset.univ : Finset (Fin n)).powersetCard (r - 2) := by
          rw [← hA₀_union]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hA⟩
        exact (Finset.mem_powersetCard.mp hmem).2
      have hsub : (A₀ i).filter (fun A' => A ≠ A' ∧ (A ∩ A').Nonempty) ⊆
          A.biUnion fun v => (A₀ i).filter (fun A' => v ∈ A') := by
        intro A' hA'
        obtain ⟨hA'mem, _, hne⟩ := Finset.mem_filter.mp hA'
        obtain ⟨v, hv⟩ := hne
        obtain ⟨hvA, hvA'⟩ := Finset.mem_inter.mp hv
        exact Finset.mem_biUnion.mpr ⟨v, hvA, Finset.mem_filter.mpr ⟨hA'mem, hvA'⟩⟩
      calc
        ((A₀ i).filter fun A' => A ≠ A' ∧ (A ∩ A').Nonempty).card
            ≤ (A.biUnion fun v => (A₀ i).filter (fun A' => v ∈ A')).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ v ∈ A, ((A₀ i).filter fun A' => v ∈ A').card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ A, (r - 2) := Finset.sum_le_sum fun v _ => hA₀_deg i v
        _ = A.card * (r - 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (r - 2) ^ 2 := by rw [hA_card]; ring
    have hcard_eq : (compatPairs i).card =
        ∑ A ∈ A₀ i, ((A₀ i).filter fun A' => A ≠ A' ∧ (A ∩ A').Nonempty).card := by
      have hsub_eq : (compatPairs i).card =
          ((A₀ i).sigma fun A => (A₀ i).filter fun A' => A ≠ A' ∧ (A ∩ A').Nonempty).card := by
        refine Finset.card_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_
        · intro q hq
          simp only [compatPairs, Finset.mem_filter, Finset.mem_product] at hq
          rw [Finset.mem_sigma, Finset.mem_filter]
          exact ⟨hq.1.1, hq.1.2, hq.2⟩
        · intro q₁ _ q₂ _ heq
          exact Prod.ext (congrArg Sigma.fst heq) (by simpa using congrArg Sigma.snd heq)
        · intro x hx
          rw [Finset.mem_sigma, Finset.mem_filter] at hx
          exact ⟨(x.1, x.2), by simp [compatPairs, hx.1, hx.2.1, hx.2.2], rfl⟩
      rw [hsub_eq, Finset.card_sigma]
    rw [hcard_eq]
    calc
      ∑ A ∈ A₀ i, ((A₀ i).filter fun A' => A ≠ A' ∧ (A ∩ A').Nonempty).card
          ≤ ∑ _A ∈ A₀ i, (r - 2) ^ 2 := Finset.sum_le_sum fun A hA => hdeg_compat A hA
      _ = (A₀ i).card * (r - 2) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * (r - 2) ^ 2 := Nat.mul_le_mul_right _ (hA₀_card i)
  -- Define total `X(φ)` and `Y(φ)` over all blocks `i` and compatible pairs.
  let X : Equiv.Perm (Fin n) → ℕ := fun φ =>
    ∑ i : Fin m, ∑ q ∈ compatPairs i,
      (gammaBlock hn1 r G (q.1.map φ.toEmbedding) (q.2.map φ.toEmbedding)).card
  let Y : Equiv.Perm (Fin n) → ℕ := fun φ =>
    ∑ i : Fin m, ∑ q ∈ compatPairs i,
      if rootFun hn1 G ((q.1 \ q.2).map φ.toEmbedding) ((q.2 \ q.1).map φ.toEmbedding) ∈
          (q.1 ∩ q.2).map φ.toEmbedding then 1 else 0
  -- Bound `m * n ≤ (2 ^ (r - 2) + 2) * n ^ (r - 2)`.
  have hmn_bound : m * n ≤ (2 ^ (r - 2) + 2) * n ^ (r - 2) := by
    have h1 := baranyaiNumBlocks_mul_le (n := n) (k := r - 2) hr2
    have hpad_le : baranyaiPad n (r - 2) ≤ 2 * n := by
      have := baranyaiPad_le (n := n) (k := r - 2)
      omega
    have hch_le : (baranyaiPad n (r - 2)).choose (r - 2) ≤ (2 * n) ^ (r - 2) := by
      calc
        (baranyaiPad n (r - 2)).choose (r - 2) ≤ (baranyaiPad n (r - 2)) ^ (r - 2) := by
          rw [Nat.choose_eq_descFactorial_div_factorial]
          exact le_trans (Nat.div_le_self _ _) (Nat.descFactorial_le_pow _ _)
        _ ≤ (2 * n) ^ (r - 2) := Nat.pow_le_pow_left hpad_le _
    have h2n_le : 2 * n ≤ 2 * n ^ (r - 2) := by
      have : n ≤ n ^ (r - 2) := Nat.le_self_pow (by omega) n
      exact Nat.mul_le_mul_left 2 this
    calc
      m * n ≤ (baranyaiPad n (r - 2)).choose (r - 2) + baranyaiPad n (r - 2) := h1
      _ ≤ (2 * n) ^ (r - 2) + 2 * n := Nat.add_le_add hch_le hpad_le
      _ ≤ 2 ^ (r - 2) * n ^ (r - 2) + 2 * n ^ (r - 2) := by
            rw [mul_pow]; exact Nat.add_le_add_left h2n_le _
      _ = (2 ^ (r - 2) + 2) * n ^ (r - 2) := by ring
  -- Total compatible pairs bound: `∑ i, (compatPairs i).card ≤ m * n * r ^ 2`.
  have htot_compat : ∑ i : Fin m, (compatPairs i).card ≤ m * n * r ^ 2 := by
    calc
      ∑ i : Fin m, (compatPairs i).card
          ≤ ∑ _i : Fin m, (n * (r - 2) ^ 2) := Finset.sum_le_sum fun i _ => hcompat_card_le i
      _ = m * (n * (r - 2) ^ 2) := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ m * (n * r ^ 2) := Nat.mul_le_mul_left m (Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.sub_le r 2) 2))
      _ = m * n * r ^ 2 := by ring
  -- Helper: any `q ∈ compatPairs i` consists of two `(r - 2)`-sets.
  have hq_cards : ∀ i (q : Finset (Fin n) × Finset (Fin n)), q ∈ compatPairs i →
      q.1.card = r - 2 ∧ q.2.card = r - 2 ∧ q.1 ≠ q.2 ∧ (q.1 ∩ q.2).Nonempty := by
    intro i q hq
    simp only [compatPairs, Finset.mem_filter, Finset.mem_product] at hq
    have h1 : q.1 ∈ (Finset.univ : Finset (Fin n)).powersetCard (r - 2) := by
      rw [← hA₀_union]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq.1.1⟩
    have h2 : q.2 ∈ (Finset.univ : Finset (Fin n)).powersetCard (r - 2) := by
      rw [← hA₀_union]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq.1.2⟩
    exact ⟨(Finset.mem_powersetCard.mp h1).2, (Finset.mem_powersetCard.mp h2).2, hq.2.1, hq.2.2⟩
  -- Average bound on `X`.
  have hX_sum : ∑ φ : Equiv.Perm (Fin n), X φ ≤
      Fintype.card (Equiv.Perm (Fin n)) * (r ^ (r + 6) * (2 ^ (r - 2) + 2) * n ^ (r - 2)) := by
    have hswap : ∑ φ : Equiv.Perm (Fin n), X φ =
        ∑ i : Fin m, ∑ q ∈ compatPairs i, ∑ φ : Equiv.Perm (Fin n),
          (gammaBlock hn1 r G (q.1.map φ.toEmbedding) (q.2.map φ.toEmbedding)).card := by
      simp only [X]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hswap]
    calc
      ∑ i : Fin m, ∑ q ∈ compatPairs i, ∑ φ : Equiv.Perm (Fin n),
          (gammaBlock hn1 r G (q.1.map φ.toEmbedding) (q.2.map φ.toEmbedding)).card
          ≤ ∑ i : Fin m, ∑ _q ∈ compatPairs i,
              (Fintype.card (Equiv.Perm (Fin n)) * r ^ (r + 4)) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun q hq => ?_
            obtain ⟨h1, h2, h3, h4⟩ := hq_cards i q hq
            exact (partition_H_pair_avg hr hn G hG_unif hG_free hG_star q.1 q.2 h1 h2 h3 h4).1
      _ = (∑ i : Fin m, (compatPairs i).card) * (Fintype.card (Equiv.Perm (Fin n)) * r ^ (r + 4)) := by
            simp only [Finset.sum_const, smul_eq_mul, Finset.sum_mul]
      _ ≤ (m * n * r ^ 2) * (Fintype.card (Equiv.Perm (Fin n)) * r ^ (r + 4)) :=
            Nat.mul_le_mul_right _ htot_compat
      _ = Fintype.card (Equiv.Perm (Fin n)) * (r ^ (r + 6) * (m * n)) := by
            have : r ^ 2 * r ^ (r + 4) = r ^ (r + 6) := by rw [← pow_add]; congr 1; omega
            calc
              m * n * r ^ 2 * (Fintype.card (Equiv.Perm (Fin n)) * r ^ (r + 4))
                  = Fintype.card (Equiv.Perm (Fin n)) * ((r ^ 2 * r ^ (r + 4)) * (m * n)) := by ring
              _ = Fintype.card (Equiv.Perm (Fin n)) * (r ^ (r + 6) * (m * n)) := by rw [this]
      _ ≤ Fintype.card (Equiv.Perm (Fin n)) * (r ^ (r + 6) * ((2 ^ (r - 2) + 2) * n ^ (r - 2))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmn_bound)
      _ = Fintype.card (Equiv.Perm (Fin n)) * (r ^ (r + 6) * (2 ^ (r - 2) + 2) * n ^ (r - 2)) := by
            ring
  -- Average bound on `Y`.
  have hY_sum : ∑ φ : Equiv.Perm (Fin n), Y φ ≤
      Fintype.card (Equiv.Perm (Fin n)) * (r ^ 4 * m) := by
    have hmul : n * ∑ φ : Equiv.Perm (Fin n), Y φ ≤
        n * (Fintype.card (Equiv.Perm (Fin n)) * (r ^ 4 * m)) := by
      have hswap : n * ∑ φ : Equiv.Perm (Fin n), Y φ =
          ∑ i : Fin m, ∑ q ∈ compatPairs i, n * ∑ φ : Equiv.Perm (Fin n),
            (if rootFun hn1 G ((q.1 \ q.2).map φ.toEmbedding) ((q.2 \ q.1).map φ.toEmbedding) ∈
                (q.1 ∩ q.2).map φ.toEmbedding then 1 else 0) := by
        simp only [Y]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
      rw [hswap]
      calc
        ∑ i : Fin m, ∑ q ∈ compatPairs i, n * ∑ φ : Equiv.Perm (Fin n),
            (if rootFun hn1 G ((q.1 \ q.2).map φ.toEmbedding) ((q.2 \ q.1).map φ.toEmbedding) ∈
                (q.1 ∩ q.2).map φ.toEmbedding then 1 else 0)
            ≤ ∑ i : Fin m, ∑ _q ∈ compatPairs i,
                (Fintype.card (Equiv.Perm (Fin n)) * r ^ 2) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun q hq => ?_
              obtain ⟨h1, h2, h3, h4⟩ := hq_cards i q hq
              exact (partition_H_pair_avg hr hn G hG_unif hG_free hG_star q.1 q.2 h1 h2 h3 h4).2
        _ = (∑ i : Fin m, (compatPairs i).card) * (Fintype.card (Equiv.Perm (Fin n)) * r ^ 2) := by
              simp only [Finset.sum_const, smul_eq_mul, Finset.sum_mul]
        _ ≤ (m * n * r ^ 2) * (Fintype.card (Equiv.Perm (Fin n)) * r ^ 2) :=
              Nat.mul_le_mul_right _ htot_compat
        _ = n * (Fintype.card (Equiv.Perm (Fin n)) * (r ^ 4 * m)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  -- Pick a single good permutation `φ` via simultaneous finite averaging!
  obtain ⟨φ, hXφ, hYφ⟩ := exists_witness_two_bounds X Y
    (r ^ (r + 6) * (2 ^ (r - 2) + 2) * n ^ (r - 2)) (r ^ 4 * m) hX_sum hY_sum
  -- Define the permuted blocks `A i = φ(A₀ i)` and cleaned subgraphs `H_sub i`.
  let mapSet : Finset (Fin n) ↪ Finset (Fin n) :=
    ⟨Finset.map φ.toEmbedding, Finset.map_injective φ.toEmbedding⟩
  let A : Fin m → Finset (Finset (Fin n)) := fun i => (A₀ i).map mapSet
  let F : Fin m → Finset (Finset (Fin n) × Finset (Fin n)) := fun i =>
    H_restrict (H_proj r G) (A i)
  let delEdges : Fin m → Finset (Finset (Fin n) × Finset (Fin n)) := fun i =>
    (compatPairs i).biUnion fun q =>
      (gammaBlock hn1 r G (q.1.map φ.toEmbedding) (q.2.map φ.toEmbedding)).image
        fun p => (q.1.map φ.toEmbedding, p)
  let H_sub : Fin m → Finset (Finset (Fin n) × Finset (Fin n)) := fun i =>
    F i \ delEdges i
  -- Verify all partition & subgraph properties!
  have hA_disj : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    exact disjoint_map_of_disjoint mapSet (hA₀_disj i j hij)
  have hA_union : Finset.univ.biUnion A = (Finset.univ : Finset (Fin n)).powersetCard (r - 2) := by
    ext B
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A, Finset.mem_map, mapSet,
      Function.Embedding.coeFn_mk, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨i, S, hS, rfl⟩
      have hmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard (r - 2) := by
        rw [← hA₀_union]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hS⟩
      rw [Finset.card_map]
      exact (Finset.mem_powersetCard.mp hmem).2
    · intro hBc
      let S := B.map φ.symm.toEmbedding
      have hS_mem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard (r - 2) := by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hBc⟩
      rw [← hA₀_union, Finset.mem_biUnion] at hS_mem
      rcases hS_mem with ⟨i, _, hSi⟩
      refine ⟨i, S, hSi, ?_⟩
      ext x
      simp only [S, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hx; exact ⟨φ.symm x, ⟨x, hx, rfl⟩, by simp⟩
  have hA_decomp : ∀ i, ∃ (t : ℕ) (M : Fin t → Finset (Finset (Fin n))),
      t ≤ r - 2 ∧ (∀ a b, a ≠ b → Disjoint (M a) (M b)) ∧
      (∀ a, IsMatching (M a)) ∧ Finset.univ.biUnion M = A i := by
    intro i
    obtain ⟨t, M₀, ht, hM₀_disj, hM₀_match, hM₀_union⟩ := hA₀_decomp i
    refine ⟨t, fun a => (M₀ a).map mapSet, ht, ?_, ?_, ?_⟩
    · intro a b hab; exact disjoint_map_of_disjoint mapSet (hM₀_disj a b hab)
    · intro a S hS T hT hne
      rcases Finset.mem_map.mp hS with ⟨S₀, hS₀, rfl⟩
      rcases Finset.mem_map.mp hT with ⟨T₀, hT₀, rfl⟩
      have hne₀ : S₀ ≠ T₀ := fun h => hne (congrArg mapSet h)
      exact disjoint_map_of_disjoint φ.toEmbedding (hM₀_match a S₀ hS₀ T₀ hT₀ hne₀)
    · ext B
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, A]
      constructor
      · rintro ⟨a, S₀, hS₀, rfl⟩
        exact ⟨S₀, hM₀_union ▸ Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hS₀⟩, rfl⟩
      · rintro ⟨S₀, hS₀, rfl⟩
        rw [← hM₀_union, Finset.mem_biUnion] at hS₀
        rcases hS₀ with ⟨a, _, ha⟩
        exact ⟨a, S₀, ha, rfl⟩
  have hA_deg : ∀ i (v : Fin n), ((A i).filter (fun S => v ∈ S)).card ≤ r - 2 := by
    intro i v
    have hcard : ((A i).filter (fun S => v ∈ S)).card =
        ((A₀ i).filter (fun S => φ.symm v ∈ S)).card := by
      refine Finset.card_bij (fun S _ => S.map φ.symm.toEmbedding) ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSA, hvS⟩ := Finset.mem_filter.mp hS
        rcases Finset.mem_map.mp hSA with ⟨S₀, hS₀, rfl⟩
        have hback : (mapSet S₀).map φ.symm.toEmbedding = S₀ := by
          ext x; simp [mapSet]
        rw [hback]
        refine Finset.mem_filter.mpr ⟨hS₀, ?_⟩
        rcases Finset.mem_map.mp hvS with ⟨x, hx, hxv⟩
        have : φ.symm v = x := by rw [← hxv]; simp
        exact this ▸ hx
      · intro S₁ _ S₂ _ heq; exact Finset.map_injective φ.symm.toEmbedding heq
      · intro S₀ hS₀
        obtain ⟨hS₀A, hvS₀⟩ := Finset.mem_filter.mp hS₀
        refine ⟨mapSet S₀, Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem mapSet hS₀A, ?_⟩, ?_⟩
        · exact Finset.mem_map.mpr ⟨φ.symm v, hvS₀, by simp⟩
        · ext x; simp [mapSet]
    rw [hcard]
    exact hA₀_deg i (φ.symm v)
  have hA_card : ∀ i, (A i).card ≤ n := by
    intro i; rw [Finset.card_map]; exact hA₀_card i
  have hA_compat_deg : ∀ i (B : Finset (Fin n)), B ∈ A i →
      ((A i).filter (fun B' => B ≠ B' ∧ (B ∩ B').Nonempty)).card ≤ (r - 2) * (r - 2) := by
    intro i B hB
    have hB_card : B.card = r - 2 := by
      have hmem : B ∈ (Finset.univ : Finset (Fin n)).powersetCard (r - 2) := by
        rw [← hA_union]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hB⟩
      exact (Finset.mem_powersetCard.mp hmem).2
    have hsub : (A i).filter (fun B' => B ≠ B' ∧ (B ∩ B').Nonempty) ⊆
        B.biUnion fun v => (A i).filter (fun B' => v ∈ B') := by
      intro B' hB'
      obtain ⟨hB'A, _, ⟨v, hv⟩⟩ := Finset.mem_filter.mp hB'
      obtain ⟨hvB, hvB'⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_biUnion.mpr ⟨v, hvB, Finset.mem_filter.mpr ⟨hB'A, hvB'⟩⟩
    calc
      ((A i).filter (fun B' => B ≠ B' ∧ (B ∩ B').Nonempty)).card
          ≤ (B.biUnion fun v => (A i).filter (fun B' => v ∈ B')).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ B, ((A i).filter fun B' => v ∈ B').card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ B, (r - 2) := Finset.sum_le_sum fun v _ => hA_deg i v
      _ = B.card * (r - 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (r - 2) * (r - 2) := by rw [hB_card]
  have hA_inter : ∀ i (S : Finset (Finset (Fin n))), S ⊆ A i →
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, (e₁ ∩ e₂).Nonempty) → S.card ≤ r - 2 := by
    intro i S hS_sub hS_int
    let S₀ := S.image (Finset.map φ.symm.toEmbedding)
    have hS₀_card : S₀.card = S.card :=
      Finset.card_image_of_injective S (Finset.map_injective φ.symm.toEmbedding)
    have hS₀_sub : S₀ ⊆ A₀ i := by
      intro B₀ hB₀
      rcases Finset.mem_image.mp hB₀ with ⟨B, hBS, rfl⟩
      rcases Finset.mem_map.mp (hS_sub hBS) with ⟨C, hCA, rfl⟩
      have : (mapSet C).map φ.symm.toEmbedding = C := by ext x; simp [mapSet]
      rwa [this]
    have hS₀_int : ∀ e₁ ∈ S₀, ∀ e₂ ∈ S₀, (e₁ ∩ e₂).Nonempty := by
      intro e₁ he₁ e₂ he₂
      rcases Finset.mem_image.mp he₁ with ⟨B₁, hB₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨B₂, hB₂, rfl⟩
      obtain ⟨v, hv⟩ := hS_int B₁ hB₁ B₂ hB₂
      obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
      exact ⟨φ.symm v, Finset.mem_inter.mpr
        ⟨Finset.mem_map_of_mem _ hv1, Finset.mem_map_of_mem _ hv2⟩⟩
    rw [← hS₀_card]
    exact hA₀_inter i S₀ hS₀_sub hS₀_int
  -- Edge count bound: `(H_proj r G).card ≤ ∑ i, (H_sub i).card + partitionHC1 r * n ^ (r - 2)`.
  have hF_sum : ∑ i : Fin m, (F i).card = (H_proj r G).card := by
    have hdisjF : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ∀ j ∈ (Finset.univ : Finset (Fin m)), i ≠ j → Disjoint (F i) (F j) := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro e hi hj
      exact Finset.disjoint_left.mp (hA_disj i j hij)
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    rw [← Finset.card_biUnion hdisjF]
    congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F, H_restrict, Finset.mem_filter]
    constructor
    · rintro ⟨_, he, _⟩; exact he
    · intro he
      have he1 : e.1 ∈ (Finset.univ : Finset (Fin n)).powersetCard (r - 2) :=
        (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
      rw [← hA_union, Finset.mem_biUnion] at he1
      rcases he1 with ⟨i, _, hi⟩
      exact ⟨i, he, hi⟩
  have hdel_le : ∑ i : Fin m, (delEdges i).card ≤ X φ := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (delEdges i).card
          ≤ ∑ q ∈ compatPairs i,
              ((gammaBlock hn1 r G (q.1.map φ.toEmbedding) (q.2.map φ.toEmbedding)).image
                fun p => (q.1.map φ.toEmbedding, p)).card := Finset.card_biUnion_le
      _ ≤ ∑ q ∈ compatPairs i,
              (gammaBlock hn1 r G (q.1.map φ.toEmbedding) (q.2.map φ.toEmbedding)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
  have hedge_bound : (H_proj r G).card ≤ (∑ i, (H_sub i).card) + partitionHC1 r * n ^ (r - 2) := by
    have hsub_add : ∀ i, (F i).card ≤ (H_sub i).card + (delEdges i).card := by
      intro i
      have h1 : (H_sub i).card + (F i ∩ delEdges i).card = (F i).card :=
        Finset.card_sdiff_add_card_inter (F i) (delEdges i)
      have hinter_le : (F i ∩ delEdges i).card ≤ (delEdges i).card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    have h1 : (H_proj r G).card ≤ (∑ i, (H_sub i).card) + ∑ i, (delEdges i).card := by
      rw [← hF_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hsub_add i
    have hX_C1 : X φ ≤ partitionHC1 r * n ^ (r - 2) := by
      have hn_pow : 1 ≤ n ^ (r - 2) := Nat.one_le_pow _ _ (by omega)
      calc
        X φ ≤ 2 * (r ^ (r + 6) * (2 ^ (r - 2) + 2) * n ^ (r - 2) + 1) := hXφ
        _ ≤ 2 * (r ^ (r + 6) * (2 ^ (r - 2) + 2) * n ^ (r - 2) + n ^ (r - 2)) :=
              Nat.mul_le_mul_left 2 (Nat.add_le_add_left hn_pow _)
        _ = partitionHC1 r * n ^ (r - 2) := by simp only [partitionHC1]; ring
    omega
  -- Alpha count bound: `∑ i, alphaCount (H_sub i) ≤ partitionHC2 r * m`.
  have halpha_le : ∑ i : Fin m, alphaCount (H_sub i) ≤ Y φ := by
    refine Finset.sum_le_sum fun i _ => ?_
    let goodQ := (compatPairs i).filter fun q =>
      rootFun hn1 G ((q.1 \ q.2).map φ.toEmbedding) ((q.2 \ q.1).map φ.toEmbedding) ∈
        (q.1 ∩ q.2).map φ.toEmbedding
    have hY_eq : (∑ q ∈ compatPairs i,
        if rootFun hn1 G ((q.1 \ q.2).map φ.toEmbedding) ((q.2 \ q.1).map φ.toEmbedding) ∈
            (q.1 ∩ q.2).map φ.toEmbedding then 1 else 0) = goodQ.card := by
      simp [goodQ]
    rw [hY_eq]
    have hsub_img : alphaSet (H_sub i) ⊆
        goodQ.image (fun q => ({q.1.map φ.toEmbedding, q.2.map φ.toEmbedding} :
          Finset (Finset (Fin n)))) := by
      intro pair hpair
      simp only [alphaSet, Finset.mem_filter, Finset.mem_powersetCard] at hpair
      obtain ⟨⟨hpair_sub, _⟩, B, B', rfl, hBB', hinter_BB', hnot_star⟩ := hpair
      have hB_in_F : B ∈ (H_sub i).image Prod.fst := hpair_sub (by simp)
      have hB'_in_F : B' ∈ (H_sub i).image Prod.fst := hpair_sub (by simp)
      rcases Finset.mem_image.mp hB_in_F with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hB'_in_F with ⟨e₂, he₂, rfl⟩
      have hBA : e₁.1 ∈ A i := (Finset.mem_filter.mp (Finset.sdiff_subset he₁)).2
      have hB'A : e₂.1 ∈ A i := (Finset.mem_filter.mp (Finset.sdiff_subset he₂)).2
      rcases Finset.mem_map.mp hBA with ⟨S₁, hS₁, hS₁_eq⟩
      rcases Finset.mem_map.mp hB'A with ⟨S₂, hS₂, hS₂_eq⟩
      simp only [mapSet, Function.Embedding.coeFn_mk] at hS₁_eq hS₂_eq
      rw [← hS₁_eq, ← hS₂_eq] at hBB' hinter_BB' hnot_star ⊢
      have hS₁₂_ne : S₁ ≠ S₂ := fun h => hBB' (by rw [h])
      have hS₁₂_int : (S₁ ∩ S₂).Nonempty := by
        rw [← Finset.map_inter] at hinter_BB'
        rcases hinter_BB' with ⟨y, hy⟩
        rcases Finset.mem_map.mp hy with ⟨x, hx, _⟩
        exact ⟨x, hx⟩
      have hq_compat : (S₁, S₂) ∈ compatPairs i := by
        simp [compatPairs, hS₁, hS₂, hS₁₂_ne, hS₁₂_int]
      have hroot_in : rootFun hn1 G ((S₁ \ S₂).map φ.toEmbedding) ((S₂ \ S₁).map φ.toEmbedding) ∈
          (S₁ ∩ S₂).map φ.toEmbedding := by
        by_contra hroot_not
        refine hnot_star (Or.inr ⟨rootFun hn1 G ((S₁ \ S₂).map φ.toEmbedding) ((S₂ \ S₁).map φ.toEmbedding), ?_⟩)
        intro p hp
        simp only [commonNbr, Finset.mem_filter] at hp
        obtain ⟨hp2, h1, h2⟩ := hp
        have h1F : (S₁.map φ.toEmbedding, p) ∈ H_proj r G :=
          (Finset.mem_filter.mp (Finset.sdiff_subset h1)).1
        have h2F : (S₂.map φ.toEmbedding, p) ∈ H_proj r G :=
          (Finset.mem_filter.mp (Finset.sdiff_subset h2)).1
        have hnot_del : (S₁.map φ.toEmbedding, p) ∉ delEdges i := (Finset.mem_sdiff.mp h1).2
        have hp_not_GB : p ∉ gammaBlock hn1 r G (S₁.map φ.toEmbedding) (S₂.map φ.toEmbedding) := by
          intro hGB
          exact hnot_del (Finset.mem_biUnion.mpr ⟨(S₁, S₂), hq_compat,
            Finset.mem_image.mpr ⟨p, hGB, rfl⟩⟩)
        simp only [gammaBlock, commonNbr, Finset.mem_filter, hp2, h1F, h2F, and_self,
          true_and, not_not] at hp_not_GB
        rw [← Finset.map_sdiff, ← Finset.map_sdiff, ← Finset.map_inter] at hp_not_GB
        rcases Finset.mem_union.mp hp_not_GB with h | h
        · exact h
        · exact (hroot_not h).elim
      exact Finset.mem_image.mpr ⟨(S₁, S₂), Finset.mem_filter.mpr ⟨hq_compat, hroot_in⟩, rfl⟩
    exact le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
  have halpha_bound : ∑ i : Fin m, alphaCount (H_sub i) ≤ partitionHC2 r * m := by
    calc
      ∑ i : Fin m, alphaCount (H_sub i) ≤ Y φ := halpha_le
      _ ≤ 2 * (r ^ 4 * m + 1) := hYφ
      _ ≤ 2 * (r ^ 4 * m + m) := Nat.mul_le_mul_left 2 (Nat.add_le_add_left hm_pos _)
      _ = partitionHC2 r * m := by simp only [partitionHC2]; ring
  exact ⟨A, H_sub, hA_disj, hA_union, hA_decomp, hA_deg, hA_card, hA_compat_deg, hA_inter,
    fun _ => Finset.sdiff_subset, hedge_bound, halpha_bound⟩

end PartitionH

end Erdos643Baranyai
end Mod_Baranyai

end Erdos643
