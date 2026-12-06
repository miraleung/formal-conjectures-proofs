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
# Lower bound for Erdős Problem 1183 (Part iii)

Proves that for every real $c$ and all sufficiently large $n$, every $2$-colouring of
$\mathcal{P}(\mathrm{Fin}\ n)$ contains a monochromatic union-closed family of cardinality
strictly greater than $n^c$.

The proof is completely elementary and proceeds in four steps for any fixed integer $k \ge 1$:
1. An inductive $k$-cube Ramsey lemma on $\mathcal{P}(S)$ with $|S| = D(k, r)$.
2. Exact double-counting over $D$-subsets $S \subseteq \mathrm{Fin}\ n$ to find a single base
   $T' = \mathrm{Fin}\ n \setminus B$ ($|T'| = N = n - b$) carrying at least
   $\frac{1}{C_1 D!} \frac{N!}{(N-e)!}$ monochromatic pairwise-disjoint $k$-tuples
   $(E_1, \dots, E_k)$ of fixed positive sizes $(e_1, \dots, e_k)$.
3. Permutation double-counting over $\mathrm{Equiv.Perm}\ T'$ to align at least
   $\Omega_k(n^k)$ of these tuples with a fixed partition of $T'$ into $k$ disjoint parts
   subdivided into disjoint blocks of sizes $e_j$.
4. Taking all complement-subsets $T' \setminus \bigcup_{j \in I} E_j$ ($I \subseteq \mathrm{Fin}\ k$)
   over aligned tuples yields a monochromatic union-closed family of size $\Omega_k(n^k)$.
-/

@[expose] public section

open Filter

namespace Erdos1183Lower

/-! ### Elementary finite pigeonhole helpers -/

/-- Fiberwise pigeonhole: some fiber in `t` has size at least `s.card / t.card`. -/
lemma exists_fiber_mul_ge {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (hf : ∀ a ∈ s, f a ∈ t) (ht : t.Nonempty) :
    ∃ b ∈ t, s.card ≤ t.card * (s.filter fun a => f a = b).card := by
  by_contra h
  push Not at h
  have hsum_lt : ∑ b ∈ t, t.card * (s.filter fun a => f a = b).card < ∑ _b ∈ t, s.card :=
    Finset.sum_lt_sum_of_nonempty ht h
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum_lt
  have hfib : ∑ b ∈ t, (s.filter fun a => f a = b).card = s.card :=
    (Finset.card_eq_sum_card_fiberwise hf).symm
  rw [hfib] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- Double-counting averaging lemma for a binary relation `P` on finite sets `s` and `t`. -/
lemma exists_left_count_ge {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [DecidableRel P] (hs : s.Nonempty) (K : ℕ)
    (hK : ∀ b ∈ t, K ≤ (s.filter fun a => P a b).card) :
    ∃ a ∈ s, t.card * K ≤ s.card * (t.filter fun b => P a b).card := by
  have hswap : ∑ a ∈ s, (t.filter fun b => P a b).card =
      ∑ b ∈ t, (s.filter fun a => P a b).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hge : t.card * K ≤ ∑ a ∈ s, (t.filter fun b => P a b).card := by
    rw [hswap]
    calc t.card * K = ∑ _b ∈ t, K := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ b ∈ t, (s.filter fun a => P a b).card := Finset.sum_le_sum hK
  by_contra h
  push Not at h
  have hlt : ∑ a ∈ s, s.card * (t.filter fun b => P a b).card < ∑ _a ∈ s, t.card * K :=
    Finset.sum_lt_sum_of_nonempty hs h
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
  have hmul : s.card * (t.card * K) ≤ s.card * ∑ a ∈ s, (t.filter fun b => P a b).card :=
    Nat.mul_le_mul_left s.card hge
  omega

/-! ### Step A: Elementary combinatorial $k$-cube Ramsey lemma -/

/-- Dimension bound for the $r$-colour combinatorial $k$-cube lemma. -/
def cubeDim : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, r => cubeDim k r + r ^ (2 ^ cubeDim k r)

lemma cubeDim_pos {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) : 1 ≤ cubeDim k r := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [cubeDim]
    have hpow : 1 ≤ r ^ (2 ^ cubeDim k r) := Nat.one_le_pow _ _ hr
    omega

/-- Chain pigeonhole: any colouring of $\mathcal{P}(S)$ into a type of size $\le |S|$ has
disjoint $B, E \subseteq S$ with $E \ne \emptyset$ and $h(B) = h(B \cup E)$. -/
lemma chain_pigeonhole {α β : Type*} [DecidableEq α] [Fintype β]
    {S : Finset α} {N : ℕ} (hS : S.card = N) (hβ : Fintype.card β ≤ N) (h : Finset α → β) :
    ∃ B E : Finset α, B ⊆ S ∧ E ⊆ S ∧ Disjoint B E ∧ E.Nonempty ∧ h B = h (B ∪ E) := by
  classical
  let e : Fin N ≃ S := (S.equivFinOfCardEq hS).symm
  let P : Fin (N + 1) → Finset α := fun t =>
    (Finset.univ.filter fun i : Fin N => i.val < t.val).image (fun i => (e i).val)
  have hP_sub : ∀ t, P t ⊆ S := by
    intro t x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (e i).property
  have hP_mono : ∀ {t₁ t₂ : Fin (N + 1)}, t₁.val ≤ t₂.val → P t₁ ⊆ P t₂ := by
    intro t₁ t₂ hle x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter] at hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_lt_of_le hi.2 hle⟩, rfl⟩
  have hP_strict : ∀ {t₁ t₂ : Fin (N + 1)}, t₁.val < t₂.val → (P t₂ \ P t₁).Nonempty := by
    intro t₁ t₂ hlt
    let i : Fin N := ⟨t₁.val, by omega⟩
    refine ⟨(e i).val, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, rfl⟩
    · intro hmem
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
      have hij : j = i := e.injective (Subtype.ext heq)
      subst hij
      have := (Finset.mem_filter.mp hj).2
      dsimp only [i] at this
      omega
  have hlt_card : Fintype.card β < Fintype.card (Fin (N + 1)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t => h (P t)) hlt_card
  have hne_val : t₁.val ≠ t₂.val := fun h' => hne (Fin.ext h')
  rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
  · refine ⟨P t₁, P t₂ \ P t₁, hP_sub t₁, Finset.sdiff_subset.trans (hP_sub t₂),
      Finset.disjoint_sdiff, hP_strict hlt, ?_⟩
    rw [Finset.union_sdiff_of_subset (hP_mono (le_of_lt hlt))]
    exact heq
  · refine ⟨P t₂, P t₁ \ P t₂, hP_sub t₂, Finset.sdiff_subset.trans (hP_sub t₁),
      Finset.disjoint_sdiff, hP_strict hgt, ?_⟩
    rw [Finset.union_sdiff_of_subset (hP_mono (le_of_lt hgt))]
    exact heq.symm

/-- Inductive $k$-cube Ramsey lemma on $\mathcal{P}(S)$ for $|S| = \mathrm{cubeDim}\ k\ r$. -/
lemma cube_ramsey {α : Type*} [DecidableEq α] :
    ∀ (k r : ℕ), 1 ≤ r → ∀ (S : Finset α), S.card = cubeDim k r →
      ∀ (g : Finset α → Fin r),
      ∃ (B : Finset α) (E : Fin k → Finset α) (col : Fin r),
        B ⊆ S ∧ (∀ j, E j ⊆ S) ∧ (∀ j, (E j).Nonempty) ∧
        (∀ j, Disjoint B (E j)) ∧ Pairwise (fun i j => Disjoint (E i) (E j)) ∧
        ∀ I : Finset (Fin k), g (B ∪ I.biUnion E) = col
  | 0, _, _, S, _, g => by
    refine ⟨∅, Fin.elim0, g ∅, Finset.empty_subset S, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun i => i.elim0, ?_⟩
    intro I
    have hI : I = ∅ := Finset.eq_empty_of_isEmpty I
    simp [hI]
  | k + 1, r, hr, S, hS, g => by
    classical
    let d₁ := cubeDim k r
    let d₂ := r ^ (2 ^ d₁)
    have hle : d₁ ≤ S.card := by rw [hS]; simp [cubeDim, d₁]
    obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq hle
    let S₂ := S \ S₁
    have hS₂_sub : S₂ ⊆ S := Finset.sdiff_subset
    have hS₁₂_disj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
    have hS₂_card : S₂.card = d₂ := by
      dsimp only [S₂]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS₁_sub, hS, hS₁_card]
      simp [cubeDim, d₁, d₂]
    -- Colour subsets of `S₂` by their slice on `S₁.powerset`.
    let hSlice : Finset α → (S₁.powerset → Fin r) := fun Y X => g (X.val ∪ Y)
    have hcard_cod : Fintype.card (S₁.powerset → Fin r) ≤ d₂ := by
      rw [Fintype.card_fun, Fintype.card_coe, Finset.card_powerset, hS₁_card, Fintype.card_fin]
    obtain ⟨B₂, E_new, hB₂_sub, hEnew_sub, hB₂_Enew, hEnew_ne, hslice_eq⟩ :=
      chain_pigeonhole hS₂_card hcard_cod hSlice
    -- Apply IH on `S₁` with `X ↦ g (X ∪ B₂)`.
    obtain ⟨B₁, E₁, col, hB₁_sub, hE₁_sub, hE₁_ne, hB₁_E₁, hE₁_pair, hg₁⟩ :=
      cube_ramsey k r hr S₁ hS₁_card (fun X => g (X ∪ B₂))
    let B := B₁ ∪ B₂
    let E : Fin (k + 1) → Finset α := Fin.snoc E₁ E_new
    refine ⟨B, E, col, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.union_subset (hB₁_sub.trans hS₁_sub) (hB₂_sub.trans hS₂_sub)
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa [E] using hEnew_sub.trans hS₂_sub
      · intro i; simpa [E] using (hE₁_sub i).trans hS₁_sub
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa [E] using hEnew_ne
      · intro i; simpa [E] using hE₁_ne i
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [E, Fin.snoc_last, B, Finset.disjoint_union_left]
        exact ⟨hS₁₂_disj.mono hB₁_sub hEnew_sub, hB₂_Enew⟩
      · intro i
        simp only [E, Fin.snoc_castSucc, B, Finset.disjoint_union_left]
        exact ⟨hB₁_E₁ i, hS₁₂_disj.symm.mono hB₂_sub (hE₁_sub i)⟩
    · intro i j
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ j
        · intro hij; exact absurd rfl hij
        · intro j' _
          simp only [E, Fin.snoc_last, Fin.snoc_castSucc]
          exact hS₁₂_disj.symm.mono hEnew_sub (hE₁_sub j')
      · intro i'
        refine Fin.lastCases ?_ ?_ j
        · intro _
          simp only [E, Fin.snoc_last, Fin.snoc_castSucc]
          exact hS₁₂_disj.mono (hE₁_sub i') hEnew_sub
        · intro j' hij
          simp only [E, Fin.snoc_castSucc]
          exact hE₁_pair (fun h => hij (congrArg Fin.castSucc h))
    · intro I
      let I₀ : Finset (Fin k) := Finset.univ.filter fun i : Fin k => Fin.castSucc i ∈ I
      have hsub_S₁ : B₁ ∪ I₀.biUnion E₁ ⊆ S₁ :=
        Finset.union_subset hB₁_sub (Finset.biUnion_subset.mpr fun i _ => hE₁_sub i)
      by_cases hlast : Fin.last k ∈ I
      · have hEq : B ∪ I.biUnion E = (B₁ ∪ I₀.biUnion E₁) ∪ (B₂ ∪ E_new) := by
          ext u
          simp only [B, Finset.mem_union, Finset.mem_biUnion, I₀, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ((h | h) | ⟨j, hjI, hu⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
            · refine Fin.lastCases ?_ ?_ j hjI hu
              · intro _ hu'; simp only [E, Fin.snoc_last] at hu'; exact Or.inr (Or.inr hu')
              · intro i hiI hu'; simp only [E, Fin.snoc_castSucc] at hu'
                exact Or.inl (Or.inr ⟨i, hiI, hu'⟩)
          · rintro ((h | ⟨i, hiI, hu⟩) | (h | hu))
            · exact Or.inl (Or.inl h)
            · exact Or.inr ⟨Fin.castSucc i, hiI, by simpa [E] using hu⟩
            · exact Or.inl (Or.inr h)
            · exact Or.inr ⟨Fin.last k, hlast, by simpa [E] using hu⟩
        rw [hEq]
        have hstep := congrFun hslice_eq ⟨B₁ ∪ I₀.biUnion E₁, Finset.mem_powerset.mpr hsub_S₁⟩
        simp only [hSlice] at hstep
        rw [← hstep]
        exact hg₁ I₀
      · have hEq : B ∪ I.biUnion E = (B₁ ∪ I₀.biUnion E₁) ∪ B₂ := by
          ext u
          simp only [B, Finset.mem_union, Finset.mem_biUnion, I₀, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ((h | h) | ⟨j, hjI, hu⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
            · refine Fin.lastCases ?_ ?_ j hjI hu
              · intro h' _; exact absurd h' hlast
              · intro i hiI hu'; simp only [E, Fin.snoc_castSucc] at hu'
                exact Or.inl (Or.inr ⟨i, hiI, hu'⟩)
          · rintro ((h | ⟨i, hiI, hu⟩) | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inr ⟨Fin.castSucc i, hiI, by simpa [E] using hu⟩
            · exact Or.inl (Or.inr h)
        rw [hEq]
        exact hg₁ I₀

/-! ### Step B: Exact factorial identity and single-base supersaturation -/

/-- Exact natural-number factorial cancellation identity for Step B. -/
lemma choose_factorial_identity {n D b e : ℕ} (hD : D ≤ n) (hbe : b + e ≤ D) :
    n.choose b * (n - b - e).choose (D - b - e) * b.factorial * (D - b - e).factorial *
      (n - b).factorial =
    n.choose D * D.factorial * (n - b - e).factorial := by
  have hpos : 0 < (n - D).factorial := Nat.factorial_pos (n - D)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : n.choose b * b.factorial * (n - b).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : (n - b - e).choose (D - b - e) * (D - b - e).factorial * (n - D).factorial =
      (n - b - e).factorial := by
    have heq : n - b - e - (D - b - e) = n - D := by omega
    simpa [heq] using Nat.choose_mul_factorial_mul_factorial (n := n - b - e) (k := D - b - e)
      (by omega)
  have h3 : n.choose D * D.factorial * (n - D).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hD
  calc n.choose b * (n - b - e).choose (D - b - e) * b.factorial * (D - b - e).factorial *
        (n - b).factorial * (n - D).factorial
      = (n.choose b * b.factorial * (n - b).factorial) *
          ((n - b - e).choose (D - b - e) * (D - b - e).factorial * (n - D).factorial) := by ring
    _ = n.factorial * (n - b - e).factorial := by rw [h1, h2]
    _ = (n.choose D * D.factorial * (n - D).factorial) * (n - b - e).factorial := by rw [h3]
    _ = n.choose D * D.factorial * (n - b - e).factorial * (n - D).factorial := by ring

/-- Supersaturation at a single base `T' = univ \ B`: there exist a base `B` of size `b`,
positive tuple sizes `e_fn` with `b + ∑ e_fn ≤ D`, a colour `col`, and a set `ℳ` of
monochromatic pairwise-disjoint tuples `E : Fin k → Finset (Fin n)` inside `univ \ B` satisfying
the exact factorial inequality `C₁ * D! * (n - b - e)! * |ℳ| ≥ (n - b)!`. -/
lemma single_base_supersat {k n : ℕ} (hn : cubeDim k 2 ≤ n)
    (c : Finset (Fin n) → Bool) :
    let D := cubeDim k 2
    let C₁ := 2 * (D + 1) ^ (k + 1)
    ∃ (col : Bool) (B : Finset (Fin n)) (e_fn : Fin k → ℕ)
      (ℳ : Finset (Fin k → Finset (Fin n))),
      let e := ∑ j : Fin k, e_fn j
      B.card + e ≤ D ∧
      (∀ j, 1 ≤ e_fn j) ∧
      (∀ E ∈ ℳ, (∀ j, Disjoint B (E j)) ∧ (∀ j, (E j).card = e_fn j) ∧
        Pairwise (fun i j => Disjoint (E i) (E j)) ∧
        ∀ I : Finset (Fin k), c ((Finset.univ \ B) \ I.biUnion E) = col) ∧
      (n - B.card).factorial ≤ C₁ * D.factorial * (n - B.card - e).factorial * ℳ.card := by
  classical
  let D := cubeDim k 2
  let C₁ := 2 * (D + 1) ^ (k + 1)
  let 𝒮 : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard D
  have h𝒮_card : 𝒮.card = n.choose D := by simp [𝒮]
  have h𝒮_pos : 0 < 𝒮.card := by rw [h𝒮_card]; exact Nat.choose_pos hn
  -- For each `S ∈ 𝒮`, pick a monochromatic `k`-cube via `cube_ramsey`.
  have hcube : ∀ S : Finset (Fin n), S ∈ 𝒮 →
      ∃ (B : Finset (Fin n)) (E : Fin k → Finset (Fin n)) (col : Bool),
        B ⊆ S ∧ (∀ j, E j ⊆ S) ∧ (∀ j, (E j).Nonempty) ∧
        (∀ j, Disjoint B (E j)) ∧ Pairwise (fun i j => Disjoint (E i) (E j)) ∧
        ∀ I : Finset (Fin k), c (Finset.univ \ (B ∪ I.biUnion E)) = col := by
    intro S hS
    have hScard : S.card = D := (Finset.mem_powersetCard.mp hS).2
    let g : Finset (Fin n) → Fin 2 := fun U => if c (Finset.univ \ U) then 1 else 0
    obtain ⟨B, E, col₂, hB, hE, hEne, hBE, hpair, hmono⟩ :=
      cube_ramsey k 2 (by omega) S hScard g
    refine ⟨B, E, decide (col₂ = 1), hB, hE, hEne, hBE, hpair, fun I => ?_⟩
    have hI := hmono I
    simp only [g] at hI
    cases hc : c (Finset.univ \ (B ∪ I.biUnion E)) <;> simp [hc] at hI <;> simp [← hI]
  let pickB : Finset (Fin n) → Finset (Fin n) := fun S =>
    if h : S ∈ 𝒮 then Classical.choose (hcube S h) else ∅
  let pickE : Finset (Fin n) → (Fin k → Finset (Fin n)) := fun S =>
    if h : S ∈ 𝒮 then Classical.choose (Classical.choose_spec (hcube S h)) else fun _ => ∅
  let pickCol : Finset (Fin n) → Bool := fun S =>
    if h : S ∈ 𝒮 then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hcube S h)))
    else false
  have hspec : ∀ S (h : S ∈ 𝒮),
      pickB S ⊆ S ∧ (∀ j, pickE S j ⊆ S) ∧ (∀ j, (pickE S j).Nonempty) ∧
      (∀ j, Disjoint (pickB S) (pickE S j)) ∧
      Pairwise (fun i j => Disjoint (pickE S i) (pickE S j)) ∧
      ∀ I : Finset (Fin k), c (Finset.univ \ (pickB S ∪ I.biUnion (pickE S))) = pickCol S := by
    intro S h
    simp only [pickB, pickE, pickCol, dite_eq_left, h]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcube S h)))
  -- Pigeonhole over profiles `(col, b, e_fn)`.
  let Prof := Bool × Fin (D + 1) × (Fin k → Fin (D + 1))
  let prof : Finset (Fin n) → Prof := fun S =>
    if h : S ∈ 𝒮 then
      have hs := hspec S h
      have hScard : S.card = D := (Finset.mem_powersetCard.mp h).2
      (pickCol S,
        ⟨(pickB S).card, by have := Finset.card_le_card hs.1; omega⟩,
        fun j => ⟨(pickE S j).card, by have := Finset.card_le_card (hs.2.1 j); omega⟩)
    else (false, ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩)
  have hProf_card : (Finset.univ : Finset Prof).card = C₁ := by
    simp only [Prof, C₁, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fun]
    ring
  obtain ⟨⟨col, bFin, eFin⟩, _, hprof_ge⟩ :=
    exists_fiber_mul_ge 𝒮 Finset.univ prof (fun _ _ => Finset.mem_univ _)
      ⟨(false, ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩), Finset.mem_univ _⟩
  rw [hProf_card] at hprof_ge
  let 𝒮₁ := 𝒮.filter fun S => prof S = (col, bFin, eFin)
  have hprof_ge' : 𝒮.card ≤ C₁ * 𝒮₁.card := hprof_ge
  have h𝒮₁_ne : 𝒮₁.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, mul_zero] at hprof_ge'
    omega
  let b : ℕ := bFin.val
  let e_fn : Fin k → ℕ := fun j => (eFin j).val
  let e : ℕ := ∑ j : Fin k, e_fn j
  have h𝒮₁_props : ∀ S ∈ 𝒮₁,
      S ∈ 𝒮 ∧ pickCol S = col ∧ (pickB S).card = b ∧ (∀ j, (pickE S j).card = e_fn j) := by
    intro S hS
    obtain ⟨hS𝒮, hpeq⟩ := Finset.mem_filter.mp hS
    simp only [prof, dite_eq_left, hS𝒮] at hpeq
    refine ⟨hS𝒮, congrArg Prod.fst hpeq, ?_, ?_⟩
    · exact congrArg (fun p : Prof => p.2.1.val) hpeq
    · intro j; exact congrArg (fun p : Prof => (p.2.2 j).val) hpeq
  -- Extract `b + e ≤ D` and `1 ≤ e_fn j` from any witness `S₀ ∈ 𝒮₁`.
  obtain ⟨S₀, hS₀⟩ := h𝒮₁_ne
  have hbe_le : b + e ≤ D := by
    obtain ⟨hS₀𝒮, _, hb₀, he₀⟩ := h𝒮₁_props S₀ hS₀
    have hs := hspec S₀ hS₀𝒮
    have hdisj : Disjoint (pickB S₀) (Finset.univ.biUnion (pickE S₀)) := by
      rw [Finset.disjoint_right]
      intro u hu huB
      obtain ⟨j, _, huj⟩ := Finset.mem_biUnion.mp hu
      exact Finset.disjoint_left.mp (hs.2.2.2.1 j) huB huj
    have hsub : pickB S₀ ∪ Finset.univ.biUnion (pickE S₀) ⊆ S₀ :=
      Finset.union_subset hs.1 (Finset.biUnion_subset.mpr fun j _ => hs.2.1 j)
    have hcard_u : (pickB S₀ ∪ Finset.univ.biUnion (pickE S₀)).card = b + e := by
      rw [Finset.card_union_of_disjoint hdisj, hb₀,
          Finset.card_biUnion (fun i _ j _ hij => hs.2.2.2.2.1 hij)]
      simp [e, he₀]
    have hScard : S₀.card = D := (Finset.mem_powersetCard.mp hS₀𝒮).2
    have := Finset.card_le_card hsub
    omega
  have he_pos : ∀ j, 1 ≤ e_fn j := by
    intro j
    obtain ⟨hS₀𝒮, _, _, he₀⟩ := h𝒮₁_props S₀ hS₀
    have hne := Finset.card_pos.mpr ((hspec S₀ hS₀𝒮).2.2.1 j)
    rw [he₀ j] at hne
    exact hne
  -- Map `S ∈ 𝒮₁` to `(pickB S, pickE S)` and bound each fiber size by `(n - b - e).choose (D - b - e)`.
  let pairs : Finset (Finset (Fin n) × (Fin k → Finset (Fin n))) :=
    𝒮₁.image fun S => (pickB S, pickE S)
  have hfiber_le : ∀ p ∈ pairs,
      (𝒮₁.filter fun S => (pickB S, pickE S) = p).card ≤ (n - b - e).choose (D - b - e) := by
    intro p hp
    obtain ⟨S_w, hSw, rfl⟩ := Finset.mem_image.mp hp
    let U := pickB S_w ∪ Finset.univ.biUnion (pickE S_w)
    have hSw_p := h𝒮₁_props S_w hSw
    have hs_w := hspec S_w hSw_p.1
    have hU_card : U.card = b + e := by
      have hdisj : Disjoint (pickB S_w) (Finset.univ.biUnion (pickE S_w)) := by
        rw [Finset.disjoint_right]
        intro u hu huB
        obtain ⟨j, _, huj⟩ := Finset.mem_biUnion.mp hu
        exact Finset.disjoint_left.mp (hs_w.2.2.2.1 j) huB huj
      rw [Finset.card_union_of_disjoint hdisj, hSw_p.2.2.1,
          Finset.card_biUnion (fun i _ j _ hij => hs_w.2.2.2.2.1 hij)]
      simp [e, hSw_p.2.2.2]
    let target := (Finset.univ \ U).powersetCard (D - b - e)
    have htarget_card : target.card = (n - b - e).choose (D - b - e) := by
      rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U),
          Finset.card_univ, Fintype.card_fin, hU_card, Nat.sub_add_eq]
    rw [← htarget_card]
    refine Finset.card_le_card_of_injOn (fun S => S \ U) ?_ ?_
    · intro S hS
      obtain ⟨hS₁, hpeq⟩ := Finset.mem_filter.mp hS
      have hS𝒮 := (h𝒮₁_props S hS₁).1
      have hs := hspec S hS𝒮
      have hB_eq : pickB S = pickB S_w := congrArg Prod.fst hpeq
      have hE_eq : pickE S = pickE S_w := congrArg Prod.snd hpeq
      have hUS : U ⊆ S := by
        dsimp only [U]
        rw [← hB_eq, ← hE_eq]
        exact Finset.union_subset hs.1 (Finset.biUnion_subset.mpr fun j _ => hs.2.1 j)
      have hScard : S.card = D := (Finset.mem_powersetCard.mp hS𝒮).2
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) Finset.Subset.rfl, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUS, hScard, hU_card, Nat.sub_add_eq]
    · intro S₁' hS₁' S₂' hS₂' heq
      dsimp only at heq
      obtain ⟨hS₁'₁, hpeq₁⟩ := Finset.mem_filter.mp hS₁'
      obtain ⟨hS₂'₁, hpeq₂⟩ := Finset.mem_filter.mp hS₂'
      have hUS₁ : U ⊆ S₁' := by
        have hs := hspec S₁' (h𝒮₁_props S₁' hS₁'₁).1
        have hB1 : pickB S₁' = pickB S_w := congrArg Prod.fst hpeq₁
        have hE1 : pickE S₁' = pickE S_w := congrArg Prod.snd hpeq₁
        dsimp only [U]
        rw [← hB1, ← hE1]
        exact Finset.union_subset hs.1 (Finset.biUnion_subset.mpr fun j _ => hs.2.1 j)
      have hUS₂ : U ⊆ S₂' := by
        have hs := hspec S₂' (h𝒮₁_props S₂' hS₂'₁).1
        have hB2 : pickB S₂' = pickB S_w := congrArg Prod.fst hpeq₂
        have hE2 : pickE S₂' = pickE S_w := congrArg Prod.snd hpeq₂
        dsimp only [U]
        rw [← hB2, ← hE2]
        exact Finset.union_subset hs.1 (Finset.biUnion_subset.mpr fun j _ => hs.2.1 j)
      rw [← Finset.union_sdiff_of_subset hUS₁, ← Finset.union_sdiff_of_subset hUS₂, heq]
  have hpairs_ge : 𝒮₁.card ≤ pairs.card * (n - b - e).choose (D - b - e) := by
    calc 𝒮₁.card = ∑ p ∈ pairs, (𝒮₁.filter fun S => (pickB S, pickE S) = p).card :=
          Finset.card_eq_sum_card_fiberwise (fun S hS => Finset.mem_image_of_mem _ hS)
      _ ≤ ∑ _p ∈ pairs, (n - b - e).choose (D - b - e) := Finset.sum_le_sum hfiber_le
      _ = pairs.card * (n - b - e).choose (D - b - e) := by rw [Finset.sum_const, smul_eq_mul]
  -- Average over `B ∈ powersetCard b univ`.
  let ℬ := (Finset.univ : Finset (Fin n)).powersetCard b
  have hℬ_card : ℬ.card = n.choose b := by simp [ℬ]
  have hℬ_ne : ℬ.Nonempty := by
    rw [← Finset.card_pos, hℬ_card]
    exact Nat.choose_pos (by omega)
  have hfst_mem : ∀ p ∈ pairs, p.1 ∈ ℬ := by
    intro p hp
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (h𝒮₁_props S hS).2.2.1⟩
  obtain ⟨B, hBℬ, hB_ge⟩ := exists_fiber_mul_ge pairs ℬ Prod.fst hfst_mem hℬ_ne
  rw [hℬ_card] at hB_ge
  have hB_card : B.card = b := (Finset.mem_powersetCard.mp hBℬ).2
  let ℳ : Finset (Fin k → Finset (Fin n)) := (pairs.filter fun p => p.1 = B).image Prod.snd
  have hℳ_card : ℳ.card = (pairs.filter fun p => p.1 = B).card := by
    refine Finset.card_image_of_injOn ?_
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext (h1.trans h2.symm) heq
  refine ⟨col, B, e_fn, ℳ, ?_, he_pos, ?_, ?_⟩
  · simpa [hB_card] using hbe_le
  · intro E hE
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hp_mem, hp1⟩ := Finset.mem_filter.mp hp
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hp_mem
    dsimp only at hp1 ⊢
    subst hp1
    have hSp := h𝒮₁_props S hS
    have hs := hspec S hSp.1
    refine ⟨hs.2.2.2.1, hSp.2.2.2, hs.2.2.2.2.1, fun I => ?_⟩
    have hEq : (Finset.univ \ pickB S) \ I.biUnion (pickE S) =
        Finset.univ \ (pickB S ∪ I.biUnion (pickE S)) := by
      ext u; simp [Finset.mem_sdiff, Finset.mem_union]
    rw [hEq, hs.2.2.2.2.2 I, hSp.2.1]
  · -- Combine the inequalities and cancel `n.choose D > 0` via `choose_factorial_identity`.
    have hcomb : n.choose D ≤ C₁ * n.choose b * (n - b - e).choose (D - b - e) * ℳ.card := by
      calc n.choose D = 𝒮.card := h𝒮_card.symm
        _ ≤ C₁ * 𝒮₁.card := hprof_ge
        _ ≤ C₁ * (pairs.card * (n - b - e).choose (D - b - e)) := Nat.mul_le_mul_left C₁ hpairs_ge
        _ ≤ C₁ * ((n.choose b * ℳ.card) * (n - b - e).choose (D - b - e)) := by
          rw [hℳ_card]
          exact Nat.mul_le_mul_left C₁ (Nat.mul_le_mul_right _ hB_ge)
        _ = C₁ * n.choose b * (n - b - e).choose (D - b - e) * ℳ.card := by ring
    have hmul := Nat.mul_le_mul_right (b.factorial * (D - b - e).factorial * (n - b).factorial) hcomb
    have hid := choose_factorial_identity hn hbe_le
    have hleft : n.choose D * (n - b).factorial ≤
        n.choose D * (b.factorial * (D - b - e).factorial * (n - b).factorial) := by
      have hge1 : 1 ≤ b.factorial * (D - b - e).factorial :=
        Nat.mul_pos (Nat.factorial_pos b) (Nat.factorial_pos (D - b - e))
      calc n.choose D * (n - b).factorial
          = n.choose D * (1 * (n - b).factorial) := by ring
        _ ≤ n.choose D * (b.factorial * (D - b - e).factorial * (n - b).factorial) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hge1)
    have hright : C₁ * n.choose b * (n - b - e).choose (D - b - e) * ℳ.card *
          (b.factorial * (D - b - e).factorial * (n - b).factorial) =
        n.choose D * (C₁ * D.factorial * (n - b - e).factorial * ℳ.card) := by
      calc C₁ * n.choose b * (n - b - e).choose (D - b - e) * ℳ.card *
            (b.factorial * (D - b - e).factorial * (n - b).factorial)
          = C₁ * ℳ.card * (n.choose b * (n - b - e).choose (D - b - e) * b.factorial *
              (D - b - e).factorial * (n - b).factorial) := by ring
        _ = C₁ * ℳ.card * (n.choose D * D.factorial * (n - b - e).factorial) := by rw [hid]
        _ = n.choose D * (C₁ * D.factorial * (n - b - e).factorial * ℳ.card) := by ring
    have hle_final : n.choose D * (n - b).factorial ≤
        n.choose D * (C₁ * D.factorial * (n - b - e).factorial * ℳ.card) :=
      hleft.trans (hmul.trans_eq hright)
    have hch_pos : 0 < n.choose D := Nat.choose_pos hn
    rw [hB_card]
    exact Nat.le_of_mul_le_mul_left hle_final hch_pos

/-! ### Step C & D: Permutation alignment and union-closed family extraction -/

private lemma sigma_subtype_ext {α : Type*} {k : ℕ} {E : Fin k → Finset α}
    {j₁ j₂ : Fin k} {x : α} (h₁ : x ∈ E j₁) (h₂ : x ∈ E j₂) (hj : j₁ = j₂) :
    (⟨j₁, ⟨x, h₁⟩⟩ : Σ j : Fin k, {y : α // y ∈ E j}) = ⟨j₂, ⟨x, h₂⟩⟩ := by
  subst hj
  rfl

/-- Glue a disjoint family of subsets into an equivalence with their sigma type. -/
noncomputable def equivSigmaOfPairwiseDisjoint {α : Type*} [DecidableEq α] {k : ℕ}
    (E : Fin k → Finset α) (hpair : Pairwise (fun i j => Disjoint (E i) (E j))) :
    {x : α // x ∈ Finset.univ.biUnion E} ≃ Σ j : Fin k, {x : α // x ∈ E j} := by
  classical
  refine
    { toFun := fun ⟨x, hx⟩ =>
        let j := Classical.choose (Finset.mem_biUnion.mp hx)
        ⟨j, ⟨x, (Classical.choose_spec (Finset.mem_biUnion.mp hx)).2⟩⟩
      invFun := fun ⟨j, ⟨x, hx⟩⟩ =>
        ⟨x, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩⟩
      left_inv := by
        rintro ⟨x, hx⟩
        rfl
      right_inv := by
        rintro ⟨j, ⟨x, hx⟩⟩
        dsimp only
        let hx' : x ∈ Finset.univ.biUnion E := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩
        have hjeq : Classical.choose (Finset.mem_biUnion.mp hx') = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (hpair hne)
            (Classical.choose_spec (Finset.mem_biUnion.mp hx')).2 hx
        exact sigma_subtype_ext _ hx hjeq }

/-- Alignment on a finite ground type `α` of size `N`: given pairwise-disjoint block families
`blk j : Fin (r j) → Finset α` inside pairwise-disjoint parts `V j`, each tuple `E` of matching
sizes is aligned by at least `(∏ j, r j) * (N - e)!` permutations `σ : Equiv.Perm α`. -/
lemma perm_align_count_ge {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (e_fn r : Fin k → ℕ) (he_pos : ∀ j, 1 ≤ e_fn j)
    (V : Fin k → Finset α) (hV_pair : Pairwise (fun i j => Disjoint (V i) (V j)))
    (blk : ∀ j : Fin k, Fin (r j) → Finset α)
    (hblk_sub : ∀ j u, blk j u ⊆ V j)
    (hblk_card : ∀ j u, (blk j u).card = e_fn j)
    (hblk_disj : ∀ j, Pairwise (fun u v => Disjoint (blk j u) (blk j v)))
    (E : Fin k → Finset α)
    (hE_card : ∀ j, (E j).card = e_fn j)
    (hE_pair : Pairwise (fun i j => Disjoint (E i) (E j))) :
    (∏ j : Fin k, r j) * (Fintype.card α - ∑ j : Fin k, e_fn j).factorial ≤
      (Finset.univ.filter fun σ : Equiv.Perm α =>
        ∀ j : Fin k, ∃ u : Fin (r j), (E j).map σ.toEmbedding = blk j u).card := by
  classical
  let U_E : Finset α := Finset.univ.biUnion E
  have hUE_card : U_E.card = ∑ j : Fin k, e_fn j := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hE_pair hij)]
    simp [hE_card]
  have hcompl_E_card : Fintype.card {x : α // x ∉ U_E} =
      Fintype.card α - ∑ j : Fin k, e_fn j := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hUE_card]
  -- For each choice `u : ∀ j, Fin (r j)`, pick a canonical bijection on `U_E` and on `U_Eᶜ`.
  let U_B : (∀ j : Fin k, Fin (r j)) → Finset α := fun u =>
    Finset.univ.biUnion fun j => blk j (u j)
  have hblk_pair : ∀ u : (∀ j : Fin k, Fin (r j)),
      Pairwise (fun i j => Disjoint (blk i (u i)) (blk j (u j))) :=
    fun u i j hij => (hV_pair hij).mono (hblk_sub i (u i)) (hblk_sub j (u j))
  have hUB_card : ∀ u, (U_B u).card = ∑ j : Fin k, e_fn j := by
    intro u
    rw [Finset.card_biUnion (fun i _ j _ hij => hblk_pair u hij)]
    simp [hblk_card]
  let φ_j : ∀ (u : ∀ j : Fin k, Fin (r j)) (j : Fin k),
      {x : α // x ∈ E j} ≃ {x : α // x ∈ blk j (u j)} := fun u j =>
    Fintype.equivOfCardEq (by simp [hE_card j, hblk_card j (u j)])
  let Φ : ∀ u : (∀ j : Fin k, Fin (r j)),
      {x : α // x ∈ U_E} ≃ {x : α // x ∈ U_B u} := fun u =>
    (equivSigmaOfPairwiseDisjoint E hE_pair).trans
      ((Equiv.sigmaCongrRight (φ_j u)).trans
        (equivSigmaOfPairwiseDisjoint (fun j => blk j (u j)) (hblk_pair u)).symm)
  let Ψ : ∀ u : (∀ j : Fin k, Fin (r j)),
      {x : α // x ∉ U_E} ≃ {x : α // x ∉ U_B u} := fun u =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
          Fintype.card_coe, Fintype.card_coe, hUE_card, hUB_card u])
  let mkPerm : (∀ j : Fin k, Fin (r j)) × Equiv.Perm {x : α // x ∉ U_E} → Equiv.Perm α :=
    fun ⟨u, τ⟩ =>
      (Equiv.sumCompl (· ∈ U_E)).symm.trans
        ((Equiv.sumCongr (Φ u) (τ.trans (Ψ u))).trans (Equiv.sumCompl (· ∈ U_B u)))
  have hmk_maps_E : ∀ u τ j, (E j).map (mkPerm (u, τ)).toEmbedding = blk j (u j) := by
    intro u τ j
    ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxU : x ∈ U_E := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩
      have hval : mkPerm (u, τ) x = (Φ u ⟨x, hxU⟩).val := by
        simp [mkPerm, Equiv.sumCompl_symm_apply_of_pos hxU]
      rw [hval]
      have hsig : equivSigmaOfPairwiseDisjoint E hE_pair ⟨x, hxU⟩ = ⟨j, ⟨x, hx⟩⟩ :=
        (equivSigmaOfPairwiseDisjoint E hE_pair).right_inv ⟨j, ⟨x, hx⟩⟩
      change ((Φ u) ⟨x, hxU⟩).val ∈ blk j (u j)
      simp only [Φ, Equiv.trans_apply, hsig, Equiv.sigmaCongrRight_apply]
      exact (φ_j u j ⟨x, hx⟩).property
    · intro hy
      have hyU : y ∈ U_B u := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hy⟩
      let x₀ := (φ_j u j).symm ⟨y, hy⟩
      refine ⟨x₀.val, x₀.property, ?_⟩
      have hxU : x₀.val ∈ U_E := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, x₀.property⟩
      have hval : mkPerm (u, τ) x₀.val = (Φ u ⟨x₀.val, hxU⟩).val := by
        simp [mkPerm, Equiv.sumCompl_symm_apply_of_pos hxU]
      rw [hval]
      have hsig : equivSigmaOfPairwiseDisjoint E hE_pair ⟨x₀.val, hxU⟩ = ⟨j, x₀⟩ :=
        (equivSigmaOfPairwiseDisjoint E hE_pair).right_inv ⟨j, x₀⟩
      simp only [Φ, Equiv.trans_apply, hsig, Equiv.sigmaCongrRight_apply]
      have happ : φ_j u j x₀ = ⟨y, hy⟩ := (φ_j u j).apply_symm_apply ⟨y, hy⟩
      rw [happ]
      rfl
  have hmk_inj : Function.Injective mkPerm := by
    rintro ⟨u₁, τ₁⟩ ⟨u₂, τ₂⟩ heq
    have hu : u₁ = u₂ := by
      funext j
      have hset : blk j (u₁ j) = blk j (u₂ j) := by
        rw [← hmk_maps_E u₁ τ₁ j, ← hmk_maps_E u₂ τ₂ j, heq]
      by_contra hne
      have hdisj : Disjoint (blk j (u₁ j)) (blk j (u₂ j)) := hblk_disj j hne
      rw [hset] at hdisj
      have hne_blk : (blk j (u₂ j)).Nonempty :=
        Finset.card_pos.mp (by rw [hblk_card j (u₂ j)]; exact he_pos j)
      obtain ⟨z, hz⟩ := hne_blk
      exact Finset.disjoint_left.mp hdisj hz hz
    subst hu
    have hτ : τ₁ = τ₂ := by
      ext ⟨x, hx⟩
      have hx1 : mkPerm (u₁, τ₁) x = (Ψ u₁ (τ₁ ⟨x, hx⟩)).val := by
        simp [mkPerm, Equiv.sumCompl_symm_apply_of_neg hx]
      have hx2 : mkPerm (u₁, τ₂) x = (Ψ u₁ (τ₂ ⟨x, hx⟩)).val := by
        simp [mkPerm, Equiv.sumCompl_symm_apply_of_neg hx]
      have hval : (Ψ u₁ (τ₁ ⟨x, hx⟩)).val = (Ψ u₁ (τ₂ ⟨x, hx⟩)).val := by
        rw [← hx1, ← hx2, heq]
      have hsub := (Ψ u₁).injective (Subtype.ext hval)
      exact congrArg Subtype.val hsub
    exact Prod.ext rfl hτ
  have hdom_card :
      Fintype.card ((∀ j : Fin k, Fin (r j)) × Equiv.Perm {x : α // x ∉ U_E}) =
      (∏ j : Fin k, r j) * (Fintype.card α - ∑ j : Fin k, e_fn j).factorial := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_perm, hcompl_E_card]
    simp
  rw [← hdom_card, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn mkPerm ?_ (fun _ _ _ _ h => hmk_inj h)
  intro ⟨u, τ⟩ _
  rw [Finset.mem_coe, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, fun j => ⟨u j, hmk_maps_E u τ j⟩⟩

/-- Main polynomial lower bound for any fixed integer `k ≥ 1`: for all `n ≥ 4 * k * cubeDim k 2`,
every $2$-colouring of $\mathcal{P}(\mathrm{Fin}\ n)$ has a monochromatic union-closed family of
size at least `(n / (4 * k * D)) ^ k / (2 * (D + 1)^(k + 1) * D!)` (stated without division). -/
lemma exists_monochromatic_supClosed_poly {k n : ℕ} (hk : 1 ≤ k)
    (hn : 4 * k * cubeDim k 2 ≤ n) (c : Finset (Fin n) → Bool) :
    let D := cubeDim k 2
    let C := 2 * (D + 1) ^ (k + 1) * D.factorial
    ∃ ℱ : Finset (Finset (Fin n)),
      (n / (4 * k * D)) ^ k ≤ C * ℱ.card ∧
      (∃ b : Bool, ∀ A ∈ ℱ, c A = b) ∧
      SupClosed (ℱ : Set (Finset (Fin n))) := by
  classical
  let D := cubeDim k 2
  let C₁ := 2 * (D + 1) ^ (k + 1)
  have hD_pos : 1 ≤ D := cubeDim_pos hk (by omega)
  have hD_le_n : D ≤ n := by nlinarith
  obtain ⟨col, B, e_fn, ℳ, hbe_le, he_pos, hℳ_prop, hℳ_fact⟩ :=
    single_base_supersat hD_le_n c
  let e := ∑ j : Fin k, e_fn j
  let T' : Finset (Fin n) := Finset.univ \ B
  let α := {x : Fin n // x ∈ T'}
  have hN : Fintype.card α = n - B.card := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B),
        Finset.card_univ, Fintype.card_fin]
  let N := n - B.card
  have hN_ge : 2 * k * D ≤ N := by
    have hB_le : B.card ≤ D := by omega
    have hD2 : D ≤ 2 * k * D := by nlinarith
    have h4 : 4 * k * D ≤ n := hn
    have h42 : 4 * k * D = 2 * (2 * k * D) := by ring
    dsimp only [N]
    omega
  -- Construct canonical disjoint parts `V₀ j` and disjoint blocks `blk j u` inside `α`.
  let enum : Fin N ≃ α := (Fintype.equivFinOfCardEq hN).symm
  let q := N / k
  let r : Fin k → ℕ := fun j => q / e_fn j
  have he_le_D : ∀ j, e_fn j ≤ D := by
    intro j
    have : e_fn j ≤ e := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  let V₀ : Fin k → Finset α := fun j =>
    (Finset.univ.filter fun t : Fin N => j.val * q ≤ t.val ∧ t.val < (j.val + 1) * q).image enum
  let blk : ∀ j : Fin k, Fin (r j) → Finset α := fun j u =>
    (Finset.univ.filter fun t : Fin N =>
      j.val * q + u.val * e_fn j ≤ t.val ∧ t.val < j.val * q + (u.val + 1) * e_fn j).image enum
  have hV₀_pair : Pairwise (fun i j => Disjoint (V₀ i) (V₀ j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hxi
    obtain ⟨t₂, ht₂, heqt⟩ := Finset.mem_image.mp hxj
    have ht : t₁ = t₂ := enum.injective heqt.symm
    subst ht
    have h1 := (Finset.mem_filter.mp ht₁).2
    have h2 := (Finset.mem_filter.mp ht₂).2
    have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hij_val with hlt | hgt
    · have : (i.val + 1) * q ≤ j.val * q := Nat.mul_le_mul_right q hlt
      omega
    · have : (j.val + 1) * q ≤ i.val * q := Nat.mul_le_mul_right q hgt
      omega
  have hblk_sub : ∀ j u, blk j u ⊆ V₀ j := by
    intro j u x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have h1 := (Finset.mem_filter.mp ht).2
    have hu_bound : (u.val + 1) * e_fn j ≤ q := by
      have : u.val + 1 ≤ r j := u.isLt
      calc (u.val + 1) * e_fn j ≤ r j * e_fn j := Nat.mul_le_mul_right _ this
        _ ≤ q := Nat.div_mul_le_self q (e_fn j)
    refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_, ?_⟩, rfl⟩
    · omega
    · nlinarith
  have hblk_disj : ∀ j, Pairwise (fun u v => Disjoint (blk j u) (blk j v)) := by
    intro j u v huv
    rw [Finset.disjoint_left]
    intro x hxu hxv
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hxu
    obtain ⟨t₂, ht₂, heqt⟩ := Finset.mem_image.mp hxv
    have ht : t₁ = t₂ := enum.injective heqt.symm
    subst ht
    have h1 := (Finset.mem_filter.mp ht₁).2
    have h2 := (Finset.mem_filter.mp ht₂).2
    have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne huv_val with hlt | hgt
    · have : (u.val + 1) * e_fn j ≤ v.val * e_fn j := Nat.mul_le_mul_right _ hlt
      omega
    · have : (v.val + 1) * e_fn j ≤ u.val * e_fn j := Nat.mul_le_mul_right _ hgt
      omega
  have hblk_card : ∀ j u, (blk j u).card = e_fn j := by
    intro j u
    rw [Finset.card_image_of_injective _ enum.injective]
    have hhi_le : j.val * q + (u.val + 1) * e_fn j ≤ N := by
      have hu_bound : (u.val + 1) * e_fn j ≤ q := by
        calc (u.val + 1) * e_fn j ≤ r j * e_fn j := Nat.mul_le_mul_right _ u.isLt
          _ ≤ q := Nat.div_mul_le_self q (e_fn j)
      have hj_bound : (j.val + 1) * q ≤ N := by
        calc (j.val + 1) * q ≤ k * q := Nat.mul_le_mul_right q j.isLt
          _ ≤ N := by rw [mul_comm]; exact Nat.div_mul_le_self N k
      nlinarith
    let f : Fin (e_fn j) → Fin N := fun s =>
      ⟨j.val * q + u.val * e_fn j + s.val, by nlinarith [s.isLt]⟩
    have hf_inj : Function.Injective f := by
      intro s₁ s₂ heq
      apply Fin.ext
      have := congrArg Fin.val heq
      dsimp [f] at this
      omega
    have hEq : (Finset.univ.filter fun t : Fin N =>
        j.val * q + u.val * e_fn j ≤ t.val ∧ t.val < j.val * q + (u.val + 1) * e_fn j) =
        Finset.univ.image f := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨hlo, hhi⟩
        have hsub : t.val - (j.val * q + u.val * e_fn j) < e_fn j := by
          have : (u.val + 1) * e_fn j = u.val * e_fn j + e_fn j := by ring
          omega
        refine ⟨⟨t.val - (j.val * q + u.val * e_fn j), hsub⟩, Fin.ext ?_⟩
        dsimp [f]; omega
      · rintro ⟨s, rfl⟩
        dsimp [f]; constructor <;> nlinarith [s.isLt]
    rw [hEq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  -- Lift each tuple `E ∈ ℳ` into `Fin k → Finset α`.
  let liftSet : Finset (Fin n) → Finset α := fun S => Finset.univ.filter fun x : α => x.val ∈ S
  let liftTuple : (Fin k → Finset (Fin n)) → (Fin k → Finset α) := fun E j => liftSet (E j)
  have hlift_sub : ∀ E ∈ ℳ, ∀ j, E j ⊆ T' := by
    intro E hE j x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp ((hℳ_prop E hE).1 j) hx⟩
  have hlift_card : ∀ E ∈ ℳ, ∀ j, (liftTuple E j).card = e_fn j := by
    intro E hE j
    have hEq : (liftTuple E j).image Subtype.val = E j := by
      ext x
      simp only [liftTuple, liftSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hlift_sub E hE j hx⟩, hx, rfl⟩
    rw [← (hℳ_prop E hE).2.1 j, ← hEq, Finset.card_image_of_injective _ Subtype.val_injective]
  have hlift_pair : ∀ E ∈ ℳ, Pairwise (fun i j => Disjoint (liftTuple E i) (liftTuple E j)) := by
    intro E hE i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact Finset.disjoint_left.mp ((hℳ_prop E hE).2.2.1 hij)
      (Finset.mem_filter.mp hxi).2 (Finset.mem_filter.mp hxj).2
  -- Double-count over `σ : Equiv.Perm α` and `E ∈ ℳ`.
  let Aligned : Equiv.Perm α → (Fin k → Finset (Fin n)) → Prop := fun σ E =>
    ∀ j : Fin k, ∃ u : Fin (r j), (liftTuple E j).map σ.toEmbedding = blk j u
  have hcount : ∀ E ∈ ℳ,
      (∏ j : Fin k, r j) * (N - e).factorial ≤ (Finset.univ.filter fun σ => Aligned σ E).card := by
    intro E hE
    simpa [hN, e, Aligned] using
      perm_align_count_ge e_fn r he_pos V₀ hV₀_pair blk hblk_sub hblk_card hblk_disj
        (liftTuple E) (hlift_card E hE) (hlift_pair E hE)
  obtain ⟨σ, _, hσ_ge⟩ := exists_left_count_ge (Finset.univ : Finset (Equiv.Perm α)) ℳ Aligned
    ⟨Equiv.refl α, Finset.mem_univ _⟩ ((∏ j : Fin k, r j) * (N - e).factorial) hcount
  let ℳ' := ℳ.filter (Aligned σ)
  have hperm_card : (Finset.univ : Finset (Equiv.Perm α)).card = N.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, hN]
  rw [hperm_card] at hσ_ge
  have hℳ'_ge : ∏ j : Fin k, r j ≤ C₁ * D.factorial * ℳ'.card := by
    have hmul1 : N.factorial * (∏ j : Fin k, r j) ≤
        N.factorial * (C₁ * D.factorial * ℳ'.card) := by
      calc N.factorial * (∏ j : Fin k, r j)
          ≤ (C₁ * D.factorial * (N - e).factorial * ℳ.card) * (∏ j : Fin k, r j) :=
            Nat.mul_le_mul_right _ (by simpa [N, e, D, C₁] using hℳ_fact)
        _ = C₁ * D.factorial * (ℳ.card * ((∏ j : Fin k, r j) * (N - e).factorial)) := by ring
        _ ≤ C₁ * D.factorial * (N.factorial * ℳ'.card) := Nat.mul_le_mul_left _ hσ_ge
        _ = N.factorial * (C₁ * D.factorial * ℳ'.card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul1 (Nat.factorial_pos N)
  -- Define the aligned union-closed monochromatic family `ℱ`.
  let ℱ : Finset (Finset (Fin n)) :=
    (ℳ' ×ˢ (Finset.univ : Finset (Finset (Fin k)))).image fun p => T' \ p.2.biUnion p.1
  have hℱ_mono : ∀ A ∈ ℱ, c A = col := by
    intro A hA
    obtain ⟨⟨E, I⟩, hEI, rfl⟩ := Finset.mem_image.mp hA
    have hE : E ∈ ℳ := (Finset.mem_filter.mp (Finset.mem_product.mp hEI).1).1
    exact (hℳ_prop E hE).2.2.2 I
  -- Pulled-back blocks `E j` are pairwise disjoint unless `j = l` and `E j = F l`.
  have halign_inter : ∀ E ∈ ℳ', ∀ F ∈ ℳ', ∀ j l : Fin k,
      (j = l ∧ E j = F l) ∨ Disjoint (E j) (F l) := by
    intro E hE F hF j l
    have hE_al : Aligned σ E := (Finset.mem_filter.mp hE).2
    have hF_al : Aligned σ F := (Finset.mem_filter.mp hF).2
    have hE_m : E ∈ ℳ := (Finset.mem_filter.mp hE).1
    have hF_m : F ∈ ℳ := (Finset.mem_filter.mp hF).1
    obtain ⟨u, hu⟩ := hE_al j
    obtain ⟨v, hv⟩ := hF_al l
    by_cases hjl : j = l
    · subst hjl
      by_cases huv : u = v
      · subst huv
        left
        refine ⟨rfl, ?_⟩
        have hlift_eq : liftTuple E j = liftTuple F j := by
          have : (liftTuple E j).map σ.toEmbedding = (liftTuple F j).map σ.toEmbedding :=
            hu.trans hv.symm
          ext x
          have hmem := Finset.ext_iff.mp this (σ x)
          simpa using hmem
        ext x
        constructor
        · intro hx
          have : (⟨x, hlift_sub E hE_m j hx⟩ : α) ∈ liftTuple E j := by
            simp [liftTuple, liftSet, hx]
          rw [hlift_eq] at this
          exact (Finset.mem_filter.mp this).2
        · intro hx
          have : (⟨x, hlift_sub F hF_m j hx⟩ : α) ∈ liftTuple F j := by
            simp [liftTuple, liftSet, hx]
          rw [← hlift_eq] at this
          exact (Finset.mem_filter.mp this).2
      · right
        rw [Finset.disjoint_left]
        intro x hxE hxF
        have h1 : σ ⟨x, hlift_sub E hE_m j hxE⟩ ∈ blk j u := by
          rw [← hu]; exact Finset.mem_map.mpr ⟨⟨x, hlift_sub E hE_m j hxE⟩, by simp [liftTuple, liftSet, hxE], rfl⟩
        have h2 : σ ⟨x, hlift_sub F hF_m j hxF⟩ ∈ blk j v := by
          rw [← hv]; exact Finset.mem_map.mpr ⟨⟨x, hlift_sub F hF_m j hxF⟩, by simp [liftTuple, liftSet, hxF], rfl⟩
        exact Finset.disjoint_left.mp (hblk_disj j huv) h1 h2
    · right
      rw [Finset.disjoint_left]
      intro x hxE hxF
      have h1 : σ ⟨x, hlift_sub E hE_m j hxE⟩ ∈ V₀ j := by
        apply hblk_sub j u
        rw [← hu]; exact Finset.mem_map.mpr ⟨⟨x, hlift_sub E hE_m j hxE⟩, by simp [liftTuple, liftSet, hxE], rfl⟩
      have h2 : σ ⟨x, hlift_sub F hF_m l hxF⟩ ∈ V₀ l := by
        apply hblk_sub l v
        rw [← hv]; exact Finset.mem_map.mpr ⟨⟨x, hlift_sub F hF_m l hxF⟩, by simp [liftTuple, liftSet, hxF], rfl⟩
      exact Finset.disjoint_left.mp (hV₀_pair hjl) h1 h2
  have hℱ_sup : SupClosed (ℱ : Set (Finset (Fin n))) := by
    intro A₁ hA₁ A₂ hA₂
    rw [Finset.mem_coe] at hA₁ hA₂ ⊢
    obtain ⟨⟨E, I₁⟩, hEI₁, rfl⟩ := Finset.mem_image.mp hA₁
    obtain ⟨⟨F, I₂⟩, hEI₂, rfl⟩ := Finset.mem_image.mp hA₂
    have hE' : E ∈ ℳ' := (Finset.mem_product.mp hEI₁).1
    have hF' : F ∈ ℳ' := (Finset.mem_product.mp hEI₂).1
    let I₃ : Finset (Fin k) := (I₁ ∩ I₂).filter fun j => E j = F j
    have hEq : (T' \ I₁.biUnion E) ⊔ (T' \ I₂.biUnion F) = T' \ I₃.biUnion E := by
      ext x
      simp only [Finset.sup_eq_union, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
        I₃, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro (⟨hxT, hnot⟩ | ⟨hxT, hnot⟩)
        · refine ⟨hxT, ?_⟩
          rintro ⟨j, ⟨⟨hj₁, _⟩, _⟩, hxEj⟩
          exact hnot ⟨j, hj₁, hxEj⟩
        · refine ⟨hxT, ?_⟩
          rintro ⟨j, ⟨⟨_, hj₂⟩, hEqj⟩, hxEj⟩
          exact hnot ⟨j, hj₂, hEqj ▸ hxEj⟩
      · rintro ⟨hxT, hnot⟩
        by_cases h1 : ∃ j ∈ I₁, x ∈ E j
        · right
          refine ⟨hxT, ?_⟩
          rintro ⟨l, hl₂, hxFl⟩
          obtain ⟨j, hj₁, hxEj⟩ := h1
          rcases halign_inter E hE' F hF' j l with ⟨rfl, hEqj⟩ | hdisj
          · exact hnot ⟨j, ⟨⟨hj₁, hl₂⟩, hEqj⟩, hxEj⟩
          · exact Finset.disjoint_left.mp hdisj hxEj hxFl
        · exact Or.inl ⟨hxT, h1⟩
    rw [hEq]
    exact Finset.mem_image.mpr ⟨(E, I₃), Finset.mem_product.mpr ⟨hE', Finset.mem_univ I₃⟩, rfl⟩
  -- Injectivity of `E ↦ T' \ univ.biUnion E` on `ℳ'` gives `ℳ'.card ≤ ℱ.card`.
  have hℳ'_le_ℱ : ℳ'.card ≤ ℱ.card := by
    refine Finset.card_le_card_of_injOn (fun E => T' \ Finset.univ.biUnion E) ?_ ?_
    · intro E hE
      rw [Finset.mem_coe]
      exact Finset.mem_image.mpr
        ⟨(E, Finset.univ), Finset.mem_product.mpr ⟨hE, Finset.mem_univ _⟩, rfl⟩
    · intro E hE F hF heq
      dsimp only at heq
      have hEm : E ∈ ℳ := (Finset.mem_filter.mp hE).1
      have hFm : F ∈ ℳ := (Finset.mem_filter.mp hF).1
      have hU_eq : Finset.univ.biUnion E = Finset.univ.biUnion F := by
        have hEsub : Finset.univ.biUnion E ⊆ T' :=
          Finset.biUnion_subset.mpr fun j _ => hlift_sub E hEm j
        have hFsub : Finset.univ.biUnion F ⊆ T' :=
          Finset.biUnion_subset.mpr fun j _ => hlift_sub F hFm j
        ext x
        constructor
        · intro hx
          have hxT : x ∈ T' := hEsub hx
          have hnot : x ∉ T' \ Finset.univ.biUnion E := fun h => (Finset.mem_sdiff.mp h).2 hx
          rw [heq] at hnot
          by_contra hxF
          exact hnot (Finset.mem_sdiff.mpr ⟨hxT, hxF⟩)
        · intro hx
          have hxT : x ∈ T' := hFsub hx
          have hnot : x ∉ T' \ Finset.univ.biUnion F := fun h => (Finset.mem_sdiff.mp h).2 hx
          rw [← heq] at hnot
          by_contra hxE
          exact hnot (Finset.mem_sdiff.mpr ⟨hxT, hxE⟩)
      funext j
      ext x
      constructor
      · intro hxE
        have hxU : x ∈ Finset.univ.biUnion F := by
          rw [← hU_eq]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxE⟩
        obtain ⟨l, _, hxFl⟩ := Finset.mem_biUnion.mp hxU
        rcases halign_inter E hE F hF j l with ⟨rfl, hEqj⟩ | hdisj
        · exact hEqj ▸ hxE
        · exact absurd hxFl (Finset.disjoint_left.mp hdisj hxE)
      · intro hxF
        have hxU : x ∈ Finset.univ.biUnion E := by
          rw [hU_eq]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxF⟩
        obtain ⟨l, _, hxEl⟩ := Finset.mem_biUnion.mp hxU
        rcases halign_inter E hE F hF l j with ⟨rfl, hEqj⟩ | hdisj
        · exact hEqj.symm ▸ hxF
        · exact absurd hxF (Finset.disjoint_left.mp hdisj hxEl)
  -- Lower bound each `r j` by `n / (4 * k * D)`.
  have hr_ge : ∀ j : Fin k, n / (4 * k * D) ≤ r j := by
    intro j
    have hN2 : n ≤ 2 * N := by
      have hB_le : B.card ≤ D := by omega
      have h2D : 2 * D ≤ n := by nlinarith
      dsimp only [N]
      omega
    have h1 : n / (4 * k * D) * (e_fn j * k) ≤ N := by
      have hmul_le : 2 * (e_fn j * k) ≤ 4 * k * D := by
        have := he_le_D j
        nlinarith
      have hdiv_le : n / (4 * k * D) * (4 * k * D) ≤ n := Nat.div_mul_le_self n (4 * k * D)
      have hstep : 2 * (n / (4 * k * D) * (e_fn j * k)) ≤ 2 * N := by
        calc 2 * (n / (4 * k * D) * (e_fn j * k))
            = n / (4 * k * D) * (2 * (e_fn j * k)) := by ring
          _ ≤ n / (4 * k * D) * (4 * k * D) := Nat.mul_le_mul_left _ hmul_le
          _ ≤ n := hdiv_le
          _ ≤ 2 * N := hN2
      omega
    have h2 : n / (4 * k * D) * e_fn j ≤ q := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
      simpa [mul_assoc] using h1
    exact (Nat.le_div_iff_mul_le (he_pos j)).mpr h2
  have hprod_ge : (n / (4 * k * D)) ^ k ≤ ∏ j : Fin k, r j := by
    calc (n / (4 * k * D)) ^ k = ∏ _j : Fin k, (n / (4 * k * D)) := by
          rw [Finset.prod_const, Finset.card_fin]
      _ ≤ ∏ j : Fin k, r j := Finset.prod_le_prod fun j _ => hr_ge j
  refine ⟨ℱ, ?_, ⟨col, hℱ_mono⟩, hℱ_sup⟩
  calc (n / (4 * k * D)) ^ k ≤ ∏ j : Fin k, r j := hprod_ge
    _ ≤ C₁ * D.factorial * ℳ'.card := hℳ'_ge
    _ ≤ C₁ * D.factorial * ℱ.card := Nat.mul_le_mul_left _ hℳ'_le_ℱ

/-- Main superpolynomial lower bound for `Erdos1183.erdos_1183.parts.iii`: for every real `c` and
all sufficiently large `n`, there exists `m : ℕ` with `(n : ℝ) ^ c < (m : ℝ)` such that every
$2$-colouring of $\mathcal{P}(\mathrm{Fin}\ n)$ admits a monochromatic union-closed family of size
at least `m`. -/
theorem exists_poly_lower_bound (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, (n : ℝ) ^ c < (m : ℝ) ∧
      ∀ col : Finset (Fin n) → Bool, ∃ ℱ : Finset (Finset (Fin n)),
        m ≤ ℱ.card ∧ (∃ b : Bool, ∀ A ∈ ℱ, col A = b) ∧ SupClosed (ℱ : Set (Finset (Fin n))) := by
  let k : ℕ := max 1 (Nat.floor c + 2)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hkc : c + 1 ≤ (k : ℝ) := by
    have h1 : (Nat.floor c : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 (Nat.floor c + 2)
    by_cases hc0 : 0 ≤ c
    · have := Nat.lt_floor_add_one c
      linarith
    · push Not at hc0
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
  let D := cubeDim k 2
  let C := 2 * (D + 1) ^ (k + 1) * D.factorial
  have hD_pos : 1 ≤ D := cubeDim_pos hk1 (by omega)
  have hC_pos : (0 : ℝ) < (C : ℝ) := by
    have : 0 < C := by positivity
    exact_mod_cast this
  let A : ℕ := 4 * k * D
  have hA_pos : 1 ≤ A := by dsimp [A]; nlinarith
  let α : ℝ := 1 / ((C : ℝ) * (2 * (A : ℝ)) ^ k)
  have hα_pos : 0 < α := by positivity
  -- For large `n`, `n / A ≥ n / (2 * A)` (as reals) and `α * n ^ k - 1 > n ^ c`.
  have hev : ∀ᶠ n : ℕ in atTop,
      A ≤ n ∧ 2 * A ≤ n ∧ (n : ℝ) ^ c + 1 < α * (n : ℝ) ^ k := by
    have h1 : ∀ᶠ n : ℕ in atTop, A ≤ n := eventually_ge_atTop A
    have h2 : ∀ᶠ n : ℕ in atTop, 2 * A ≤ n := eventually_ge_atTop (2 * A)
    have h3 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) / α < (n : ℝ) ∧ (1 : ℝ) ≤ (n : ℝ) := by
      filter_upwards [eventually_gt_atTop (Nat.ceil ((2 : ℝ) / α) + 1)] with n hn
      have hge1 : 1 ≤ n := by omega
      refine ⟨?_, by exact_mod_cast hge1⟩
      have : (2 : ℝ) / α ≤ (Nat.ceil ((2 : ℝ) / α) : ℝ) := Nat.le_ceil _
      have : ((Nat.ceil ((2 : ℝ) / α) + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hn
      push_cast at this
      linarith
    filter_upwards [h1, h2, h3] with n hn1 hn2 ⟨hnα, hn_ge1⟩
    refine ⟨hn1, hn2, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hrpow : (n : ℝ) ^ c * (n : ℝ) ≤ (n : ℝ) ^ k := by
      rw [← Real.rpow_add_one hn_pos.ne', ← Real.rpow_natCast (n : ℝ) k]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hkc
    have h2_lt : (2 : ℝ) < α * (n : ℝ) := by
      rwa [div_lt_iff₀ hα_pos, mul_comm] at hnα
    by_cases hle : (n : ℝ) ^ c ≤ 1
    · have hnk : (n : ℝ) ≤ (n : ℝ) ^ k := by
        calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (n : ℝ) ^ k := pow_le_pow_right₀ hn_ge1 hk1
      nlinarith
    · push Not at hle
      nlinarith
  filter_upwards [hev] with n ⟨hnA, _, hnc⟩
  let m : ℕ := ((n / A) ^ k + C - 1) / C
  refine ⟨m, ?_, fun col => ?_⟩
  · have hdiv_real : (n : ℝ) / (2 * (A : ℝ)) ≤ ((n / A : ℕ) : ℝ) := by
      have hA_r : (0 : ℝ) < (A : ℝ) := by positivity
      have hmod : n < (n / A + 1) * A := by
        have := Nat.div_add_mod n A
        have := Nat.mod_lt n (by omega : 0 < A)
        nlinarith
      have hq_ge : 1 ≤ n / A := Nat.div_pos hnA (by omega)
      have h2q : n ≤ 2 * (n / A) * A := by nlinarith
      have h2q_r : (n : ℝ) ≤ 2 * ((n / A : ℕ) : ℝ) * (A : ℝ) := by exact_mod_cast h2q
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hpow_real : ((n : ℝ) / (2 * (A : ℝ))) ^ k ≤ (((n / A) ^ k : ℕ) : ℝ) := by
      have : ((n : ℝ) / (2 * (A : ℝ))) ^ k ≤ (((n / A : ℕ) : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) hdiv_real k
      simpa [Nat.cast_pow] using this
    have hm_real : (((n / A) ^ k : ℕ) : ℝ) / (C : ℝ) ≤ (m : ℝ) := by
      rw [div_le_iff₀ hC_pos]
      have hC_nat : 0 < C := by positivity
      have hceil : (n / A) ^ k ≤ m * C := by
        have h1 := Nat.div_add_mod ((n / A) ^ k + C - 1) C
        have h2 := Nat.mod_lt ((n / A) ^ k + C - 1) hC_nat
        have hmul_comm : C * m = m * C := mul_comm C m
        dsimp only [m] at hmul_comm ⊢
        omega
      exact_mod_cast hceil
    have hα_le : α * (n : ℝ) ^ k ≤ (m : ℝ) := by
      calc α * (n : ℝ) ^ k = ((n : ℝ) / (2 * (A : ℝ))) ^ k / (C : ℝ) := by
            simp only [α, div_pow]; field_simp
        _ ≤ (((n / A) ^ k : ℕ) : ℝ) / (C : ℝ) := div_le_div_of_nonneg_right hpow_real hC_pos.le
        _ ≤ (m : ℝ) := hm_real
    linarith
  · obtain ⟨ℱ, hcard, hmono, hsup⟩ := exists_monochromatic_supClosed_poly hk1 hnA col
    refine ⟨ℱ, ?_, hmono, hsup⟩
    have hC_nat : 0 < C := by positivity
    dsimp [m]
    rw [Nat.div_le_iff_le_mul_add_pred hC_nat]
    have hcard' : (n / A) ^ k ≤ C * ℱ.card := by
      dsimp only [A, C, D]; exact hcard
    have hmul_comm : C * ℱ.card = ℱ.card * C := mul_comm C ℱ.card
    omega

end Erdos1183Lower
