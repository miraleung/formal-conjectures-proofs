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
public import Erdos911.Defs

/-!
# WS44 Graph and Combinatorial Foundation

Graph-theoretic and combinatorial preliminaries for Erdős Problem 911 (WS44):
- Ramsey relation, finite Ramsey theorem, and basic properties of `sizeRamsey`.
- Degrees, edge counts, induced subgraphs on `Fin`, and vertex peeling.
- Spanning-tree walk and embedding count bounds.
- Section 2 combinatorial lemmas (degree-cover bound, restricted-star count,
  centers for a candidate list, residual codegrees).
-/


@[expose] public section

open SimpleGraph Finset

namespace Erdos911

/-! ## 1. Ramsey and `sizeRamsey` core -/

/-- `F` is Ramsey for `(G, H)` if every 2-coloring `(R, F \ R)` of `F` contains
a copy of `G` in `R` or a copy of `H` in `F \ R`. -/
def IsRamseyFor {α β γ : Type*} (G : SimpleGraph α) (H : SimpleGraph β)
    (F : SimpleGraph γ) : Prop :=
  ∀ R : SimpleGraph γ, R ≤ F → G.IsContained R ∨ H.IsContained (F \ R)

lemma isContained_of_le {α : Type*} {G₁ G₂ : SimpleGraph α} (h : G₁ ≤ G₂) :
    G₁.IsContained G₂ :=
  ⟨⟨⟨id, fun hab => h hab⟩, Function.injective_id⟩⟩

lemma isContained_trans {α β γ : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    {G₃ : SimpleGraph γ} (h₁ : G₁.IsContained G₂) (h₂ : G₂.IsContained G₃) :
    G₁.IsContained G₃ := by
  rcases h₁ with ⟨f⟩
  rcases h₂ with ⟨g⟩
  exact ⟨g.comp f⟩

lemma edgeSet_ncard_le_of_isContained {n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)}
    {G₂ : SimpleGraph (Fin n₂)} (h : G₁.IsContained G₂) :
    G₁.edgeSet.ncard ≤ G₂.edgeSet.ncard := by
  rcases h with ⟨φ⟩
  refine Set.ncard_le_ncard_of_injOn (Sym2.map φ) ?_ ?_ (Set.toFinite G₂.edgeSet)
  · intro e he
    induction e using Sym2.ind with
    | _ u v => exact φ.toHom.map_rel he
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective φ.injective heq

/-- Finite Ramsey theorem for complete graphs. -/
theorem exists_complete_ramsey (r s : ℕ) :
    ∃ N : ℕ, ∀ R : SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin r)).IsContained R ∨
        (⊤ : SimpleGraph (Fin s)).IsContained (⊤ \ R) := by
  induction r generalizing s with
  | zero =>
    refine ⟨0, fun R => Or.inl ?_⟩
    exact ⟨⟨⟨Fin.elim0, fun {a} => a.elim0⟩, fun a => a.elim0⟩⟩
  | succ r ihr =>
    induction s with
    | zero =>
      refine ⟨0, fun R => Or.inr ?_⟩
      exact ⟨⟨⟨Fin.elim0, fun {a} => a.elim0⟩, fun a => a.elim0⟩⟩
    | succ s ihs =>
      rcases ihr (s + 1) with ⟨a, ha⟩
      rcases ihs with ⟨b, hb⟩
      refine ⟨a + b + 1, fun R => ?_⟩
      classical
      let v₀ : Fin (a + b + 1) := Fin.last (a + b)
      let U : Finset (Fin (a + b + 1)) := Finset.univ.erase v₀
      let A : Finset (Fin (a + b + 1)) := U.filter (R.Adj v₀)
      let B : Finset (Fin (a + b + 1)) := U.filter (fun u => ¬R.Adj v₀ u)
      have hUcard : U.card = a + b := by
        simp [U, Finset.card_erase_of_mem]
      have hAB : A.card + B.card = a + b := by
        dsimp only [A, B]
        rw [Finset.card_filter_add_card_filter_not, hUcard]
      have hcases : a ≤ A.card ∨ b ≤ B.card := by omega
      rcases hcases with hA | hB
      · let emb : Fin a ↪ Fin (a + b + 1) :=
          (Fin.castLEEmb hA).trans (A.orderEmbOfFin rfl).toEmbedding
        have hemb_mem : ∀ i, emb i ∈ A := fun i =>
          Finset.orderEmbOfFin_mem A rfl (Fin.castLE hA i)
        have hemb_ne : ∀ i, emb i ≠ v₀ := fun i =>
          (Finset.mem_erase.mp (Finset.mem_filter.mp (hemb_mem i)).1).1
        have hemb_adj : ∀ i, R.Adj v₀ (emb i) := fun i =>
          (Finset.mem_filter.mp (hemb_mem i)).2
        rcases ha (R.comap emb) with hleft | hright
        · rcases hleft with ⟨φ⟩
          left
          let f : Fin (r + 1) → Fin (a + b + 1) := fun i =>
            if h : i.1 < r then emb (φ ⟨i.1, h⟩) else v₀
          have hf_inj : Function.Injective f := by
            intro x y hxy
            by_cases hx : x.1 < r <;> by_cases hy : y.1 < r
            · simp only [f, dite_eq_left hx, dite_eq_left hy] at hxy
              have hφ := φ.injective (emb.injective hxy)
              exact Fin.ext (by simpa using congrArg Fin.val hφ)
            · simp only [f, dite_eq_left hx, dite_eq_right hy] at hxy
              exact absurd hxy (hemb_ne _)
            · simp only [f, dite_eq_right hx, dite_eq_left hy] at hxy
              exact absurd hxy.symm (hemb_ne _)
            · exact Fin.ext (by omega)
          refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
          intro x y hxy
          have hne : x ≠ y := hxy
          by_cases hx : x.1 < r <;> by_cases hy : y.1 < r
          · simp only [f, dite_eq_left hx, dite_eq_left hy]
            have hne' : (⟨x.1, hx⟩ : Fin r) ≠ ⟨y.1, hy⟩ := by
              intro heq
              exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
            exact φ.toHom.map_rel hne'
          · simp only [f, dite_eq_left hx, dite_eq_right hy]
            exact (hemb_adj _).symm
          · simp only [f, dite_eq_right hx, dite_eq_left hy]
            exact hemb_adj _
          · exact absurd (Fin.ext (by omega)) hne
        · rcases hright with ⟨φ⟩
          right
          refine ⟨⟨⟨emb ∘ φ, ?_⟩, emb.injective.comp φ.injective⟩⟩
          intro x y hxy
          have h := φ.toHom.map_rel hxy
          exact ⟨fun heq => h.1 (emb.injective heq), h.2⟩
      · let emb : Fin b ↪ Fin (a + b + 1) :=
          (Fin.castLEEmb hB).trans (B.orderEmbOfFin rfl).toEmbedding
        have hemb_mem : ∀ i, emb i ∈ B := fun i =>
          Finset.orderEmbOfFin_mem B rfl (Fin.castLE hB i)
        have hemb_ne : ∀ i, emb i ≠ v₀ := fun i =>
          (Finset.mem_erase.mp (Finset.mem_filter.mp (hemb_mem i)).1).1
        have hemb_nadj : ∀ i, ¬R.Adj v₀ (emb i) := fun i =>
          (Finset.mem_filter.mp (hemb_mem i)).2
        rcases hb (R.comap emb) with hleft | hright
        · rcases hleft with ⟨φ⟩
          left
          refine ⟨⟨⟨emb ∘ φ, ?_⟩, emb.injective.comp φ.injective⟩⟩
          intro x y hxy
          exact φ.toHom.map_rel hxy
        · rcases hright with ⟨φ⟩
          right
          let f : Fin (s + 1) → Fin (a + b + 1) := fun i =>
            if h : i.1 < s then emb (φ ⟨i.1, h⟩) else v₀
          have hf_inj : Function.Injective f := by
            intro x y hxy
            by_cases hx : x.1 < s <;> by_cases hy : y.1 < s
            · simp only [f, dite_eq_left hx, dite_eq_left hy] at hxy
              have hφ := φ.injective (emb.injective hxy)
              exact Fin.ext (by simpa using congrArg Fin.val hφ)
            · simp only [f, dite_eq_left hx, dite_eq_right hy] at hxy
              exact absurd hxy (hemb_ne _)
            · simp only [f, dite_eq_right hx, dite_eq_left hy] at hxy
              exact absurd hxy.symm (hemb_ne _)
            · exact Fin.ext (by omega)
          refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
          intro x y hxy
          have hne : x ≠ y := hxy
          by_cases hx : x.1 < s <;> by_cases hy : y.1 < s
          · simp only [f, dite_eq_left hx, dite_eq_left hy]
            have hne' : (⟨x.1, hx⟩ : Fin s) ≠ ⟨y.1, hy⟩ := by
              intro heq
              exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
            have h := φ.toHom.map_rel hne'
            exact ⟨fun heq => h.1 (emb.injective heq), h.2⟩
          · simp only [f, dite_eq_left hx, dite_eq_right hy]
            exact ⟨hemb_ne _, fun hadj => hemb_nadj _ hadj.symm⟩
          · simp only [f, dite_eq_right hx, dite_eq_left hy]
            exact ⟨(hemb_ne _).symm, hemb_nadj _⟩
          · exact absurd (Fin.ext (by omega)) hne

theorem sizeRamsey_set_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) :
    { m | ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
      F.edgeSet.ncard = m ∧ IsRamseyFor G G F }.Nonempty := by
  rcases exists_complete_ramsey n n with ⟨N, hN⟩
  refine ⟨(⊤ : SimpleGraph (Fin N)).edgeSet.ncard, N, ⊤, rfl, fun R _ => ?_⟩
  have hG : G.IsContained (⊤ : SimpleGraph (Fin n)) := isContained_of_le le_top
  rcases hN R with h | h
  · exact Or.inl (isContained_trans hG h)
  · exact Or.inr (isContained_trans hG h)

theorem sizeRamsey_le_of_isRamseyFor {n N : ℕ} {G : SimpleGraph (Fin n)}
    {F : SimpleGraph (Fin N)} (h : IsRamseyFor G G F) :
    sizeRamsey G G ≤ F.edgeSet.ncard :=
  Nat.sInf_le ⟨N, F, rfl, h⟩

theorem exists_min_sizeRamsey_host {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
      F.edgeSet.ncard = sizeRamsey G G ∧ IsRamseyFor G G F :=
  Nat.sInf_mem (sizeRamsey_set_nonempty G)

theorem sizeRamsey_gt_iff {n : ℕ} (G : SimpleGraph (Fin n)) (B : ℝ) :
    B < (sizeRamsey G G : ℝ) ↔
      ∀ (N : ℕ) (F : SimpleGraph (Fin N)), (F.edgeSet.ncard : ℝ) ≤ B →
        ∃ R : SimpleGraph (Fin N), R ≤ F ∧ ¬G.IsContained R ∧ ¬G.IsContained (F \ R) := by
  constructor
  · intro hB N F hF
    have hlt : F.edgeSet.ncard < sizeRamsey G G := by
      have : (F.edgeSet.ncard : ℝ) < (sizeRamsey G G : ℝ) := lt_of_le_of_lt hF hB
      exact_mod_cast this
    have hnot : ¬IsRamseyFor G G F := fun hR =>
      not_le_of_gt hlt (sizeRamsey_le_of_isRamseyFor hR)
    unfold IsRamseyFor at hnot
    simp only [not_forall, not_or] at hnot
    rcases hnot with ⟨R, hRF, h1, h2⟩
    exact ⟨R, hRF, h1, h2⟩
  · intro hall
    by_contra hle
    have hle' : (sizeRamsey G G : ℝ) ≤ B := le_of_not_gt hle
    rcases exists_min_sizeRamsey_host G with ⟨N, F, hcard, hram⟩
    have hF : (F.edgeSet.ncard : ℝ) ≤ B := by
      rw [hcard]
      exact hle'
    rcases hall N F hF with ⟨R, hRF, h1, h2⟩
    rcases hram R hRF with hc | hc
    · exact h1 hc
    · exact h2 hc

theorem sizeRamsey_mono_isContained {n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)}
    {G₂ : SimpleGraph (Fin n₂)} (h : G₁.IsContained G₂) :
    sizeRamsey G₁ G₁ ≤ sizeRamsey G₂ G₂ := by
  rcases exists_min_sizeRamsey_host G₂ with ⟨N, F, hcard, hram⟩
  rw [← hcard]
  refine sizeRamsey_le_of_isRamseyFor fun R hRF => ?_
  rcases hram R hRF with hc | hc
  · exact Or.inl (isContained_trans h hc)
  · exact Or.inr (isContained_trans h hc)

theorem sizeRamsey_mono_le {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ ≤ G₂) :
    sizeRamsey G₁ G₁ ≤ sizeRamsey G₂ G₂ :=
  sizeRamsey_mono_isContained (isContained_of_le h)

theorem edgeCount_le_sizeRamsey {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard ≤ sizeRamsey G G := by
  rcases exists_min_sizeRamsey_host G with ⟨N, F, hcard, hram⟩
  rw [← hcard]
  have hGF : G.IsContained F := by
    rcases hram F le_rfl with hc | hc
    · exact hc
    · exact isContained_trans hc (isContained_of_le sdiff_le)
  exact edgeSet_ncard_le_of_isContained hGF

/-! ## 2. Degree, edge count, induced subgraphs, and peeling -/

lemma two_mul_edgeSet_ncard_eq_sum_degree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = ∑ v : Fin n, G.degree v := by
  have h : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [h, SimpleGraph.sum_degrees_eq_twice_card_edges]

lemma minDeg_mul_card_le_two_mul_edges {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {d : ℕ} (h : ∀ v, d ≤ G.degree v) :
    d * n ≤ 2 * G.edgeSet.ncard := by
  rw [two_mul_edgeSet_ncard_eq_sum_degree]
  calc d * n = ∑ _v : Fin n, d := by simp [mul_comm]
    _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum fun v _ => h v

/-- The induced subgraph of `G` on `S : Finset (Fin n)`, re-indexed by `Fin S.card`
via the canonical order embedding `S.orderEmbOfFin rfl`. -/
def inducedFin {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Fin S.card) :=
  G.comap (S.orderEmbOfFin rfl)

instance instDecidableRelInducedFinAdj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    DecidableRel (inducedFin G S).Adj :=
  fun i j => inferInstanceAs (Decidable (G.Adj (S.orderEmbOfFin rfl i) (S.orderEmbOfFin rfl j)))

lemma inducedFin_adj {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (i j : Fin S.card) :
    (inducedFin G S).Adj i j ↔ G.Adj (S.orderEmbOfFin rfl i) (S.orderEmbOfFin rfl j) :=
  Iff.rfl

lemma inducedFin_isContained {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (inducedFin G S).IsContained G :=
  ⟨⟨⟨S.orderEmbOfFin rfl, fun h => h⟩, (S.orderEmbOfFin rfl).injective⟩⟩

lemma inducedFin_degree_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (i : Fin S.card) :
    (inducedFin G S).degree i = (S.filter (G.Adj (S.orderEmbOfFin rfl i))).card := by
  rw [SimpleGraph.degree]
  refine Finset.card_bij (fun j _ => S.orderEmbOfFin rfl j) ?_ ?_ ?_
  · intro j hj
    rw [SimpleGraph.mem_neighborFinset] at hj
    exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S rfl j, hj⟩
  · intro j₁ _ j₂ _ h
    exact (S.orderEmbOfFin rfl).injective h
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvS, hadj⟩
    have hmem : v ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hvS
    rcases hmem with ⟨j, rfl⟩
    exact ⟨j, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩

lemma two_mul_inducedFin_edgeSet_ncard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    2 * (inducedFin G S).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  rw [two_mul_edgeSet_ncard_eq_sum_degree]
  refine Finset.sum_bij (fun i _ => S.orderEmbOfFin rfl i) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.orderEmbOfFin_mem S rfl i
  · intro i₁ _ i₂ _ h
    exact (S.orderEmbOfFin rfl).injective h
  · intro v hv
    have hmem : v ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hv
    rcases hmem with ⟨i, rfl⟩
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro i _
    exact inducedFin_degree_eq G S i

lemma inducedFin_edgeSet_ncard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    (inducedFin G S).edgeSet.ncard =
      (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)).card := by
  have hnc : (inducedFin G S).edgeSet.ncard = (inducedFin G S).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hnc]
  let f : Fin S.card → Fin n := S.orderEmbOfFin rfl
  refine Finset.card_bij (fun e _ => Sym2.map f e) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ i j =>
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he, ?_⟩
      intro v hv
      rw [Sym2.map_mk, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact Finset.orderEmbOfFin_mem S rfl i
      · exact Finset.orderEmbOfFin_mem S rfl j
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective (S.orderEmbOfFin rfl).injective h
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, hall⟩
    rw [SimpleGraph.mem_edgeFinset] at heG
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ∈ Set.range f := by
        rw [Finset.range_orderEmbOfFin]
        exact hall u (Sym2.mem_mk_left u v)
      have hv : v ∈ Set.range f := by
        rw [Finset.range_orderEmbOfFin]
        exact hall v (Sym2.mem_mk_right u v)
      rcases hu with ⟨i, rfl⟩
      rcases hv with ⟨j, rfl⟩
      refine ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr heG, rfl⟩

lemma inducedFin_univ_edgeSet_ncard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (inducedFin G Finset.univ).edgeSet.ncard = G.edgeSet.ncard := by
  rw [inducedFin_edgeSet_ncard]
  have hfilt : G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ (Finset.univ : Finset (Fin n))) =
      G.edgeFinset := by
    ext e
    simp
  rw [hfilt, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

lemma inducedFin_edgeSet_ncard_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    (inducedFin G S).edgeSet.ncard ≤ G.edgeSet.ncard :=
  edgeSet_ncard_le_of_isContained (inducedFin_isContained G S)

lemma inducedFin_erase_edgeSet_ncard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) :
    (inducedFin G S).edgeSet.ncard =
      (inducedFin G (S.erase v)).edgeSet.ncard + (S.filter (G.Adj v)).card := by
  have h1 := two_mul_inducedFin_edgeSet_ncard G S
  have h2 := two_mul_inducedFin_edgeSet_ncard G (S.erase v)
  have hsplit :
      ∑ u ∈ S, (S.filter (G.Adj u)).card =
        (S.filter (G.Adj v)).card + ∑ u ∈ S.erase v, (S.filter (G.Adj u)).card :=
    (Finset.add_sum_erase S (fun u => (S.filter (G.Adj u)).card) hv).symm
  have hterm : ∀ u ∈ S.erase v,
      (S.filter (G.Adj u)).card =
        ((S.erase v).filter (G.Adj u)).card + if G.Adj u v then 1 else 0 := by
    intro u _
    have hsub : S.filter (G.Adj u) =
        if G.Adj u v then insert v ((S.erase v).filter (G.Adj u))
        else (S.erase v).filter (G.Adj u) := by
      split_ifs with hadj
      · ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hxS, hux⟩
          by_cases hxv : x = v
          · exact Or.inl hxv
          · exact Or.inr ⟨⟨hxv, hxS⟩, hux⟩
        · rintro (rfl | ⟨⟨_, hxS⟩, hux⟩)
          · exact ⟨hv, hadj⟩
          · exact ⟨hxS, hux⟩
      · ext x
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hxS, hux⟩
          refine ⟨⟨?_, hxS⟩, hux⟩
          rintro rfl
          exact hadj hux
        · rintro ⟨⟨_, hxS⟩, hux⟩
          exact ⟨hxS, hux⟩
    rw [hsub]
    split_ifs with hadj
    · rw [Finset.card_insert_of_notMem]
      simp
    · simp
  have hsum :
      ∑ u ∈ S.erase v, (S.filter (G.Adj u)).card =
        ∑ u ∈ S.erase v, ((S.erase v).filter (G.Adj u)).card +
          ((S.erase v).filter (fun u => G.Adj u v)).card := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp [Finset.sum_boole]
  have hsym : ((S.erase v).filter (fun u => G.Adj u v)).card = (S.filter (G.Adj v)).card := by
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, huS⟩, huv⟩
      exact ⟨huS, huv.symm⟩
    · rintro ⟨huS, hvu⟩
      exact ⟨⟨(G.ne_of_adj hvu).symm, huS⟩, hvu.symm⟩
  omega

/-- Weighted peeling (sharp `ℕ` version): iteratively removing vertices `v` with current
degree `< w v` deletes at most `w v - 1` edges per removed vertex. -/
theorem exists_weighted_peeled_core_nat {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S₀ : Finset (Fin n)) (w : Fin n → ℕ) :
    ∃ S ⊆ S₀,
      (∀ v ∈ S, w v ≤ (S.filter (G.Adj v)).card) ∧
      (inducedFin G S₀).edgeSet.ncard ≤
        (inducedFin G S).edgeSet.ncard + ∑ v ∈ S₀ \ S, (w v - 1) := by
  suffices h : ∀ k (T : Finset (Fin n)), T.card = k →
      ∃ S ⊆ T,
        (∀ v ∈ S, w v ≤ (S.filter (G.Adj v)).card) ∧
        (inducedFin G T).edgeSet.ncard ≤
          (inducedFin G S).edgeSet.ncard + ∑ v ∈ T \ S, (w v - 1) from
    h S₀.card S₀ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T hk
    by_cases hgood : ∀ v ∈ T, w v ≤ (T.filter (G.Adj v)).card
    · refine ⟨T, Finset.Subset.rfl, hgood, ?_⟩
      simp
    · push Not at hgood
      rcases hgood with ⟨v, hvT, hlt⟩
      have hcard_lt : (T.erase v).card < k := by
        rw [← hk]
        exact Finset.card_erase_lt_of_mem hvT
      rcases ih (T.erase v).card hcard_lt (T.erase v) rfl with ⟨S, hSsub, hSdeg, hSedge⟩
      have hST : S ⊆ T := hSsub.trans (Finset.erase_subset v T)
      have hv_notS : v ∉ S := fun hvS => (Finset.mem_erase.mp (hSsub hvS)).1 rfl
      have hsdiff : T \ S = insert v ((T.erase v) \ S) := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨huT, huS⟩
          by_cases huv : u = v
          · exact Or.inl huv
          · exact Or.inr ⟨⟨huv, huT⟩, huS⟩
        · rintro (rfl | ⟨⟨_, huT⟩, huS⟩)
          · exact ⟨hvT, hv_notS⟩
          · exact ⟨huT, huS⟩
      have hv_notmem : v ∉ (T.erase v) \ S := by simp
      have hsum_eq :
          ∑ u ∈ T \ S, (w u - 1) =
            (w v - 1) + ∑ u ∈ (T.erase v) \ S, (w u - 1) := by
        rw [hsdiff, Finset.sum_insert hv_notmem]
      have herase := inducedFin_erase_edgeSet_ncard G hvT
      refine ⟨S, hST, hSdeg, ?_⟩
      omega

/-- Weighted peeling (`ℤ` version): iteratively removing vertices with degree `< w v`. -/
theorem exists_weighted_peeled_core {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S₀ : Finset (Fin n)) (w : Fin n → ℕ) :
    ∃ S ⊆ S₀,
      (∀ v ∈ S, w v ≤ (S.filter (G.Adj v)).card) ∧
      ((inducedFin G S₀).edgeSet.ncard : ℤ) - ∑ v ∈ S₀ \ S, (w v : ℤ) ≤
        ((inducedFin G S).edgeSet.ncard : ℤ) := by
  rcases exists_weighted_peeled_core_nat G S₀ w with ⟨S, hsub, hdeg, hnat⟩
  refine ⟨S, hsub, hdeg, ?_⟩
  have hle : ∑ v ∈ S₀ \ S, (w v - 1) ≤ ∑ v ∈ S₀ \ S, w v :=
    Finset.sum_le_sum fun v _ => Nat.sub_le (w v) 1
  have hnat' : (inducedFin G S₀).edgeSet.ncard ≤
      (inducedFin G S).edgeSet.ncard + ∑ v ∈ S₀ \ S, w v := le_trans hnat (by omega)
  have hz : ((inducedFin G S₀).edgeSet.ncard : ℤ) ≤
      ((inducedFin G S).edgeSet.ncard : ℤ) + ((∑ v ∈ S₀ \ S, w v : ℕ) : ℤ) := by
    exact_mod_cast hnat'
  rw [Nat.cast_sum] at hz
  linarith

/-- Uniform peeling / `t`-core lemma. -/
theorem exists_peeled_core {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) :
    ∃ S : Finset (Fin n),
      (∀ v ∈ S, t ≤ (S.filter (G.Adj v)).card) ∧
      (G.edgeSet.ncard : ℤ) - (t : ℤ) * (n - S.card : ℤ) ≤
        ((inducedFin G S).edgeSet.ncard : ℤ) := by
  rcases exists_weighted_peeled_core G Finset.univ (fun _ => t) with ⟨S, _, hdeg, hedge⟩
  refine ⟨S, hdeg, ?_⟩
  rw [inducedFin_univ_edgeSet_ncard] at hedge
  have hcard : (Finset.univ \ S).card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hS_le : S.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hsum : ∑ _v ∈ Finset.univ \ S, (t : ℤ) = (t : ℤ) * (n - S.card : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
    congr 1
    exact Nat.cast_sub hS_le
  rw [hsum] at hedge
  exact hedge

/-- Non-empty `t`-core when `t > 0`, `n > 0`, and `t * n ≤ e(G)`. -/
theorem exists_peeled_core_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {t : ℕ} (ht : 0 < t) (hn : 0 < n) (he : t * n ≤ G.edgeSet.ncard) :
    ∃ S : Finset (Fin n),
      S.Nonempty ∧
      0 < (inducedFin G S).edgeSet.ncard ∧
      (∀ v ∈ S, t ≤ (S.filter (G.Adj v)).card) ∧
      (G.edgeSet.ncard : ℤ) - (t : ℤ) * (n - S.card : ℤ) ≤
        ((inducedFin G S).edgeSet.ncard : ℤ) := by
  rcases exists_weighted_peeled_core_nat G Finset.univ (fun _ => t) with ⟨S, _, hdeg, hnat⟩
  rw [inducedFin_univ_edgeSet_ncard] at hnat
  have hcard : (Finset.univ \ S).card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hS_le : S.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  rw [Finset.sum_const, smul_eq_mul, hcard] at hnat
  have hpos_e : 0 < (inducedFin G S).edgeSet.ncard := by
    have h1 : (n - S.card) * (t - 1) ≤ n * (t - 1) := Nat.mul_le_mul_right _ (Nat.sub_le n _)
    have h2 : n * (t - 1) < n * t := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt ht Nat.one_pos) hn
    have h3 : n * t = t * n := mul_comm n t
    omega
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have h0 : 2 * (inducedFin G ∅).edgeSet.ncard = 0 := by
      rw [two_mul_inducedFin_edgeSet_ncard]
      simp
    omega
  have hz : (G.edgeSet.ncard : ℤ) - (t : ℤ) * (n - S.card : ℤ) ≤
      ((inducedFin G S).edgeSet.ncard : ℤ) := by
    have hle : (n - S.card) * (t - 1) ≤ (n - S.card) * t :=
      Nat.mul_le_mul_left _ (Nat.sub_le t 1)
    have hnat' : G.edgeSet.ncard ≤ (inducedFin G S).edgeSet.ncard + t * (n - S.card) := by
      have : (n - S.card) * t = t * (n - S.card) := mul_comm _ _
      omega
    have hz' : (G.edgeSet.ncard : ℤ) ≤
        ((inducedFin G S).edgeSet.ncard : ℤ) + (t : ℤ) * ((n - S.card : ℕ) : ℤ) := by
      exact_mod_cast hnat'
    rw [Nat.cast_sub hS_le] at hz'
    linarith
  exact ⟨S, hne, hpos_e, hdeg, hz⟩

/-- Non-empty `t`-core when `t * n < e(G)` (no positivity assumptions on `t` or `n` needed). -/
theorem exists_peeled_core_of_strict {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {t : ℕ} (he : t * n < G.edgeSet.ncard) :
    ∃ S : Finset (Fin n),
      S.Nonempty ∧
      0 < (inducedFin G S).edgeSet.ncard ∧
      (∀ v ∈ S, t ≤ (S.filter (G.Adj v)).card) ∧
      (G.edgeSet.ncard : ℤ) - (t : ℤ) * (n - S.card : ℤ) ≤
        ((inducedFin G S).edgeSet.ncard : ℤ) := by
  rcases exists_peeled_core G t with ⟨S, hdeg, hedge⟩
  have hS_le : S.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hpos_e : 0 < (inducedFin G S).edgeSet.ncard := by
    have h1 : (t : ℤ) * (n - S.card : ℤ) ≤ (t : ℤ) * (n : ℤ) := by nlinarith
    have h2 : (t : ℤ) * (n : ℤ) < (G.edgeSet.ncard : ℤ) := by exact_mod_cast he
    have h3 : (0 : ℤ) < ((inducedFin G S).edgeSet.ncard : ℤ) := by linarith
    exact_mod_cast h3
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have h0 : 2 * (inducedFin G ∅).edgeSet.ncard = 0 := by
      rw [two_mul_inducedFin_edgeSet_ncard]
      simp
    omega
  exact ⟨S, hne, hpos_e, hdeg, hedge⟩

/-! ## 3. Spanning-tree walk and embedding counts -/

private lemma exists_crossing_edge_walk {α : Type*} {F : SimpleGraph α} {U : Set α}
    {a b : α} (p : F.Walk a b) (ha : a ∈ U) (hb : b ∉ U) :
    ∃ u ∈ U, ∃ z ∉ U, F.Adj u z := by
  induction p with
  | nil => exact absurd ha hb
  | @cons a c b hac p' ih =>
    by_cases hc : c ∈ U
    · exact ih hc hb
    · exact ⟨a, ha, c, hc, hac⟩

private lemma exists_crossing_edge {k : ℕ} {F : SimpleGraph (Fin k)} (hconn : F.Connected)
    (U : Finset (Fin k)) {a b : Fin k} (ha : a ∈ U) (hb : b ∉ U) :
    ∃ u ∈ U, ∃ z ∉ U, F.Adj u z := by
  rcases hconn a b with ⟨p⟩
  exact exists_crossing_edge_walk (U := (U : Set (Fin k))) p ha hb

private lemma exists_connected_ordering_ext {k : ℕ} {F : SimpleGraph (Fin k)}
    (hconn : F.Connected) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (L₀ : Fin m₀ ↪ Fin k) :
    ∀ d, m₀ + d ≤ k →
      ∃ L : Fin (m₀ + d) ↪ Fin k,
        (∀ i : Fin m₀, L ⟨i.1, by omega⟩ = L₀ i) ∧
        (∀ i : Fin (m₀ + d), m₀ ≤ i.1 → ∃ j : Fin (m₀ + d), j.1 < i.1 ∧ F.Adj (L j) (L i)) := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨L₀, fun _ => rfl, fun i hi => by omega⟩
  | succ d ih =>
    intro hd
    rcases ih (by omega) with ⟨L, hLext, hLadj⟩
    let U : Finset (Fin k) := Finset.univ.image L
    have hUcard : U.card = m₀ + d := by
      rw [Finset.card_image_of_injective _ L.injective, Finset.card_univ, Fintype.card_fin]
    have hex_out : ∃ y : Fin k, y ∉ U := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin k)) ⊆ U := fun y _ => hall y
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin, hUcard] at hle
      omega
    rcases hex_out with ⟨y, hy⟩
    have h0in : L ⟨0, by omega⟩ ∈ U :=
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    rcases exists_crossing_edge hconn U h0in hy with ⟨u, huU, z, hzU, huz⟩
    rcases Finset.mem_image.mp huU with ⟨j₀, _, rfl⟩
    let f : Fin (m₀ + d + 1) → Fin k := fun i =>
      if h : i.1 < m₀ + d then L ⟨i.1, h⟩ else z
    have hf_inj : Function.Injective f := by
      intro x₁ x₂ hx
      by_cases h₁ : x₁.1 < m₀ + d <;> by_cases h₂ : x₂.1 < m₀ + d
      · simp only [f, dite_eq_left h₁, dite_eq_left h₂] at hx
        exact Fin.ext (by simpa using congrArg Fin.val (L.injective hx))
      · simp only [f, dite_eq_left h₁, dite_eq_right h₂] at hx
        exact absurd (hx ▸ Finset.mem_image.mpr ⟨⟨x₁.1, h₁⟩, Finset.mem_univ _, rfl⟩) hzU
      · simp only [f, dite_eq_right h₁, dite_eq_left h₂] at hx
        exact absurd (hx.symm ▸ Finset.mem_image.mpr ⟨⟨x₂.1, h₂⟩, Finset.mem_univ _, rfl⟩) hzU
      · exact Fin.ext (by omega)
    refine ⟨⟨f, hf_inj⟩, ?_, ?_⟩
    · intro i
      change f ⟨i.1, by omega⟩ = L₀ i
      simp only [f, dite_eq_left (show i.1 < m₀ + d by omega)]
      exact hLext i
    · intro i hi
      by_cases hilt : i.1 < m₀ + d
      · rcases hLadj ⟨i.1, hilt⟩ hi with ⟨j, hjlt, hjadj⟩
        refine ⟨⟨j.1, by omega⟩, hjlt, ?_⟩
        change F.Adj (f ⟨j.1, by omega⟩) (f i)
        simp only [f, dite_eq_left j.2, dite_eq_left hilt]
        exact hjadj
      · have hj₀_lt : j₀.1 < m₀ + d := j₀.2
        refine ⟨⟨j₀.1, by omega⟩, by show j₀.1 < i.1; omega, ?_⟩
        change F.Adj (f ⟨j₀.1, by omega⟩) (f i)
        simp only [f, dite_eq_left hj₀_lt, dite_eq_right hilt]
        exact huz

private lemma card_partial_homs_le {k N D : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (hD : ∀ w, H.degree w ≤ D)
    {m₀ : ℕ} (g₀ : Fin m₀ → Fin N) :
    ∀ d (L : Fin (m₀ + d) ↪ Fin k),
      (∀ i : Fin (m₀ + d), m₀ ≤ i.1 →
        ∃ j : Fin (m₀ + d), j.1 < i.1 ∧ F.Adj (L j) (L i)) →
      ((Finset.univ : Finset (Fin (m₀ + d) → Fin N)).filter
        (fun f : Fin (m₀ + d) → Fin N =>
          (∀ i : Fin m₀, f ⟨i.1, by omega⟩ = g₀ i) ∧
          (∀ i j : Fin (m₀ + d), F.Adj (L i) (L j) → H.Adj (f i) (f j)))).card ≤ D ^ d := by
  intro d
  induction d with
  | zero =>
    intro L _
    have hsub : ((Finset.univ : Finset (Fin (m₀ + 0) → Fin N)).filter
        (fun f : Fin (m₀ + 0) → Fin N =>
          (∀ i : Fin m₀, f ⟨i.1, by omega⟩ = g₀ i) ∧
          (∀ i j : Fin (m₀ + 0), F.Adj (L i) (L j) → H.Adj (f i) (f j)))) ⊆ {g₀} := by
      intro f hf
      rw [Finset.mem_singleton]
      have hfix := (Finset.mem_filter.mp hf).2.1
      funext i
      exact hfix i
    calc _ ≤ ({g₀} : Finset (Fin (m₀ + 0) → Fin N)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton g₀
      _ = D ^ 0 := (pow_zero D).symm
  | succ d ih =>
    intro L hLadj
    let L' : Fin (m₀ + d) ↪ Fin k := (Fin.castSuccEmb).trans L
    have hL'adj : ∀ i : Fin (m₀ + d), m₀ ≤ i.1 →
        ∃ j : Fin (m₀ + d), j.1 < i.1 ∧ F.Adj (L' j) (L' i) := by
      intro i hi
      rcases hLadj i.castSucc hi with ⟨j, hjlt, hjadj⟩
      exact ⟨⟨j.1, by omega⟩, hjlt, hjadj⟩
    let Sprev : Finset (Fin (m₀ + d) → Fin N) :=
      Finset.univ.filter (fun f : Fin (m₀ + d) → Fin N =>
        (∀ i : Fin m₀, f ⟨i.1, by omega⟩ = g₀ i) ∧
        (∀ i j : Fin (m₀ + d), F.Adj (L' i) (L' j) → H.Adj (f i) (f j)))
    let Scurr : Finset (Fin (m₀ + d + 1) → Fin N) :=
      Finset.univ.filter (fun f : Fin (m₀ + d + 1) → Fin N =>
        (∀ i : Fin m₀, f ⟨i.1, by omega⟩ = g₀ i) ∧
        (∀ i j : Fin (m₀ + d + 1), F.Adj (L i) (L j) → H.Adj (f i) (f j)))
    rcases hLadj (Fin.last (m₀ + d)) (by simp) with ⟨j, hjlt, hjadj⟩
    let j' : Fin (m₀ + d) := ⟨j.1, by simpa using hjlt⟩
    let target : Finset (Σ _ : Fin (m₀ + d) → Fin N, Fin N) :=
      Sprev.sigma (fun g => H.neighborFinset (g j'))
    have hle_sig : Scurr.card ≤ target.card := by
      refine Finset.card_le_card_of_injOn
        (fun f => ⟨fun i => f i.castSucc, f (Fin.last (m₀ + d))⟩) ?_ ?_
      · intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨hfix, hhom⟩
        refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hfix i, ?_⟩
          intro i₁ i₂ hadj
          exact hhom i₁.castSucc i₂.castSucc hadj
        · rw [SimpleGraph.mem_neighborFinset]
          dsimp only
          have hjeq : j'.castSucc = j := Fin.ext rfl
          rw [hjeq]
          exact hhom j (Fin.last (m₀ + d)) hjadj
      · intro f₁ _ f₂ _ heq
        have h1 : (fun i : Fin (m₀ + d) => f₁ i.castSucc) = (fun i => f₂ i.castSucc) :=
          congrArg Sigma.fst heq
        have h2 : f₁ (Fin.last (m₀ + d)) = f₂ (Fin.last (m₀ + d)) := by
          have := Sigma.mk.inj_iff.mp heq
          exact eq_of_heq this.2
        funext i
        refine Fin.lastCases h2 (fun i' => congrFun h1 i') i
    have htarget : target.card ≤ Sprev.card * D := by
      rw [Finset.card_sigma]
      calc ∑ g ∈ Sprev, (H.neighborFinset (g j')).card
          = ∑ g ∈ Sprev, H.degree (g j') := rfl
        _ ≤ ∑ _g ∈ Sprev, D := Finset.sum_le_sum fun g _ => hD (g j')
        _ = Sprev.card * D := by simp
    calc Scurr.card ≤ target.card := hle_sig
      _ ≤ Sprev.card * D := htarget
      _ ≤ D ^ d * D := Nat.mul_le_mul_right D (ih L' hL'adj)
      _ = D ^ (d + 1) := (pow_succ D d).symm

/-- Number of copies of a connected graph `F` in `H` mapping a fixed vertex `v₀` to `w₀`
is at most `D ^ (k - 1)` when `H` has maximum degree at most `D`. -/
theorem card_copy_fixing_vertex_le {k N : ℕ} (F : SimpleGraph (Fin k))
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (hconn : F.Connected)
    (D : ℕ) (hD : ∀ w, H.degree w ≤ D) (v₀ : Fin k) (w₀ : Fin N) :
    Nat.card { φ : F.Copy H // φ v₀ = w₀ } ≤ D ^ (k - 1) := by
  classical
  have hk : 1 ≤ k := Nat.succ_le_of_lt v₀.pos
  let L₀ : Fin 1 ↪ Fin k := ⟨fun _ => v₀, fun a b _ => Subsingleton.elim a b⟩
  rcases exists_connected_ordering_ext hconn le_rfl L₀ (k - 1) (by omega) with ⟨L, hLext, hLadj⟩
  have hsum : 1 + (k - 1) = k := by omega
  let e : Fin (1 + (k - 1)) ≃ Fin k := finCongr hsum
  let L' : Fin k ↪ Fin k := e.symm.toEmbedding.trans L
  have hL'_bij : Function.Bijective L' := Finite.injective_iff_bijective.mp L'.injective
  let S : Finset (Fin (1 + (k - 1)) → Fin N) :=
    Finset.univ.filter (fun f : Fin (1 + (k - 1)) → Fin N =>
      (∀ i : Fin 1, f ⟨i.1, by omega⟩ = w₀) ∧
      (∀ i j : Fin (1 + (k - 1)), F.Adj (L i) (L j) → H.Adj (f i) (f j)))
  have hScard : S.card ≤ D ^ (k - 1) :=
    card_partial_homs_le F H hD (fun _ => w₀) (k - 1) L hLadj
  have hinj : Function.Injective (fun φ : { φ : F.Copy H // φ v₀ = w₀ } =>
      (⟨fun i => φ.1 (L i), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i
          dsimp only
          have h0 : L ⟨i.1, by omega⟩ = v₀ := hLext i
          rw [h0]
          exact φ.2
        · intro i j hadj
          exact φ.1.toHom.map_rel hadj⟩ : S)) := by
    intro φ₁ φ₂ heq
    have hfun : (fun i => φ₁.1 (L i)) = (fun i => φ₂.1 (L i)) := congrArg Subtype.val heq
    apply Subtype.ext
    apply SimpleGraph.Copy.ext
    intro x
    rcases hL'_bij.2 x with ⟨y, rfl⟩
    exact congrFun hfun (e.symm y)
  calc Nat.card { φ : F.Copy H // φ v₀ = w₀ }
      ≤ Nat.card S := Nat.card_le_card_of_injective _ hinj
    _ = S.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe S)
    _ ≤ D ^ (k - 1) := hScard

/-- Number of copies of a connected graph `F` in `H` mapping a fixed ordered edge `(u₀, v₀)`
to `(x₀, y₀)` is at most `D ^ (k - 2)` when `H` has maximum degree at most `D`. -/
theorem card_copy_fixing_edge_le {k N : ℕ} (F : SimpleGraph (Fin k))
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (hconn : F.Connected)
    (D : ℕ) (hD : ∀ w, H.degree w ≤ D) (u₀ v₀ : Fin k) (huv : F.Adj u₀ v₀)
    (x₀ y₀ : Fin N) :
    Nat.card { φ : F.Copy H // φ u₀ = x₀ ∧ φ v₀ = y₀ } ≤ D ^ (k - 2) := by
  classical
  have hne : u₀ ≠ v₀ := F.ne_of_adj huv
  have hk : 2 ≤ k := by
    by_contra hlt
    have : Subsingleton (Fin k) := ⟨fun a b => Fin.ext (by omega)⟩
    exact hne (Subsingleton.elim u₀ v₀)
  let f₀ : Fin 2 → Fin k := fun i => if i.1 = 0 then u₀ else v₀
  have hf₀_inj : Function.Injective f₀ := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl
  let L₀ : Fin 2 ↪ Fin k := ⟨f₀, hf₀_inj⟩
  let g₀ : Fin 2 → Fin N := fun i => if i.1 = 0 then x₀ else y₀
  rcases exists_connected_ordering_ext hconn (by omega) L₀ (k - 2) (by omega) with
    ⟨L, hLext, hLadj⟩
  have hsum : 2 + (k - 2) = k := by omega
  let e : Fin (2 + (k - 2)) ≃ Fin k := finCongr hsum
  let L' : Fin k ↪ Fin k := e.symm.toEmbedding.trans L
  have hL'_bij : Function.Bijective L' := Finite.injective_iff_bijective.mp L'.injective
  let S : Finset (Fin (2 + (k - 2)) → Fin N) :=
    Finset.univ.filter (fun f : Fin (2 + (k - 2)) → Fin N =>
      (∀ i : Fin 2, f ⟨i.1, by omega⟩ = g₀ i) ∧
      (∀ i j : Fin (2 + (k - 2)), F.Adj (L i) (L j) → H.Adj (f i) (f j)))
  have hScard : S.card ≤ D ^ (k - 2) :=
    card_partial_homs_le F H hD g₀ (k - 2) L hLadj
  have hinj : Function.Injective (fun φ : { φ : F.Copy H // φ u₀ = x₀ ∧ φ v₀ = y₀ } =>
      (⟨fun i => φ.1 (L i), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i
          dsimp only
          rw [hLext i]
          fin_cases i
          · exact φ.2.1
          · exact φ.2.2
        · intro i j hadj
          exact φ.1.toHom.map_rel hadj⟩ : S)) := by
    intro φ₁ φ₂ heq
    have hfun : (fun i => φ₁.1 (L i)) = (fun i => φ₂.1 (L i)) := congrArg Subtype.val heq
    apply Subtype.ext
    apply SimpleGraph.Copy.ext
    intro x
    rcases hL'_bij.2 x with ⟨y, rfl⟩
    exact congrFun hfun (e.symm y)
  calc Nat.card { φ : F.Copy H // φ u₀ = x₀ ∧ φ v₀ = y₀ }
      ≤ Nat.card S := Nat.card_le_card_of_injective _ hinj
    _ = S.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe S)
    _ ≤ D ^ (k - 2) := hScard

/-- Number of copies of a connected graph `F` in `H` mapping a fixed unordered edge
`s(u₀, v₀)` to `s(x₀, y₀)` is at most `2 * D ^ (k - 2)`. -/
theorem card_copy_fixing_sym2_edge_le {k N : ℕ} (F : SimpleGraph (Fin k))
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (hconn : F.Connected)
    (D : ℕ) (hD : ∀ w, H.degree w ≤ D) (u₀ v₀ : Fin k) (huv : F.Adj u₀ v₀)
    (x₀ y₀ : Fin N) :
    Nat.card { φ : F.Copy H // s(φ u₀, φ v₀) = s(x₀, y₀) } ≤ 2 * D ^ (k - 2) := by
  have : Finite (F.Copy H) :=
    Finite.of_injective (fun φ : F.Copy H => (φ : Fin k → Fin N))
      (fun _ _ h => SimpleGraph.Copy.ext (congrFun h))
  let A := { φ : F.Copy H // φ u₀ = x₀ ∧ φ v₀ = y₀ }
  let B := { φ : F.Copy H // φ u₀ = y₀ ∧ φ v₀ = x₀ }
  let g : { φ : F.Copy H // s(φ u₀, φ v₀) = s(x₀, y₀) } → A ⊕ B := fun φ =>
    if h : φ.1 u₀ = x₀ ∧ φ.1 v₀ = y₀ then Sum.inl ⟨φ.1, h⟩
    else Sum.inr ⟨φ.1, (Sym2.eq_iff.mp φ.2).resolve_left h⟩
  have hg_inj : Function.Injective g := by
    intro φ₁ φ₂ heq
    dsimp only [g] at heq
    by_cases h₁ : φ₁.1 u₀ = x₀ ∧ φ₁.1 v₀ = y₀ <;> by_cases h₂ : φ₂.1 u₀ = x₀ ∧ φ₂.1 v₀ = y₀
    · rw [dite_eq_left h₁, dite_eq_left h₂] at heq
      exact Subtype.ext (congrArg (fun x : A => x.1) (Sum.inl.inj heq))
    · rw [dite_eq_left h₁, dite_eq_right h₂] at heq
      exact absurd heq (by simp)
    · rw [dite_eq_right h₁, dite_eq_left h₂] at heq
      exact absurd heq (by simp)
    · rw [dite_eq_right h₁, dite_eq_right h₂] at heq
      exact Subtype.ext (congrArg (fun x : B => x.1) (Sum.inr.inj heq))
  have hle : Nat.card { φ : F.Copy H // s(φ u₀, φ v₀) = s(x₀, y₀) } ≤ Nat.card (A ⊕ B) :=
    Nat.card_le_card_of_injective g hg_inj
  have hsum : Nat.card (A ⊕ B) = Nat.card A + Nat.card B := Nat.card_sum
  have hA : Nat.card A ≤ D ^ (k - 2) := card_copy_fixing_edge_le F H hconn D hD u₀ v₀ huv x₀ y₀
  have hB : Nat.card B ≤ D ^ (k - 2) := card_copy_fixing_edge_le F H hconn D hD u₀ v₀ huv y₀ x₀
  omega

/-- Rooted tree structure used to encode spanning trees of connected vertex subsets. -/
private inductive RTree (α : Type*) where
  | node (root : α) (children : List (RTree α))

private def RTree.root {α : Type*} : RTree α → α
  | .node r _ => r

private def RTree.size {α : Type*} : RTree α → ℕ
  | .node _ cs => 1 + (cs.attach.map (fun ⟨c, _⟩ => c.size)).sum

private lemma RTree.size_node {α : Type*} (r : α) (cs : List (RTree α)) :
    (RTree.node r cs).size = 1 + (cs.map RTree.size).sum := by
  simp [RTree.size]

private def RTree.nodes {α : Type*} [DecidableEq α] : RTree α → Finset α
  | .node r cs => insert r (cs.attach.foldr (fun ⟨c, _⟩ acc => c.nodes ∪ acc) ∅)

private lemma RTree.nodes_node {α : Type*} [DecidableEq α] (r : α) (cs : List (RTree α)) :
    (RTree.node r cs).nodes = insert r (cs.foldr (fun c acc => c.nodes ∪ acc) ∅) := by
  simp [RTree.nodes]

private def RTree.IsValid {α : Type*} (H : SimpleGraph α) : RTree α → Prop
  | .node r cs => ∀ c ∈ cs, H.Adj r c.root ∧ c.IsValid H

private lemma RTree.isValid_node {α : Type*} (H : SimpleGraph α) (r : α) (cs : List (RTree α)) :
    (RTree.node r cs).IsValid H ↔ ∀ c ∈ cs, H.Adj r c.root ∧ c.IsValid H := by
  simp [RTree.IsValid]

private def RTree.encodeDirs {α : Type*} : RTree α → List Bool
  | .node _ cs => (cs.attach.map (fun ⟨c, _⟩ => true :: (c.encodeDirs ++ [false]))).flatten

private lemma RTree.encodeDirs_node {α : Type*} (r : α) (cs : List (RTree α)) :
    (RTree.node r cs).encodeDirs =
      (cs.map (fun c => true :: (c.encodeDirs ++ [false]))).flatten := by
  simp [RTree.encodeDirs]

private lemma RTree.encodeDirs_length {α : Type*} (t : RTree α) :
    t.encodeDirs.length = 2 * (t.size - 1) := by
  match t with
  | .node r cs =>
    rw [RTree.encodeDirs_node, RTree.size_node]
    simp only [Nat.add_sub_cancel_left]
    suffices h : ∀ (l : List (RTree α)),
        (∀ c ∈ l, c.encodeDirs.length = 2 * (c.size - 1) ∧ 1 ≤ c.size) →
        (l.map (fun c => true :: (c.encodeDirs ++ [false]))).flatten.length =
          2 * (l.map RTree.size).sum by
      apply h cs
      intro c hc
      refine ⟨RTree.encodeDirs_length c, ?_⟩
      cases c with
      | node _ _ => rw [RTree.size_node]; omega
    intro l
    induction l with
    | nil => intro _; simp
    | cons c cs' ih =>
      intro hall
      rcases hall c List.mem_cons_self with ⟨hlen, hsz⟩
      have hrest := ih (fun x hx => hall x (List.mem_cons_of_mem c hx))
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        List.length_nil, List.sum_cons]
      omega
termination_by t

private def nbrList {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (w : Fin N) :
    List (Fin N) :=
  (H.neighborFinset w).sort (· ≤ ·)

private lemma nbrList_length {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (w : Fin N) :
    (nbrList H w).length = H.degree w :=
  Finset.length_sort _

private lemma mem_nbrList {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {w y : Fin N} : y ∈ nbrList H w ↔ H.Adj w y := by
  rw [nbrList, Finset.mem_sort, SimpleGraph.mem_neighborFinset]

private def nbrIdx {N D : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hDpos : 0 < D) (r y : Fin N) : Fin D :=
  let idx := (nbrList H r).idxOf y
  if h : idx < D then ⟨idx, h⟩ else ⟨0, hDpos⟩

private def RTree.encodeChs {N D : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hDpos : 0 < D) : RTree (Fin N) → List (Fin D)
  | .node r cs =>
    (cs.attach.map (fun ⟨c, _⟩ => nbrIdx H hDpos r c.root :: c.encodeChs H hDpos)).flatten

private lemma RTree.encodeChs_node {N D : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hDpos : 0 < D) (r : Fin N) (cs : List (RTree (Fin N))) :
    (RTree.node r cs).encodeChs H hDpos =
      (cs.map (fun c => nbrIdx H hDpos r c.root :: c.encodeChs H hDpos)).flatten := by
  simp [RTree.encodeChs]

private lemma RTree.encodeChs_length {N D : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hDpos : 0 < D) (t : RTree (Fin N)) :
    (t.encodeChs H hDpos).length = t.size - 1 := by
  match t with
  | .node r cs =>
    rw [RTree.encodeChs_node, RTree.size_node]
    simp only [Nat.add_sub_cancel_left]
    suffices h : ∀ (l : List (RTree (Fin N))),
        (∀ c ∈ l, (c.encodeChs H hDpos).length = c.size - 1 ∧ 1 ≤ c.size) →
        (l.map (fun c => nbrIdx H hDpos r c.root :: c.encodeChs H hDpos)).flatten.length =
          (l.map RTree.size).sum by
      apply h cs
      intro c hc
      refine ⟨RTree.encodeChs_length H hDpos c, ?_⟩
      cases c with
      | node _ _ => rw [RTree.size_node]; omega
    intro l
    induction l with
    | nil => intro _; simp
    | cons c cs' ih =>
      intro hall
      rcases hall c List.mem_cons_self with ⟨hlen, hsz⟩
      have hrest := ih (fun x hx => hall x (List.mem_cons_of_mem c hx))
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        List.sum_cons]
      omega
termination_by t

private def decodeDFS {N D : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] :
    List Bool → List (Fin D) → Fin N → List (Fin N) → Finset (Fin N) → Finset (Fin N)
  | [], _, _, _, vis => vis
  | true :: dirs, ch :: chs, curr, stack, vis =>
    match (nbrList H curr)[ch.1]? with
    | some nxt => decodeDFS H dirs chs nxt (curr :: stack) (insert nxt vis)
    | none => vis
  | true :: _, [], _, _, vis => vis
  | false :: dirs, chs, _, parent :: stack, vis =>
    decodeDFS H dirs chs parent stack vis
  | false :: _, _, _, [], vis => vis

private lemma decodeDFS_encode {N D : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hD : ∀ w, H.degree w ≤ D) (hDpos : 0 < D) (t : RTree (Fin N)) (hval : t.IsValid H) :
    ∀ dirs chs stack vis,
      decodeDFS H (t.encodeDirs ++ dirs) (t.encodeChs H hDpos ++ chs)
        t.root stack (insert t.root vis) =
      decodeDFS H dirs chs t.root stack (t.nodes ∪ vis) := by
  match t with
  | .node r cs =>
    have hval' : ∀ c ∈ cs, H.Adj r c.root ∧ c.IsValid H := (RTree.isValid_node H r cs).mp hval
    rw [RTree.encodeDirs_node, RTree.encodeChs_node, RTree.nodes_node]
    have hcs : ∀ (l : List (RTree (Fin N))),
        (∀ c ∈ l, H.Adj r c.root ∧ c.IsValid H) →
        (∀ c ∈ l, ∀ dirs chs stack vis,
          decodeDFS H (c.encodeDirs ++ dirs) (c.encodeChs H hDpos ++ chs)
            c.root stack (insert c.root vis) =
          decodeDFS H dirs chs c.root stack (c.nodes ∪ vis)) →
        ∀ dirs chs stack vis,
          decodeDFS H ((l.map (fun c => true :: (c.encodeDirs ++ [false]))).flatten ++ dirs)
            ((l.map (fun c => nbrIdx H hDpos r c.root :: c.encodeChs H hDpos)).flatten ++ chs)
            r stack vis =
          decodeDFS H dirs chs r stack
            ((l.foldr (fun c acc => c.nodes ∪ acc) ∅) ∪ vis) := by
      intro l
      induction l with
      | nil =>
        intro _ _ dirs chs stack vis
        simp
      | cons c cs' ih =>
        intro hall hrec dirs chs stack vis
        rcases hall c List.mem_cons_self with ⟨hadj, _⟩
        have hmem : c.root ∈ nbrList H r := (mem_nbrList H).mpr hadj
        have hidx_lt : (nbrList H r).idxOf c.root < (nbrList H r).length :=
          List.idxOf_lt_length_of_mem hmem
        have hidx_ltD : (nbrList H r).idxOf c.root < D :=
          lt_of_lt_of_le hidx_lt (by rw [nbrList_length]; exact hD r)
        have hval_idx : (nbrIdx H hDpos r c.root).1 = (nbrList H r).idxOf c.root := by
          simp [nbrIdx, dite_eq_left hidx_ltD]
        have hget : (nbrList H r)[(nbrIdx H hDpos r c.root).1]? = some c.root := by
          rw [hval_idx, List.getElem?_eq_getElem hidx_lt, List.getElem_idxOf]
        simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append,
          List.foldr_cons]
        rw [decodeDFS]
        simp only [hget]
        rw [hrec c List.mem_cons_self]
        rw [decodeDFS, List.nil_append]
        rw [ih (fun x hx => hall x (List.mem_cons_of_mem c hx))
          (fun x hx => hrec x (List.mem_cons_of_mem c hx))]
        congr 1
        ext x
        simp only [Finset.mem_union]
        tauto
    intro dirs chs stack vis
    change decodeDFS H ((cs.map (fun c => true :: (c.encodeDirs ++ [false]))).flatten ++ dirs)
        ((cs.map (fun c => nbrIdx H hDpos r c.root :: c.encodeChs H hDpos)).flatten ++ chs)
        r stack (insert r vis) =
      decodeDFS H dirs chs r stack (insert r (cs.foldr (fun c acc => c.nodes ∪ acc) ∅) ∪ vis)
    rw [hcs cs hval' (fun c hc => decodeDFS_encode H hD hDpos c (hval' c hc).2)]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
termination_by t

private lemma exists_spanning_rtree {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] :
    ∀ k (U : Finset (Fin N)), U.card = k → ∀ v₀ ∈ U, (inducedFin H U).Connected →
      ∃ t : RTree (Fin N), t.root = v₀ ∧ t.size = U.card ∧ t.nodes = U ∧ t.IsValid H := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U hk v₀ hv₀ hconn
    classical
    let U' : Finset (Fin N) := U.erase v₀
    let H' : SimpleGraph (Fin U'.card) := inducedFin H U'
    let embU' : Fin U'.card ↪o Fin N := U'.orderEmbOfFin rfl
    let embU : Fin U.card ↪o Fin N := U.orderEmbOfFin rfl
    let compSet : H'.ConnectedComponent → Finset (Fin N) := fun c =>
      (Finset.univ.filter (fun i : Fin U'.card => H'.connectedComponentMk i = c)).image embU'
    have hcomp_sub : ∀ c, compSet c ⊆ U' := by
      intro c x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem U' rfl i
    have hcomp_lt : ∀ c, (compSet c).card < k := by
      intro c
      calc (compSet c).card ≤ U'.card := Finset.card_le_card (hcomp_sub c)
        _ < U.card := Finset.card_erase_lt_of_mem hv₀
        _ = k := hk
    have hcomp_conn : ∀ c, (inducedFin H (compSet c)).Connected := by
      intro c
      have hne : (compSet c).Nonempty := by
        rcases c.exists_rep with ⟨i₀, rfl⟩
        exact ⟨embU' i₀, Finset.mem_image.mpr ⟨i₀, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
      have hpos : 0 < (compSet c).card := Finset.card_pos.mpr hne
      have : Nonempty (Fin (compSet c).card) := ⟨⟨0, hpos⟩⟩
      refine SimpleGraph.Connected.mk ?_
      intro a b
      have ha : (compSet c).orderEmbOfFin rfl a ∈ compSet c :=
        Finset.orderEmbOfFin_mem _ rfl a
      have hb : (compSet c).orderEmbOfFin rfl b ∈ compSet c :=
        Finset.orderEmbOfFin_mem _ rfl b
      rcases Finset.mem_image.mp ha with ⟨ia, hia, haeq⟩
      rcases Finset.mem_image.mp hb with ⟨ib, hib, hbeq⟩
      have hreach : H'.Reachable ia ib := by
        have h1 : H'.connectedComponentMk ia = c := (Finset.mem_filter.mp hia).2
        have h2 : H'.connectedComponentMk ib = c := (Finset.mem_filter.mp hib).2
        exact SimpleGraph.ConnectedComponent.exact (h1.trans h2.symm)
      rcases hreach with ⟨p⟩
      suffices hwalk : ∀ {x y : Fin U'.card} (q : H'.Walk x y)
          (hx : embU' x ∈ compSet c),
          ∀ (a' b' : Fin (compSet c).card),
            (compSet c).orderEmbOfFin rfl a' = embU' x →
            (compSet c).orderEmbOfFin rfl b' = embU' y →
            (inducedFin H (compSet c)).Reachable a' b' by
        exact hwalk p (haeq ▸ ha) a b haeq.symm hbeq.symm
      intro x y q
      induction q with
      | nil =>
        intro _ a' b' ha' hb'
        have : a' = b' := ((compSet c).orderEmbOfFin rfl).injective (ha'.trans hb'.symm)
        subst this
        exact SimpleGraph.Reachable.refl a'
      | @cons x z y hxz q' ihq =>
        intro hx a' b' ha' hb'
        have hxc : H'.connectedComponentMk x = c := by
          rcases Finset.mem_image.mp hx with ⟨x', hx', hxx'⟩
          have : x' = x := embU'.injective hxx'
          subst this
          exact (Finset.mem_filter.mp hx').2
        have hzc : H'.connectedComponentMk z = c := by
          rw [← hxc]
          exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hxz).symm
        have hz_mem : embU' z ∈ compSet c :=
          Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzc⟩, rfl⟩
        have hz_range : embU' z ∈ Set.range ((compSet c).orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hz_mem
        rcases hz_range with ⟨z', hz'⟩
        have hadj' : (inducedFin H (compSet c)).Adj a' z' := by
          change H.Adj ((compSet c).orderEmbOfFin rfl a') ((compSet c).orderEmbOfFin rfl z')
          rw [ha', hz']
          exact hxz
        exact (SimpleGraph.Adj.reachable hadj').trans (ihq hz_mem z' b' hz' hb')
    have hcomp_nbr : ∀ c, ∃ w ∈ compSet c, H.Adj v₀ w := by
      intro c
      rcases c.exists_rep with ⟨i₀, rfl⟩
      let S : Finset (Fin U.card) :=
        Finset.univ.filter (fun j : Fin U.card => embU j ∈ compSet (H'.connectedComponentMk i₀))
      have hi₀_U : embU' i₀ ∈ U :=
        Finset.mem_of_mem_erase (Finset.orderEmbOfFin_mem U' rfl i₀)
      have hi₀_range : embU' i₀ ∈ Set.range embU := by
        rw [Finset.range_orderEmbOfFin]
        exact hi₀_U
      rcases hi₀_range with ⟨j₀, hj₀⟩
      have hv₀_range : v₀ ∈ Set.range embU := by
        rw [Finset.range_orderEmbOfFin]
        exact hv₀
      rcases hv₀_range with ⟨jv, hjv⟩
      have hj₀_S : j₀ ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hj₀]
        exact Finset.mem_image.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      have hjv_notS : jv ∉ S := by
        intro hmem
        have hvU' := hcomp_sub _ (hjv ▸ (Finset.mem_filter.mp hmem).2)
        exact (Finset.mem_erase.mp hvU').1 rfl
      rcases exists_crossing_edge hconn S hj₀_S hjv_notS with ⟨a, haS, b, hbS, hab⟩
      have ha_comp : embU a ∈ compSet (H'.connectedComponentMk i₀) :=
        (Finset.mem_filter.mp haS).2
      have hb_notcomp : embU b ∉ compSet (H'.connectedComponentMk i₀) := by
        intro hc
        exact hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      have hb_eq : embU b = v₀ := by
        by_contra hne
        have hb_U' : embU b ∈ U' :=
          Finset.mem_erase.mpr ⟨hne, Finset.orderEmbOfFin_mem U rfl b⟩
        have hb_range : embU b ∈ Set.range embU' := by
          rw [Finset.range_orderEmbOfFin]
          exact hb_U'
        rcases hb_range with ⟨ib, hib⟩
        rcases Finset.mem_image.mp ha_comp with ⟨ia, hia, haeq⟩
        have hadj' : H'.Adj ia ib := by
          change H.Adj (embU' ia) (embU' ib)
          rw [haeq, hib]
          exact hab
        have hcomp_eq : H'.connectedComponentMk ib = H'.connectedComponentMk i₀ := by
          have h1 := SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj').symm
          exact h1.trans (Finset.mem_filter.mp hia).2
        apply hb_notcomp
        rw [← hib]
        exact Finset.mem_image.mpr ⟨ib, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp_eq⟩, rfl⟩
      exact ⟨embU a, ha_comp, hb_eq ▸ hab.symm⟩
    have htree : ∀ c : H'.ConnectedComponent,
        ∃ t : RTree (Fin N), H.Adj v₀ t.root ∧ t.size = (compSet c).card ∧
          t.nodes = compSet c ∧ t.IsValid H := by
      intro c
      rcases hcomp_nbr c with ⟨w, hw, hadj⟩
      rcases ih (compSet c).card (hcomp_lt c) (compSet c) rfl w hw (hcomp_conn c) with
        ⟨t, hroot, hsz, hnd, hval⟩
      exact ⟨t, hroot ▸ hadj, hsz, hnd, hval⟩
    choose tf htf_adj htf_sz htf_nd htf_val using htree
    let clist : List H'.ConnectedComponent := Finset.univ.toList
    let cs : List (RTree (Fin N)) := clist.map tf
    refine ⟨RTree.node v₀ cs, rfl, ?_, ?_, ?_⟩
    · rw [RTree.size_node]
      have hmap : cs.map RTree.size = clist.map (fun c => (compSet c).card) := by
        simp [cs, List.map_map, Function.comp_def, htf_sz]
      rw [hmap]
      have hsum_list : (clist.map (fun c => (compSet c).card)).sum =
          ∑ c : H'.ConnectedComponent, (compSet c).card := by
        simp [clist]
      rw [hsum_list]
      have hdisj :
          Set.PairwiseDisjoint (↑(Finset.univ : Finset H'.ConnectedComponent) :
            Set H'.ConnectedComponent) compSet := by
        intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨i₁, hi₁, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨i₂, hi₂, heq⟩
        have : i₂ = i₁ := embU'.injective heq
        subst this
        exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
      have hbiUnion : Finset.univ.biUnion compSet = U' := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨c, hc⟩
          exact hcomp_sub c hc
        · intro hx
          have hx_range : x ∈ Set.range embU' := by
            rw [Finset.range_orderEmbOfFin]
            exact hx
          rcases hx_range with ⟨i, rfl⟩
          exact ⟨H'.connectedComponentMk i,
            Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
      have hcard_sum : ∑ c : H'.ConnectedComponent, (compSet c).card = U'.card := by
        rw [← Finset.card_biUnion hdisj, hbiUnion]
      rw [hcard_sum]
      have := Finset.card_erase_add_one hv₀
      dsimp only [U']
      omega
    · rw [RTree.nodes_node]
      have hfold : ∀ (l : List H'.ConnectedComponent),
          (l.map tf).foldr (fun c acc => c.nodes ∪ acc) ∅ =
            l.toFinset.biUnion compSet := by
        intro l
        induction l with
        | nil => simp
        | cons c l' ihl =>
          simp only [List.map_cons, List.foldr_cons, List.toFinset_cons, Finset.biUnion_insert,
            ihl, htf_nd]
      rw [hfold clist]
      have htoF : clist.toFinset = Finset.univ := by
        ext c
        simp [clist]
      rw [htoF]
      ext x
      simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨c, hc⟩)
        · exact hv₀
        · exact Finset.mem_of_mem_erase (hcomp_sub c hc)
      · intro hxU
        by_cases hxv : x = v₀
        · exact Or.inl hxv
        · right
          have hxU' : x ∈ U' := Finset.mem_erase.mpr ⟨hxv, hxU⟩
          have hx_range : x ∈ Set.range embU' := by
            rw [Finset.range_orderEmbOfFin]
            exact hxU'
          rcases hx_range with ⟨i, rfl⟩
          exact ⟨H'.connectedComponentMk i,
            Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
    · rw [RTree.isValid_node]
      intro c hc
      rcases List.mem_map.mp hc with ⟨comp, _, rfl⟩
      exact ⟨htf_adj comp, htf_val comp⟩

/-- Number of connected vertex subsets `U` of size `u ≥ 1` containing `v₀` in a graph `H`
of maximum degree at most `D` is at most `(4 * D) ^ (u - 1)`. -/
theorem card_connected_finsets_containing_le {N : ℕ} (H : SimpleGraph (Fin N))
    [DecidableRel H.Adj] (D : ℕ) (hD : ∀ w, H.degree w ≤ D) (v₀ : Fin N)
    (u : ℕ) (hu : 1 ≤ u) :
    ((Finset.univ : Finset (Finset (Fin N))).filter
      (fun U => U.card = u ∧ v₀ ∈ U ∧ (inducedFin H U).Connected)).card ≤
      (4 * D) ^ (u - 1) := by
  classical
  by_cases hD0 : D = 0
  · subst hD0
    by_cases hu1 : u = 1
    · subst hu1
      have hsub : (Finset.univ.filter
          (fun U : Finset (Fin N) => U.card = 1 ∧ v₀ ∈ U ∧ (inducedFin H U).Connected)) ⊆
          {{v₀}} := by
        intro U hU
        rcases (Finset.mem_filter.mp hU).2 with ⟨hcard, hmem, _⟩
        rw [Finset.mem_singleton]
        rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
        rw [Finset.mem_singleton.mp hmem]
      calc _ ≤ ({{v₀}} : Finset (Finset (Fin N))).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ = (4 * 0) ^ (1 - 1) := by simp
    · have hempty : Finset.univ.filter
          (fun U : Finset (Fin N) => U.card = u ∧ v₀ ∈ U ∧ (inducedFin H U).Connected) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro U _ ⟨hcard, hv₀, hconn⟩
        have hgt : 1 < U.card := by omega
        rcases Finset.exists_mem_ne hgt v₀ with ⟨w, hwU, hne⟩
        have hrange_v : v₀ ∈ Set.range (U.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hv₀
        have hrange_w : w ∈ Set.range (U.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hwU
        rcases hrange_v with ⟨iv, hiv⟩
        rcases hrange_w with ⟨iw, hiw⟩
        rcases hconn iv iw with ⟨p⟩
        cases p with
        | nil => exact hne (hiw.symm.trans hiv)
        | @cons _ z _ hadj _ =>
          have hHadj : H.Adj v₀ (U.orderEmbOfFin rfl z) := by
            rw [← hiv]
            exact hadj
          have hpos : 0 < H.degree v₀ :=
            Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset _ _ _).mpr hHadj⟩
          have hle := hD v₀
          omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  · have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
    let Code := (Fin (2 * (u - 1)) → Bool) × (Fin (u - 1) → Fin D)
    let dec : Code → Finset (Fin N) := fun c =>
      decodeDFS H (List.ofFn c.1) (List.ofFn c.2) v₀ [] {v₀}
    have hsub : (Finset.univ.filter
        (fun U : Finset (Fin N) => U.card = u ∧ v₀ ∈ U ∧ (inducedFin H U).Connected)) ⊆
        Finset.univ.image dec := by
      intro U hU
      rcases (Finset.mem_filter.mp hU).2 with ⟨hcard, hv₀, hconn⟩
      rcases exists_spanning_rtree H U.card U rfl v₀ hv₀ hconn with ⟨t, hroot, hsz, hnd, hval⟩
      have hlen1 : t.encodeDirs.length = 2 * (u - 1) := by
        rw [RTree.encodeDirs_length, hsz, hcard]
      have hlen2 : (t.encodeChs H hDpos).length = u - 1 := by
        rw [RTree.encodeChs_length, hsz, hcard]
      let f1 : Fin (2 * (u - 1)) → Bool := fun i => t.encodeDirs[i.1]'(by omega)
      let f2 : Fin (u - 1) → Fin D := fun i => (t.encodeChs H hDpos)[i.1]'(by omega)
      refine Finset.mem_image.mpr ⟨(f1, f2), Finset.mem_univ _, ?_⟩
      have hof1 : List.ofFn f1 = t.encodeDirs :=
        List.ext_getElem (by simp [hlen1]) (fun i h1 h2 => by simp [f1])
      have hof2 : List.ofFn f2 = t.encodeChs H hDpos :=
        List.ext_getElem (by simp [hlen2]) (fun i h1 h2 => by simp [f2])
      change decodeDFS H (List.ofFn f1) (List.ofFn f2) v₀ [] {v₀} = U
      rw [hof1, hof2, ← hroot]
      have hdec := decodeDFS_encode H hD hDpos t hval [] [] [] ∅
      simp only [List.append_nil, Finset.union_empty] at hdec
      change decodeDFS H t.encodeDirs (t.encodeChs H hDpos) t.root [] (insert t.root ∅) = U
      rw [hdec, decodeDFS, hnd]
    calc _ ≤ (Finset.univ.image dec).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset Code).card := Finset.card_image_le
      _ = Fintype.card Code := Finset.card_univ
      _ = (4 * D) ^ (u - 1) := by
        simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [mul_pow, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

/-! ## 4. Section 2 combinatorial lemmas (Lemmas 2.3–2.6) -/

/-- Lemma 2.3 (Degree and cover, vertex-cover form): if `J₀ ≤ J`, `J` has a vertex of
degree at least `Δ`, and every vertex cover of `J₀` has size at least `τ`, then
`Δ * τ ≤ 2 * sizeRamsey J J`. -/
theorem sizeRamsey_degree_cover_bound {n : ℕ} {J₀ J : SimpleGraph (Fin n)}
    [DecidableRel J.Adj] (hle : J₀ ≤ J) {Δ τ : ℕ}
    (hΔ : ∃ v : Fin n, Δ ≤ J.degree v)
    (hτ : ∀ S : Finset (Fin n), (∀ u v, J₀.Adj u v → u ∈ S ∨ v ∈ S) → τ ≤ S.card) :
    Δ * τ ≤ 2 * sizeRamsey J J := by
  classical
  rcases exists_min_sizeRamsey_host J with ⟨N, F, hcard, hram⟩
  rw [← hcard]
  by_contra hlt
  push Not at hlt
  let B : Finset (Fin N) := Finset.univ.filter (fun w => Δ ≤ F.degree w)
  have hBcard : B.card < τ := by
    have hsum : Δ * B.card ≤ 2 * F.edgeSet.ncard := by
      rw [two_mul_edgeSet_ncard_eq_sum_degree]
      calc Δ * B.card = ∑ _w ∈ B, Δ := by simp [mul_comm]
        _ ≤ ∑ w ∈ B, F.degree w := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
        _ ≤ ∑ w : Fin N, F.degree w :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hΔpos : 0 < Δ := by
      by_contra h0
      have : Δ = 0 := by omega
      subst this
      omega
    nlinarith
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => F.Adj x y ∧ x ∉ B ∧ y ∉ B
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => F.loopless.irrefl x h.1⟩ }
  have hRF : R ≤ F := fun _ _ h => h.1
  rcases hram R hRF with hR | hFR
  · rcases hR with ⟨φ⟩
    rcases hΔ with ⟨v, hv⟩
    have hdeg_le : J.degree v ≤ R.degree (φ v) := by
      rw [SimpleGraph.degree, SimpleGraph.degree]
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro u hu
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu ⊢
        exact φ.toHom.map_rel hu
      · intro u₁ _ u₂ _ h
        exact φ.injective h
    by_cases hmem : φ v ∈ B
    · have hR0 : R.degree (φ v) = 0 := by
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact hw.2.1 hmem
      have hΔpos : 0 < Δ := by
        by_contra h0
        have : Δ = 0 := by omega
        subst this
        omega
      omega
    · have hltΔ : F.degree (φ v) < Δ := by
        have := Finset.mem_filter.not.mp hmem
        simp only [Finset.mem_univ, true_and, not_le] at this
        exact this
      have hRFdeg : R.degree (φ v) ≤ F.degree (φ v) :=
        Finset.card_le_card fun w hw => by
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          exact hw.1
      omega
  · have hJ₀FR : J₀.IsContained (F \ R) := isContained_trans (isContained_of_le hle) hFR
    rcases hJ₀FR with ⟨ψ⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun u => ψ u ∈ B)
    have hScover : ∀ u v, J₀.Adj u v → u ∈ S ∨ v ∈ S := by
      intro u v huv
      have h := ψ.toHom.map_rel huv
      have hFadj : F.Adj (ψ u) (ψ v) := h.1
      have hnotR : ¬(F.Adj (ψ u) (ψ v) ∧ ψ u ∉ B ∧ ψ v ∉ B) := h.2
      by_cases hu : ψ u ∈ B
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      · by_cases hv : ψ v ∈ B
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
        · exact absurd ⟨hFadj, hu, hv⟩ hnotR
    have hτS : τ ≤ S.card := hτ S hScover
    have hSB : S.card ≤ B.card := by
      refine Finset.card_le_card_of_injOn ψ ?_ ?_
      · intro u hu
        exact (Finset.mem_filter.mp hu).2
      · intro u₁ _ u₂ _ h
        exact ψ.injective h
    omega

/-- Lemma 2.3 (Degree and cover, edge/max-degree form): if `J₀ ≤ J`, `J` has a vertex of
degree at least `Δ`, and `J₀` has maximum degree at most `D₀`, then
`Δ * e(J₀) ≤ 2 * D₀ * sizeRamsey J J`. -/
theorem sizeRamsey_degree_edge_bound {n : ℕ} {J₀ J : SimpleGraph (Fin n)}
    [DecidableRel J₀.Adj] [DecidableRel J.Adj] (hle : J₀ ≤ J) {Δ D₀ : ℕ}
    (hΔ : ∃ v : Fin n, Δ ≤ J.degree v)
    (hD₀ : ∀ v : Fin n, J₀.degree v ≤ D₀) :
    Δ * J₀.edgeSet.ncard ≤ 2 * D₀ * sizeRamsey J J := by
  by_cases hD0 : D₀ = 0
  · subst hD0
    have h0 : 2 * J₀.edgeSet.ncard = 0 := by
      rw [two_mul_edgeSet_ncard_eq_sum_degree]
      exact Finset.sum_eq_zero fun v _ => Nat.le_zero.mp (hD₀ v)
    have he0 : J₀.edgeSet.ncard = 0 := by omega
    rw [he0, mul_zero]
    exact Nat.zero_le _
  · have hD0pos : 0 < D₀ := Nat.pos_of_ne_zero hD0
    let τ : ℕ := (J₀.edgeSet.ncard + D₀ - 1) / D₀
    have hcover : ∀ S : Finset (Fin n), (∀ u v, J₀.Adj u v → u ∈ S ∨ v ∈ S) → τ ≤ S.card := by
      intro S hS
      have hsub : J₀.edgeFinset ⊆ S.biUnion (fun v => J₀.incidenceFinset v) := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          rcases hS u v he with hu | hv
          · refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
            rw [SimpleGraph.mem_incidenceFinset]
            exact ⟨he, Sym2.mem_mk_left u v⟩
          · refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
            rw [SimpleGraph.mem_incidenceFinset]
            exact ⟨he, Sym2.mem_mk_right u v⟩
      have he_le : J₀.edgeSet.ncard ≤ S.card * D₀ := by
        have hnc : J₀.edgeSet.ncard = J₀.edgeFinset.card := by
          rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
        rw [hnc]
        calc J₀.edgeFinset.card
            ≤ (S.biUnion (fun v => J₀.incidenceFinset v)).card := Finset.card_le_card hsub
          _ ≤ ∑ v ∈ S, (J₀.incidenceFinset v).card := Finset.card_biUnion_le
          _ = ∑ v ∈ S, J₀.degree v := by
            refine Finset.sum_congr rfl fun v _ => SimpleGraph.card_incidenceFinset_eq_degree _ _
          _ ≤ ∑ _v ∈ S, D₀ := Finset.sum_le_sum fun v _ => hD₀ v
          _ = S.card * D₀ := by simp
      have hle_num : J₀.edgeSet.ncard + D₀ - 1 ≤ S.card * D₀ + (D₀ - 1) := by omega
      calc τ = (J₀.edgeSet.ncard + D₀ - 1) / D₀ := rfl
        _ ≤ (S.card * D₀ + (D₀ - 1)) / D₀ := Nat.div_le_div_right hle_num
        _ = S.card := by
          rw [mul_comm S.card D₀, Nat.mul_add_div hD0pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hcov_bound : Δ * τ ≤ 2 * sizeRamsey J J :=
      sizeRamsey_degree_cover_bound hle hΔ hcover
    have he_le_τ : J₀.edgeSet.ncard ≤ τ * D₀ := by
      have hdiv := Nat.div_add_mod (J₀.edgeSet.ncard + D₀ - 1) D₀
      have hmod := Nat.mod_lt (J₀.edgeSet.ncard + D₀ - 1) hD0pos
      have hcomm : D₀ * τ = τ * D₀ := mul_comm D₀ τ
      dsimp only [τ] at hcomm ⊢
      omega
    calc Δ * J₀.edgeSet.ncard ≤ Δ * (τ * D₀) := Nat.mul_le_mul_left Δ he_le_τ
      _ = (Δ * τ) * D₀ := by ring
      _ ≤ (2 * sizeRamsey J J) * D₀ := Nat.mul_le_mul_right D₀ hcov_bound
      _ = 2 * D₀ * sizeRamsey J J := by ring

private lemma choose_le_exp_pow (n r : ℕ) (hr : 0 < r) :
    (n.choose r : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (r : ℝ)) ^ r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hfact_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have h1 : (n.choose r : ℝ) * (r.factorial : ℝ) ≤ (n : ℝ) ^ r := by
    have hnat : n.choose r * r.factorial ≤ n ^ r := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n r
    exact_mod_cast hnat
  have h2 : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) :=
    Real.pow_div_factorial_le_exp (r : ℝ) (le_of_lt hrpos) r
  have h3 : (r : ℝ) ^ r ≤ Real.exp (r : ℝ) * (r.factorial : ℝ) := by
    rwa [div_le_iff₀ hfact_pos] at h2
  have hexp : Real.exp (r : ℝ) = (Real.exp 1) ^ r := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at h3
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hrpos r)]
  have hmul : (n.choose r : ℝ) * (r : ℝ) ^ r * (r.factorial : ℝ) ≤
      (Real.exp 1) ^ r * (n : ℝ) ^ r * (r.factorial : ℝ) := by
    calc (n.choose r : ℝ) * (r : ℝ) ^ r * (r.factorial : ℝ)
        = ((n.choose r : ℝ) * (r.factorial : ℝ)) * (r : ℝ) ^ r := by ring
      _ ≤ (n : ℝ) ^ r * ((Real.exp 1) ^ r * (r.factorial : ℝ)) :=
        mul_le_mul h1 h3 (pow_nonneg (le_of_lt hrpos) r) (pow_nonneg (Nat.cast_nonneg n) r)
      _ = (Real.exp 1) ^ r * (n : ℝ) ^ r * (r.factorial : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hfact_pos

private lemma choose_le_exp_log (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    (n.choose r : ℝ) ≤ Real.exp ((r : ℝ) * Real.log ((n : ℝ) / (r : ℝ)) + (r : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  calc (n.choose r : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (r : ℝ)) ^ r := choose_le_exp_pow n r hr
    _ = Real.exp ((r : ℝ) * Real.log ((n : ℝ) / (r : ℝ)) + (r : ℝ)) := by
      rw [mul_div_assoc, mul_pow, ← Real.exp_nat_mul, mul_one, Real.exp_add, mul_comm]
      congr 1
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hnpos hrpos), mul_comm]

/-- Lemma 2.4 (Restricted-star count, exponential form). Holds for all `C, t : Fin k → ℕ`
with `∑ v, t v ≤ a`, including when some `C v = 0` or `t v = 0`. -/
theorem restricted_star_count_le_exp {k P a : ℕ} (hk : 0 < k) (hP : 0 < P) (ha : 0 < a)
    (C t : Fin k → ℕ) (ht : ∑ v, t v ≤ a) :
    ((∏ v : Fin k, (C v).choose (t v) : ℕ) : ℝ) *
        (((P * k).choose (a - ∑ v, t v) : ℕ) : ℝ) ≤
      Real.exp ((a : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
        ∑ v : Fin k, (t v : ℝ) * Real.log ((P : ℝ) / (C v : ℝ))) := by
  by_cases hzero : ∃ v : Fin k, 0 < t v ∧ C v = 0
  · rcases hzero with ⟨v₀, ht₀, hC₀⟩
    have hch0 : (C v₀).choose (t v₀) = 0 := by
      rw [hC₀]
      exact Nat.choose_eq_zero_of_lt ht₀
    have hprod0 : ∏ v : Fin k, (C v).choose (t v) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v₀) hch0
    rw [hprod0]
    simp only [Nat.cast_zero, zero_mul]
    exact le_of_lt (Real.exp_pos _)
  · push Not at hzero
    have hCpos : ∀ v : Fin k, 0 < t v → 0 < C v := fun v hv =>
      Nat.pos_of_ne_zero (hzero v hv)
    set T : ℕ := ∑ v : Fin k, t v
    set b : ℕ := a - T
    have hPk_pos : 0 < P * k := Nat.mul_pos hP hk
    have hP_r : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
    have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have ha_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hPk_r : (0 : ℝ) < ((P * k : ℕ) : ℝ) := Nat.cast_pos.mpr hPk_pos
    have hprod_le : ((∏ v : Fin k, (C v).choose (t v) : ℕ) : ℝ) ≤
        if T = 0 then 1
        else Real.exp ((T : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (T : ℝ)) + (T : ℝ) -
          ∑ v : Fin k, (t v : ℝ) * Real.log ((P : ℝ) / (C v : ℝ))) := by
      split_ifs with hT0
      · have hall0 : ∀ v : Fin k, t v = 0 := fun v =>
          Nat.eq_zero_of_le_zero (by
            have := Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
            omega)
        have h1 : ∏ v : Fin k, (C v).choose (t v) = 1 :=
          Finset.prod_eq_one fun v _ => by rw [hall0 v, Nat.choose_zero_right]
        rw [h1, Nat.cast_one]
      · have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
        have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
        let Spos : Finset (Fin k) := Finset.univ.filter (fun v => 0 < t v)
        have hterm : ∀ v : Fin k, ((C v).choose (t v) : ℝ) ≤
            Real.exp (if 0 < t v then (t v : ℝ) * Real.log ((C v : ℝ) / (t v : ℝ)) + (t v : ℝ)
              else 0) := by
          intro v
          split_ifs with hv
          · exact choose_le_exp_log (C v) (t v) (hCpos v hv) hv
          · have hv0 : t v = 0 := by omega
            rw [hv0, Nat.choose_zero_right, Nat.cast_one, Real.exp_zero]
        rw [Nat.cast_prod]
        calc ∏ v : Fin k, ((C v).choose (t v) : ℝ)
            ≤ ∏ v : Fin k, Real.exp (if 0 < t v then
                (t v : ℝ) * Real.log ((C v : ℝ) / (t v : ℝ)) + (t v : ℝ) else 0) :=
              Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun v _ => hterm v)
          _ = Real.exp (∑ v : Fin k, if 0 < t v then
                (t v : ℝ) * Real.log ((C v : ℝ) / (t v : ℝ)) + (t v : ℝ) else 0) :=
              (Real.exp_sum _ _).symm
          _ ≤ Real.exp ((T : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (T : ℝ)) + (T : ℝ) -
                ∑ v : Fin k, (t v : ℝ) * Real.log ((P : ℝ) / (C v : ℝ))) := by
              apply Real.exp_le_exp.mpr
              have hsum_t : ∑ v ∈ Spos, (t v : ℝ) = (T : ℝ) := by
                have : ∑ v ∈ Spos, t v = ∑ v : Fin k, t v := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  split_ifs with hv
                  · rfl
                  · omega
                exact_mod_cast this
              have hsum_logPC : ∑ v ∈ Spos, (t v : ℝ) * Real.log ((P : ℝ) / (C v : ℝ)) =
                  ∑ v : Fin k, (t v : ℝ) * Real.log ((P : ℝ) / (C v : ℝ)) := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun v _ => ?_
                split_ifs with hv
                · rfl
                · have : t v = 0 := by omega
                  simp [this]
              rw [← Finset.sum_filter, ← hsum_logPC]
              have hdiff_term : ∀ v ∈ Spos,
                  (t v : ℝ) * Real.log ((C v : ℝ) / (t v : ℝ)) + (t v : ℝ) =
                  (t v : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (T : ℝ)) + (t v : ℝ) -
                    (t v : ℝ) * Real.log ((P : ℝ) / (C v : ℝ)) +
                    (t v : ℝ) * Real.log ((T : ℝ) / ((k : ℝ) * (t v : ℝ))) := by
                intro v hv
                have htv : 0 < t v := (Finset.mem_filter.mp hv).2
                have htv_r : (0 : ℝ) < (t v : ℝ) := Nat.cast_pos.mpr htv
                have hCv_r : (0 : ℝ) < (C v : ℝ) := Nat.cast_pos.mpr (hCpos v htv)
                rw [Nat.cast_mul, Real.log_div hCv_r.ne' htv_r.ne',
                  Real.log_div (mul_pos hP_r hk_r).ne' hT_r.ne',
                  Real.log_mul hP_r.ne' hk_r.ne',
                  Real.log_div hP_r.ne' hCv_r.ne',
                  Real.log_div hT_r.ne' (mul_pos hk_r htv_r).ne',
                  Real.log_mul hk_r.ne' htv_r.ne']
                ring
              rw [Finset.sum_congr rfl hdiff_term]
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_t]
              have hkl :
                  ∑ v ∈ Spos, (t v : ℝ) * Real.log ((T : ℝ) / ((k : ℝ) * (t v : ℝ))) ≤ 0 := by
                calc ∑ v ∈ Spos, (t v : ℝ) * Real.log ((T : ℝ) / ((k : ℝ) * (t v : ℝ)))
                    ≤ ∑ v ∈ Spos, (t v : ℝ) * ((T : ℝ) / ((k : ℝ) * (t v : ℝ)) - 1) := by
                      refine Finset.sum_le_sum fun v hv => ?_
                      have htv_r : (0 : ℝ) < (t v : ℝ) :=
                        Nat.cast_pos.mpr (Finset.mem_filter.mp hv).2
                      exact mul_le_mul_of_nonneg_left
                        (Real.log_le_sub_one_of_pos (div_pos hT_r (mul_pos hk_r htv_r)))
                        htv_r.le
                  _ = ∑ v ∈ Spos, ((T : ℝ) / (k : ℝ) - (t v : ℝ)) := by
                      refine Finset.sum_congr rfl fun v hv => ?_
                      have htv_r : (0 : ℝ) < (t v : ℝ) :=
                        Nat.cast_pos.mpr (Finset.mem_filter.mp hv).2
                      field_simp [htv_r.ne', hk_r.ne']
                  _ = (Spos.card : ℝ) * ((T : ℝ) / (k : ℝ)) - (T : ℝ) := by
                      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_t]
                  _ ≤ (k : ℝ) * ((T : ℝ) / (k : ℝ)) - (T : ℝ) := by
                      have hcard : (Spos.card : ℝ) ≤ (k : ℝ) := by
                        have : Spos.card ≤ k := by
                          simpa [Fintype.card_fin] using Finset.card_le_univ Spos
                        exact_mod_cast this
                      have hdiv : 0 ≤ (T : ℝ) / (k : ℝ) := div_nonneg hT_r.le hk_r.le
                      nlinarith
                  _ = 0 := by field_simp [hk_r.ne']; ring
              linarith
    by_cases hT0 : T = 0
    · have hb_eq : b = a := by omega
      have hall0 : ∀ v : Fin k, t v = 0 := fun v =>
        Nat.eq_zero_of_le_zero (by
          have := Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
          omega)
      have hsum0 : ∑ v : Fin k, (t v : ℝ) * Real.log ((P : ℝ) / (C v : ℝ)) = 0 :=
        Finset.sum_eq_zero fun v _ => by simp [hall0 v]
      rw [ite_eq_left hT0] at hprod_le
      rw [hsum0, sub_zero]
      have hch : (((P * k).choose b : ℕ) : ℝ) ≤
          Real.exp ((a : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (a : ℝ)) + (a : ℝ)) := by
        rw [hb_eq]
        exact choose_le_exp_log (P * k) a hPk_pos ha
      calc ((∏ v : Fin k, (C v).choose (t v) : ℕ) : ℝ) * (((P * k).choose b : ℕ) : ℝ)
          ≤ 1 * Real.exp ((a : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (a : ℝ)) + (a : ℝ)) :=
            mul_le_mul hprod_le hch (Nat.cast_nonneg _) zero_le_one
        _ = Real.exp ((a : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (a : ℝ)) + (a : ℝ)) := one_mul _
        _ ≤ Real.exp ((a : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
    · rw [ite_eq_right hT0] at hprod_le
      have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
      have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
      by_cases hb0 : b = 0
      · have hTa : T = a := by omega
        have hch1 : (((P * k).choose b : ℕ) : ℝ) = 1 := by simp [hb0]
        rw [hch1, mul_one]
        refine le_trans hprod_le (Real.exp_le_exp.mpr ?_)
        rw [hTa]
        linarith
      · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
        have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hbpos
        have hTb : (T : ℝ) + (b : ℝ) = (a : ℝ) := by exact_mod_cast (by omega : T + b = a)
        have hch : (((P * k).choose b : ℕ) : ℝ) ≤
            Real.exp ((b : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (b : ℝ)) + (b : ℝ)) :=
          choose_le_exp_log (P * k) b hPk_pos hbpos
        calc ((∏ v : Fin k, (C v).choose (t v) : ℕ) : ℝ) * (((P * k).choose b : ℕ) : ℝ)
            ≤ Real.exp ((T : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (T : ℝ)) + (T : ℝ) -
                  ∑ v : Fin k, (t v : ℝ) * Real.log ((P : ℝ) / (C v : ℝ))) *
                Real.exp ((b : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (b : ℝ)) + (b : ℝ)) :=
              mul_le_mul hprod_le hch (Nat.cast_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (((T : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (T : ℝ)) + (T : ℝ) -
                  ∑ v : Fin k, (t v : ℝ) * Real.log ((P : ℝ) / (C v : ℝ))) +
                ((b : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (b : ℝ)) + (b : ℝ))) :=
              (Real.exp_add _ _).symm
          _ ≤ Real.exp ((a : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
                ∑ v : Fin k, (t v : ℝ) * Real.log ((P : ℝ) / (C v : ℝ))) := by
              apply Real.exp_le_exp.mpr
              have h1 : (T : ℝ) * Real.log ((a : ℝ) / (T : ℝ)) ≤ (a : ℝ) - (T : ℝ) := by
                have := mul_le_mul_of_nonneg_left
                  (Real.log_le_sub_one_of_pos (div_pos ha_r hT_r)) hT_r.le
                have heq : (T : ℝ) * ((a : ℝ) / (T : ℝ) - 1) = (a : ℝ) - (T : ℝ) := by
                  field_simp [hT_r.ne']
                linarith
              have h2 : (b : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) ≤ (a : ℝ) - (b : ℝ) := by
                have := mul_le_mul_of_nonneg_left
                  (Real.log_le_sub_one_of_pos (div_pos ha_r hb_r)) hb_r.le
                have heq : (b : ℝ) * ((a : ℝ) / (b : ℝ) - 1) = (a : ℝ) - (b : ℝ) := by
                  field_simp [hb_r.ne']
                linarith
              have hlogT : Real.log (((P * k : ℕ) : ℝ) / (T : ℝ)) =
                  Real.log (((P * k : ℕ) : ℝ) / (a : ℝ)) + Real.log ((a : ℝ) / (T : ℝ)) := by
                rw [Real.log_div hPk_r.ne' hT_r.ne', Real.log_div hPk_r.ne' ha_r.ne',
                  Real.log_div ha_r.ne' hT_r.ne']
                ring
              have hlogb : Real.log (((P * k : ℕ) : ℝ) / (b : ℝ)) =
                  Real.log (((P * k : ℕ) : ℝ) / (a : ℝ)) + Real.log ((a : ℝ) / (b : ℝ)) := by
                rw [Real.log_div hPk_r.ne' hb_r.ne', Real.log_div hPk_r.ne' ha_r.ne',
                  Real.log_div ha_r.ne' hb_r.ne']
                ring
              rw [hlogT, hlogb]
              have hcomb : (T : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (a : ℝ)) +
                  (b : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (a : ℝ)) =
                  (a : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (a : ℝ)) := by
                rw [← add_mul, hTb]
              linarith

/-- Lemma 2.4 (Restricted-star count, logarithmic form). -/
theorem log_restricted_star_count_le {k P a : ℕ} (hk : 0 < k) (hP : 0 < P) (ha : 0 < a)
    (C t : Fin k → ℕ) (ht : ∑ v, t v ≤ a)
    (hpos : 0 < (∏ v : Fin k, (C v).choose (t v)) * (P * k).choose (a - ∑ v, t v)) :
    Real.log (((∏ v : Fin k, (C v).choose (t v) : ℕ) : ℝ) *
        (((P * k).choose (a - ∑ v, t v) : ℕ) : ℝ)) ≤
      (a : ℝ) * Real.log (((P * k : ℕ) : ℝ) / (a : ℝ)) + 2 * (a : ℝ) -
        ∑ v : Fin k, (t v : ℝ) * Real.log ((P : ℝ) / (C v : ℝ)) := by
  have hpos_r : (0 : ℝ) < ((∏ v : Fin k, (C v).choose (t v) : ℕ) : ℝ) *
      (((P * k).choose (a - ∑ v, t v) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_pos.mpr hpos
  exact (Real.log_le_iff_le_exp hpos_r).mpr (restricted_star_count_le_exp hk hP ha C t ht)

private lemma choose_ratio_le_pow {a m s : ℕ} (ham : a ≤ m) (hsm : s ≤ m) :
    (a.choose s : ℝ) / (m.choose s : ℝ) ≤ ((a : ℝ) / (m : ℝ)) ^ s := by
  by_cases hs0 : s = 0
  · subst hs0
    simp
  · by_cases hsa : s ≤ a
    · have hm_pos : 0 < m := by omega
      have hch_pos : (0 : ℝ) < (m.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsm)
      have hdesc : ∀ n, (n.choose s : ℝ) * (s.factorial : ℝ) =
          ∏ i ∈ Finset.range s, ((n - i : ℕ) : ℝ) := by
        intro n
        have hnat : n.choose s * s.factorial = n.descFactorial s := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        have hprod : n.descFactorial s = ∏ i ∈ Finset.range s, (n - i) :=
          Nat.descFactorial_eq_prod_range n s
        rw [← Nat.cast_mul, hnat, hprod, Nat.cast_prod]
      have hfact_pos : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
      have hratio : (a.choose s : ℝ) / (m.choose s : ℝ) =
          ∏ i ∈ Finset.range s, (((a - i : ℕ) : ℝ) / ((m - i : ℕ) : ℝ)) := by
        rw [Finset.prod_div_distrib, ← hdesc a, ← hdesc m]
        field_simp [hfact_pos.ne', hch_pos.ne']
      rw [hratio]
      calc ∏ i ∈ Finset.range s, (((a - i : ℕ) : ℝ) / ((m - i : ℕ) : ℝ))
          ≤ ∏ _i ∈ Finset.range s, ((a : ℝ) / (m : ℝ)) := by
            refine Finset.prod_le_prod₀
              (fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) fun i hi => ?_
            have hil : i < s := Finset.mem_range.mp hi
            have hmi_pos : (0 : ℝ) < ((m - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
            rw [div_le_div_iff₀ hmi_pos hm_r]
            have hnat : (a - i) * m ≤ a * (m - i) := by
              have h1 : (a - i) * m + i * m = a * m := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              have h2 : a * (m - i) + a * i = a * m := by
                rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
              have h3 : a * i ≤ i * m := by
                rw [mul_comm i m]
                exact Nat.mul_le_mul_right i ham
              omega
            exact_mod_cast hnat
        _ = ((a : ℝ) / (m : ℝ)) ^ s := by rw [Finset.prod_const, Finset.card_range]
    · have h0 : a.choose s = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, Nat.cast_zero, zero_div]
      exact pow_nonneg (div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg m)) s

/-- Lemma 2.5 (Centers for a candidate list, bipartite relation form).
If `s ≥ 2`, `Y.card > s`, every `s`-subset of `Y` has at least `T` common neighbors in `X`,
every `y ∈ Y` has at most `D` neighbors in `X`, and `ϑ = log(2D/T)/(s-1) < 1`, then at least
`T / 2` vertices `x ∈ X` are adjacent to at least `(1 - ϑ) * Y.card` elements of `Y`. -/
theorem centers_for_candidate_list_bipartite {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (adj : α → β → Prop) [DecidableRel adj]
    {D T : ℝ} (hD : 0 < D) (hT : 0 < T) {s : ℕ} (hs : 2 ≤ s) (hY : s < Y.card)
    (hdeg : ∀ y ∈ Y, ((X.filter (fun x => adj x y)).card : ℝ) ≤ D)
    (hcn : ∀ S ∈ Y.powersetCard s,
      T ≤ ((X.filter (fun x => ∀ y ∈ S, adj x y)).card : ℝ))
    (hθ : Real.log (2 * D / T) / ((s - 1 : ℕ) : ℝ) < 1) :
    T / 2 ≤ ((X.filter (fun x =>
      (1 - Real.log (2 * D / T) / ((s - 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
        ((Y.filter (adj x)).card : ℝ))).card : ℝ) := by
  set θ : ℝ := Real.log (2 * D / T) / ((s - 1 : ℕ) : ℝ)
  set m : ℕ := Y.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : α → ℕ := fun x => (Y.filter (adj x)).card
  have ha_le : ∀ x, a x ≤ m := fun x => Finset.card_filter_le Y (adj x)
  have hsum_deg : ∑ x ∈ X, (a x : ℝ) / (m : ℝ) ≤ D := by
    have hdc : ∑ x ∈ X, a x = ∑ y ∈ Y, (X.filter (fun x => adj x y)).card := by
      simp only [a, Finset.card_filter]
      exact Finset.sum_comm
    have hdc_r : ∑ x ∈ X, (a x : ℝ) = ∑ y ∈ Y, ((X.filter (fun x => adj x y)).card : ℝ) := by
      exact_mod_cast hdc
    rw [← Finset.sum_div, div_le_iff₀ hm_pos, hdc_r]
    calc ∑ y ∈ Y, ((X.filter (fun x => adj x y)).card : ℝ)
        ≤ ∑ _y ∈ Y, D := Finset.sum_le_sum fun y hy => hdeg y hy
      _ = (m : ℝ) * D := by simp [m]
      _ = D * (m : ℝ) := mul_comm _ _
  have hsum_pow : T ≤ ∑ x ∈ X, ((a x : ℝ) / (m : ℝ)) ^ s := by
    have hdc_s : ∑ S ∈ Y.powersetCard s, (X.filter (fun x => ∀ y ∈ S, adj x y)).card =
        ∑ x ∈ X, (a x).choose s := by
      calc ∑ S ∈ Y.powersetCard s, (X.filter (fun x => ∀ y ∈ S, adj x y)).card
          = ∑ S ∈ Y.powersetCard s, ∑ x ∈ X, if ∀ y ∈ S, adj x y then 1 else 0 := by
            simp only [Finset.card_filter]
        _ = ∑ x ∈ X, ∑ S ∈ Y.powersetCard s, if ∀ y ∈ S, adj x y then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ x ∈ X, ((Y.filter (adj x)).powersetCard s).card := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.card_filter]
            congr 1
            ext S
            simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
            exact ⟨fun ⟨⟨hsub, hcard⟩, hadj⟩ => ⟨fun y hy => ⟨hsub hy, hadj y hy⟩, hcard⟩,
              fun ⟨h, hcard⟩ => ⟨⟨fun y hy => (h hy).1, hcard⟩, fun y hy => (h hy).2⟩⟩
        _ = ∑ x ∈ X, (a x).choose s := by
            refine Finset.sum_congr rfl fun x _ => Finset.card_powersetCard s _
    have hdc_sr : ∑ S ∈ Y.powersetCard s,
        ((X.filter (fun x => ∀ y ∈ S, adj x y)).card : ℝ) =
        ∑ x ∈ X, ((a x).choose s : ℝ) := by
      exact_mod_cast hdc_s
    have hch_pos : (0 : ℝ) < (m.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hlow : (m.choose s : ℝ) * T ≤ ∑ x ∈ X, ((a x).choose s : ℝ) := by
      rw [← hdc_sr]
      calc (m.choose s : ℝ) * T
          = ∑ _S ∈ Y.powersetCard s, T := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
        _ ≤ ∑ S ∈ Y.powersetCard s,
              ((X.filter (fun x => ∀ y ∈ S, adj x y)).card : ℝ) :=
            Finset.sum_le_sum fun S hS => hcn S hS
    have hdiv : T ≤ ∑ x ∈ X, ((a x).choose s : ℝ) / (m.choose s : ℝ) := by
      rw [← Finset.sum_div, le_div_iff₀ hch_pos, mul_comm]
      exact hlow
    refine le_trans hdiv (Finset.sum_le_sum fun x _ => ?_)
    exact choose_ratio_le_pow (ha_le x) (by omega)
  have hpow_le_one : ∀ x, ((a x : ℝ) / (m : ℝ)) ^ s ≤ 1 := by
    intro x
    have hle1 : (a x : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one hm_pos).mpr (Nat.cast_le.mpr (ha_le x))
    exact pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) hm_pos.le) hle1
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ
  have hDθ : D * (1 - θ) ^ (s - 1) ≤ T / 2 := by
    have h1 : 1 - θ ≤ Real.exp (-θ) := by
      have := Real.add_one_le_exp (-θ)
      linarith
    have h2 : (1 - θ) ^ (s - 1) ≤ (Real.exp (-θ)) ^ (s - 1) :=
      pow_le_pow_left₀ h1mθ_pos.le h1 (s - 1)
    have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3 : (Real.exp (-θ)) ^ (s - 1) = T / (2 * D) := by
      rw [← Real.exp_nat_mul]
      have hexp_eq : ((s - 1 : ℕ) : ℝ) * (-θ) = -Real.log (2 * D / T) := by
        dsimp only [θ]
        field_simp [hs1_pos.ne']
      rw [hexp_eq, Real.exp_neg, Real.exp_log (div_pos (by linarith) hT), inv_div]
    rw [h3] at h2
    calc D * (1 - θ) ^ (s - 1) ≤ D * (T / (2 * D)) := mul_le_mul_of_nonneg_left h2 hD.le
      _ = T / 2 := by field_simp [hD.ne']
  let Good := X.filter (fun x => (1 - θ) * (m : ℝ) ≤ (a x : ℝ))
  let Bad := X.filter (fun x => ¬((1 - θ) * (m : ℝ) ≤ (a x : ℝ)))
  have hsplit : ∑ x ∈ X, ((a x : ℝ) / (m : ℝ)) ^ s =
      ∑ x ∈ Good, ((a x : ℝ) / (m : ℝ)) ^ s + ∑ x ∈ Bad, ((a x : ℝ) / (m : ℝ)) ^ s :=
    (Finset.sum_filter_add_sum_filter_not X (fun x => (1 - θ) * (m : ℝ) ≤ (a x : ℝ))
      (fun x => ((a x : ℝ) / (m : ℝ)) ^ s)).symm
  have hGood : ∑ x ∈ Good, ((a x : ℝ) / (m : ℝ)) ^ s ≤ (Good.card : ℝ) := by
    calc ∑ x ∈ Good, ((a x : ℝ) / (m : ℝ)) ^ s
        ≤ ∑ _x ∈ Good, (1 : ℝ) := Finset.sum_le_sum fun x _ => hpow_le_one x
      _ = (Good.card : ℝ) := by simp
  have hBad : ∑ x ∈ Bad, ((a x : ℝ) / (m : ℝ)) ^ s ≤ T / 2 := by
    have hterm : ∀ x ∈ Bad,
        ((a x : ℝ) / (m : ℝ)) ^ s ≤ (1 - θ) ^ (s - 1) * ((a x : ℝ) / (m : ℝ)) := by
      intro x hx
      have hlt : (a x : ℝ) < (1 - θ) * (m : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hx).2
      have hdiv_lt : (a x : ℝ) / (m : ℝ) < 1 - θ := (div_lt_iff₀ hm_pos).mpr hlt
      have hs_eq : s = (s - 1) + 1 := by omega
      rw [hs_eq, pow_succ]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hm_pos.le) hdiv_lt.le (s - 1))
        (div_nonneg (Nat.cast_nonneg _) hm_pos.le)
    calc ∑ x ∈ Bad, ((a x : ℝ) / (m : ℝ)) ^ s
        ≤ ∑ x ∈ Bad, (1 - θ) ^ (s - 1) * ((a x : ℝ) / (m : ℝ)) := Finset.sum_le_sum hterm
      _ = (1 - θ) ^ (s - 1) * ∑ x ∈ Bad, ((a x : ℝ) / (m : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 - θ) ^ (s - 1) * ∑ x ∈ X, ((a x : ℝ) / (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1mθ_pos.le _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ X)
            fun x _ _ => div_nonneg (Nat.cast_nonneg _) hm_pos.le
      _ ≤ (1 - θ) ^ (s - 1) * D :=
          mul_le_mul_of_nonneg_left hsum_deg (pow_nonneg h1mθ_pos.le _)
      _ = D * (1 - θ) ^ (s - 1) := mul_comm _ _
      _ ≤ T / 2 := hDθ
  linarith

/-- Lemma 2.5 (Centers for a candidate list, `SimpleGraph` form). -/
theorem centers_for_candidate_list {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X Y : Finset (Fin N)) {D T : ℝ} (hD : 0 < D) (hT : 0 < T) {s : ℕ} (hs : 2 ≤ s)
    (hY : s < Y.card)
    (hdeg : ∀ y ∈ Y, ((X.filter (fun x => G.Adj x y)).card : ℝ) ≤ D)
    (hcn : ∀ S ∈ Y.powersetCard s,
      T ≤ ((X.filter (fun x => ∀ y ∈ S, G.Adj x y)).card : ℝ))
    (hθ : Real.log (2 * D / T) / ((s - 1 : ℕ) : ℝ) < 1) :
    T / 2 ≤ ((X.filter (fun x =>
      (1 - Real.log (2 * D / T) / ((s - 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
        ((Y.filter (G.Adj x)).card : ℝ))).card : ℝ) := by
  refine centers_for_candidate_list_bipartite X Y G.Adj hD hT hs hY hdeg ?_ hθ
  intro S hS
  convert hcn S hS using 3
  ext x
  simp

/-- Averaging helper for Lemma 2.6: if `|U| * c < q * ∑ b ∈ B, |U ∩ N(b)|` with `1 ≤ q ≤ |U|`,
then some `q`-subset `A ⊆ U` has `c < ∑ b ∈ B, |A ∩ N(b)|`. -/
lemma exists_subset_card_sum_gt {α β : Type*} [DecidableEq α]
    (U : Finset α) (B : Finset β) (adj : α → β → Prop) [DecidableRel adj]
    {q : ℕ} (hq : 1 ≤ q) (hU : q ≤ U.card) (c : ℝ)
    (hsum : (U.card : ℝ) * c < (q : ℝ) * ∑ b ∈ B, ((U.filter (fun u => adj u b)).card : ℝ)) :
    ∃ A ∈ U.powersetCard q, c < ∑ b ∈ B, ((A.filter (fun u => adj u b)).card : ℝ) := by
  have hcount_single : ∀ b : β,
      ∑ A ∈ U.powersetCard q, (A.filter (fun u => adj u b)).card =
        (U.filter (fun u => adj u b)).card * (U.card - 1).choose (q - 1) := by
    intro b
    calc ∑ A ∈ U.powersetCard q, (A.filter (fun u => adj u b)).card
        = ∑ A ∈ U.powersetCard q, ∑ u ∈ U.filter (fun u => adj u b),
            if u ∈ A then 1 else 0 := by
          refine Finset.sum_congr rfl fun A hA => ?_
          have hAU : A ⊆ U := (Finset.mem_powersetCard.mp hA).1
          rw [← Finset.card_filter]
          congr 1
          ext u
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨huA, hadj⟩ => ⟨⟨hAU huA, hadj⟩, huA⟩, fun ⟨⟨_, hadj⟩, huA⟩ => ⟨huA, hadj⟩⟩
      _ = ∑ u ∈ U.filter (fun u => adj u b),
            ((U.powersetCard q).filter (fun A => u ∈ A)).card := by
          rw [Finset.sum_comm]
          simp only [Finset.card_filter]
      _ = ∑ _u ∈ U.filter (fun u => adj u b), (U.card - 1).choose (q - 1) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have huU : u ∈ U := (Finset.mem_filter.mp hu).1
          have hbij : ((U.powersetCard q).filter (fun A => u ∈ A)).card =
              ((U.erase u).powersetCard (q - 1)).card := by
            refine Finset.card_bij (fun A _ => A.erase u) ?_ ?_ ?_
            · intro A hA
              rcases Finset.mem_filter.mp hA with ⟨hAp, huA⟩
              rcases Finset.mem_powersetCard.mp hAp with ⟨hAU, hAc⟩
              refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase u hAU, ?_⟩
              rw [Finset.card_erase_of_mem huA, hAc]
            · intro A₁ hA₁ A₂ hA₂ heq
              have hu₁ : u ∈ A₁ := (Finset.mem_filter.mp hA₁).2
              have hu₂ : u ∈ A₂ := (Finset.mem_filter.mp hA₂).2
              rw [← Finset.insert_erase hu₁, ← Finset.insert_erase hu₂, heq]
            · intro A' hA'
              rcases Finset.mem_powersetCard.mp hA' with ⟨hA'U, hA'c⟩
              have hu_not : u ∉ A' := fun h => (Finset.mem_erase.mp (hA'U h)).1 rfl
              refine ⟨insert u A', Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                ⟨Finset.insert_subset huU (hA'U.trans (Finset.erase_subset u U)), ?_⟩,
                Finset.mem_insert_self u A'⟩, Finset.erase_insert hu_not⟩
              rw [Finset.card_insert_of_notMem hu_not, hA'c]
              omega
          rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem huU]
      _ = (U.filter (fun u => adj u b)).card * (U.card - 1).choose (q - 1) := by simp
  have hdouble : ∑ A ∈ U.powersetCard q, ∑ b ∈ B, (A.filter (fun u => adj u b)).card =
      (U.card - 1).choose (q - 1) * ∑ b ∈ B, (U.filter (fun u => adj u b)).card := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hcount_single b, mul_comm]
  have hbinom : U.card * (U.card - 1).choose (q - 1) = q * U.card.choose q := by
    have h1 : U.card = (U.card - 1) + 1 := by omega
    have h2 : q = (q - 1) + 1 := by omega
    conv_lhs => rw [h1]
    conv_rhs => rw [h1, h2]
    simpa [mul_comm] using Nat.add_one_mul_choose_eq (U.card - 1) (q - 1)
  have hdouble_mul :
      (U.card : ℝ) * ∑ A ∈ U.powersetCard q, ∑ b ∈ B, ((A.filter (fun u => adj u b)).card : ℝ) =
        (U.card.choose q : ℝ) *
          ((q : ℝ) * ∑ b ∈ B, ((U.filter (fun u => adj u b)).card : ℝ)) := by
    have hnat : U.card * ∑ A ∈ U.powersetCard q, ∑ b ∈ B, (A.filter (fun u => adj u b)).card =
        U.card.choose q * (q * ∑ b ∈ B, (U.filter (fun u => adj u b)).card) := by
      rw [hdouble, ← mul_assoc, hbinom]
      ring
    exact_mod_cast hnat
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (U.card.choose q : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hU)
  have hgt_tot : (U.card.choose q : ℝ) * c <
      ∑ A ∈ U.powersetCard q, ∑ b ∈ B, ((A.filter (fun u => adj u b)).card : ℝ) := by
    have hmul : (U.card : ℝ) * ((U.card.choose q : ℝ) * c) <
        (U.card : ℝ) * ∑ A ∈ U.powersetCard q, ∑ b ∈ B,
          ((A.filter (fun u => adj u b)).card : ℝ) := by
      rw [hdouble_mul]
      calc (U.card : ℝ) * ((U.card.choose q : ℝ) * c)
          = (U.card.choose q : ℝ) * ((U.card : ℝ) * c) := by ring
        _ < (U.card.choose q : ℝ) *
              ((q : ℝ) * ∑ b ∈ B, ((U.filter (fun u => adj u b)).card : ℝ)) :=
            mul_lt_mul_of_pos_left hsum hch_pos
    exact lt_of_mul_lt_mul_left hmul hUpos.le
  by_contra hall
  push Not at hall
  have hle_tot : ∑ A ∈ U.powersetCard q, ∑ b ∈ B, ((A.filter (fun u => adj u b)).card : ℝ) ≤
      (U.card.choose q : ℝ) * c := by
    calc ∑ A ∈ U.powersetCard q, ∑ b ∈ B, ((A.filter (fun u => adj u b)).card : ℝ)
        ≤ ∑ _A ∈ U.powersetCard q, c := Finset.sum_le_sum fun A hA => hall A hA
      _ = (U.card.choose q : ℝ) * c := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  linarith

/-- Lemma 2.6 (Residual codegrees, bipartite form). In a bipartite incidence relation where
every `y ∈ Y` has degree at most `D` into `X`, and no `q`-subsets `A ⊆ X`, `B ⊆ Y` have
cross-edge count at least `ρ * q^2`, if `q ≤ T'` and `ρ < T' / D`, then every `y ∈ Y` has
fewer than `q` partners `y' ∈ Y.erase y` with codegree `> T'`. -/
theorem residual_codegrees_bipartite {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (adj : α → β → Prop) [DecidableRel adj]
    {q : ℕ} (hq : 1 ≤ q) {D ρ T' : ℝ} (hD : 0 < D) (hρ : 0 ≤ ρ)
    (hT'q : (q : ℝ) ≤ T') (hT'ρ : ρ < T' / D)
    (hdeg : ∀ y ∈ Y, ((X.filter (fun x => adj x y)).card : ℝ) ≤ D)
    (hnodense : ∀ A ⊆ X, A.card = q → ∀ B ⊆ Y, B.card = q →
      ((∑ b ∈ B, (A.filter (fun x => adj x b)).card : ℕ) : ℝ) < ρ * (q : ℝ) ^ 2) :
    ∀ y ∈ Y,
      ((Y.erase y).filter (fun y' =>
        T' < (((X.filter (fun x => adj x y)) ∩ (X.filter (fun x => adj x y'))).card : ℝ))).card
        < q := by
  intro y hy
  by_contra hge
  push Not at hge
  let P := (Y.erase y).filter (fun y' =>
    T' < (((X.filter (fun x => adj x y)) ∩ (X.filter (fun x => adj x y'))).card : ℝ))
  rcases Finset.exists_subset_card_eq hge with ⟨B, hBP, hBcard⟩
  have hBY : B ⊆ Y := hBP.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset y Y))
  let U : Finset α := X.filter (fun x => adj x y)
  have hUX : U ⊆ X := Finset.filter_subset _ X
  have hUleD : (U.card : ℝ) ≤ D := hdeg y hy
  have hb_gt : ∀ b ∈ B, T' < ((U.filter (fun x => adj x b)).card : ℝ) := by
    intro b hb
    have h := (Finset.mem_filter.mp (hBP hb)).2
    have heq : U.filter (fun x => adj x b) =
        (X.filter (fun x => adj x y)) ∩ (X.filter (fun x => adj x b)) := by
      ext x
      simp only [U, Finset.mem_filter, Finset.mem_inter]
      tauto
    rwa [heq]
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  rcases hBne with ⟨b₀, hb₀⟩
  have hqU : q ≤ U.card := by
    have h1 : (q : ℝ) < ((U.filter (fun x => adj x b₀)).card : ℝ) :=
      lt_of_le_of_lt hT'q (hb_gt b₀ hb₀)
    have h2 : q < (U.filter (fun x => adj x b₀)).card := by exact_mod_cast h1
    have h3 : (U.filter (fun x => adj x b₀)).card ≤ U.card := Finset.card_filter_le U _
    omega
  have hsum_gt : (U.card : ℝ) * (ρ * (q : ℝ) ^ 2) <
      (q : ℝ) * ∑ b ∈ B, ((U.filter (fun x => adj x b)).card : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hsumB : (q : ℝ) * T' < ∑ b ∈ B, ((U.filter (fun x => adj x b)).card : ℝ) := by
      calc (q : ℝ) * T' = ∑ _b ∈ B, T' := by rw [Finset.sum_const, nsmul_eq_mul, hBcard]
        _ < ∑ b ∈ B, ((U.filter (fun x => adj x b)).card : ℝ) :=
            Finset.sum_lt_sum_of_nonempty ⟨b₀, hb₀⟩ fun b hb => hb_gt b hb
    have hρD : ρ * D < T' := (lt_div_iff₀ hD).mp hT'ρ
    have hUρ : (U.card : ℝ) * ρ ≤ D * ρ := mul_le_mul_of_nonneg_right hUleD hρ
    nlinarith [sq_nonneg (q : ℝ)]
  rcases exists_subset_card_sum_gt U B adj hq hqU (ρ * (q : ℝ) ^ 2) hsum_gt with ⟨A, hAp, hAgt⟩
  rcases Finset.mem_powersetCard.mp hAp with ⟨hAU, hAcard⟩
  have hbad := hnodense A (hAU.trans hUX) hAcard B hBY hBcard
  rw [Nat.cast_sum] at hbad
  linarith

/-- Lemma 2.6 (Residual codegrees, general `SimpleGraph` form). If no disjoint `q`-subsets
`A ⊆ X`, `B ⊆ Y` have at least `ρ * q^2` cross-edges, every `y ∈ Y` has at most `D` neighbors
in `X`, `2 * q ≤ T'`, and `ρ < (T' - q) / D`, then every `y ∈ Y` has fewer than `q` partners
`y' ∈ Y.erase y` with codegree in `X` greater than `T'`. -/
theorem residual_codegrees {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X Y : Finset (Fin N)) {q : ℕ} (hq : 1 ≤ q) {D ρ T' : ℝ} (hD : 0 < D) (hρ : 0 ≤ ρ)
    (hT'q : 2 * (q : ℝ) ≤ T') (hT'ρ : ρ < (T' - (q : ℝ)) / D)
    (hdeg : ∀ y ∈ Y, ((X.filter (G.Adj y)).card : ℝ) ≤ D)
    (hnodense : ∀ A ⊆ X, A.card = q → ∀ B ⊆ Y, B.card = q → Disjoint A B →
      ((∑ b ∈ B, (A.filter (G.Adj b)).card : ℕ) : ℝ) < ρ * (q : ℝ) ^ 2) :
    ∀ y ∈ Y,
      ((Y.erase y).filter (fun y' =>
        T' < (((X.filter (G.Adj y)) ∩ (X.filter (G.Adj y'))).card : ℝ))).card < q := by
  intro y hy
  by_contra hge
  push Not at hge
  let P := (Y.erase y).filter (fun y' =>
    T' < (((X.filter (G.Adj y)) ∩ (X.filter (G.Adj y'))).card : ℝ))
  rcases Finset.exists_subset_card_eq hge with ⟨B, hBP, hBcard⟩
  have hBY : B ⊆ Y := hBP.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset y Y))
  let U : Finset (Fin N) := (X.filter (G.Adj y)) \ B
  have hUX : U ⊆ X := Finset.sdiff_subset.trans (Finset.filter_subset _ X)
  have hdisj : Disjoint U B := Finset.sdiff_disjoint
  have hUleD : (U.card : ℝ) ≤ D := by
    have h1 : (U.card : ℝ) ≤ ((X.filter (G.Adj y)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
    exact le_trans h1 (hdeg y hy)
  have hb_gt : ∀ b ∈ B, T' - (q : ℝ) < ((U.filter (fun u => G.Adj u b)).card : ℝ) := by
    intro b hb
    have h := (Finset.mem_filter.mp (hBP hb)).2
    have hset : ((X.filter (G.Adj y)) ∩ (X.filter (G.Adj b))) \ B =
        U.filter (fun u => G.Adj u b) := by
      ext u
      simp only [U, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨⟨⟨huX, huy⟩, ⟨_, hub⟩⟩, huB⟩ => ⟨⟨⟨huX, huy⟩, huB⟩, hub.symm⟩,
        fun ⟨⟨⟨huX, huy⟩, huB⟩, hub⟩ => ⟨⟨⟨huX, huy⟩, ⟨huX, hub.symm⟩⟩, huB⟩⟩
    have hsub_le : ((X.filter (G.Adj y)) ∩ (X.filter (G.Adj b))).card ≤
        (U.filter (fun u => G.Adj u b)).card + B.card := by
      rw [← hset]
      have hcard := Finset.card_sdiff_add_card_inter
        ((X.filter (G.Adj y)) ∩ (X.filter (G.Adj b))) B
      have hinter : (((X.filter (G.Adj y)) ∩ (X.filter (G.Adj b))) ∩ B).card ≤ B.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    have hsub_r : (((X.filter (G.Adj y)) ∩ (X.filter (G.Adj b))).card : ℝ) ≤
        ((U.filter (fun u => G.Adj u b)).card : ℝ) + (q : ℝ) := by
      rw [← hBcard]
      exact_mod_cast hsub_le
    linarith
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  rcases hBne with ⟨b₀, hb₀⟩
  have hqU : q ≤ U.card := by
    have h1 : (q : ℝ) < ((U.filter (fun u => G.Adj u b₀)).card : ℝ) := by
      have := hb_gt b₀ hb₀
      linarith
    have h2 : q < (U.filter (fun u => G.Adj u b₀)).card := by exact_mod_cast h1
    have h3 : (U.filter (fun u => G.Adj u b₀)).card ≤ U.card := Finset.card_filter_le U _
    omega
  have hsum_gt : (U.card : ℝ) * (ρ * (q : ℝ) ^ 2) <
      (q : ℝ) * ∑ b ∈ B, ((U.filter (fun u => G.Adj u b)).card : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hsumB : (q : ℝ) * (T' - (q : ℝ)) <
        ∑ b ∈ B, ((U.filter (fun u => G.Adj u b)).card : ℝ) := by
      calc (q : ℝ) * (T' - (q : ℝ))
          = ∑ _b ∈ B, (T' - (q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, hBcard]
        _ < ∑ b ∈ B, ((U.filter (fun u => G.Adj u b)).card : ℝ) :=
            Finset.sum_lt_sum_of_nonempty ⟨b₀, hb₀⟩ fun b hb => hb_gt b hb
    have hρD : ρ * D < T' - (q : ℝ) := (lt_div_iff₀ hD).mp hT'ρ
    have hUρ : (U.card : ℝ) * ρ ≤ D * ρ := mul_le_mul_of_nonneg_right hUleD hρ
    nlinarith [sq_nonneg (q : ℝ)]
  rcases exists_subset_card_sum_gt U B G.Adj hq hqU (ρ * (q : ℝ) ^ 2) hsum_gt with
    ⟨A, hAp, hAgt⟩
  rcases Finset.mem_powersetCard.mp hAp with ⟨hAU, hAcard⟩
  have hbad := hnodense A (hAU.trans hUX) hAcard B hBY hBcard (hdisj.mono_left hAU)
  rw [Nat.cast_sum] at hbad
  have hsym : ∑ b ∈ B, ((A.filter (G.Adj b)).card : ℝ) =
      ∑ b ∈ B, ((A.filter (fun u => G.Adj u b)).card : ℝ) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 2
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
  linarith

end Erdos911
