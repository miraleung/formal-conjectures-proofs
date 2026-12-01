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

public import Erdos917ThreeDvd.Defs
public import Mathlib

/-!
# Proof of Erdős Problem 917 (Disproof of the 3 ∣ k Case)

Disproves `Erdos917.erdos_917.variants.three_dvd` by constructing arbitrarily large
12-critical graphs with edge density at least `(376 / 1000) * n^2 > (3 / 8) * n^2`.
-/

namespace SimpleGraph

private lemma lt_chromaticNumber_iff_not_colorable {V : Type*} {G : SimpleGraph V} {n : ℕ} :
    n < G.chromaticNumber ↔ ¬ G.Colorable n := by
  rw [← chromaticNumber_le_iff_colorable, not_le]

private lemma le_chromaticNumber_iff_not_colorable {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn : n ≠ 0) : n ≤ G.chromaticNumber ↔ ¬ G.Colorable (n - 1) := by
  let n + 1 := n
  simp [ENat.add_one_le_iff, lt_chromaticNumber_iff_not_colorable]

end SimpleGraph

namespace Erdos917Disproof

open SimpleGraph

-- ### Section 1: Coloring and criticality helpers

private structure IsMyCrit {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop where
  not_colorable : ¬ G.Colorable (r - 1)
  deleteVert_colorable : ∀ v : V, (G.induce {x : V | x ≠ v}).Colorable (r - 1)
  deleteEdge_colorable : ∀ u w : V, G.Adj u w → (G.deleteEdges {s(u, w)}).Colorable (r - 1)

private lemma card_ne_fin {r : ℕ} (α : Fin r) :
    Fintype.card {x : Fin r // x ≠ α} = r - 1 := by
  have h1 : Fintype.card {x : Fin r // x = α} = 1 := Fintype.card_unique
  rw [Fintype.card_subtype_compl, h1, Fintype.card_fin]

private lemma coloring_surj_of_not_colorable {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hnc : ¬ G.Colorable (r - 1)) (c : G.Coloring (Fin r)) :
    Function.Surjective c := by
  intro α
  by_contra hno
  push Not at hno
  have hcard : Fintype.card {x : Fin r // x ≠ α} = r - 1 := by
    exact card_ne_fin _
  let e : {x : Fin r // x ≠ α} ≃ Fin (r - 1) := Fintype.equivFinOfCardEq hcard
  apply hnc
  refine ⟨Coloring.mk (fun v => e ⟨c v, hno v⟩) ?_⟩
  intro u w hadj heq
  exact c.valid hadj (congrArg Subtype.val (e.injective heq))

private lemma coloring_avoid_one {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hc : G.Colorable (r - 1)) (α : Fin r) :
    ∃ c : G.Coloring (Fin r), ∀ x, c x ≠ α := by
  rcases hc with ⟨c0⟩
  have hcard : Fintype.card {x : Fin r // x ≠ α} = r - 1 := by
    exact card_ne_fin _
  let e : Fin (r - 1) ≃ {x : Fin r // x ≠ α} := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨Coloring.mk (fun v => (e (c0 v)).1) ?_, fun v => (e (c0 v)).2⟩
  intro u w hadj heq
  exact c0.valid hadj (e.injective (Subtype.ext heq))

private lemma coloring_avoid_two {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hc : G.Colorable (r - 2)) {α β : Fin r} (hab : α ≠ β) :
    ∃ c : G.Coloring (Fin r), ∀ x, c x ≠ α ∧ c x ≠ β := by
  rcases hc with ⟨c0⟩
  have hcard : Fintype.card {x : Fin r // x ∉ ({α, β} : Finset (Fin r))} = r - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hab, Fintype.card_fin]
  let e : Fin (r - 2) ≃ {x : Fin r // x ∉ ({α, β} : Finset (Fin r))} :=
    (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨Coloring.mk (fun v => (e (c0 v)).1) ?_, fun v => ?_⟩
  · intro u w hadj heq
    exact c0.valid hadj (e.injective (Subtype.ext heq))
  · have hm := (e (c0 v)).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact hm

private lemma coloring_unique_vertex {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    {v₀ : V} (hv : (G.induce {x : V | x ≠ v₀}).Colorable (r - 1)) (α : Fin r) :
    ∃ c : G.Coloring (Fin r), ∀ x, c x = α ↔ x = v₀ := by
  obtain ⟨c0, havoid⟩ := coloring_avoid_one hv α
  let φ : V → Fin r := fun x => if h : x = v₀ then α else c0 ⟨x, h⟩
  refine ⟨Coloring.mk φ ?_, fun x => ?_⟩
  · intro u w hadj
    by_cases hu : u = v₀
    · subst hu
      have hw : w ≠ u := (G.ne_of_adj hadj).symm
      change (if h : u = u then α else c0 ⟨u, h⟩) ≠ (if h : w = u then α else c0 ⟨w, h⟩)
      rw [dif_pos rfl, dif_neg hw]
      exact (havoid ⟨w, hw⟩).symm
    · by_cases hw : w = v₀
      · subst hw
        change (if h : u = w then α else c0 ⟨u, h⟩) ≠ (if h : w = w then α else c0 ⟨w, h⟩)
        rw [dif_neg hu, dif_pos rfl]
        exact havoid ⟨u, hu⟩
      · change (if h : u = v₀ then α else c0 ⟨u, h⟩) ≠ (if h : w = v₀ then α else c0 ⟨w, h⟩)
        rw [dif_neg hu, dif_neg hw]
        exact c0.valid hadj
  · change (if h : x = v₀ then α else c0 ⟨x, h⟩) = α ↔ x = v₀
    by_cases hx : x = v₀
    · rw [dif_pos hx]; exact ⟨fun _ => hx, fun _ => rfl⟩
    · rw [dif_neg hx]; exact ⟨fun h => False.elim (havoid ⟨x, hx⟩ h), fun h => False.elim (hx h)⟩

private lemma coloring_unique_vertex_avoid {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    {v₀ : V} (hv : (G.induce {x : V | x ≠ v₀}).Colorable (r - 2))
    {α β : Fin r} (hab : α ≠ β) :
    ∃ c : G.Coloring (Fin r), (∀ x, c x ≠ α) ∧ (∀ x, c x = β ↔ x = v₀) := by
  obtain ⟨c0, havoid⟩ := coloring_avoid_two hv hab
  let φ : V → Fin r := fun x => if h : x = v₀ then β else c0 ⟨x, h⟩
  refine ⟨Coloring.mk φ ?_, fun x => ?_, fun x => ?_⟩
  · intro u w hadj
    by_cases hu : u = v₀
    · subst hu
      have hw : w ≠ u := (G.ne_of_adj hadj).symm
      change (if h : u = u then β else c0 ⟨u, h⟩) ≠ (if h : w = u then β else c0 ⟨w, h⟩)
      rw [dif_pos rfl, dif_neg hw]
      exact (havoid ⟨w, hw⟩).2.symm
    · by_cases hw : w = v₀
      · subst hw
        change (if h : u = w then β else c0 ⟨u, h⟩) ≠ (if h : w = w then β else c0 ⟨w, h⟩)
        rw [dif_neg hu, dif_pos rfl]
        exact (havoid ⟨u, hu⟩).2
      · change (if h : u = v₀ then β else c0 ⟨u, h⟩) ≠ (if h : w = v₀ then β else c0 ⟨w, h⟩)
        rw [dif_neg hu, dif_neg hw]
        exact c0.valid hadj
  · change (if h : x = v₀ then β else c0 ⟨x, h⟩) ≠ α
    by_cases hx : x = v₀
    · rw [dif_pos hx]; exact hab.symm
    · rw [dif_neg hx]; exact (havoid ⟨x, hx⟩).1
  · change (if h : x = v₀ then β else c0 ⟨x, h⟩) = β ↔ x = v₀
    by_cases hx : x = v₀
    · rw [dif_pos hx]; exact ⟨fun _ => hx, fun _ => rfl⟩
    · rw [dif_neg hx]
      exact ⟨fun h => False.elim ((havoid ⟨x, hx⟩).2 h), fun h => False.elim (hx h)⟩

private lemma colorable_of_isMyCrit {V : Type*} [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r) (hG : IsMyCrit G r) : G.Colorable r := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨c, _⟩ := coloring_unique_vertex (hG.deleteVert_colorable v₀) ⟨0, hr⟩
  exact ⟨c⟩

private lemma isCritical_and_edge_of_colorings {V : Type*} [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hnc : ¬ G.Colorable (k - 1))
    (hedge : ∀ u w : V, G.Adj u w → (G.deleteEdges {s(u, w)}).Colorable (k - 1)) :
    G.IsCritical k ∧ ∀ e ∈ G.edgeSet, G.IsCriticalEdge e := by
  have hcolk : G.Colorable k := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨w₀, hadj₀⟩ := hno_iso v₀
    obtain ⟨c0⟩ := hedge v₀ w₀ hadj₀
    let φ : V → Fin k := fun x =>
      if x = v₀ then ⟨k - 1, by omega⟩ else ⟨(c0 x).1, by have := (c0 x).2; omega⟩
    refine ⟨Coloring.mk φ ?_⟩
    intro u w hadj
    by_cases hu : u = v₀
    · subst hu
      have hw : w ≠ u := (G.ne_of_adj hadj).symm
      simp only [φ, if_pos rfl, if_neg hw, ne_eq, Fin.mk.injEq]
      have := (c0 w).2
      omega
    · by_cases hw : w = v₀
      · subst hw
        simp only [φ, if_neg hu, if_pos rfl, ne_eq, Fin.mk.injEq]
        have := (c0 u).2
        omega
      · simp only [φ, if_neg hu, if_neg hw, ne_eq, Fin.mk.injEq]
        have hne_edge : s(u, w) ≠ s(v₀, w₀) := by
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hu rfl
          · exact hw rfl
        have hadj' : (G.deleteEdges {s(v₀, w₀)}).Adj u w := by
          simp [SimpleGraph.deleteEdges_adj, hadj, hne_edge]
        exact Fin.val_ne_of_ne (c0.valid hadj')
  have hchr : G.chromaticNumber = k := by
    apply le_antisymm
    · exact hcolk.chromaticNumber_le
    · rw [SimpleGraph.le_chromaticNumber_iff_not_colorable (by omega)]
      exact hnc
  have htop_chr : (⊤ : G.Subgraph).coe.chromaticNumber = k := by
    rw [← hchr]
    apply le_antisymm
    · exact SimpleGraph.chromaticNumber_mono_of_hom ⟨fun x => x.1, fun h => h⟩
    · exact SimpleGraph.chromaticNumber_mono_of_hom ⟨fun x => ⟨x, trivial⟩, fun h => h⟩
  refine ⟨⟨hchr, fun v => ?_⟩, fun e he => ?_⟩
  · change ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber <
      (⊤ : G.Subgraph).coe.chromaticNumber
    rw [htop_chr]
    obtain ⟨w, hadj⟩ := hno_iso v
    obtain ⟨c0⟩ := hedge v w hadj
    have hdv : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Colorable (k - 1) := by
      refine ⟨Coloring.mk (fun x => c0 x.1) ?_⟩
      intro x y hxy
      have hxne : x.1 ≠ v := x.2.2
      have hyne : y.1 ≠ v := y.2.2
      have hne_e : s(x.1, y.1) ≠ s(v, w) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hxne h1
        · exact hyne h2
      have hadj' : (G.deleteEdges {s(v, w)}).Adj x.1 y.1 := by
        refine (SimpleGraph.deleteEdges_adj.mpr ⟨?_, ?_⟩)
        · exact ((⊤ : G.Subgraph).deleteVerts {v}).adj_sub
            (show ((⊤ : G.Subgraph).deleteVerts {v}).Adj x.1 y.1 from hxy)
        · simpa using hne_e
      exact c0.valid hadj'
    calc ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber
        ≤ ((k - 1 : ℕ) : ℕ∞) := hdv.chromaticNumber_le
      _ < (k : ℕ∞) := by exact_mod_cast (by omega : k - 1 < k)
  · change (G.deleteEdges {e}).chromaticNumber < G.chromaticNumber
    rw [hchr]
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : G.Adj u w := he
      have hcol := hedge u w hadj
      calc (G.deleteEdges {s(u, w)}).chromaticNumber
          ≤ ((k - 1 : ℕ) : ℕ∞) := hcol.chromaticNumber_le
        _ < (k : ℕ∞) := by exact_mod_cast (by omega : k - 1 < k)

private lemma transport_to_fin {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hnc : ¬ G.Colorable (k - 1))
    (hedge : ∀ u w : V, G.Adj u w → (G.deleteEdges {s(u, w)}).Colorable (k - 1)) :
    ∃ G' : SimpleGraph (Fin (Fintype.card V)),
      (G'.IsCritical k ∧ ∀ e ∈ G'.edgeSet, G'.IsCriticalEdge e) ∧
      G'.edgeSet.ncard = G.edgeSet.ncard := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  have hne : Nonempty (Fin (Fintype.card V)) := ⟨e (Classical.arbitrary V)⟩
  have hno_iso' : ∀ v, ∃ w, G'.Adj v w := by
    intro v
    obtain ⟨w, hw⟩ := hno_iso (e.symm v)
    exact ⟨e w, by simpa [G'] using hw⟩
  have hnc' : ¬ G'.Colorable (k - 1) := by
    intro ⟨c⟩
    exact hnc ⟨Coloring.mk (fun x => c (e x)) (fun h => c.valid (by simpa [G'] using h))⟩
  have hedge' : ∀ u w, G'.Adj u w → (G'.deleteEdges {s(u, w)}).Colorable (k - 1) := by
    intro u w hadj
    obtain ⟨c⟩ := hedge (e.symm u) (e.symm w) hadj
    refine ⟨Coloring.mk (fun x => c (e.symm x)) ?_⟩
    intro x y hxy
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy
    apply c.valid
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨hxy.1, fun heq => hxy.2 ?_⟩
    rw [Sym2.eq_iff] at heq ⊢
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨e.symm.injective h1, e.symm.injective h2⟩
    · right; exact ⟨e.symm.injective h1, e.symm.injective h2⟩
  refine ⟨G', isCritical_and_edge_of_colorings hk hno_iso' hnc' hedge', ?_⟩
  have himg : Sym2.map e '' G.edgeSet = G'.edgeSet := by
    ext s
    induction s using Sym2.ind with
    | _ u w =>
      constructor
      · rintro ⟨t, ht, hst⟩
        induction t using Sym2.ind with
        | _ a b =>
          have hpair : s(e a, e b) = s(u, w) := hst
          rw [Sym2.eq_iff] at hpair
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [G'] using ht
          · simpa [G'] using ht.symm
      · intro hs
        refine ⟨s(e.symm u, e.symm w), hs, ?_⟩
        simp
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

-- ### Section 2: Odd cycles and complete joins

private def oddCycle (m : ℕ) : SimpleGraph (Fin m) where
  Adj u w := u ≠ w ∧ ((u.1 + 1) % m = w.1 ∨ (w.1 + 1) % m = u.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def distMod (m : ℕ) (b x : Fin m) : ℕ := (x.1 + m - b.1) % m

private lemma distMod_self {m : ℕ} (b : Fin m) : distMod m b b = 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 b)
  change (b.1 + m - b.1) % m = 0
  have : b.1 + m - b.1 = m := by omega
  rw [this, Nat.mod_self]

private lemma distMod_inj {m : ℕ} (b x y : Fin m) (h : distMod m b x = distMod m b y) :
    x = y := by
  apply Fin.ext
  change (x.1 + m - b.1) % m = (y.1 + m - b.1) % m at h
  by_cases hx : b.1 ≤ x.1 <;> by_cases hy : b.1 ≤ y.1
  · have hx1 : x.1 + m - b.1 = m + (x.1 - b.1) := by omega
    have hy1 : y.1 + m - b.1 = m + (y.1 - b.1) := by omega
    rw [hx1, hy1, Nat.add_mod_left, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · have hx1 : x.1 + m - b.1 = m + (x.1 - b.1) := by omega
    rw [hx1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h
    omega
  · have hy1 : y.1 + m - b.1 = m + (y.1 - b.1) := by omega
    rw [hy1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

private lemma distMod_step {m : ℕ} (b x y : Fin m) (h : (x.1 + 1) % m = y.1) :
    (distMod m b x + 1) % m = distMod m b y := by
  change ((x.1 + m - b.1) % m + 1) % m = (y.1 + m - b.1) % m
  rw [Nat.mod_add_mod]
  by_cases hx : x.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hx] at h
    have : x.1 + m - b.1 + 1 = y.1 + m - b.1 := by omega
    rw [this]
  · have hx1 : x.1 + 1 = m := by omega
    rw [hx1, Nat.mod_self] at h
    have : x.1 + m - b.1 + 1 = m + (y.1 + m - b.1) := by omega
    rw [this, Nat.add_mod_left]

private lemma oddCycle_isMyCrit (m : ℕ) (hm : Odd m) (hm3 : 3 ≤ m) :
    IsMyCrit (oddCycle m) 3 := by
  have hm0 : 0 < m := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- Not 2-colorable
    intro ⟨c⟩
    set c0 : Fin 2 := c ⟨0, hm0⟩
    have hstep : ∀ i (hi : i < m), (c ⟨i, hi⟩ = c0) ↔ i % 2 = 0 := by
      intro i
      induction i with
      | zero => intro _; simp [c0]
      | succ j ih =>
        intro hj
        have hj' : j < m := by omega
        have hadj : (oddCycle m).Adj ⟨j, hj'⟩ ⟨j + 1, hj⟩ :=
          ⟨by simp [Fin.ext_iff], Or.inl (Nat.mod_eq_of_lt hj)⟩
        have hne : c ⟨j + 1, hj⟩ ≠ c ⟨j, hj'⟩ := (c.valid hadj).symm
        have hih := ih hj'
        have h2 : ∀ a b d : Fin 2, a ≠ b → (a = d ↔ b ≠ d) := by decide
        rw [h2 _ _ c0 hne, ne_eq, hih]
        omega
    have hlast := hstep (m - 1) (by omega)
    have heven : (m - 1) % 2 = 0 := by rcases hm with ⟨k, rfl⟩; omega
    have hwrap : (oddCycle m).Adj ⟨m - 1, by omega⟩ ⟨0, hm0⟩ := by
      refine ⟨by simp [Fin.ext_iff]; omega, Or.inl ?_⟩
      have : m - 1 + 1 = m := by omega
      rw [this, Nat.mod_self]
    exact c.valid hwrap (hlast.mpr heven)
  · -- Deleting any vertex is 2-colorable
    intro v
    refine ⟨Coloring.mk (fun x => ⟨distMod m v x.1 % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
    intro x y hxy
    have hdx_pos : 0 < distMod m v x.1 := by
      by_contra h0
      exact x.2 (distMod_inj v x.1 v (by rw [distMod_self]; omega))
    have hdy_pos : 0 < distMod m v y.1 := by
      by_contra h0
      exact y.2 (distMod_inj v y.1 v (by rw [distMod_self]; omega))
    have hdx_lt : distMod m v x.1 < m := Nat.mod_lt _ hm0
    have hdy_lt : distMod m v y.1 < m := Nat.mod_lt _ hm0
    simp only [ne_eq, Fin.mk.injEq]
    rcases hxy.2 with h1 | h1
    · have hs := distMod_step v x.1 y.1 h1
      by_cases hlt : distMod m v x.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hs; omega
      · have heq : distMod m v x.1 + 1 = m := by omega
        rw [heq, Nat.mod_self] at hs; omega
    · have hs := distMod_step v y.1 x.1 h1
      by_cases hlt : distMod m v y.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hs; omega
      · have heq : distMod m v y.1 + 1 = m := by omega
        rw [heq, Nat.mod_self] at hs; omega
  · -- Deleting any edge is 2-colorable
    intro u w hadj
    have horient : ∃ a b : Fin m, s(u, w) = s(a, b) ∧ (a.1 + 1) % m = b.1 := by
      rcases hadj.2 with h | h
      · exact ⟨u, w, rfl, h⟩
      · exact ⟨w, u, Sym2.eq_swap, h⟩
    rcases horient with ⟨a, b, hsab, hab⟩
    rw [hsab]
    have hd_a : distMod m b a = m - 1 := by
      have hs := distMod_step b a b hab
      rw [distMod_self] at hs
      have hlt : distMod m b a < m := Nat.mod_lt _ hm0
      by_cases h1 : distMod m b a + 1 < m
      · rw [Nat.mod_eq_of_lt h1] at hs; omega
      · omega
    refine ⟨Coloring.mk (fun x => ⟨distMod m b x % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
    intro x y hxy
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy
    rcases hxy with ⟨hadj_xy, hne_e⟩
    have hdx_lt : distMod m b x < m := Nat.mod_lt _ hm0
    have hdy_lt : distMod m b y < m := Nat.mod_lt _ hm0
    simp only [ne_eq, Fin.mk.injEq]
    rcases hadj_xy.2 with h1 | h1
    · have hs := distMod_step b x y h1
      by_cases hlt : distMod m b x + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hs; omega
      · have hdxm : distMod m b x = m - 1 := by omega
        have hdy0 : distMod m b y = 0 := by
          have : distMod m b x + 1 = m := by omega
          rw [this, Nat.mod_self] at hs; exact hs.symm
        exfalso
        apply hne_e
        rw [distMod_inj b x a (hdxm.trans hd_a.symm),
          distMod_inj b y b (hdy0.trans (distMod_self b).symm)]
    · have hs := distMod_step b y x h1
      by_cases hlt : distMod m b y + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hs; omega
      · have hdym : distMod m b y = m - 1 := by omega
        have hdx0 : distMod m b x = 0 := by
          have : distMod m b y + 1 = m := by omega
          rw [this, Nat.mod_self] at hs; exact hs.symm
        exfalso
        apply hne_e
        rw [distMod_inj b y a (hdym.trans hd_a.symm),
          distMod_inj b x b (hdx0.trans (distMod_self b).symm), Sym2.eq_swap]

private def joinComplete (p : ℕ) {V : Type*} (B : SimpleGraph V) :
    SimpleGraph (Fin p ⊕ V) where
  Adj u w := match u, w with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr x, Sum.inr y => B.Adj x y
  symm := ⟨fun u w h => by cases u <;> cases w <;> simp_all [SimpleGraph.adj_comm, ne_comm]⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl _ => exact h rfl
    | inr x => exact B.loopless.irrefl x h⟩

private lemma joinComplete_no_isolated (p : ℕ) (hp : 1 ≤ p) {V : Type*} [Nonempty V]
    (B : SimpleGraph V) (u : Fin p ⊕ V) : ∃ w, (joinComplete p B).Adj u w := by
  cases u with
  | inl _ => exact ⟨Sum.inr (Classical.arbitrary V), trivial⟩
  | inr _ => exact ⟨Sum.inl ⟨0, hp⟩, trivial⟩

private lemma joinComplete_deleteCross {p q : ℕ} (hq : 1 ≤ q) {V : Type*} [DecidableEq V]
    {B : SimpleGraph V} (hB : IsMyCrit B q) (i : Fin p) (y : V) :
    ((joinComplete p B).deleteEdges {s(Sum.inl i, Sum.inr y)}).Colorable (p + q - 1) := by
  have hp : 1 ≤ p := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i))
  obtain ⟨cB⟩ := hB.deleteVert_colorable y
  have hcard : Fintype.card {x : Fin p // x ≠ i} = p - 1 := by
    exact card_ne_fin _
  let e : {x : Fin p // x ≠ i} ≃ Fin (p - 1) := Fintype.equivFinOfCardEq hcard
  let φ : Fin p ⊕ V → Fin (p + q - 1) := fun x => match x with
    | Sum.inl t =>
      if ht : t = i then ⟨0, by omega⟩
      else ⟨1 + (e ⟨t, ht⟩).1, by have := (e ⟨t, ht⟩).2; omega⟩
    | Sum.inr z =>
      if hz : z = y then ⟨0, by omega⟩
      else ⟨p + (cB ⟨z, hz⟩).1, by have := (cB ⟨z, hz⟩).2; omega⟩
  refine ⟨Coloring.mk φ ?_⟩
  intro a b hab
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab
  rcases hab with ⟨hab_adj, hne_e⟩
  cases a <;> cases b
  · rename_i t1 t2
    by_cases h1 : t1 = i <;> by_cases h2 : t2 = i
    · exfalso; exact hab_adj (h1.trans h2.symm)
    · simp only [φ, dif_pos h1, dif_neg h2, ne_eq, Fin.mk.injEq]; omega
    · simp only [φ, dif_neg h1, dif_pos h2, ne_eq, Fin.mk.injEq]; omega
    · simp only [φ, dif_neg h1, dif_neg h2, ne_eq, Fin.mk.injEq]
      intro heq
      have hval : (e ⟨t1, h1⟩).1 = (e ⟨t2, h2⟩).1 := by omega
      exact hab_adj (congrArg Subtype.val (e.injective (Fin.ext hval)))
  · rename_i t1 z2
    by_cases h1 : t1 = i <;> by_cases h2 : z2 = y
    · exfalso; subst h1; subst h2; exact hne_e rfl
    · simp only [φ, dif_pos h1, dif_neg h2, ne_eq, Fin.mk.injEq]; omega
    · simp only [φ, dif_neg h1, dif_pos h2, ne_eq, Fin.mk.injEq]; omega
    · simp only [φ, dif_neg h1, dif_neg h2, ne_eq, Fin.mk.injEq]
      have := (e ⟨t1, h1⟩).2; omega
  · rename_i z1 t2
    by_cases h1 : z1 = y <;> by_cases h2 : t2 = i
    · exfalso; subst h1; subst h2; exact hne_e Sym2.eq_swap
    · simp only [φ, dif_pos h1, dif_neg h2, ne_eq, Fin.mk.injEq]; omega
    · simp only [φ, dif_neg h1, dif_pos h2, ne_eq, Fin.mk.injEq]; omega
    · simp only [φ, dif_neg h1, dif_neg h2, ne_eq, Fin.mk.injEq]
      have := (e ⟨t2, h2⟩).2; omega
  · rename_i z1 z2
    by_cases h1 : z1 = y <;> by_cases h2 : z2 = y
    · exfalso; exact B.ne_of_adj hab_adj (h1.trans h2.symm)
    · simp only [φ, dif_pos h1, dif_neg h2, ne_eq, Fin.mk.injEq]; omega
    · simp only [φ, dif_neg h1, dif_pos h2, ne_eq, Fin.mk.injEq]; omega
    · simp only [φ, dif_neg h1, dif_neg h2, ne_eq, Fin.mk.injEq]
      intro heq
      have hval : (cB ⟨z1, h1⟩).1 = (cB ⟨z2, h2⟩).1 := by omega
      exact cB.valid (show (B.induce {x | x ≠ y}).Adj ⟨z1, h1⟩ ⟨z2, h2⟩ from hab_adj)
        (Fin.ext hval)

private lemma joinComplete_isMyCrit (p q : ℕ) (hq : 1 ≤ q) {V : Type*} [DecidableEq V] [Nonempty V]
    {B : SimpleGraph V} (hB : IsMyCrit B q) :
    IsMyCrit (joinComplete p B) (p + q) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Not (p + q - 1)-colorable
    intro ⟨c⟩
    let S : Finset (Fin (p + q - 1)) := Finset.univ.image (fun i : Fin p => c (Sum.inl i))
    have hinj : Function.Injective (fun i : Fin p => c (Sum.inl i)) := by
      intro i j hij
      by_contra hne
      exact c.valid (show (joinComplete p B).Adj (Sum.inl i) (Sum.inl j) from hne) hij
    have hScard : S.card = p := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hcomp_card : Fintype.card {x : Fin (p + q - 1) // x ∉ S} = q - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hScard, Fintype.card_fin]
      omega
    let e : {x : Fin (p + q - 1) // x ∉ S} ≃ Fin (q - 1) := Fintype.equivFinOfCardEq hcomp_card
    have hnotmem : ∀ y : V, c (Sum.inr y) ∉ S := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨i, -, hi⟩
      exact c.valid (show (joinComplete p B).Adj (Sum.inl i) (Sum.inr y) from trivial) hi
    apply hB.not_colorable
    refine ⟨Coloring.mk (fun y => e ⟨c (Sum.inr y), hnotmem y⟩) ?_⟩
    intro x y hxy heq
    exact c.valid (show (joinComplete p B).Adj (Sum.inr x) (Sum.inr y) from hxy)
      (congrArg Subtype.val (e.injective heq))
  · -- Deleting any vertex is (p + q - 1)-colorable
    intro v
    cases v with
    | inl i₀ =>
      have hp : 1 ≤ p := Nat.succ_le_of_lt
        (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i₀))
      obtain ⟨cB⟩ := colorable_of_isMyCrit hq hB
      have hcard : Fintype.card {i : Fin p // i ≠ i₀} = p - 1 := by
        exact card_ne_fin _
      let e : {i : Fin p // i ≠ i₀} ≃ Fin (p - 1) := Fintype.equivFinOfCardEq hcard
      refine ⟨Coloring.mk (fun x => match h : x.1 with
        | Sum.inl i =>
          have hi : i ≠ i₀ := fun heq => x.2 (by rw [h, heq])
          ⟨(e ⟨i, hi⟩).1, by have := (e ⟨i, hi⟩).2; omega⟩
        | Sum.inr y =>
          ⟨p - 1 + (cB y).1, by have := (cB y).2; omega⟩) ?_⟩
      intro u w hadj
      rcases u with ⟨i1 | y1, hu⟩ <;> rcases w with ⟨i2 | y2, hw⟩ <;>
        simp only [ne_eq, Fin.mk.injEq]
      · intro heq
        have h1 : i1 ≠ i₀ := fun h => hu (by simp [h])
        have h2 : i2 ≠ i₀ := fun h => hw (by simp [h])
        exact hadj (congrArg Subtype.val (e.injective (Fin.ext heq)))
      · have h1 : i1 ≠ i₀ := fun h => hu (by simp [h])
        have := (e ⟨i1, h1⟩).2; omega
      · have h2 : i2 ≠ i₀ := fun h => hw (by simp [h])
        have := (e ⟨i2, h2⟩).2; omega
      · intro heq
        exact cB.valid hadj (Fin.ext (by omega))
    | inr y₀ =>
      obtain ⟨cB⟩ := hB.deleteVert_colorable y₀
      refine ⟨Coloring.mk (fun x => match h : x.1 with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr y =>
          have hy : y ≠ y₀ := fun heq => x.2 (by rw [h, heq])
          ⟨p + (cB ⟨y, hy⟩).1, by have := (cB ⟨y, hy⟩).2; omega⟩) ?_⟩
      intro u w hadj
      rcases u with ⟨i1 | y1, hu⟩ <;> rcases w with ⟨i2 | y2, hw⟩ <;>
        simp only [ne_eq, Fin.mk.injEq]
      · exact Fin.val_ne_of_ne hadj
      · omega
      · omega
      · intro heq
        have h1 : y1 ≠ y₀ := fun h => hu (by simp [h])
        have h2 : y2 ≠ y₀ := fun h => hw (by simp [h])
        have hval : (cB ⟨y1, h1⟩).1 = (cB ⟨y2, h2⟩).1 := by omega
        exact cB.valid (show (B.induce {x | x ≠ y₀}).Adj ⟨y1, h1⟩ ⟨y2, h2⟩ from hadj)
          (Fin.ext hval)
  · -- Deleting any edge is (p + q - 1)-colorable
    intro u w hadj
    cases u with
    | inl i =>
      cases w with
      | inl j =>
        have hp : 1 ≤ p := Nat.succ_le_of_lt
          (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i))
        have hij : i ≠ j := hadj
        obtain ⟨cB⟩ := colorable_of_isMyCrit hq hB
        have hcard : Fintype.card {x : Fin p // x ≠ j} = p - 1 := by
          exact card_ne_fin _
        let e : {x : Fin p // x ≠ j} ≃ Fin (p - 1) := Fintype.equivFinOfCardEq hcard
        let φ : Fin p ⊕ V → Fin (p + q - 1) := fun x => match x with
          | Sum.inl t =>
            if ht : t = j then ⟨(e ⟨i, hij⟩).1, by have := (e ⟨i, hij⟩).2; omega⟩
            else ⟨(e ⟨t, ht⟩).1, by have := (e ⟨t, ht⟩).2; omega⟩
          | Sum.inr y => ⟨p - 1 + (cB y).1, by have := (cB y).2; omega⟩
        refine ⟨Coloring.mk φ ?_⟩
        intro a b hab
        simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab
        rcases hab with ⟨hab_adj, hne_e⟩
        cases a <;> cases b
        · rename_i t1 t2
          by_cases h1 : t1 = j <;> by_cases h2 : t2 = j
          · exfalso; exact hab_adj (h1.trans h2.symm)
          · simp only [φ, dif_pos h1, dif_neg h2, ne_eq, Fin.mk.injEq]
            intro heq
            have : i = t2 := congrArg Subtype.val (e.injective (Fin.ext heq))
            subst h1; subst this; exact hne_e Sym2.eq_swap
          · simp only [φ, dif_neg h1, dif_pos h2, ne_eq, Fin.mk.injEq]
            intro heq
            have : t1 = i := congrArg Subtype.val (e.injective (Fin.ext heq))
            subst h2; subst this; exact hne_e rfl
          · simp only [φ, dif_neg h1, dif_neg h2, ne_eq, Fin.mk.injEq]
            intro heq
            exact hab_adj (congrArg Subtype.val (e.injective (Fin.ext heq)))
        · rename_i t1 y2
          by_cases h1 : t1 = j
          · simp only [φ, dif_pos h1, ne_eq, Fin.mk.injEq]
            have := (e ⟨i, hij⟩).2; omega
          · simp only [φ, dif_neg h1, ne_eq, Fin.mk.injEq]
            have := (e ⟨t1, h1⟩).2; omega
        · rename_i y1 t2
          by_cases h2 : t2 = j
          · simp only [φ, dif_pos h2, ne_eq, Fin.mk.injEq]
            have := (e ⟨i, hij⟩).2; omega
          · simp only [φ, dif_neg h2, ne_eq, Fin.mk.injEq]
            have := (e ⟨t2, h2⟩).2; omega
        · simp only [φ, ne_eq, Fin.mk.injEq]
          intro heq
          exact cB.valid hab_adj (Fin.ext (by omega))
      | inr y => exact joinComplete_deleteCross hq hB i y
    | inr x =>
      cases w with
      | inl j =>
        rw [Sym2.eq_swap]
        exact joinComplete_deleteCross hq hB j x
      | inr y =>
        obtain ⟨cB⟩ := hB.deleteEdge_colorable x y hadj
        let φ : Fin p ⊕ V → Fin (p + q - 1) := fun v => match v with
          | Sum.inl i => ⟨i.1, by omega⟩
          | Sum.inr z => ⟨p + (cB z).1, by have := (cB z).2; omega⟩
        refine ⟨Coloring.mk φ ?_⟩
        intro a b hab
        simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab
        rcases hab with ⟨hab_adj, hne_e⟩
        rcases a with i1 | z1 <;> rcases b with i2 | z2 <;> simp only [φ, ne_eq, Fin.mk.injEq]
        · exact Fin.val_ne_of_ne hab_adj
        · omega
        · omega
        · intro heq
          have hne_xy : s(z1, z2) ≠ s(x, y) := by
            intro h
            apply hne_e
            rw [Sym2.eq_iff] at h ⊢
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left; exact ⟨rfl, rfl⟩
            · right; exact ⟨rfl, rfl⟩
          change B.Adj z1 z2 at hab_adj
          have hadj' : (B.deleteEdges {s(x, y)}).Adj z1 z2 := by
            simp [SimpleGraph.deleteEdges_adj, hab_adj, hne_xy]
          exact cB.valid hadj' (Fin.ext (by omega))

-- ### Section 3: Pegden's graph U(S, T) and Lemma 3

private def pegdenGraph {VS VT : Type*} (S : SimpleGraph VS) (T : SimpleGraph VT) :
    SimpleGraph (VS ⊕ VT ⊕ (VS × VT)) where
  Adj u w := match u, w with
    | Sum.inl x1, Sum.inl x2 => S.Adj x1 x2
    | Sum.inr (Sum.inl y1), Sum.inr (Sum.inl y2) => T.Adj y1 y2
    | Sum.inl x, Sum.inr (Sum.inr (x', _)) => x = x'
    | Sum.inr (Sum.inr (x', _)), Sum.inl x => x' = x
    | Sum.inr (Sum.inl y), Sum.inr (Sum.inr (_, y')) => y = y'
    | Sum.inr (Sum.inr (_, y')), Sum.inr (Sum.inl y) => y' = y
    | _, _ => False
  symm := ⟨fun u w h => by
    rcases u with x | y | ⟨x, y⟩ <;> rcases w with x' | y' | ⟨x', y'⟩ <;>
      simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u h => by
    rcases u with x | y | ⟨x, y⟩ <;> simp_all⟩

private lemma pegden_lemma3_1 {VS VT : Type*} [Nonempty VT]
    {S : SimpleGraph VS} {T : SimpleGraph VT} {r : ℕ}
    (hS : IsMyCrit S r) (hT : IsMyCrit T (r - 1))
    (c : (pegdenGraph S T).Coloring (Fin r)) (α β : Fin r) :
    ∃ a : VS × VT, c (Sum.inr (Sum.inr a)) ≠ α ∧ c (Sum.inr (Sum.inr a)) ≠ β := by
  by_contra hall
  push Not at hall
  let hS_col : S.Coloring (Fin r) :=
    Coloring.mk (fun x => c (Sum.inl x)) (fun h => c.valid h)
  have hsurj := coloring_surj_of_not_colorable hS.not_colorable hS_col
  obtain ⟨xα, hxα⟩ := hsurj α
  obtain ⟨xβ, hxβ⟩ := hsurj β
  change c (Sum.inl xα) = α at hxα
  change c (Sum.inl xβ) = β at hxβ
  by_cases hab : α = β
  · subst hab
    obtain ⟨y0⟩ := ‹Nonempty VT›
    have h1 := c.valid (show (pegdenGraph S T).Adj (Sum.inl xα)
      (Sum.inr (Sum.inr (xα, y0))) from rfl)
    have h2 := hall (xα, y0)
    have h3 : c (Sum.inr (Sum.inr (xα, y0))) = α := by
      by_contra hne; exact hne (h2 hne)
    exact h1 (hxα.trans h3.symm)
  · have hT_avoid : ∀ y : VT, c (Sum.inr (Sum.inl y)) ≠ α ∧ c (Sum.inr (Sum.inl y)) ≠ β := by
      intro y
      have ha1 : c (Sum.inr (Sum.inr (xα, y))) ≠ α := by
        intro heq
        exact c.valid (show (pegdenGraph S T).Adj (Sum.inl xα)
          (Sum.inr (Sum.inr (xα, y))) from rfl) (hxα.trans heq.symm)
      have ha2 : c (Sum.inr (Sum.inr (xα, y))) = β := hall (xα, y) ha1
      have hyβ : c (Sum.inr (Sum.inl y)) ≠ β := by
        intro heq
        exact c.valid (show (pegdenGraph S T).Adj (Sum.inr (Sum.inl y))
          (Sum.inr (Sum.inr (xα, y))) from rfl) (heq.trans ha2.symm)
      have hb1 : c (Sum.inr (Sum.inr (xβ, y))) ≠ β := by
        intro heq
        exact c.valid (show (pegdenGraph S T).Adj (Sum.inl xβ)
          (Sum.inr (Sum.inr (xβ, y))) from rfl) (hxβ.trans heq.symm)
      have hb2 : c (Sum.inr (Sum.inr (xβ, y))) = α := by
        by_contra hne
        exact hb1 (hall (xβ, y) hne)
      have hyα : c (Sum.inr (Sum.inl y)) ≠ α := by
        intro heq
        exact c.valid (show (pegdenGraph S T).Adj (Sum.inr (Sum.inl y))
          (Sum.inr (Sum.inr (xβ, y))) from rfl) (heq.trans hb2.symm)
      exact ⟨hyα, hyβ⟩
    have hcard : Fintype.card {x : Fin r // x ∉ ({α, β} : Finset (Fin r))} = r - 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hab, Fintype.card_fin]
    let e : {x : Fin r // x ∉ ({α, β} : Finset (Fin r))} ≃ Fin (r - 2) :=
      Fintype.equivFinOfCardEq hcard
    have hTnc : ¬ T.Colorable (r - 2) := by
      simpa [Nat.sub_sub] using hT.not_colorable
    apply hTnc
    refine ⟨Coloring.mk (fun y => e ⟨c (Sum.inr (Sum.inl y)), by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact hT_avoid y⟩) ?_⟩
    intro y1 y2 hy heq
    exact c.valid (show (pegdenGraph S T).Adj (Sum.inr (Sum.inl y1))
      (Sum.inr (Sum.inl y2)) from hy) (congrArg Subtype.val (e.injective heq))

private lemma pegden_lemma3_2 {VS VT : Type*} [DecidableEq VS] [DecidableEq VT]
    {S : SimpleGraph VS} {T : SimpleGraph VT} {r : ℕ}
    (hS : IsMyCrit S r) (hT : IsMyCrit T (r - 1))
    (a₀ : VS × VT) {α β γ : Fin r} (hab : α ≠ β) (hag : α ≠ γ) (hbg : β ≠ γ) :
    ∃ c : (pegdenGraph S T).Coloring (Fin r),
      (∀ a : VS × VT, c (Sum.inr (Sum.inr a)) = α ∨
        c (Sum.inr (Sum.inr a)) = β ∨ c (Sum.inr (Sum.inr a)) = γ) ∧
      (∀ a : VS × VT, c (Sum.inr (Sum.inr a)) = γ ↔ a = a₀) := by
  obtain ⟨cS, hcS⟩ := coloring_unique_vertex (hS.deleteVert_colorable a₀.1) α
  have hTd : (T.induce {y : VT | y ≠ a₀.2}).Colorable (r - 2) := by
    simpa [Nat.sub_sub] using hT.deleteVert_colorable a₀.2
  obtain ⟨cT, hcT_av, hcT_uniq⟩ := coloring_unique_vertex_avoid hTd hab
  let φ : VS ⊕ VT ⊕ (VS × VT) → Fin r := fun u => match u with
    | Sum.inl x => cS x
    | Sum.inr (Sum.inl y) => cT y
    | Sum.inr (Sum.inr (x, y)) =>
      if x ≠ a₀.1 then α else if y ≠ a₀.2 then β else γ
  have hvalid : ∀ {u w}, (pegdenGraph S T).Adj u w → φ u ≠ φ w := by
    intro u w hadj
    rcases u with x1 | y1 | ⟨x1, y1⟩ <;> rcases w with x2 | y2 | ⟨x2, y2⟩
    · exact cS.valid hadj
    · exact False.elim hadj
    · change x1 = x2 at hadj; subst hadj
      simp only [φ]
      split_ifs with h1 h2
      · exact fun heq => h1 ((hcS x1).mp heq)
      · rw [(hcS x1).mpr (not_not.mp h1)]; exact hab
      · rw [(hcS x1).mpr (not_not.mp h1)]; exact hag
    · exact False.elim hadj
    · exact cT.valid hadj
    · change y1 = y2 at hadj; subst hadj
      simp only [φ]
      split_ifs with h1 h2
      · exact hcT_av y1
      · exact fun heq => h2 ((hcT_uniq y1).mp heq)
      · rw [(hcT_uniq y1).mpr (not_not.mp h2)]; exact hbg
    · change x1 = x2 at hadj; subst hadj
      simp only [φ]
      split_ifs with h1 h2
      · exact fun heq => h1 ((hcS x1).mp heq.symm)
      · rw [(hcS x1).mpr (not_not.mp h1)]; exact hab.symm
      · rw [(hcS x1).mpr (not_not.mp h1)]; exact hag.symm
    · change y1 = y2 at hadj; subst hadj
      simp only [φ]
      split_ifs with h1 h2
      · exact (hcT_av y1).symm
      · exact fun heq => h2 ((hcT_uniq y1).mp heq.symm)
      · rw [(hcT_uniq y1).mpr (not_not.mp h2)]; exact hbg.symm
    · exact False.elim hadj
  refine ⟨Coloring.mk φ hvalid, ?_, ?_⟩
  · rintro ⟨x, y⟩
    change φ (Sum.inr (Sum.inr (x, y))) = α ∨ φ (Sum.inr (Sum.inr (x, y))) = β ∨
      φ (Sum.inr (Sum.inr (x, y))) = γ
    simp only [φ]; split_ifs <;> simp
  · rintro ⟨x, y⟩
    change φ (Sum.inr (Sum.inr (x, y))) = γ ↔ (x, y) = a₀
    simp only [φ, Prod.ext_iff]
    by_cases hx : x = a₀.1 <;> by_cases hy : y = a₀.2 <;> simp [hx, hy, hag, hbg]

private lemma pegden_lemma3_3 {VS VT : Type*} [DecidableEq VS] [DecidableEq VT]
    [Nonempty VS] [Nonempty VT]
    {S : SimpleGraph VS} {T : SimpleGraph VT} {r : ℕ} (hr : 3 ≤ r)
    (hS : IsMyCrit S r) (hT : IsMyCrit T (r - 1))
    {u w : VS ⊕ VT ⊕ (VS × VT)} (hadj : (pegdenGraph S T).Adj u w)
    {α β : Fin r} (hab : α ≠ β) :
    ∃ c : ((pegdenGraph S T).deleteEdges {s(u, w)}).Coloring (Fin r),
      ∀ a : VS × VT, c (Sum.inr (Sum.inr a)) = α ∨ c (Sum.inr (Sum.inr a)) = β := by
  have mk_S : ∀ (x₀ : VS) (y₀ : VT)
      (he : s(u, w) = s(Sum.inl x₀, Sum.inr (Sum.inr (x₀, y₀)))),
      ∃ c : ((pegdenGraph S T).deleteEdges {s(u, w)}).Coloring (Fin r),
        ∀ a : VS × VT, c (Sum.inr (Sum.inr a)) = α ∨ c (Sum.inr (Sum.inr a)) = β := by
    intro x₀ y₀ he
    rw [he]
    obtain ⟨cS, hcS⟩ := coloring_unique_vertex (hS.deleteVert_colorable x₀) α
    have hTd : (T.induce {y : VT | y ≠ y₀}).Colorable (r - 2) := by
      simpa [Nat.sub_sub] using hT.deleteVert_colorable y₀
    obtain ⟨cT, hcT_av, hcT_uniq⟩ := coloring_unique_vertex_avoid hTd hab
    let φ : VS ⊕ VT ⊕ (VS × VT) → Fin r := fun v => match v with
      | Sum.inl x => cS x
      | Sum.inr (Sum.inl y) => cT y
      | Sum.inr (Sum.inr (x, y)) => if x = x₀ ∧ y ≠ y₀ then β else α
    refine ⟨Coloring.mk φ ?_, fun ⟨x, y⟩ => by
      change (if x = x₀ ∧ y ≠ y₀ then β else α) = α ∨ (if x = x₀ ∧ y ≠ y₀ then β else α) = β
      split_ifs <;> simp⟩
    intro v1 v2 hv
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hv
    rcases hv with ⟨h12, hne_e⟩
    rcases v1 with x1 | y1 | ⟨x1, y1⟩ <;> rcases v2 with x2 | y2 | ⟨x2, y2⟩
    · exact cS.valid h12
    · exact False.elim h12
    · change x1 = x2 at h12; subst h12
      simp only [φ]
      by_cases hx : x1 = x₀
      · subst hx
        by_cases hy : y2 = y₀
        · subst hy; exfalso; exact hne_e rfl
        · rw [if_pos ⟨rfl, hy⟩, (hcS x1).mpr rfl]; exact hab
      · rw [if_neg (fun h => hx h.1)]
        exact fun heq => hx ((hcS x1).mp heq)
    · exact False.elim h12
    · exact cT.valid h12
    · change y1 = y2 at h12; subst h12
      simp only [φ]
      split_ifs with h
      · exact fun heq => h.2 ((hcT_uniq y1).mp heq)
      · exact hcT_av y1
    · change x1 = x2 at h12; subst h12
      simp only [φ]
      by_cases hx : x1 = x₀
      · subst hx
        by_cases hy : y1 = y₀
        · subst hy; exfalso; exact hne_e Sym2.eq_swap
        · rw [if_pos ⟨rfl, hy⟩, (hcS x1).mpr rfl]; exact hab.symm
      · rw [if_neg (fun h => hx h.1)]
        exact fun heq => hx ((hcS x1).mp heq.symm)
    · change y1 = y2 at h12; subst h12
      simp only [φ]
      split_ifs with h
      · exact fun heq => h.2 ((hcT_uniq y1).mp heq.symm)
      · exact (hcT_av y1).symm
    · exact False.elim h12
  have mk_T : ∀ (x₀ : VS) (y₀ : VT)
      (he : s(u, w) = s(Sum.inr (Sum.inl y₀), Sum.inr (Sum.inr (x₀, y₀)))),
      ∃ c : ((pegdenGraph S T).deleteEdges {s(u, w)}).Coloring (Fin r),
        ∀ a : VS × VT, c (Sum.inr (Sum.inr a)) = α ∨ c (Sum.inr (Sum.inr a)) = β := by
    intro x₀ y₀ he
    rw [he]
    obtain ⟨cS, hcS⟩ := coloring_unique_vertex (hS.deleteVert_colorable x₀) α
    have hTd : (T.induce {y : VT | y ≠ y₀}).Colorable (r - 2) := by
      simpa [Nat.sub_sub] using hT.deleteVert_colorable y₀
    obtain ⟨cT, hcT_av, hcT_uniq⟩ := coloring_unique_vertex_avoid hTd hab
    let φ : VS ⊕ VT ⊕ (VS × VT) → Fin r := fun v => match v with
      | Sum.inl x => cS x
      | Sum.inr (Sum.inl y) => cT y
      | Sum.inr (Sum.inr (x, _)) => if x = x₀ then β else α
    refine ⟨Coloring.mk φ ?_, fun ⟨x, _⟩ => by
      change (if x = x₀ then β else α) = α ∨ (if x = x₀ then β else α) = β
      split_ifs <;> simp⟩
    intro v1 v2 hv
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hv
    rcases hv with ⟨h12, hne_e⟩
    rcases v1 with x1 | y1 | ⟨x1, y1⟩ <;> rcases v2 with x2 | y2 | ⟨x2, y2⟩
    · exact cS.valid h12
    · exact False.elim h12
    · change x1 = x2 at h12; subst h12
      simp only [φ]
      split_ifs with hx
      · subst hx; rw [(hcS x1).mpr rfl]; exact hab
      · exact fun heq => hx ((hcS x1).mp heq)
    · exact False.elim h12
    · exact cT.valid h12
    · change y1 = y2 at h12; subst h12
      simp only [φ]
      split_ifs with hx
      · subst hx
        by_cases hy : y1 = y₀
        · subst hy; exfalso; exact hne_e rfl
        · exact fun heq => hy ((hcT_uniq y1).mp heq)
      · exact hcT_av y1
    · change x1 = x2 at h12; subst h12
      simp only [φ]
      split_ifs with hx
      · subst hx; rw [(hcS x1).mpr rfl]; exact hab.symm
      · exact fun heq => hx ((hcS x1).mp heq.symm)
    · change y1 = y2 at h12; subst h12
      simp only [φ]
      split_ifs with hx
      · subst hx
        by_cases hy : y1 = y₀
        · subst hy; exfalso; exact hne_e Sym2.eq_swap
        · exact fun heq => hy ((hcT_uniq y1).mp heq.symm)
      · exact (hcT_av y1).symm
    · exact False.elim h12
  rcases u with x1 | y1 | ⟨x1, y1⟩ <;> rcases w with x2 | y2 | ⟨x2, y2⟩
  · -- Edge inside S
    obtain ⟨cS, hcS_av⟩ := coloring_avoid_one (hS.deleteEdge_colorable x1 x2 hadj) α
    obtain ⟨cT, hcT_av⟩ := coloring_avoid_one (colorable_of_isMyCrit (by omega) hT) α
    let φ : VS ⊕ VT ⊕ (VS × VT) → Fin r := fun v => match v with
      | Sum.inl x => cS x
      | Sum.inr (Sum.inl y) => cT y
      | Sum.inr (Sum.inr _) => α
    refine ⟨Coloring.mk φ ?_, fun _ => Or.inl rfl⟩
    intro v1 v2 hv
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hv
    rcases hv with ⟨h12, hne_e⟩
    rcases v1 with a1 | b1 | ⟨a1, b1⟩ <;> rcases v2 with a2 | b2 | ⟨a2, b2⟩
    · apply cS.valid
      simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨h12, fun heq => hne_e ?_⟩
      rw [Sym2.eq_iff] at heq ⊢
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
    · exact False.elim h12
    · exact hcS_av a1
    · exact False.elim h12
    · exact cT.valid h12
    · exact hcT_av b1
    · exact (hcS_av a2).symm
    · exact (hcT_av b2).symm
    · exact False.elim h12
  · exact False.elim hadj
  · change x1 = x2 at hadj; subst hadj
    exact mk_S x1 y2 rfl
  · exact False.elim hadj
  · -- Edge inside T
    have hTe : (T.deleteEdges {s(y1, y2)}).Colorable (r - 2) := by
      simpa [Nat.sub_sub] using hT.deleteEdge_colorable y1 y2 hadj
    obtain ⟨cT, hcT_av⟩ := coloring_avoid_two hTe hab
    obtain ⟨x₀⟩ := ‹Nonempty VS›
    obtain ⟨cS, hcS⟩ := coloring_unique_vertex (hS.deleteVert_colorable x₀) α
    let φ : VS ⊕ VT ⊕ (VS × VT) → Fin r := fun v => match v with
      | Sum.inl x => cS x
      | Sum.inr (Sum.inl y) => cT y
      | Sum.inr (Sum.inr (x, _)) => if x = x₀ then β else α
    refine ⟨Coloring.mk φ ?_, fun ⟨x, _⟩ => by
      change (if x = x₀ then β else α) = α ∨ (if x = x₀ then β else α) = β
      split_ifs <;> simp⟩
    intro v1 v2 hv
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hv
    rcases hv with ⟨h12, hne_e⟩
    rcases v1 with a1 | b1 | ⟨a1, b1⟩ <;> rcases v2 with a2 | b2 | ⟨a2, b2⟩
    · exact cS.valid h12
    · exact False.elim h12
    · change a1 = a2 at h12; subst h12
      simp only [φ]
      split_ifs with hx
      · subst hx; rw [(hcS a1).mpr rfl]; exact hab
      · exact fun heq => hx ((hcS a1).mp heq)
    · exact False.elim h12
    · apply cT.valid
      simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨h12, fun heq => hne_e ?_⟩
      rw [Sym2.eq_iff] at heq ⊢
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
    · simp only [φ]
      split_ifs
      · exact (hcT_av b1).2
      · exact (hcT_av b1).1
    · change a1 = a2 at h12; subst h12
      simp only [φ]
      split_ifs with hx
      · subst hx; rw [(hcS a1).mpr rfl]; exact hab.symm
      · exact fun heq => hx ((hcS a1).mp heq.symm)
    · simp only [φ]
      split_ifs
      · exact (hcT_av b2).2.symm
      · exact (hcT_av b2).1.symm
    · exact False.elim h12
  · change y1 = y2 at hadj; subst hadj
    exact mk_T x2 y1 rfl
  · change x1 = x2 at hadj; subst hadj
    exact mk_S x1 y1 Sym2.eq_swap
  · change y1 = y2 at hadj; subst hadj
    exact mk_T x1 y1 Sym2.eq_swap
  · exact False.elim hadj

-- ### Section 4: Kneser graph KG(5r - 1, r)

private abbrev KneserV (r : ℕ) := { A : Finset (Fin (5 * r - 1)) // A.card = r }

private def kneserGraph (r : ℕ) (hr : 1 ≤ r) : SimpleGraph (KneserV r) where
  Adj A B := Disjoint A.1 B.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun A h => by
    have hne : A.1.Nonempty := Finset.card_pos.mp (by rw [A.2]; omega)
    rcases hne with ⟨x, hx⟩
    exact Finset.disjoint_left.mp h hx hx⟩

private instance kneserGraph_decidableRel (r : ℕ) (hr : 1 ≤ r) :
    DecidableRel (kneserGraph r hr).Adj :=
  fun A B => inferInstanceAs (Decidable (Disjoint A.1 B.1))

private lemma kneser_k5_free (r : ℕ) (hr : 1 ≤ r) (f : Fin 5 → KneserV r)
    (hcliq : ∀ i j : Fin 5, i ≠ j → (kneserGraph r hr).Adj (f i) (f j)) : False := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 5)) (fun i => (f i).1) := by
    intro i _ j _ hij
    exact hcliq i j hij
  have hcard_union : (Finset.univ.biUnion (fun i : Fin 5 => (f i).1)).card = 5 * r := by
    rw [Finset.card_biUnion hdisj]
    simp [fun i => (f i).2]
  have hle : (Finset.univ.biUnion (fun i : Fin 5 => (f i).1)).card ≤ 5 * r - 1 := by
    calc (Finset.univ.biUnion (fun i : Fin 5 => (f i).1)).card
        ≤ (Finset.univ : Finset (Fin (5 * r - 1))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 5 * r - 1 := Finset.card_fin _
  omega

private lemma kneser_k5_sat (r : ℕ) (hr : 1 ≤ r) {A B : KneserV r}
    (hnot : ¬ (kneserGraph r hr).Adj A B) :
    ∃ w : Fin 3 → KneserV r,
      (∀ i j : Fin 3, i ≠ j → (kneserGraph r hr).Adj (w i) (w j)) ∧
      (∀ i : Fin 3, (kneserGraph r hr).Adj A (w i) ∧ (kneserGraph r hr).Adj B (w i)) := by
  have hinter : 1 ≤ (A.1 ∩ B.1).card := by
    rw [Finset.one_le_card]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hnot (Finset.disjoint_iff_inter_eq_empty.mpr hemp)
  have hunion : (A.1 ∪ B.1).card ≤ 2 * r - 1 := by
    have h := Finset.card_union_add_card_inter A.1 B.1
    rw [A.2, B.2] at h
    omega
  let R : Finset (Fin (5 * r - 1)) := Finset.univ \ (A.1 ∪ B.1)
  have hR : 3 * r ≤ R.card := by
    have h : R.card = (5 * r - 1) - (A.1 ∪ B.1).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
    omega
  obtain ⟨C0, hC0_sub, hC0_card⟩ := Finset.exists_subset_card_eq (by omega : r ≤ R.card)
  have hR1 : 2 * r ≤ (R \ C0).card := by
    rw [Finset.card_sdiff_of_subset hC0_sub, hC0_card]
    omega
  obtain ⟨C1, hC1_sub, hC1_card⟩ := Finset.exists_subset_card_eq (by omega : r ≤ (R \ C0).card)
  have hR2 : r ≤ ((R \ C0) \ C1).card := by
    rw [Finset.card_sdiff_of_subset hC1_sub, hC1_card]
    omega
  obtain ⟨C2, hC2_sub, hC2_card⟩ := Finset.exists_subset_card_eq hR2
  let w : Fin 3 → KneserV r := fun i => match i with
    | ⟨0, _⟩ => ⟨C0, hC0_card⟩
    | ⟨1, _⟩ => ⟨C1, hC1_card⟩
    | ⟨2, _⟩ => ⟨C2, hC2_card⟩
  have hsubR : ∀ i : Fin 3, (w i).1 ⊆ R := by
    intro i; fin_cases i
    · exact hC0_sub
    · exact hC1_sub.trans Finset.sdiff_subset
    · exact (hC2_sub.trans Finset.sdiff_subset).trans Finset.sdiff_subset
  have hd01 : Disjoint C0 C1 :=
    Finset.disjoint_of_subset_right hC1_sub Finset.disjoint_sdiff
  have hd02 : Disjoint C0 C2 :=
    Finset.disjoint_of_subset_right (hC2_sub.trans Finset.sdiff_subset) Finset.disjoint_sdiff
  have hd12 : Disjoint C1 C2 :=
    Finset.disjoint_of_subset_right hC2_sub Finset.disjoint_sdiff
  refine ⟨w, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [w, kneserGraph, Disjoint.symm]
  · intro i
    have hdisjAB : Disjoint (A.1 ∪ B.1) (w i).1 :=
      Finset.disjoint_of_subset_right (hsubR i) Finset.disjoint_sdiff
    exact ⟨Finset.disjoint_of_subset_left Finset.subset_union_left hdisjAB,
      Finset.disjoint_of_subset_left Finset.subset_union_right hdisjAB⟩

private lemma kneser_card (r : ℕ) :
    Fintype.card (KneserV r) = (5 * r - 1).choose r := by
  have heq : Fintype.card (KneserV r) =
      ((Finset.univ : Finset (Fin (5 * r - 1))).powersetCard r).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext A
    simp [Finset.mem_powersetCard]
  rw [heq, Finset.card_powersetCard, Finset.card_fin]

private lemma kneser_deg (r : ℕ) (hr : 1 ≤ r) (A : KneserV r) :
    (Finset.univ.filter (fun B : KneserV r => (kneserGraph r hr).Adj A B)).card =
      (4 * r - 1).choose r := by
  let T := ((Finset.univ \ A.1).powersetCard r)
  have hTcard : T.card = (4 * r - 1).choose r := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_fin, A.2]
    have : 5 * r - 1 - r = 4 * r - 1 := by omega
    rw [this]
  rw [← hTcard]
  refine Finset.card_bij (fun B _ => B.1) ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_filter] at hB
    rw [Finset.mem_powersetCard]
    refine ⟨?_, B.2⟩
    intro x hx
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ x, Finset.disjoint_right.mp hB.2 hx⟩
  · intro B1 _ B2 _ heq
    exact Subtype.ext heq
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    refine ⟨⟨S, hS.2⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change Disjoint A.1 S
    rw [Finset.disjoint_right]
    intro x hx
    exact (Finset.mem_sdiff.mp (hS.1 hx)).2

private lemma kneser_deg_ratio (r : ℕ) :
    5 ^ r * (4 * r - 1).choose r ≤ 4 ^ r * (5 * r - 1).choose r := by
  have hfac : ∀ n k : ℕ, k.factorial * n.choose k = ∏ j ∈ Finset.range k, (n - j) := by
    intro n k
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have hpos : 0 < r.factorial := Nat.factorial_pos r
  suffices h : r.factorial * (5 ^ r * (4 * r - 1).choose r) ≤
      r.factorial * (4 ^ r * (5 * r - 1).choose r) from Nat.le_of_mul_le_mul_left h hpos
  calc r.factorial * (5 ^ r * (4 * r - 1).choose r)
      = 5 ^ r * (r.factorial * (4 * r - 1).choose r) := by ring
    _ = (∏ _j ∈ Finset.range r, 5) * (∏ j ∈ Finset.range r, (4 * r - 1 - j)) := by
        rw [hfac, Finset.prod_const, Finset.card_range]
    _ = ∏ j ∈ Finset.range r, (5 * (4 * r - 1 - j)) := by rw [Finset.prod_mul_distrib]
    _ ≤ ∏ j ∈ Finset.range r, (4 * (5 * r - 1 - j)) := by
        refine Finset.prod_le_prod' fun j hj => ?_
        rw [Finset.mem_range] at hj
        omega
    _ = (∏ _j ∈ Finset.range r, 4) * (∏ j ∈ Finset.range r, (5 * r - 1 - j)) := by
        rw [Finset.prod_mul_distrib]
    _ = 4 ^ r * (r.factorial * (5 * r - 1).choose r) := by
        rw [hfac, Finset.prod_const, Finset.card_range]
    _ = r.factorial * (4 ^ r * (5 * r - 1).choose r) := by ring

private lemma kneser_1400_bound (r : ℕ) (hr : 33 ≤ r) :
    1400 * (4 * r - 1).choose r < (5 * r - 1).choose r := by
  have hpow : 1400 * 4 ^ r < 5 ^ r := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    induction k with
    | zero => norm_num
    | succ m ih =>
      calc 1400 * 4 ^ (33 + (m + 1))
          = 4 * (1400 * 4 ^ (33 + m)) := by ring
        _ < 4 * 5 ^ (33 + m) := by omega
        _ ≤ 5 * 5 ^ (33 + m) := by omega
        _ = 5 ^ (33 + (m + 1)) := by ring
  have hpos_v : 0 < (5 * r - 1).choose r := Nat.choose_pos (by omega)
  have hratio := kneser_deg_ratio r
  have h1 : 5 ^ r * (1400 * (4 * r - 1).choose r) < 5 ^ r * (5 * r - 1).choose r := by
    calc 5 ^ r * (1400 * (4 * r - 1).choose r)
        = 1400 * (5 ^ r * (4 * r - 1).choose r) := by ring
      _ ≤ 1400 * (4 ^ r * (5 * r - 1).choose r) := Nat.mul_le_mul_left 1400 hratio
      _ = (1400 * 4 ^ r) * (5 * r - 1).choose r := by ring
      _ < 5 ^ r * (5 * r - 1).choose r := Nat.mul_lt_mul_of_pos_right hpow hpos_v
  exact Nat.lt_of_mul_lt_mul_left h1

private lemma kneser_card_ge (r : ℕ) (hr : 1 ≤ r) :
    4 * r ≤ Fintype.card (KneserV r) := by
  let tail : Finset (Fin (5 * r - 1)) :=
    Finset.univ.filter (fun x : Fin (5 * r - 1) => 4 * r ≤ x.1)
  have htail_card : tail.card = r - 1 := by
    have hbij : tail.card = (Finset.Ico (4 * r) (5 * r - 1)).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        exact Finset.mem_Ico.mpr ⟨hx.2, x.2⟩
      · intro x _ y _ hxy; exact Fin.ext hxy
      · intro n hn
        rw [Finset.mem_Ico] at hn
        exact ⟨⟨n, hn.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
    omega
  let f : Fin (4 * r) → KneserV r := fun i =>
    ⟨insert ⟨i.1, by omega⟩ tail, by
      have hnot : (⟨i.1, by omega⟩ : Fin (5 * r - 1)) ∉ tail := by
        simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact i.2
      rw [Finset.card_insert_of_notMem hnot, htail_card]
      omega⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hmem : (⟨i.1, by omega⟩ : Fin (5 * r - 1)) ∈ (f j).1 := by
      rw [← hij]; exact Finset.mem_insert_self _ _
    simp only [f, Finset.mem_insert, Fin.mk.injEq, tail, Finset.mem_filter,
      Finset.mem_univ, true_and] at hmem
    rcases hmem with h | h
    · exact Fin.ext h
    · omega
  simpa using Fintype.card_le_of_injective f hinj


-- ### Section 5: Proposition 4 construction for t = 5, h = 35, k = 12

private abbrev VS := Fin 8 ⊕ Fin 27

private def graphS : SimpleGraph VS := joinComplete 8 (oddCycle 27)

private lemma card_VS : Fintype.card VS = 35 := by
  simp [VS]

private lemma graphS_isMyCrit : IsMyCrit graphS 11 := by
  have h27 : IsMyCrit (oddCycle 27) 3 := oddCycle_isMyCrit 27 ⟨13, rfl⟩ (by omega)
  exact joinComplete_isMyCrit 8 3 (by omega) h27

private abbrev kV (r : ℕ) : ℕ := (5 * r - 1).choose r

private abbrev kD (r : ℕ) : ℕ := (4 * r - 1).choose r

private abbrev VT (r : ℕ) := Fin 7 ⊕ Fin (2 * kV r - 7)

private def graphT (r : ℕ) : SimpleGraph (VT r) := joinComplete 7 (oddCycle (2 * kV r - 7))

private lemma kV_ge_1400 (r : ℕ) (hr : 33 ≤ r) : 1400 ≤ kV r := by
  dsimp only [kV]
  have h1 := kneser_1400_bound r hr
  have h2 : 1 ≤ (4 * r - 1).choose r := Nat.choose_pos (by omega)
  omega

private lemma card_VT (r : ℕ) (hr : 33 ≤ r) : Fintype.card (VT r) = 2 * kV r := by
  have hv := kV_ge_1400 r hr
  simp [VT]
  omega

private lemma graphT_isMyCrit (r : ℕ) (hr : 33 ≤ r) : IsMyCrit (graphT r) 10 := by
  have hv := kV_ge_1400 r hr
  have : Nonempty (Fin (2 * kV r - 7)) := ⟨⟨0, by omega⟩⟩
  have hodd : Odd (2 * kV r - 7) := ⟨kV r - 4, by omega⟩
  have h3 : 3 ≤ 2 * kV r - 7 := by omega
  exact joinComplete_isMyCrit 7 3 (by omega) (oddCycle_isMyCrit _ hodd h3)

private noncomputable def equivT (r : ℕ) (hr : 33 ≤ r) : VT r ≃ KneserV r × Bool :=
  Fintype.equivOfCardEq (by
    rw [card_VT r hr, Fintype.card_prod, kneser_card, Fintype.card_bool]; ring)

private noncomputable def label (r : ℕ) (hr : 33 ≤ r) (a : VS × VT r) : KneserV r :=
  (equivT r hr a.2).1

private noncomputable def mkActive (r : ℕ) (hr : 33 ≤ r) (z : KneserV r) : VS × VT r :=
  (Sum.inl ⟨0, by omega⟩, (equivT r hr).symm (z, false))

private lemma label_mkActive (r : ℕ) (hr : 33 ≤ r) (z : KneserV r) :
    label r hr (mkActive r hr z) = z := by
  simp [label, mkActive]

private abbrev UVert (r : ℕ) := VS ⊕ VT r ⊕ (VS × VT r)

private abbrev MainV (r : ℕ) := Fin 5 × UVert r

private noncomputable def mainGraph (r : ℕ) (hr : 33 ≤ r) : SimpleGraph (MainV r) where
  Adj u w :=
    if u.1 = w.1 then (pegdenGraph graphS (graphT r)).Adj u.2 w.2
    else match u.2, w.2 with
      | Sum.inr (Sum.inr a1), Sum.inr (Sum.inr a2) =>
        ¬ (kneserGraph r (by omega)).Adj (label r hr a1) (label r hr a2)
      | _, _ => False
  symm := ⟨fun u w h => by
    by_cases hij : u.1 = w.1
    · rw [if_pos hij] at h
      rw [if_pos hij.symm]
      exact (pegdenGraph graphS (graphT r)).symm.symm _ _ h
    · rw [if_neg hij] at h
      rw [if_neg (Ne.symm hij)]
      rcases u with ⟨i, x1 | y1 | a1⟩ <;> rcases w with ⟨j, x2 | y2 | a2⟩ <;>
        simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u h => by
    rw [if_pos rfl] at h
    exact (pegdenGraph graphS (graphT r)).loopless.irrefl u.2 h⟩

private lemma active_adj_card (r : ℕ) (hr : 33 ≤ r) (z : KneserV r) :
    (Finset.univ.filter (fun a : VS × VT r =>
      (kneserGraph r (by omega)).Adj (label r hr a) z)).card = 70 * kD r := by
  let S := Finset.univ.filter (fun z' : KneserV r => (kneserGraph r (by omega)).Adj z z')
  have hS : S.card = kD r := kneser_deg r (by omega) z
  let T := (Finset.univ : Finset VS) ×ˢ (S ×ˢ (Finset.univ : Finset Bool))
  have hT : T.card = 70 * kD r := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
      card_VS, Fintype.card_bool, hS]
    ring
  rw [← hT]
  refine Finset.card_bij (fun a _ => (a.1, (equivT r hr a.2).1, (equivT r hr a.2).2)) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_product, Finset.mem_product]
    refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    exact ha.2.symm
  · intro a1 _ a2 _ heq
    simp only [Prod.mk.injEq] at heq
    have h2 : equivT r hr a1.2 = equivT r hr a2.2 := Prod.ext heq.2.1 heq.2.2
    exact Prod.ext heq.1 ((equivT r hr).injective h2)
  · rintro ⟨x, z', b⟩ hmem
    rw [Finset.mem_product, Finset.mem_product] at hmem
    have hz' := (Finset.mem_filter.mp hmem.2.1).2
    refine ⟨(x, (equivT r hr).symm (z', b)), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [label] using hz'.symm
    · simp

private lemma mainGraph_no_isolated (r : ℕ) (hr : 33 ≤ r) (u : MainV r) :
    ∃ w : MainV r, (mainGraph r hr).Adj u w := by
  have hv := kV_ge_1400 r hr
  have : Nonempty (Fin (2 * kV r - 7)) := ⟨⟨0, by omega⟩⟩
  rcases u with ⟨i, x | y | ⟨x, y⟩⟩
  · obtain ⟨x', hx'⟩ := joinComplete_no_isolated 8 (by omega) (oddCycle 27) x
    exact ⟨(i, Sum.inl x'), by simpa [mainGraph, pegdenGraph, graphS] using hx'⟩
  · obtain ⟨y', hy'⟩ := joinComplete_no_isolated 7 (by omega) (oddCycle (2 * kV r - 7)) y
    exact ⟨(i, Sum.inr (Sum.inl y')), by simpa [mainGraph, pegdenGraph, graphT] using hy'⟩
  · exact ⟨(i, Sum.inl x), by simp [mainGraph, pegdenGraph]⟩

private lemma mainGraph_not_colorable_11 (r : ℕ) (hr : 33 ≤ r) :
    ¬ (mainGraph r hr).Colorable 11 := by
  intro ⟨c⟩
  have hv := kV_ge_1400 r hr
  have : Nonempty (VT r) := ⟨Sum.inl ⟨0, by omega⟩⟩
  set D := 70 * kD r
  have h10D : 10 * D < Fintype.card (VT r) := by
    rw [card_VT r hr]
    have := kneser_1400_bound r hr
    dsimp only [D, kV, kD] at *
    omega
  -- Step A: For each i and α, some β ≠ α appears > D times on A_i
  have hstepA : ∀ (i : Fin 5) (α : Fin 11),
      ∃ β : Fin 11, β ≠ α ∧
        D < (Finset.univ.filter (fun a : VS × VT r => c (i, Sum.inr (Sum.inr a)) = β)).card := by
    intro i α
    let cS : graphS.Coloring (Fin 11) :=
      Coloring.mk (fun x => c (i, Sum.inl x))
        (fun h => c.valid (by simp [mainGraph, pegdenGraph, h]))
    obtain ⟨x, hx⟩ := coloring_surj_of_not_colorable graphS_isMyCrit.not_colorable cS α
    change c (i, Sum.inl x) = α at hx
    let rowColor : VT r → Fin 11 := fun y => c (i, Sum.inr (Sum.inr (x, y)))
    have hmaps : ∀ y : VT r, rowColor y ∈ (Finset.univ : Finset (Fin 11)).erase α := by
      intro y
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      exact c.valid (show (mainGraph r hr).Adj (i, Sum.inl x)
        (i, Sum.inr (Sum.inr (x, y))) by simp [mainGraph, pegdenGraph]) (hx.trans heq.symm)
    have hsum : Fintype.card (VT r) =
        ∑ β ∈ (Finset.univ : Finset (Fin 11)).erase α,
          (Finset.univ.filter (fun y : VT r => rowColor y = β)).card := by
      rw [← Finset.card_univ, ← Finset.card_biUnion]
      · congr 1
        ext y
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨rowColor y, hmaps y, rfl⟩
      · intro b1 _ b2 _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    have hex : ∃ β ∈ (Finset.univ : Finset (Fin 11)).erase α,
        D < (Finset.univ.filter (fun y : VT r => rowColor y = β)).card := by
      by_contra hno
      push Not at hno
      have hle : ∑ β ∈ (Finset.univ : Finset (Fin 11)).erase α,
          (Finset.univ.filter (fun y : VT r => rowColor y = β)).card ≤ 10 * D := by
        calc ∑ β ∈ (Finset.univ : Finset (Fin 11)).erase α,
              (Finset.univ.filter (fun y : VT r => rowColor y = β)).card
            ≤ ∑ _β ∈ (Finset.univ : Finset (Fin 11)).erase α, D := Finset.sum_le_sum hno
          _ = ((Finset.univ : Finset (Fin 11)).erase α).card * D := by
            rw [Finset.sum_const, smul_eq_mul]
          _ = 10 * D := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    rcases hex with ⟨β, hβ_mem, hβ_lt⟩
    refine ⟨β, (Finset.mem_erase.mp hβ_mem).1, lt_of_lt_of_le hβ_lt ?_⟩
    refine Finset.card_le_card_of_injOn (fun y => (x, y)) ?_ ?_
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ _, hy.2⟩
    · intro y1 _ y2 _ hxy
      exact (Prod.mk.inj hxy).2
  -- Step B: Choose α_i ≠ β_i appearing > D times on A_i
  choose α hα using fun i : Fin 5 => hstepA i ⟨0, by omega⟩
  choose β hβ using fun i : Fin 5 => hstepA i (α i)
  -- Step C: Any color appearing > D times on A_i cannot appear on A_j for j ≠ i
  have hstepC : ∀ (i j : Fin 5) (γ : Fin 11), i ≠ j →
      D < (Finset.univ.filter (fun a : VS × VT r => c (i, Sum.inr (Sum.inr a)) = γ)).card →
      ∀ a' : VS × VT r, c (j, Sum.inr (Sum.inr a')) ≠ γ := by
    intro i j γ hij hgt a' ha'
    have hsub : Finset.univ.filter (fun a : VS × VT r => c (i, Sum.inr (Sum.inr a)) = γ) ⊆
        Finset.univ.filter (fun a : VS × VT r =>
          (kneserGraph r (by omega)).Adj (label r hr a) (label r hr a')) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hnot
      have hadj : (mainGraph r hr).Adj (i, Sum.inr (Sum.inr a)) (j, Sum.inr (Sum.inr a')) := by
        simp [mainGraph, hij, hnot]
      exact c.valid hadj (ha.2.trans ha'.symm)
    have hle := Finset.card_le_card hsub
    rw [active_adj_card r hr (label r hr a')] at hle
    omega
  -- Step D: The 10 colors α_i, β_i are pairwise distinct, leaving one unique color γ
  let f10 : Fin 5 × Bool → Fin 11 := fun p => if p.2 then β p.1 else α p.1
  have hf10_gt : ∀ p : Fin 5 × Bool,
      D < (Finset.univ.filter (fun a : VS × VT r =>
        c (p.1, Sum.inr (Sum.inr a)) = f10 p)).card := by
    rintro ⟨i, b⟩
    cases b
    · exact (hα i).2
    · exact (hβ i).2
  have hf10_inj : Function.Injective f10 := by
    rintro ⟨i1, b1⟩ ⟨i2, b2⟩ heq
    by_cases hi : i1 = i2
    · subst hi
      cases b1 <;> cases b2
      · rfl
      · exfalso; exact (hβ i1).1 heq.symm
      · exfalso; exact (hβ i1).1 heq
      · rfl
    · exfalso
      have hpos : 0 < (Finset.univ.filter (fun a : VS × VT r =>
          c (i2, Sum.inr (Sum.inr a)) = f10 (i2, b2))).card :=
        lt_of_le_of_lt (Nat.zero_le _) (hf10_gt (i2, b2))
      obtain ⟨a2, ha2⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at ha2
      exact hstepC i1 i2 (f10 (i1, b1)) hi (hf10_gt (i1, b1)) a2 (ha2.2.trans heq.symm)
  let S10 : Finset (Fin 11) := Finset.univ.image f10
  have hS10_card : S10.card = 10 := by
    rw [Finset.card_image_of_injective _ hf10_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
  have hrem_card : ((Finset.univ : Finset (Fin 11)) \ S10).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hS10_card]
  obtain ⟨γ, hγ_eq⟩ := Finset.card_eq_one.mp hrem_card
  -- Step E: On each A_i, some vertex a_i has color γ
  have hhasγ : ∀ i : Fin 5, ∃ a : VS × VT r, c (i, Sum.inr (Sum.inr a)) = γ := by
    intro i
    let cU : (pegdenGraph graphS (graphT r)).Coloring (Fin 11) :=
      Coloring.mk (fun u => c (i, u)) (fun h => c.valid (by simp [mainGraph, h]))
    obtain ⟨a, ha1, ha2⟩ := pegden_lemma3_1 graphS_isMyCrit (graphT_isMyCrit r hr) cU (α i) (β i)
    change c (i, Sum.inr (Sum.inr a)) ≠ α i at ha1
    change c (i, Sum.inr (Sum.inr a)) ≠ β i at ha2
    refine ⟨a, ?_⟩
    have hnotS10 : c (i, Sum.inr (Sum.inr a)) ∉ S10 := by
      intro hmem
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨⟨j, b⟩, -, hjb⟩
      by_cases hij : j = i
      · subst hij
        cases b
        · exact ha1 hjb.symm
        · exact ha2 hjb.symm
      · exact hstepC j i (f10 (j, b)) hij (hf10_gt (j, b)) a hjb.symm
    have hmem_rem : c (i, Sum.inr (Sum.inr a)) ∈ (Finset.univ : Finset (Fin 11)) \ S10 :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS10⟩
    rw [hγ_eq, Finset.mem_singleton] at hmem_rem
    exact hmem_rem
  -- Step F: The 5 labels form a K_5 in Kneser graph, contradiction!
  choose aγ haγ using hhasγ
  apply kneser_k5_free r (by omega) (fun i => label r hr (aγ i))
  intro i j hij
  by_contra hnot
  have hadj : (mainGraph r hr).Adj (i, Sum.inr (Sum.inr (aγ i))) (j, Sum.inr (Sum.inr (aγ j))) := by
    simp [mainGraph, hij, hnot]
  exact c.valid hadj ((haγ i).trans (haγ j).symm)

private def colA (i : Fin 5) : Fin 11 := ⟨2 * i.1, by omega⟩
private def colB (i : Fin 5) : Fin 11 := ⟨2 * i.1 + 1, by omega⟩
private def colG : Fin 11 := ⟨10, by omega⟩

private lemma col_disjoint {i j : Fin 5} (hij : i ≠ j) {x y : Fin 11}
    (hx : x = colA i ∨ x = colB i ∨ x = colG) (hy : y = colA j ∨ y = colB j ∨ y = colG)
    (heq : x = y) : x = colG ∧ y = colG := by
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · simp [colA, Fin.ext_iff] at heq; omega
  · simp [colA, colB, Fin.ext_iff] at heq; omega
  · simp [colA, colG, Fin.ext_iff] at heq; omega
  · simp [colA, colB, Fin.ext_iff] at heq; omega
  · simp [colB, Fin.ext_iff] at heq; omega
  · simp [colB, colG, Fin.ext_iff] at heq; omega
  · simp [colA, colG, Fin.ext_iff] at heq; omega
  · simp [colB, colG, Fin.ext_iff] at heq; omega
  · exact ⟨rfl, rfl⟩

private lemma mainGraph_deleteEdge_colorable_11 (r : ℕ) (hr : 33 ≤ r)
    (u w : MainV r) (hadj : (mainGraph r hr).Adj u w) :
    ((mainGraph r hr).deleteEdges {s(u, w)}).Colorable 11 := by
  have hv := kV_ge_1400 r hr
  have : Nonempty VS := ⟨Sum.inl ⟨0, by omega⟩⟩
  have : Nonempty (VT r) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have : Nonempty (KneserV r) := Fintype.card_pos_iff.mp (by
    rw [kneser_card]; dsimp only [kV] at hv; omega)
  have hcolAB : ∀ i : Fin 5, colA i ≠ colB i := fun i => by simp [colA, colB, Fin.ext_iff]
  have hcolAG : ∀ i : Fin 5, colA i ≠ colG := fun i => by simp [colA, colG, Fin.ext_iff]; omega
  have hcolBG : ∀ i : Fin 5, colB i ≠ colG := fun i => by simp [colB, colG, Fin.ext_iff]; omega
  by_cases hij : u.1 = w.1
  · -- Case 1: Edge inside U_{u.1}
    rcases u with ⟨i0, u2⟩
    rcases w with ⟨j0, w2⟩
    dsimp only at hij; subst hij
    have hadjU : (pegdenGraph graphS (graphT r)).Adj u2 w2 := by simpa [mainGraph] using hadj
    obtain ⟨c0, hc0⟩ := pegden_lemma3_3 (by omega) graphS_isMyCrit (graphT_isMyCrit r hr)
      hadjU (hcolAB i0)
    -- Build a K_4 in Kneser graph using z0 and a triangle in its neighborhood
    let z0 : KneserV r := Classical.arbitrary (KneserV r)
    have hnot_self : ¬ (kneserGraph r (by omega)).Adj z0 z0 :=
      (kneserGraph r (by omega)).loopless.irrefl z0
    obtain ⟨w3, hw3_cliq, hw3_adj⟩ := kneser_k5_sat r (by omega) hnot_self
    let k4 : Fin 4 → KneserV r := fun t => match t with
      | ⟨0, _⟩ => z0
      | ⟨1, _⟩ => w3 ⟨0, by omega⟩
      | ⟨2, _⟩ => w3 ⟨1, by omega⟩
      | ⟨3, _⟩ => w3 ⟨2, by omega⟩
    have hk4_cliq : ∀ a b : Fin 4, a ≠ b → (kneserGraph r (by omega)).Adj (k4 a) (k4 b) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
      · exact (hw3_adj ⟨0, by omega⟩).1
      · exact (hw3_adj ⟨1, by omega⟩).1
      · exact (hw3_adj ⟨2, by omega⟩).1
      · exact (hw3_adj ⟨0, by omega⟩).1.symm
      · exact hw3_cliq ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
      · exact hw3_cliq ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp)
      · exact (hw3_adj ⟨1, by omega⟩).1.symm
      · exact hw3_cliq ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp)
      · exact hw3_cliq ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp)
      · exact (hw3_adj ⟨2, by omega⟩).1.symm
      · exact hw3_cliq ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp)
      · exact hw3_cliq ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp)
    let e4 : {j : Fin 5 // j ≠ i0} ≃ Fin 4 := Fintype.equivFinOfCardEq (card_ne_fin i0)
    have hother : ∀ j : {j : Fin 5 // j ≠ i0},
        ∃ cj : (pegdenGraph graphS (graphT r)).Coloring (Fin 11),
          (∀ a : VS × VT r, cj (Sum.inr (Sum.inr a)) = colA j.1 ∨
            cj (Sum.inr (Sum.inr a)) = colB j.1 ∨ cj (Sum.inr (Sum.inr a)) = colG) ∧
          (∀ a : VS × VT r, cj (Sum.inr (Sum.inr a)) = colG ↔ a = mkActive r hr (k4 (e4 j))) :=
      fun j => pegden_lemma3_2 graphS_isMyCrit (graphT_isMyCrit r hr)
        (mkActive r hr (k4 (e4 j))) (hcolAB j.1) (hcolAG j.1) (hcolBG j.1)
    choose cO hcO_mem hcO_uniq using hother
    let φ : MainV r → Fin 11 := fun v =>
      if h : v.1 = i0 then c0 v.2 else cO ⟨v.1, h⟩ v.2
    refine ⟨Coloring.mk φ ?_⟩
    intro v1 v2 hv
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hv
    rcases hv with ⟨h12, hne_e⟩
    by_cases h1 : v1.1 = v2.1
    · rw [mainGraph] at h12
      dsimp only at h12
      rw [if_pos h1] at h12
      by_cases hi : v1.1 = i0
      · have hi2 : v2.1 = i0 := h1.symm.trans hi
        change φ v1 ≠ φ v2
        simp only [φ, dif_pos hi, dif_pos hi2]
        apply c0.valid
        simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨h12, fun heq => hne_e ?_⟩
        rcases v1 with ⟨a1, b1⟩; rcases v2 with ⟨a2, b2⟩
        dsimp only at hi hi2; subst hi; subst hi2
        rw [Sym2.eq_iff] at heq ⊢
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
      · have hi2 : v2.1 ≠ i0 := fun h => hi (h1.trans h)
        change φ v1 ≠ φ v2
        simp only [φ, dif_neg hi, dif_neg hi2]
        have hsub : (⟨v1.1, hi⟩ : {j : Fin 5 // j ≠ i0}) = ⟨v2.1, hi2⟩ := Subtype.ext h1
        rw [hsub]
        exact (cO ⟨v2.1, hi2⟩).valid h12
    · rcases v1 with ⟨j1, x1 | y1 | a1⟩ <;> rcases v2 with ⟨j2, x2 | y2 | a2⟩
      all_goals try (simp [mainGraph, h1] at h12)
      have hnot_k : ¬ (kneserGraph r (by omega)).Adj (label r hr a1) (label r hr a2) := by
        simpa [mainGraph, h1] using h12
      change φ (j1, Sum.inr (Sum.inr a1)) ≠ φ (j2, Sum.inr (Sum.inr a2))
      intro heq
      have hm1 : φ (j1, Sum.inr (Sum.inr a1)) = colA j1 ∨
          φ (j1, Sum.inr (Sum.inr a1)) = colB j1 ∨ φ (j1, Sum.inr (Sum.inr a1)) = colG := by
        by_cases hj1 : j1 = i0
        · subst hj1; simp only [φ, dif_pos rfl]
          rcases hc0 a1 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · simp only [φ, dif_neg hj1]; exact hcO_mem ⟨j1, hj1⟩ a1
      have hm2 : φ (j2, Sum.inr (Sum.inr a2)) = colA j2 ∨
          φ (j2, Sum.inr (Sum.inr a2)) = colB j2 ∨ φ (j2, Sum.inr (Sum.inr a2)) = colG := by
        by_cases hj2 : j2 = i0
        · subst hj2; simp only [φ, dif_pos rfl]
          rcases hc0 a2 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · simp only [φ, dif_neg hj2]; exact hcO_mem ⟨j2, hj2⟩ a2
      obtain ⟨hG1, hG2⟩ := col_disjoint h1 hm1 hm2 heq
      have hj1 : j1 ≠ i0 := by
        intro h; subst h; simp only [φ, dif_pos rfl] at hG1
        rcases hc0 a1 with hc | hc
        · exact hcolAG j1 (hc.symm.trans hG1)
        · exact hcolBG j1 (hc.symm.trans hG1)
      have hj2 : j2 ≠ i0 := by
        intro h; subst h; simp only [φ, dif_pos rfl] at hG2
        rcases hc0 a2 with hc | hc
        · exact hcolAG j2 (hc.symm.trans hG2)
        · exact hcolBG j2 (hc.symm.trans hG2)
      simp only [φ, dif_neg hj1] at hG1
      simp only [φ, dif_neg hj2] at hG2
      have ha1 := (hcO_uniq ⟨j1, hj1⟩ a1).mp hG1
      have ha2 := (hcO_uniq ⟨j2, hj2⟩ a2).mp hG2
      rw [ha1, ha2, label_mkActive, label_mkActive] at hnot_k
      have hne4 : e4 ⟨j1, hj1⟩ ≠ e4 ⟨j2, hj2⟩ := fun h =>
        h1 (congrArg Subtype.val (e4.injective h))
      exact hnot_k (hk4_cliq _ _ hne4)
  · -- Case 2: Edge between two distinct active sets
    rcases u with ⟨i1, x1 | y1 | a1⟩ <;> rcases w with ⟨i2, x2 | y2 | a2⟩
    all_goals try (simp [mainGraph, hij] at hadj)
    have hij' : i1 ≠ i2 := hij
    have hnot_k : ¬ (kneserGraph r (by omega)).Adj (label r hr a1) (label r hr a2) := by
      simpa [mainGraph, hij'] using hadj
    obtain ⟨w3, hw3_cliq, hw3_adj⟩ := kneser_k5_sat r (by omega) hnot_k
    have hcard3 : Fintype.card {j : Fin 5 // j ∉ ({i1, i2} : Finset (Fin 5))} = 3 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hij', Fintype.card_fin]
    let e3 : {j : Fin 5 // j ∉ ({i1, i2} : Finset (Fin 5))} ≃ Fin 3 :=
      Fintype.equivFinOfCardEq hcard3
    let pick : Fin 5 → VS × VT r := fun j =>
      if h1 : j = i1 then a1
      else if h2 : j = i2 then a2
      else mkActive r hr (w3 (e3 ⟨j, by simp [h1, h2]⟩))
    have hcols : ∀ j : Fin 5,
        ∃ cj : (pegdenGraph graphS (graphT r)).Coloring (Fin 11),
          (∀ a : VS × VT r, cj (Sum.inr (Sum.inr a)) = colA j ∨
            cj (Sum.inr (Sum.inr a)) = colB j ∨ cj (Sum.inr (Sum.inr a)) = colG) ∧
          (∀ a : VS × VT r, cj (Sum.inr (Sum.inr a)) = colG ↔ a = pick j) :=
      fun j => pegden_lemma3_2 graphS_isMyCrit (graphT_isMyCrit r hr)
        (pick j) (hcolAB j) (hcolAG j) (hcolBG j)
    choose cP hcP_mem hcP_uniq using hcols
    let φ : MainV r → Fin 11 := fun v => cP v.1 v.2
    refine ⟨Coloring.mk φ ?_⟩
    intro v1 v2 hv
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hv
    rcases hv with ⟨h12, hne_e⟩
    by_cases h1 : v1.1 = v2.1
    · rw [mainGraph] at h12
      dsimp only at h12
      rw [if_pos h1] at h12
      change cP v1.1 v1.2 ≠ cP v2.1 v2.2
      rw [h1]
      exact (cP v2.1).valid h12
    · rcases v1 with ⟨j1, x1 | y1 | b1⟩ <;> rcases v2 with ⟨j2, x2 | y2 | b2⟩
      all_goals try (simp [mainGraph, h1] at h12)
      have hnot_b : ¬ (kneserGraph r (by omega)).Adj (label r hr b1) (label r hr b2) := by
        simpa [mainGraph, h1] using h12
      change cP j1 (Sum.inr (Sum.inr b1)) ≠ cP j2 (Sum.inr (Sum.inr b2))
      intro heq
      obtain ⟨hG1, hG2⟩ := col_disjoint h1 (hcP_mem j1 b1) (hcP_mem j2 b2) heq
      have hb1 : b1 = pick j1 := (hcP_uniq j1 b1).mp hG1
      have hb2 : b2 = pick j2 := (hcP_uniq j2 b2).mp hG2
      subst hb1; subst hb2
      by_cases h11 : j1 = i1
      · subst h11
        by_cases h22 : j2 = i2
        · subst h22
          apply hne_e
          simp [pick, hij'.symm]
        · have h21 : j2 ≠ j1 := Ne.symm h1
          have hlab1 : label r hr (pick j1) = label r hr a1 := by simp [pick]
          have hlab2 : label r hr (pick j2) =
              w3 (e3 ⟨j2, by simp [h21, h22]⟩) := by
            simp [pick, h21, h22, label_mkActive]
          rw [hlab1, hlab2] at hnot_b
          exact hnot_b (hw3_adj _).1
      · by_cases h12' : j1 = i2
        · subst h12'
          by_cases h21 : j2 = i1
          · subst h21
            apply hne_e
            rw [Sym2.eq_swap]
            simp [pick, hij'.symm]
          · have h22 : j2 ≠ j1 := Ne.symm h1
            have hlab1 : label r hr (pick j1) = label r hr a2 := by simp [pick, hij'.symm]
            have hlab2 : label r hr (pick j2) =
                w3 (e3 ⟨j2, by simp [h21, h22]⟩) := by
              simp [pick, h21, h22, label_mkActive]
            rw [hlab1, hlab2] at hnot_b
            exact hnot_b (hw3_adj _).2
        · by_cases h21 : j2 = i1
          · subst h21
            have hlab1 : label r hr (pick j1) =
                w3 (e3 ⟨j1, by simp [h11, h12']⟩) := by
              simp [pick, h11, h12', label_mkActive]
            have hlab2 : label r hr (pick j2) = label r hr a1 := by simp [pick]
            rw [hlab1, hlab2] at hnot_b
            exact hnot_b (hw3_adj _).1.symm
          · by_cases h22 : j2 = i2
            · subst h22
              have hlab1 : label r hr (pick j1) =
                  w3 (e3 ⟨j1, by simp [h11, h12']⟩) := by
                simp [pick, h11, h12', label_mkActive]
              have hlab2 : label r hr (pick j2) = label r hr a2 := by simp [pick, hij'.symm]
              rw [hlab1, hlab2] at hnot_b
              exact hnot_b (hw3_adj _).2.symm
            · have hlab1 : label r hr (pick j1) =
                  w3 (e3 ⟨j1, by simp [h11, h12']⟩) := by
                simp [pick, h11, h12', label_mkActive]
              have hlab2 : label r hr (pick j2) =
                  w3 (e3 ⟨j2, by simp [h21, h22]⟩) := by
                simp [pick, h21, h22, label_mkActive]
              rw [hlab1, hlab2] at hnot_b
              have hne3 : e3 ⟨j1, by simp [h11, h12']⟩ ≠ e3 ⟨j2, by simp [h21, h22]⟩ := fun h =>
                h1 (congrArg Subtype.val (e3.injective h))
              exact hnot_b (hw3_cliq _ _ hne3)

private lemma mainGraph_card (r : ℕ) (hr : 33 ≤ r) :
    Fintype.card (MainV r) = 360 * kV r + 175 := by
  simp only [MainV, UVert, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    card_VT r hr]
  ring

private lemma mainGraph_edgeSet_ncard_ge (r : ℕ) (hr : 33 ≤ r) :
    49000 * kV r * (kV r - kD r) ≤ (mainGraph r hr).edgeSet.ncard := by
  let pairs5 : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun p => p.1 < p.2)
  have hpairs5 : pairs5.card = 10 := by decide
  let good : Finset ((VS × VT r) × (VS × VT r)) :=
    Finset.univ.filter (fun p =>
      ¬ (kneserGraph r (by omega)).Adj (label r hr p.1) (label r hr p.2))
  have hcard_A : Fintype.card (VS × VT r) = 70 * kV r := by
    rw [Fintype.card_prod, card_VS, card_VT r hr]; ring
  have hgood_card : good.card = 4900 * kV r * (kV r - kD r) := by
    have hsum : good.card = ∑ a1 : VS × VT r,
        (Finset.univ.filter (fun a2 : VS × VT r =>
          ¬ (kneserGraph r (by omega)).Adj (label r hr a1) (label r hr a2))).card := by
      simp only [good, Finset.card_filter]
      rw [Fintype.sum_prod_type]
    rw [hsum]
    have hterm : ∀ a1 : VS × VT r,
        (Finset.univ.filter (fun a2 : VS × VT r =>
          ¬ (kneserGraph r (by omega)).Adj (label r hr a1) (label r hr a2))).card =
          70 * (kV r - kD r) := by
      intro a1
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (VS × VT r)))
        (p := fun a2 => (kneserGraph r (by omega)).Adj (label r hr a1) (label r hr a2))
      have hadj_c : (Finset.univ.filter (fun a2 : VS × VT r =>
          (kneserGraph r (by omega)).Adj (label r hr a1) (label r hr a2))).card = 70 * kD r := by
        convert active_adj_card r hr (label r hr a1) using 2
        ext a2
        simp [SimpleGraph.adj_comm]
      rw [Finset.card_univ, hcard_A, hadj_c] at htot
      omega
    simp only [hterm, Finset.sum_const, Finset.card_univ, hcard_A, smul_eq_mul]
    ring
  let idx := pairs5 ×ˢ good
  have hidx_card : idx.card = 49000 * kV r * (kV r - kD r) := by
    rw [Finset.card_product, hpairs5, hgood_card]; ring
  let emb : (Fin 5 × Fin 5) × ((VS × VT r) × (VS × VT r)) → Sym2 (MainV r) :=
    fun q => s((q.1.1, Sum.inr (Sum.inr q.2.1)), (q.1.2, Sum.inr (Sum.inr q.2.2)))
  have hinj : Set.InjOn emb (idx : Set _) := by
    rintro ⟨⟨i1, j1⟩, ⟨a1, b1⟩⟩ h1 ⟨⟨i2, j2⟩, ⟨a2, b2⟩⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    have hij1 : i1 < j1 := (Finset.mem_filter.mp h1.1).2
    have hij2 : i2 < j2 := (Finset.mem_filter.mp h2.1).2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [Prod.mk.injEq, Sum.inr.injEq] at ha hb
      rcases ha with ⟨rfl, rfl⟩
      rcases hb with ⟨rfl, rfl⟩
      rfl
    · simp only [Prod.mk.injEq] at ha hb
      have : i1 < i1 := calc i1 < j1 := hij1
        _ = i2 := hb.1
        _ < j2 := hij2
        _ = i1 := ha.1.symm
      exact absurd this (lt_irrefl _)
  have hsub : emb '' (idx : Set _) ⊆ (mainGraph r hr).edgeSet := by
    rintro _ ⟨⟨⟨i, j⟩, ⟨a1, a2⟩⟩, hmem, rfl⟩
    rw [Finset.mem_coe, Finset.mem_product] at hmem
    have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hmem.1).2
    have hnot := (Finset.mem_filter.mp hmem.2).2
    change (mainGraph r hr).Adj (i, Sum.inr (Sum.inr a1)) (j, Sum.inr (Sum.inr a2))
    simp [mainGraph, hij, hnot]
  have hnc_img : (emb '' (idx : Set _)).ncard = idx.card := by
    rw [hinj.ncard_image, Set.ncard_coe_finset]
  calc 49000 * kV r * (kV r - kD r)
      = idx.card := hidx_card.symm
    _ = (emb '' (idx : Set _)).ncard := hnc_img.symm
    _ ≤ (mainGraph r hr).edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

-- ### Section 6: Existence of arbitrarily large dense 12-critical graphs

private theorem exists_dense_12_critical (N0 : ℕ) :
    ∃ n : ℕ, N0 ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      (G.IsCritical 12 ∧ ∀ e ∈ G.edgeSet, G.IsCriticalEdge e) ∧
      (376 / 1000 : ℝ) * (n : ℝ) ^ 2 ≤ (G.edgeSet.ncard : ℝ) := by
  let r : ℕ := max 33 N0
  have hr : 33 ≤ r := le_max_left _ _
  have hN0 : N0 ≤ r := le_max_right _ _
  have hv1400 : 1400 ≤ kV r := kV_ge_1400 r hr
  have h1400 : 1400 * kD r < kV r := kneser_1400_bound r hr
  have hv_ge_r : 4 * r ≤ kV r := by
    dsimp only [kV]
    rw [← kneser_card]
    exact kneser_card_ge r (by omega)
  have : Nonempty (MainV r) := ⟨(⟨0, by omega⟩, Sum.inl (Sum.inl ⟨0, by omega⟩))⟩
  obtain ⟨G', hcrit', hncard'⟩ := transport_to_fin (G := mainGraph r hr) (k := 12) (by omega)
    (mainGraph_no_isolated r hr) (mainGraph_not_colorable_11 r hr)
    (mainGraph_deleteEdge_colorable_11 r hr)
  refine ⟨Fintype.card (MainV r), ?_, G', hcrit', ?_⟩
  · rw [mainGraph_card r hr]
    omega
  · rw [hncard', mainGraph_card r hr]
    have hedge_nat : 48965 * kV r * kV r ≤ (mainGraph r hr).edgeSet.ncard := by
      have hsub : 1399 * kV r ≤ 1400 * (kV r - kD r) := by omega
      calc 48965 * kV r * kV r
          = 35 * kV r * (1399 * kV r) := by ring
        _ ≤ 35 * kV r * (1400 * (kV r - kD r)) := Nat.mul_le_mul_left _ hsub
        _ = 49000 * kV r * (kV r - kD r) := by ring
        _ ≤ (mainGraph r hr).edgeSet.ncard := mainGraph_edgeSet_ncard_ge r hr
    have hedge_real : (48965 : ℝ) * (kV r : ℝ) ^ 2 ≤ ((mainGraph r hr).edgeSet.ncard : ℝ) := by
      have h1 : ((48965 * kV r * kV r : ℕ) : ℝ) ≤ ((mainGraph r hr).edgeSet.ncard : ℝ) :=
        Nat.cast_le.mpr hedge_nat
      push_cast at h1
      linarith
    have hv_real : (1400 : ℝ) ≤ (kV r : ℝ) := Nat.cast_le.mpr hv1400
    push_cast
    nlinarith

end Erdos917Disproof

open Filter Asymptotics

namespace Erdos917

private theorem edgeSet_ncard_le_f {k n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsKCritical G k) :
    G.edgeSet.ncard ≤ f k n := by
  unfold f
  refine le_csSup ⟨Nat.card (Sym2 (Fin n)), ?_⟩ ⟨G, hG, rfl⟩
  rintro m ⟨H, -, rfl⟩
  exact Set.ncard_le_card _

@[expose] public section

theorem erdos_917_three_dvd_proof :
    ¬ (∀ k : ℕ, 6 ≤ k → 3 ∣ k →
      (fun n : ℕ ↦ (f k n : ℝ)) ~[atTop] conjecturedValue k) := by
  intro hall
  have h12 : (fun n : ℕ ↦ (f 12 n : ℝ)) ~[atTop] conjecturedValue 12 :=
    hall 12 (by norm_num) (by norm_num)
  have h12_val : ∀ n : ℕ, conjecturedValue 12 n = (3 / 8 : ℝ) * (n : ℝ) ^ 2 := by
    intro n
    have h4 : ((12 / 3 : ℕ) : ℝ) = 4 := by norm_num
    rw [conjecturedValue, h4]
    ring
  have hbd := h12.isLittleO.bound (show (0 : ℝ) < 1 / 1000 by norm_num)
  rw [Filter.eventually_atTop] at hbd
  obtain ⟨N0, hN0⟩ := hbd
  obtain ⟨n, hn, G, hG, hG_edges⟩ := Erdos917Disproof.exists_dense_12_critical (max N0 1)
  have hn_N0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hspec := hN0 n hn_N0
  simp only [Pi.sub_apply, h12_val n, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 8 * (n : ℝ) ^ 2)] at hspec
  have hf_le : (f 12 n : ℝ) ≤ (3003 / 8000 : ℝ) * (n : ℝ) ^ 2 := by
    have hle := (abs_le.mp hspec).2
    linarith
  have hf_ge : (G.edgeSet.ncard : ℝ) ≤ (f 12 n : ℝ) := by
    exact_mod_cast edgeSet_ncard_le_f (k := 12) (n := n) hG
  nlinarith

end

end Erdos917
