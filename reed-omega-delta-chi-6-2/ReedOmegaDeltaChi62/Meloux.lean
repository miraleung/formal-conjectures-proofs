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

public import ReedOmegaDeltaChi62.Defs
public import Mathlib

/-!
# Five-Colouring Triangle-Free Graphs of Maximum Degree Six

Complete proof of `ReedOmegaDeltaChi.reed_conjecture_Δ_6_ω_2_proof` via Gaël Meloux's
elementary odd-cycle-forest and degree-two independent transversal proof for finite graphs,
lifted to arbitrary graphs via De Bruijn–Erdős compactness.
-/

section PrivateHelpers

set_option linter.unusedSectionVars false

open scoped Finset

namespace ReedOmegaDeltaChiPrivate

/- ### Part 0: Small modular arithmetic helpers for cycles -/

private lemma mod_succ_eq_of_lt {i k : ℕ} (hi : i < k) :
    (i + 1) % k = if i + 1 = k then 0 else i + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma mod_pred_eq_of_lt {i k : ℕ} (hk : 1 ≤ k) (hi : i < k) :
    (i + k - 1) % k = if i = 0 then k - 1 else i - 1 := by
  split_ifs with h
  · subst h; simp only [zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · have : i + k - 1 = (i - 1) + k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma mod_pred_succ {i k : ℕ} (hk : 1 ≤ k) (hi : i < k) :
    ((i + k - 1) % k + 1) % k = i := by
  rw [mod_pred_eq_of_lt hk hi]
  split_ifs with h
  · subst h; rw [show k - 1 + 1 = k by omega, Nat.mod_self]
  · rw [show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]

private lemma mod_add_succ {a b k : ℕ} :
    ((a + b) % k + 1) % k = (a + (b + 1)) % k := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma mod_sub_self_add {r i k : ℕ} (hr : r < k) (hi : i < k) :
    (r + (i + k - r) % k) % k = i := by
  by_cases hri : r ≤ i
  · have h1 : i + k - r = (i - r) + k := by omega
    have h2 : i - r < k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2,
      show r + (i - r) = i by omega, Nat.mod_eq_of_lt hi]
  · have h1 : i + k - r < k := by omega
    rw [Nat.mod_eq_of_lt h1, show r + (i + k - r) = i + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma mod_sub_eq_ite {r i k : ℕ} (hr : r < k) (hi : i < k) :
    (i + k - r) % k = if r ≤ i then i - r else i + k - r := by
  split_ifs with h
  · have h1 : i + k - r = (i - r) + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/- ### Part 1: Basic finite-graph definitions, bipartite subgraphs, and optimality -/

section FiniteGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def nbrsIn (S : Finset V) (v : V) : Finset V :=
  S.filter (G.Adj v)

private def degIn (S : Finset V) (v : V) : ℕ :=
  (nbrsIn G S v).card

private def twoEdges (S : Finset V) : ℕ :=
  S.sum (degIn G S)

private def crossEdges (S T : Finset V) : ℕ :=
  S.sum (fun u => degIn G T u)

private def IsBip (S : Finset V) : Prop :=
  ∃ c : V → Bool, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v

private def highVerts (S : Finset V) : Finset V :=
  S.filter (fun v => 3 ≤ degIn G S v)

omit [DecidableEq V] in
private lemma mem_nbrsIn {S : Finset V} {v w : V} :
    w ∈ nbrsIn G S v ↔ w ∈ S ∧ G.Adj v w := by
  simp [nbrsIn]

private lemma degIn_le_degree [Fintype V] (S : Finset V) (v : V) :
    degIn G S v ≤ G.degree v := by
  rw [degIn, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card (fun w hw => ?_)
  rw [mem_nbrsIn] at hw
  exact (SimpleGraph.mem_neighborFinset G v w).2 hw.2

omit [DecidableEq V] in
private lemma degIn_mono {S T : Finset V} (h : S ⊆ T) (v : V) :
    degIn G S v ≤ degIn G T v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

private lemma degIn_erase_self (S : Finset V) (v : V) :
    degIn G (S.erase v) v = degIn G S v := by
  unfold degIn nbrsIn
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hw⟩, ha⟩ => ⟨hw, ha⟩, fun ⟨hw, ha⟩ => ⟨⟨(G.ne_of_adj ha).symm, hw⟩, ha⟩⟩

private lemma degIn_insert_self (S : Finset V) (v : V) :
    degIn G (insert v S) v = degIn G S v := by
  unfold degIn nbrsIn
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hw, ha⟩ => ⟨hw.resolve_left (G.ne_of_adj ha).symm, ha⟩,
    fun ⟨hw, ha⟩ => ⟨Or.inr hw, ha⟩⟩

private lemma degIn_union_disjoint {S T : Finset V} (h : Disjoint S T) (v : V) :
    degIn G (S ∪ T) v = degIn G S v + degIn G T v := by
  unfold degIn nbrsIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ S) (Finset.filter_subset _ T) h

private lemma degIn_erase_of_mem {S : Finset V} {x y : V} (hx : x ∈ S) :
    degIn G S y = degIn G (S.erase x) y + if G.Adj y x then 1 else 0 := by
  unfold degIn nbrsIn
  by_cases hadj : G.Adj y x
  · rw [if_pos hadj]
    have hmem : x ∈ S.filter (G.Adj y) := Finset.mem_filter.2 ⟨hx, hadj⟩
    have hsub : (S.erase x).filter (G.Adj y) = (S.filter (G.Adj y)).erase x := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [hsub, Finset.card_erase_add_one hmem]
  · rw [if_neg hadj, add_zero]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hw, ha⟩ => ⟨⟨fun hwx => hadj (hwx ▸ ha), hw⟩, ha⟩,
      fun ⟨⟨_, hw⟩, ha⟩ => ⟨hw, ha⟩⟩

private lemma degIn_insert_of_not_mem {S : Finset V} {x y : V} (hx : x ∉ S) :
    degIn G (insert x S) y = degIn G S y + if G.Adj y x then 1 else 0 := by
  have h := degIn_erase_of_mem G (S := insert x S) (x := x) (y := y) (Finset.mem_insert_self x S)
  rwa [Finset.erase_insert hx] at h

private lemma twoEdges_erase {U : Finset V} {x : V} (hx : x ∈ U) :
    twoEdges G U = twoEdges G (U.erase x) + 2 * degIn G U x := by
  unfold twoEdges
  rw [← Finset.add_sum_erase _ _ hx]
  have hsum : (U.erase x).sum (degIn G U) =
      (U.erase x).sum (degIn G (U.erase x)) + degIn G U x := by
    have h1 : (U.erase x).sum (degIn G U) =
        (U.erase x).sum (fun y => degIn G (U.erase x) y + if G.Adj y x then 1 else 0) :=
      Finset.sum_congr rfl (fun y _ => degIn_erase_of_mem G hx)
    rw [h1, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    congr 1
    have h2 : (U.erase x).filter (fun y => G.Adj y x) = nbrsIn G U x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase, mem_nbrsIn]
      exact ⟨fun ⟨⟨_, hy⟩, ha⟩ => ⟨hy, ha.symm⟩,
        fun ⟨hy, ha⟩ => ⟨⟨(G.ne_of_adj ha).symm, hy⟩, ha.symm⟩⟩
    rw [h2]; rfl
  rw [hsum]; omega

private lemma twoEdges_insert {S : Finset V} {x : V} (hx : x ∉ S) :
    twoEdges G (insert x S) = twoEdges G S + 2 * degIn G S x := by
  have h := twoEdges_erase G (U := insert x S) (x := x) (Finset.mem_insert_self x S)
  rw [Finset.erase_insert hx, degIn_insert_self] at h
  exact h

omit [DecidableEq V] in
private lemma crossEdges_symm (S T : Finset V) :
    crossEdges G S T = crossEdges G T S := by
  unfold crossEdges degIn nbrsIn
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
  by_cases h : G.Adj u v
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

private lemma twoEdges_union_disjoint {S T : Finset V} (h : Disjoint S T) :
    twoEdges G (S ∪ T) = twoEdges G S + twoEdges G T + 2 * crossEdges G S T := by
  unfold twoEdges
  rw [Finset.sum_union h]
  have hS : S.sum (degIn G (S ∪ T)) = S.sum (degIn G S) + crossEdges G S T := by
    rw [crossEdges, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun u _ => degIn_union_disjoint G h u)
  have hT : T.sum (degIn G (S ∪ T)) = T.sum (degIn G T) + crossEdges G T S := by
    rw [crossEdges, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [degIn_union_disjoint G h u, add_comm]
  rw [hS, hT, crossEdges_symm G T S]
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma isBip_empty : IsBip G ∅ :=
  ⟨fun _ => false, fun _ hu => (Finset.notMem_empty _ hu).elim⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma isBip_subset {S T : Finset V} (h : S ⊆ T) (hT : IsBip G T) : IsBip G S := by
  rcases hT with ⟨c, hc⟩
  exact ⟨c, fun u hu v hv ha => hc u (h hu) v (h hv) ha⟩

private lemma isBip_insert_of_deg_le_one {S : Finset V} {x : V}
    (hS : IsBip G S) (hd : degIn G S x ≤ 1) : IsBip G (insert x S) := by
  rcases hS with ⟨c, hc⟩
  by_cases hne : (nbrsIn G S x).Nonempty
  · rcases hne with ⟨y, hy⟩
    have huniq : ∀ w ∈ S, G.Adj x w → w = y := by
      intro w hw hxw
      have hw' : w ∈ nbrsIn G S x := (mem_nbrsIn G).2 ⟨hw, hxw⟩
      have hcard : (nbrsIn G S x).card = 1 :=
        le_antisymm hd (Finset.card_pos.2 ⟨y, hy⟩)
      rcases Finset.card_eq_one.1 hcard with ⟨z, hz⟩
      rw [hz, Finset.mem_singleton] at hy hw'
      exact hw'.trans hy.symm
    refine ⟨fun v => if v = x then !(c y) else c v, fun u hu v hv ha => ?_⟩
    by_cases hux : u = x
    · subst hux
      have hvx : v ≠ u := (G.ne_of_adj ha).symm
      have hvS : v ∈ S := (Finset.mem_insert.1 hv).resolve_left hvx
      have hvy : v = y := huniq v hvS ha
      subst hvy
      simp only [↓reduceIte, hvx]
      cases c v <;> decide
    · by_cases hvx : v = x
      · subst hvx
        have huS : u ∈ S := (Finset.mem_insert.1 hu).resolve_left hux
        have huy : u = y := huniq u huS ha.symm
        subst huy
        simp only [↓reduceIte, hux]
        cases c u <;> decide
      · have huS : u ∈ S := (Finset.mem_insert.1 hu).resolve_left hux
        have hvS : v ∈ S := (Finset.mem_insert.1 hv).resolve_left hvx
        simp only [hux, hvx, ↓reduceIte]
        exact hc u huS v hvS ha
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hno : ∀ w ∈ S, ¬ G.Adj x w := fun w hw hxw => by
      have : w ∈ nbrsIn G S x := (mem_nbrsIn G).2 ⟨hw, hxw⟩
      rw [hne] at this; exact Finset.notMem_empty _ this
    refine ⟨fun v => if v = x then false else c v, fun u hu v hv ha => ?_⟩
    by_cases hux : u = x
    · subst hux
      have hvS : v ∈ S := (Finset.mem_insert.1 hv).resolve_left (G.ne_of_adj ha).symm
      exact (hno v hvS ha).elim
    · by_cases hvx : v = x
      · subst hvx
        have huS : u ∈ S := (Finset.mem_insert.1 hu).resolve_left hux
        exact (hno u huS ha.symm).elim
      · have huS : u ∈ S := (Finset.mem_insert.1 hu).resolve_left hux
        have hvS : v ∈ S := (Finset.mem_insert.1 hv).resolve_left hvx
        simp only [hux, hvx, ↓reduceIte]
        exact hc u huS v hvS ha

omit [DecidableRel G.Adj] in
private lemma isBip_union_at_most_one_edge {S T : Finset V} (hdisj : Disjoint S T)
    (hS : IsBip G S) (hT : IsBip G T)
    (hedge : ∃ u0 v0, ∀ u ∈ S, ∀ v ∈ T, G.Adj u v → u = u0 ∧ v = v0) :
    IsBip G (S ∪ T) := by
  rcases hS with ⟨cS, hcS⟩
  rcases hT with ⟨cT, hcT⟩
  rcases hedge with ⟨u0, v0, h0⟩
  let flip : Bool := decide (cS u0 = cT v0)
  let cT' : V → Bool := fun v => if flip then !(cT v) else cT v
  refine ⟨fun v => if v ∈ S then cS v else cT' v, fun u hu v hv ha => ?_⟩
  rcases Finset.mem_union.1 hu with huS | huT <;>
    rcases Finset.mem_union.1 hv with hvS | hvT
  · simp [huS, hvS, hcS u huS v hvS ha]
  · have hvS : v ∉ S := Finset.disjoint_right.1 hdisj hvT
    rcases h0 u huS v hvT ha with ⟨rfl, rfl⟩
    simp only [huS, hvS, ↓reduceIte, cT', flip]
    by_cases h : cS u = cT v
    · simp only [h, decide_true, ↓reduceIte]; cases cT v <;> decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact h
  · have huS : u ∉ S := Finset.disjoint_right.1 hdisj huT
    rcases h0 v hvS u huT ha.symm with ⟨rfl, rfl⟩
    simp only [huS, hvS, ↓reduceIte, cT', flip]
    by_cases h : cS v = cT u
    · simp only [h, decide_true, ↓reduceIte]; cases cT u <;> decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact Ne.symm h
  · have huS : u ∉ S := Finset.disjoint_right.1 hdisj huT
    have hvS : v ∉ S := Finset.disjoint_right.1 hdisj hvT
    simp only [huS, hvS, ↓reduceIte, cT']
    have hne := hcT u huT v hvT ha
    cases flip <;> simp [hne]

omit [DecidableRel G.Adj] in
private lemma isBip_union_no_edges {S T : Finset V} (hdisj : Disjoint S T)
    (hS : IsBip G S) (hT : IsBip G T) (hno : ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v) :
    IsBip G (S ∪ T) := by
  rcases hS with ⟨cS, hcS⟩
  rcases hT with ⟨cT, hcT⟩
  refine ⟨fun v => if v ∈ S then cS v else cT v, fun u hu v hv ha => ?_⟩
  rcases Finset.mem_union.1 hu with huS | huT <;>
    rcases Finset.mem_union.1 hv with hvS | hvT
  · simp [huS, hvS, hcS u huS v hvS ha]
  · exact (hno u huS v hvT ha).elim
  · exact (hno v hvS u huT ha.symm).elim
  · have huS : u ∉ S := Finset.disjoint_right.1 hdisj huT
    have hvS : v ∉ S := Finset.disjoint_right.1 hdisj hvT
    simp [huS, hvS, hcT u huT v hvT ha]

omit [DecidableRel G.Adj] in
private lemma isBip_insert_two_same_nbr {S : Finset V} {a b y0 : V}
    (hS : IsBip G S) (hab : ¬ G.Adj a b)
    (ha : ∀ y ∈ S, G.Adj a y → y = y0) (hb : ∀ y ∈ S, G.Adj b y → y = y0) :
    IsBip G (insert a (insert b S)) := by
  rcases hS with ⟨c, hc⟩
  refine ⟨fun v => if v = a ∨ v = b then !(c y0) else c v, fun u hu v hv hadj => ?_⟩
  have hcase : ∀ x y, (x = a ∨ x = b) → y ∈ S → G.Adj x y → (!c y0) ≠ c y := by
    intro x y hx hy hxy
    have hy0 : y = y0 := by rcases hx with rfl | rfl; exact ha y hy hxy; exact hb y hy hxy
    subst hy0; cases c y <;> decide
  by_cases huab : u = a ∨ u = b
  · by_cases hvab : v = a ∨ v = b
    · rcases huab with rfl | rfl <;> rcases hvab with rfl | rfl
      · exact (G.ne_of_adj hadj rfl).elim
      · exact (hab hadj).elim
      · exact (hab hadj.symm).elim
      · exact (G.ne_of_adj hadj rfl).elim
    · have hvS : v ∈ S := by
        rcases Finset.mem_insert.1 hv with h | h
        · exact (hvab (Or.inl h)).elim
        · rcases Finset.mem_insert.1 h with h' | h'
          · exact (hvab (Or.inr h')).elim
          · exact h'
      dsimp only; rw [if_pos huab, if_neg hvab]
      exact hcase u v huab hvS hadj
  · have huS : u ∈ S := by
      rcases Finset.mem_insert.1 hu with h | h
      · exact (huab (Or.inl h)).elim
      · rcases Finset.mem_insert.1 h with h' | h'
        · exact (huab (Or.inr h')).elim
        · exact h'
    by_cases hvab : v = a ∨ v = b
    · dsimp only; rw [if_neg huab, if_pos hvab]
      exact (hcase v u hvab huS hadj.symm).symm
    · have hvS : v ∈ S := by
        rcases Finset.mem_insert.1 hv with h | h
        · exact (hvab (Or.inl h)).elim
        · rcases Finset.mem_insert.1 h with h' | h'
          · exact (hvab (Or.inr h')).elim
          · exact h'
      dsimp only; rw [if_neg huab, if_neg hvab]
      exact hc u huS v hvS hadj

private def ValidPair (A B : Finset V) : Prop :=
  Disjoint A B ∧ IsBip G A ∧ IsBip G B

private def MaxOrder (A B : Finset V) : Prop :=
  ValidPair G A B ∧ ∀ A' B', ValidPair G A' B' → A'.card + B'.card ≤ A.card + B.card

private def Optimal (A B : Finset V) : Prop :=
  MaxOrder G A B ∧
    ∀ A' B', MaxOrder G A' B' → twoEdges G A + twoEdges G B ≤ twoEdges G A' + twoEdges G B'

private def SuperOptimal (A B : Finset V) : Prop :=
  Optimal G A B ∧
    ∀ A' B', Optimal G A' B' →
      (highVerts G A').card + (highVerts G B').card ≤
        (highVerts G A).card + (highVerts G B).card

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma validPair_symm {A B : Finset V} (h : ValidPair G A B) : ValidPair G B A :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma maxOrder_symm {A B : Finset V} (h : MaxOrder G A B) : MaxOrder G B A :=
  ⟨validPair_symm G h.1, fun A' B' h' => by
    have := h.2 B' A' (validPair_symm G h'); omega⟩

private lemma optimal_symm {A B : Finset V} (h : Optimal G A B) : Optimal G B A :=
  ⟨maxOrder_symm G h.1, fun A' B' h' => by
    have := h.2 B' A' (maxOrder_symm G h'); omega⟩

private lemma superOptimal_symm {A B : Finset V} (h : SuperOptimal G A B) :
    SuperOptimal G B A :=
  ⟨optimal_symm G h.1, fun A' B' h' => by
    have := h.2 B' A' (optimal_symm G h'); omega⟩

private lemma exists_superOptimal [Fintype V] : ∃ A B : Finset V, SuperOptimal G A B := by
  classical
  let validSet : Finset (Finset V × Finset V) :=
    Finset.univ.filter (fun p => ValidPair G p.1 p.2)
  have hvalid_ne : validSet.Nonempty :=
    ⟨(∅, ∅), Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.disjoint_empty_left _, isBip_empty G,
      isBip_empty G⟩⟩
  rcases Finset.exists_max_image validSet (fun p => p.1.card + p.2.card) hvalid_ne with
    ⟨p0, hp0, hp0_max⟩
  let maxSet : Finset (Finset V × Finset V) :=
    Finset.univ.filter (fun p => MaxOrder G p.1 p.2)
  have hmax_ne : maxSet.Nonempty := by
    refine ⟨p0, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp0).2, ?_⟩⟩
    intro A' B' h'
    exact hp0_max (A', B') (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
  rcases Finset.exists_min_image maxSet (fun p => twoEdges G p.1 + twoEdges G p.2) hmax_ne with
    ⟨p1, hp1, hp1_min⟩
  let optSet : Finset (Finset V × Finset V) :=
    Finset.univ.filter (fun p => Optimal G p.1 p.2)
  have hopt_ne : optSet.Nonempty := by
    refine ⟨p1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp1).2, ?_⟩⟩
    intro A' B' h'
    exact hp1_min (A', B') (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
  rcases Finset.exists_max_image optSet
      (fun p => (highVerts G p.1).card + (highVerts G p.2).card) hopt_ne with
    ⟨p2, hp2, hp2_max⟩
  refine ⟨p2.1, p2.2, (Finset.mem_filter.1 hp2).2, fun A' B' h' => ?_⟩
  exact hp2_max (A', B') (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)

private lemma hole_deg_ge_two_left {A B : Finset V} {h : V}
    (hm : MaxOrder G A B) (hA : h ∉ A) (hB : h ∉ B) : 2 ≤ degIn G A h := by
  by_contra hlt
  have hle : degIn G A h ≤ 1 := by omega
  have hv : ValidPair G (insert h A) B :=
    ⟨Finset.disjoint_insert_left.2 ⟨hB, hm.1.1⟩,
      isBip_insert_of_deg_le_one G hm.1.2.1 hle, hm.1.2.2⟩
  have hcard := hm.2 (insert h A) B hv
  rw [Finset.card_insert_of_notMem hA] at hcard
  omega

private lemma hole_deg_ge_two_right {A B : Finset V} {h : V}
    (hm : MaxOrder G A B) (hA : h ∉ A) (hB : h ∉ B) : 2 ≤ degIn G B h :=
  hole_deg_ge_two_left G (maxOrder_symm G hm) hB hA

omit [DecidableRel G.Adj] in
private lemma cliqueFree_three_not_adj {u v w : V} (htf : G.CliqueFree 3)
    (h1 : G.Adj u v) (h2 : G.Adj u w) : ¬ G.Adj v w := by
  intro h3
  have hne1 : u ≠ v := G.ne_of_adj h1
  have hne2 : u ≠ w := G.ne_of_adj h2
  have hne3 : v ≠ w := G.ne_of_adj h3
  refine htf {u, v, w} ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact h1
    · exact h2
    · exact h1.symm
    · exact (hxy rfl).elim
    · exact h3
    · exact h2.symm
    · exact h3.symm
    · exact (hxy rfl).elim
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne3]
    · simp [hne1, hne2]

/- ### Part 2: Components, induced odd cycles, and Lemma 2 -/

private def ReachIn (U : Finset V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ G.Adj x y) u v

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma reachIn_symm {U : Finset V} {u v : V} (h : ReachIn G U u v) :
    ReachIn G U v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

private noncomputable def compIn (U : Finset V) (h : V) : Finset V :=
  by classical exact U.filter (ReachIn G U h)

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma mem_compIn {U : Finset V} {h x : V} :
    x ∈ compIn G U h ↔ x ∈ U ∧ ReachIn G U h x := by
  classical simp [compIn]

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma compIn_subset (U : Finset V) (h : V) : compIn G U h ⊆ U := by
  classical exact Finset.filter_subset _ U

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma self_mem_compIn {U : Finset V} {h : V} (hh : h ∈ U) : h ∈ compIn G U h :=
  (mem_compIn G).2 ⟨hh, Relation.ReflTransGen.refl⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma compIn_closed_adj {U : Finset V} {h x y : V}
    (hx : x ∈ compIn G U h) (hy : y ∈ U) (ha : G.Adj x y) : y ∈ compIn G U h := by
  rw [mem_compIn] at hx ⊢
  exact ⟨hy, hx.2.tail ⟨hx.1, hy, ha⟩⟩

omit [DecidableRel G.Adj] in
private lemma compIn_no_edges_out {U : Finset V} {h x y : V}
    (hx : x ∈ compIn G U h) (hy : y ∈ U \ compIn G U h) : ¬ G.Adj x y := by
  intro ha
  exact (Finset.mem_sdiff.1 hy).2 (compIn_closed_adj G hx (Finset.mem_sdiff.1 hy).1 ha)

omit [DecidableEq V] in
private lemma degIn_compIn_eq {U : Finset V} {h x : V} (hx : x ∈ compIn G U h) :
    degIn G (compIn G U h) x = degIn G U x := by
  unfold degIn
  congr 1
  ext y
  simp only [mem_nbrsIn]
  exact ⟨fun ⟨hy, ha⟩ => ⟨compIn_subset G U h hy, ha⟩,
    fun ⟨hy, ha⟩ => ⟨compIn_closed_adj G hx hy ha, ha⟩⟩

private structure RecCycle where
  verts : List V
  nodup : verts.Nodup
  len_ge_five : 5 ≤ verts.length
  adj_iff : ∀ (i j : Fin verts.length),
    G.Adj verts[i] verts[j] ↔
      (i.1 + 1) % verts.length = j.1 ∨ (j.1 + 1) % verts.length = i.1

private def RecCycle.entrant (c : RecCycle G) : V :=
  c.verts[0]'(by have := c.len_ge_five; omega)

private def RecCycle.siteSet (c : RecCycle G) : Finset V :=
  c.verts.toFinset

private def RecCycle.puncture (c : RecCycle G) : Finset V :=
  c.siteSet.erase c.entrant

omit [DecidableRel G.Adj] in
private lemma RecCycle.mem_siteSet {c : RecCycle G} {v : V} :
    v ∈ c.siteSet ↔ v ∈ c.verts :=
  List.mem_toFinset

omit [DecidableRel G.Adj] in
private lemma RecCycle.entrant_mem (c : RecCycle G) : c.entrant ∈ c.siteSet :=
  c.mem_siteSet.2 (List.getElem_mem _)

omit [DecidableRel G.Adj] in
private lemma RecCycle.card_siteSet (c : RecCycle G) : c.siteSet.card = c.verts.length :=
  List.toFinset_card_of_nodup c.nodup

private lemma RecCycle.degIn_siteSet (c : RecCycle G) {v : V} (hv : v ∈ c.siteSet) :
    degIn G c.siteSet v = 2 := by
  rw [RecCycle.mem_siteSet] at hv
  rcases List.getElem_of_mem hv with ⟨i, hi, rfl⟩
  let k := c.verts.length
  have hk : 5 ≤ k := c.len_ge_five
  let i1 : Fin k := ⟨(i + 1) % k, Nat.mod_lt _ (by omega)⟩
  let i2 : Fin k := ⟨(i + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hne : i1 ≠ i2 := by
    intro heq
    have hval : (i + 1) % k = (i + k - 1) % k := congrArg Fin.val heq
    rw [mod_succ_eq_of_lt hi, mod_pred_eq_of_lt (by omega) hi] at hval
    split_ifs at hval <;> omega
  have hset : nbrsIn G c.siteSet c.verts[i] = {c.verts[i1.1]'i1.2, c.verts[i2.1]'i2.2} := by
    ext w
    simp only [mem_nbrsIn, RecCycle.mem_siteSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, ha⟩
      rcases List.getElem_of_mem hw with ⟨j, hj, rfl⟩
      have h := (c.adj_iff ⟨i, hi⟩ ⟨j, hj⟩).1 ha
      rcases h with h1 | h2
      · left
        have hj' : j = i1.1 := h1.symm
        simp only [hj']
      · right
        change (j + 1) % k = i at h2
        rw [mod_succ_eq_of_lt hj] at h2
        have hj' : j = i2.1 := by
          change j = (i + k - 1) % k
          rw [mod_pred_eq_of_lt (by omega) hi]
          split_ifs at h2 ⊢ <;> omega
        simp only [hj']
    · rintro (rfl | rfl)
      · refine ⟨List.getElem_mem _, (c.adj_iff ⟨i, hi⟩ i1).2 (Or.inl rfl)⟩
      · refine ⟨List.getElem_mem _, (c.adj_iff ⟨i, hi⟩ i2).2 (Or.inr ?_)⟩
        exact mod_pred_succ (by omega) hi
  rw [degIn, hset, Finset.card_pair]
  intro heq
  exact hne (Fin.ext ((c.nodup.getElem_inj_iff).1 heq))

private lemma RecCycle.twoEdges_erase (c : RecCycle G) {x : V} (hx : x ∈ c.siteSet) :
    twoEdges G (c.siteSet.erase x) = 2 * (c.verts.length - 2) := by
  have htot : twoEdges G c.siteSet = 2 * c.verts.length := by
    unfold twoEdges
    rw [Finset.sum_congr rfl (fun v hv => c.degIn_siteSet G hv), Finset.sum_const,
      smul_eq_mul, c.card_siteSet, mul_comm]
  have he := ReedOmegaDeltaChiPrivate.twoEdges_erase G hx
  rw [htot, c.degIn_siteSet G hx] at he
  have := c.len_ge_five
  omega

omit [DecidableRel G.Adj] in
private lemma RecCycle.isBip_erase (c : RecCycle G) {x : V} (hx : x ∈ c.siteSet) :
    IsBip G (c.siteSet.erase x) := by
  rw [RecCycle.mem_siteSet] at hx
  rcases List.getElem_of_mem hx with ⟨r, hr, rfl⟩
  let k := c.verts.length
  have hk : 5 ≤ k := c.len_ge_five
  refine ⟨fun v => if h : v ∈ c.verts then
      decide (((c.verts.idxOf v + k - r) % k) % 2 = 0) else false, ?_⟩
  intro u hu v hv ha
  have hu' : u ≠ c.verts[r] ∧ u ∈ c.verts := by
    simpa [RecCycle.mem_siteSet] using Finset.mem_erase.1 hu
  have hv' : v ≠ c.verts[r] ∧ v ∈ c.verts := by
    simpa [RecCycle.mem_siteSet] using Finset.mem_erase.1 hv
  rcases List.getElem_of_mem hu'.2 with ⟨i, hi, rfl⟩
  rcases List.getElem_of_mem hv'.2 with ⟨j, hj, rfl⟩
  have hir : i ≠ r := fun h => hu'.1 (by congr 1)
  have hjr : j ≠ r := fun h => hv'.1 (by congr 1)
  have hidx_i : c.verts.idxOf c.verts[i] = i := c.nodup.idxOf_getElem i hi
  have hidx_j : c.verts.idxOf c.verts[j] = j := c.nodup.idxOf_getElem j hj
  simp only [hu'.2, hv'.2, ↓reduceDIte, hidx_i, hidx_j, ne_eq, decide_eq_decide]
  have hadj := (c.adj_iff ⟨i, hi⟩ ⟨j, hj⟩).1 ha
  change (i + 1) % k = j ∨ (j + 1) % k = i at hadj
  rw [mod_succ_eq_of_lt hi, mod_succ_eq_of_lt hj] at hadj
  rw [mod_sub_eq_ite hr hi, mod_sub_eq_ite hr hj]
  rcases hadj with h1 | h2
  · split_ifs at h1 ⊢ <;> omega
  · split_ifs at h2 ⊢ <;> omega

omit [DecidableRel G.Adj] in
private lemma RecCycle.reachIn_erase (c : RecCycle G) {x : V} (hx : x ∈ c.siteSet) :
    ∀ u ∈ c.siteSet.erase x, ∀ v ∈ c.siteSet.erase x, ReachIn G (c.siteSet.erase x) u v := by
  rw [RecCycle.mem_siteSet] at hx
  rcases List.getElem_of_mem hx with ⟨r, hr, rfl⟩
  let k := c.verts.length
  have hk : 5 ≤ k := c.len_ge_five
  have hstep : ∀ d : ℕ, 1 ≤ d → d < k →
      ReachIn G (c.siteSet.erase c.verts[r])
        (c.verts[(r + 1) % k]'(Nat.mod_lt _ (by omega)))
        (c.verts[(r + d) % k]'(Nat.mod_lt _ (by omega))) := by
    intro d hd1 hdk
    induction d with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; exact Relation.ReflTransGen.refl
      · have hm1 : 1 ≤ m := by omega
        have hmk : m < k := by omega
        have hprev := ih hm1 hmk
        have hne_mod : ∀ t, 1 ≤ t → t < k → (r + t) % k ≠ r := by
          intro t ht1 htk heq
          by_cases hlt : r + t < k
          · rw [Nat.mod_eq_of_lt hlt] at heq; omega
          · have h1 : r + t = (r + t - k) + k := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq; omega
        have hne1 : (r + m) % k ≠ r := hne_mod m hm1 hmk
        have hne2 : (r + (m + 1)) % k ≠ r := hne_mod (m + 1) (by omega) hdk
        have hmem1 : c.verts[(r + m) % k]'(Nat.mod_lt _ (by omega)) ∈
            c.siteSet.erase c.verts[r] :=
          Finset.mem_erase.2 ⟨fun heq => hne1 ((c.nodup.getElem_inj_iff).1 heq),
            c.mem_siteSet.2 (List.getElem_mem _)⟩
        have hmem2 : c.verts[(r + (m + 1)) % k]'(Nat.mod_lt _ (by omega)) ∈
            c.siteSet.erase c.verts[r] :=
          Finset.mem_erase.2 ⟨fun heq => hne2 ((c.nodup.getElem_inj_iff).1 heq),
            c.mem_siteSet.2 (List.getElem_mem _)⟩
        have hadj : G.Adj (c.verts[(r + m) % k]'(Nat.mod_lt _ (by omega)))
            (c.verts[(r + (m + 1)) % k]'(Nat.mod_lt _ (by omega))) := by
          apply (c.adj_iff ⟨(r + m) % k, Nat.mod_lt _ (by omega)⟩
            ⟨(r + (m + 1)) % k, Nat.mod_lt _ (by omega)⟩).2
          exact Or.inl mod_add_succ
        exact hprev.tail ⟨hmem1, hmem2, hadj⟩
  intro u hu v hv
  have hu' : u ≠ c.verts[r] ∧ u ∈ c.verts := by
    simpa [RecCycle.mem_siteSet] using Finset.mem_erase.1 hu
  have hv' : v ≠ c.verts[r] ∧ v ∈ c.verts := by
    simpa [RecCycle.mem_siteSet] using Finset.mem_erase.1 hv
  rcases List.getElem_of_mem hu'.2 with ⟨i, hi, rfl⟩
  rcases List.getElem_of_mem hv'.2 with ⟨j, hj, rfl⟩
  have hir : i ≠ r := fun h => hu'.1 (by congr 1)
  have hjr : j ≠ r := fun h => hv'.1 (by congr 1)
  let di := (i + k - r) % k
  let dj := (j + k - r) % k
  have hdi1 : 1 ≤ di := by
    dsimp only [di]; rw [mod_sub_eq_ite hr hi]; split_ifs <;> omega
  have hdik : di < k := Nat.mod_lt _ (by omega)
  have hdj1 : 1 ≤ dj := by
    dsimp only [dj]; rw [mod_sub_eq_ite hr hj]; split_ifs <;> omega
  have hdjk : dj < k := Nat.mod_lt _ (by omega)
  have hri : (r + di) % k = i := mod_sub_self_add hr hi
  have hrj : (r + dj) % k = j := mod_sub_self_add hr hj
  have h1 := hstep di hdi1 hdik
  have h2 := hstep dj hdj1 hdjk
  simp only [hri] at h1
  simp only [hrj] at h2
  exact (reachIn_symm G h1).trans h2

private lemma RecCycle.deg_one_iff_adj (c : RecCycle G) {x v : V}
    (hx : x ∈ c.siteSet) (hv : v ∈ c.siteSet.erase x) :
    degIn G (c.siteSet.erase x) v = 1 ↔ G.Adj x v := by
  have hdeg := c.degIn_siteSet G (Finset.mem_of_mem_erase hv)
  have he := degIn_erase_of_mem G (S := c.siteSet) (x := x) (y := v) hx
  rw [hdeg] at he
  by_cases ha : G.Adj x v
  · rw [if_pos ha.symm] at he
    exact ⟨fun _ => ha, fun _ => by omega⟩
  · rw [if_neg (fun h => ha h.symm)] at he
    exact ⟨fun h1 => by omega, fun h1 => (ha h1).elim⟩

private def RecCycle.part4 (c : RecCycle G) : Finset V :=
  {c.verts[1]'(by have := c.len_ge_five; omega),
   c.verts[2]'(by have := c.len_ge_five; omega),
   c.verts[3]'(by have := c.len_ge_five; omega),
   c.verts[4]'(by have := c.len_ge_five; omega)}

omit [DecidableRel G.Adj] in
private lemma RecCycle.part4_subset_puncture (c : RecCycle G) :
    c.part4 G ⊆ c.puncture G := by
  intro v hv
  have hk := c.len_ge_five
  have hne : ∀ (a b : ℕ) (ha : a < c.verts.length) (hb : b < c.verts.length),
      a ≠ b → c.verts[a]'ha ≠ c.verts[b]'hb := fun a b ha hb hab heq =>
    hab ((c.nodup.getElem_inj_iff).1 heq)
  simp only [RecCycle.part4, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl <;>
    exact Finset.mem_erase.2 ⟨hne _ 0 _ _ (by omega), c.mem_siteSet.2 (List.getElem_mem _)⟩

omit [DecidableRel G.Adj] in
private lemma RecCycle.card_part4 (c : RecCycle G) : (c.part4 G).card = 4 := by
  have hk := c.len_ge_five
  have hne : ∀ (a b : ℕ) (ha : a < c.verts.length) (hb : b < c.verts.length),
      a ≠ b → c.verts[a]'ha ≠ c.verts[b]'hb := fun a b ha hb hab heq =>
    hab ((c.nodup.getElem_inj_iff).1 heq)
  unfold RecCycle.part4
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hne 3 4 _ _ (by omega)]
  · simp [hne 2 3 _ _ (by omega), hne 2 4 _ _ (by omega)]
  · simp [hne 1 2 _ _ (by omega), hne 1 3 _ _ (by omega), hne 1 4 _ _ (by omega)]

omit [DecidableRel G.Adj] in
private lemma RecCycle.part4_pairs_adj (c : RecCycle G) :
    ∃ a1 a2 b1 b2, c.part4 G = {a1, a2, b1, b2} ∧ G.Adj a1 a2 ∧ G.Adj b1 b2 := by
  have hk := c.len_ge_five
  refine ⟨c.verts[1], c.verts[2], c.verts[3], c.verts[4], rfl, ?_, ?_⟩
  · apply (c.adj_iff ⟨1, by omega⟩ ⟨2, by omega⟩).2
    left; change (1 + 1) % c.verts.length = 2; exact Nat.mod_eq_of_lt (by omega)
  · apply (c.adj_iff ⟨3, by omega⟩ ⟨4, by omega⟩).2
    left; change (3 + 1) % c.verts.length = 4; exact Nat.mod_eq_of_lt (by omega)

private lemma cycle_of_two_reg {C : Finset V} {h : V}
    (hh : h ∈ C) (hconn : ∀ x ∈ C, ReachIn G C h x) (hreg : ∀ x ∈ C, degIn G C x = 2) :
    ∃ L : List V, L.Nodup ∧ 3 ≤ L.length ∧
      (∃ h0 : 0 < L.length, L[0]'h0 = h) ∧
      (∀ v, v ∈ L ↔ v ∈ C) ∧
      (∀ (i j : Fin L.length),
        G.Adj L[i] L[j] ↔ (i.1 + 1) % L.length = j.1 ∨ (j.1 + 1) % L.length = i.1) := by
  classical
  let IsGoodPath : List V → Prop := fun L =>
    L.Nodup ∧ 2 ≤ L.length ∧ (∀ v ∈ L, v ∈ C) ∧
      (∃ h0 : 0 < L.length, L[0]'h0 = h) ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1])
  have hex2 : ∃ L : List V, IsGoodPath L := by
    have hpos : 0 < (nbrsIn G C h).card := by rw [← degIn, hreg h hh]; omega
    rcases Finset.card_pos.1 hpos with ⟨v1, hv1⟩
    rw [mem_nbrsIn] at hv1
    refine ⟨[h, v1], ?_, by simp, ?_, ⟨by simp, rfl⟩, ?_⟩
    · simp [G.ne_of_adj hv1.2]
    · intro v hv; simp at hv; rcases hv with rfl | rfl; exact hh; exact hv1.1
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have hi0 : i = 0 := by omega
      subst hi0; exact hv1.2
  have hbound : ∀ L : List V, IsGoodPath L → L.length ≤ C.card := by
    intro L hL
    have hsub : L.toFinset ⊆ C := fun v hv => hL.2.2.1 v (List.mem_toFinset.1 hv)
    rw [← List.toFinset_card_of_nodup hL.1]
    exact Finset.card_le_card hsub
  have hexMax : ∃ L : List V, IsGoodPath L ∧ ∀ L', IsGoodPath L' → L'.length ≤ L.length := by
    let S : Finset ℕ := (Finset.range (C.card + 1)).filter
      (fun n => ∃ L, IsGoodPath L ∧ L.length = n)
    rcases hex2 with ⟨L0, hL0⟩
    have hSne : S.Nonempty := ⟨L0.length, Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hbound L0 hL0)), L0, hL0, rfl⟩⟩
    rcases Finset.exists_max_image S id hSne with ⟨m, hm, hm_max⟩
    rcases (Finset.mem_filter.1 hm).2 with ⟨L, hL, rfl⟩
    refine ⟨L, hL, fun L' hL' => hm_max L'.length (Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hbound L' hL')), L', hL', rfl⟩)⟩
  rcases hexMax with ⟨L, ⟨hnd, hlen2, hsubC, ⟨h0, hhead⟩, hadj_consec⟩, hmax⟩
  let m := L.length
  have hm_eq : L.length = m := rfl
  let ulast := L[m - 1]'(by omega)
  let uprev := L[m - 2]'(by omega)
  have hulast : ulast ∈ C := hsubC ulast (List.getElem_mem _)
  have huprev : uprev ∈ C := hsubC uprev (List.getElem_mem _)
  have hadj_lp : G.Adj ulast uprev := by
    have hstep := hadj_consec (m - 2) (by omega)
    have h1 : m - 2 + 1 = m - 1 := by omega
    exact (by simpa [ulast, uprev, h1] using hstep : G.Adj uprev ulast).symm
  have hdeg_last : (nbrsIn G C ulast).card = 2 := hreg ulast hulast
  have hmem_prev : uprev ∈ nbrsIn G C ulast := (mem_nbrsIn G).2 ⟨huprev, hadj_lp⟩
  have hother_ne : ((nbrsIn G C ulast).erase uprev).Nonempty := by
    rw [Finset.card_pos.symm, Finset.card_erase_of_mem hmem_prev, hdeg_last]; omega
  rcases hother_ne with ⟨w, hw⟩
  rcases Finset.mem_erase.1 hw with ⟨hw_ne_prev, hw_nbr⟩
  rcases (mem_nbrsIn G).1 hw_nbr with ⟨hwC, hadj_lw⟩
  have hw_in_L : w ∈ L := by
    by_contra hw_not
    have hL' : IsGoodPath (L ++ [w]) := by
      refine ⟨?_, by simp; omega, ?_, ⟨by simp, by rw [List.getElem_append_left h0, hhead]⟩, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton w, fun x hx y hy heq => by
          simp at hy; subst hy; subst heq; exact hw_not hx⟩
      · intro v hv; simp at hv; rcases hv with hv | rfl; exact hsubC v hv; exact hwC
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < m
        · simp [List.getElem_append_left (by omega : i < m),
            List.getElem_append_left hlt, hadj_consec i hlt]
        · have him : i = m - 1 := by omega
          subst him
          have h1 : (L ++ [w])[m - 1]'(by simp; omega) = ulast :=
            List.getElem_append_left (by omega)
          have h2 : (L ++ [w])[m - 1 + 1]'(by simp; omega) = w := by
            have hidx : m - 1 + 1 = m := by omega
            simp [hidx, hm_eq]
          rw [h1, h2]; exact hadj_lw
    have hle := hmax (L ++ [w]) hL'
    simp at hle
  rcases List.getElem_of_mem hw_in_L with ⟨jw, hjw, hLw⟩
  have hjw_ne_last : jw ≠ m - 1 := fun heq => by
    subst heq; exact G.ne_of_adj (hLw ▸ hadj_lw) rfl
  have hjw_ne_prev : jw ≠ m - 2 := fun heq => by
    subst heq; exact hw_ne_prev hLw.symm
  have hjw0 : jw = 0 := by
    by_contra hpos
    have hlt : jw + 1 < m - 1 := by omega
    have hjw_in : L[jw] ∈ C := hsubC _ (List.getElem_mem _)
    have hnb1 : L[jw - 1]'(by omega) ∈ nbrsIn G C L[jw] := by
      refine (mem_nbrsIn G).2 ⟨hsubC _ (List.getElem_mem _), ?_⟩
      have h1 : jw - 1 + 1 = jw := by omega
      have hstep := hadj_consec (jw - 1) (by omega)
      have hstep' : G.Adj (L[jw - 1]'(by omega)) L[jw] := by simpa [h1] using hstep
      exact hstep'.symm
    have hnb2 : L[jw + 1]'(by omega) ∈ nbrsIn G C L[jw] :=
      (mem_nbrsIn G).2 ⟨hsubC _ (List.getElem_mem _), hadj_consec jw (by omega)⟩
    have hnb3 : ulast ∈ nbrsIn G C L[jw] :=
      (mem_nbrsIn G).2 ⟨hulast, (hLw ▸ hadj_lw).symm⟩
    have hsub3 : ({L[jw - 1]'(by omega), L[jw + 1]'(by omega), ulast} : Finset V) ⊆
        nbrsIn G C L[jw] := by
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl; exact hnb1; exact hnb2; exact hnb3
    have hinj : ∀ a b (ha : a < m) (hb : b < m), a ≠ b → L[a]'ha ≠ L[b]'hb :=
      fun a b ha hb hab heq => hab ((hnd.getElem_inj_iff).1 heq)
    have hcard3 : ({L[jw - 1]'(by omega), L[jw + 1]'(by omega), ulast} : Finset V).card = 3 := by
      have h12 : L[jw - 1]'(by omega) ≠ L[jw + 1]'(by omega) := hinj _ _ _ _ (by omega)
      have h13 : L[jw - 1]'(by omega) ≠ ulast := hinj _ _ _ _ (by omega)
      have h23 : L[jw + 1]'(by omega) ≠ ulast := hinj _ _ _ _ (by omega)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact Finset.notMem_singleton.2 h23
      · simp [h12, h13]
    have hle := Finset.card_le_card hsub3
    rw [hcard3, ← degIn, hreg _ hjw_in] at hle
    omega
  have hlen3 : 3 ≤ m := by omega
  have hclose : G.Adj ulast L[0] := by
    have hw0 : w = L[0] := by rw [← hLw]; congr 1
    exact hw0 ▸ hadj_lw
  have hcyc_adj : ∀ (i : Fin m),
      G.Adj L[i] (L[(i.1 + 1) % m]'(Nat.mod_lt _ (by omega))) := by
    intro i
    by_cases hlt : i.1 + 1 < m
    · simp only [Nat.mod_eq_of_lt hlt]
      exact hadj_consec i.1 hlt
    · have him : i.1 = m - 1 := by omega
      have hmod : (i.1 + 1) % m = 0 := by
        rw [him, show m - 1 + 1 = m by omega, Nat.mod_self]
      have hLi : L[i] = ulast := by simp [ulast, him]
      have hL0 : L[(i.1 + 1) % m]'(Nat.mod_lt _ (by omega)) = L[0] := by simp [hmod]
      rw [hLi, hL0]; exact hclose
  have hnbrs_eq : ∀ (i : Fin m),
      nbrsIn G C L[i] = {L[(i.1 + 1) % m]'(Nat.mod_lt _ (by omega)),
        L[(i.1 + m - 1) % m]'(Nat.mod_lt _ (by omega))} := by
    intro i
    have hne : (i.1 + 1) % m ≠ (i.1 + m - 1) % m := by
      rw [mod_succ_eq_of_lt i.2, mod_pred_eq_of_lt (by omega) i.2]
      split_ifs <;> omega
    have hvne : L[(i.1 + 1) % m]'(Nat.mod_lt _ (by omega)) ≠
        L[(i.1 + m - 1) % m]'(Nat.mod_lt _ (by omega)) :=
      fun heq => hne ((hnd.getElem_inj_iff).1 heq)
    have hsub : ({L[(i.1 + 1) % m]'(Nat.mod_lt _ (by omega)),
        L[(i.1 + m - 1) % m]'(Nat.mod_lt _ (by omega))} : Finset V) ⊆ nbrsIn G C L[i] := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact (mem_nbrsIn G).2 ⟨hsubC _ (List.getElem_mem _), hcyc_adj i⟩
      · refine (mem_nbrsIn G).2 ⟨hsubC _ (List.getElem_mem _), ?_⟩
        have hstep := hcyc_adj ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
        have hidx : ((i.1 + m - 1) % m + 1) % m = i.1 := mod_pred_succ (by omega) i.2
        have hstep' : G.Adj (L[(i.1 + m - 1) % m]'(Nat.mod_lt _ (by omega))) L[i] := by
          simpa [hidx] using hstep
        exact hstep'.symm
    have hcard_le : (nbrsIn G C L[i]).card ≤ ({L[(i.1 + 1) % m]'(Nat.mod_lt _ (by omega)),
        L[(i.1 + m - 1) % m]'(Nat.mod_lt _ (by omega))} : Finset V).card := by
      rw [Finset.card_pair hvne]
      exact le_of_eq (hreg _ (hsubC _ (List.getElem_mem _)))
    exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
  have hmem_iff : ∀ v, v ∈ L ↔ v ∈ C := by
    intro v
    refine ⟨hsubC v, fun hvC => ?_⟩
    have hreach := hconn v hvC
    have h0L : h ∈ L := hhead ▸ List.getElem_mem h0
    induction hreach with
    | refl => exact h0L
    | @tail x y _ hstep ih =>
      rcases List.getElem_of_mem (ih hstep.1) with ⟨i, hi, hi_eq⟩
      have hnb : y ∈ nbrsIn G C L[(⟨i, hi⟩ : Fin m)] :=
        (mem_nbrsIn G).2 ⟨hstep.2.1, hi_eq ▸ hstep.2.2⟩
      rw [hnbrs_eq ⟨i, hi⟩] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with h1 | h2
      · rw [h1]; exact List.getElem_mem _
      · rw [h2]; exact List.getElem_mem _
  refine ⟨L, hnd, hlen3, ⟨h0, hhead⟩, hmem_iff, fun i j => ?_⟩
  constructor
  · intro ha
    have hnb : L[j] ∈ nbrsIn G C L[i] := (mem_nbrsIn G).2 ⟨hsubC _ (List.getElem_mem _), ha⟩
    rw [hnbrs_eq i] at hnb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with heq | heq
    · left; exact ((hnd.getElem_inj_iff).1 heq).symm
    · right
      have h1 : j.1 = (i.1 + m - 1) % m := (hnd.getElem_inj_iff).1 heq
      rw [h1]
      exact mod_pred_succ (by omega) i.2
  · intro hor
    rcases hor with h1 | h2
    · have hj_eq : j.1 = (i.1 + 1) % m := h1.symm
      have hLj : L[j] = L[(i.1 + 1) % m]'(Nat.mod_lt _ (by omega)) := by
        simp [hj_eq]
      rw [hLj]; exact hcyc_adj i
    · have hi_eq : i.1 = (j.1 + 1) % m := h2.symm
      have hLi : L[i] = L[(j.1 + 1) % m]'(Nat.mod_lt _ (by omega)) := by
        simp [hi_eq]
      rw [hLi]; exact (hcyc_adj j).symm

private lemma lemma2 {A B : Finset V} {h : V}
    (htf : G.CliqueFree 3) (hopt : Optimal G A B)
    (hA : h ∉ A) (hB : h ∉ B) (hdeg : degIn G A h = 2) :
    ∃ c : RecCycle G, c.entrant = h ∧ c.siteSet = compIn G (insert h A) h ∧
      c.puncture ⊆ A ∧
      (∀ x ∈ c.siteSet, Optimal G ((insert h A).erase x) B) ∧
      (∀ u ∈ c.siteSet, ∀ v ∈ A \ c.puncture, ¬ G.Adj u v) := by
  let U := insert h A
  let C := compIn G U h
  have hprop_aux : ∀ x, ReachIn G U h x → Optimal G (U.erase x) B ∧ degIn G U x = 2 := by
    intro x hreach
    induction hreach with
    | refl =>
      refine ⟨?_, ?_⟩
      · simpa [U, Finset.erase_insert hA] using hopt
      · rw [degIn_insert_self]; exact hdeg
    | @tail x y _ hstep ih =>
      rcases ih with ⟨hopt_x, hdeg_x⟩
      rcases hstep with ⟨hxU, hyU, hxy⟩
      have hne : x ≠ y := G.ne_of_adj hxy
      have hUx_bip : IsBip G ((U.erase x).erase y) :=
        isBip_subset G (Finset.erase_subset y _) hopt_x.1.1.2.1
      have hdeg_x_sub : degIn G ((U.erase x).erase y) x ≤ 1 := by
        have h1 := degIn_erase_of_mem G (S := U) (x := y) (y := x) hyU
        rw [hdeg_x, if_pos hxy] at h1
        have h2 : degIn G ((U.erase x).erase y) x = degIn G (U.erase y) x := by
          rw [Finset.erase_right_comm, degIn_erase_self]
        omega
      have hUy_eq : U.erase y = insert x ((U.erase x).erase y) := by
        ext z; simp only [Finset.mem_erase, Finset.mem_insert]
        by_cases hzx : z = x
        · subst hzx; simp [hne, hxU]
        · simp [hzx]
      have hUy_bip : IsBip G (U.erase y) := by
        rw [hUy_eq]; exact isBip_insert_of_deg_le_one G hUx_bip hdeg_x_sub
      have hUy_disj : Disjoint (U.erase y) B :=
        Disjoint.mono_left (Finset.erase_subset y U)
          (Finset.disjoint_insert_left.2 ⟨hB, hopt.1.1.1⟩)
      have hUy_valid : ValidPair G (U.erase y) B := ⟨hUy_disj, hUy_bip, hopt.1.1.2.2⟩
      have hcard_eq : (U.erase y).card = (U.erase x).card := by
        rw [Finset.card_erase_of_mem hyU, Finset.card_erase_of_mem hxU]
      have hUy_max : MaxOrder G (U.erase y) B :=
        ⟨hUy_valid, fun A' B' hv => by rw [hcard_eq]; exact hopt_x.1.2 A' B' hv⟩
      have hcost_le : twoEdges G (U.erase x) + twoEdges G B ≤
          twoEdges G (U.erase y) + twoEdges G B := hopt_x.2 (U.erase y) B hUy_max
      have he_x := twoEdges_erase G hxU
      have he_y := twoEdges_erase G hyU
      have hdeg_y_le : degIn G U y ≤ 2 := by omega
      have hy_not_B : y ∉ B := Finset.disjoint_left.1
        (Finset.disjoint_insert_left.2 ⟨hB, hopt.1.1.1⟩) hyU
      have hdeg_y_ge : 2 ≤ degIn G U y := by
        have := hole_deg_ge_two_left G hUy_max (Finset.notMem_erase y U) hy_not_B
        rwa [degIn_erase_self] at this
      have hdeg_y : degIn G U y = 2 := by omega
      refine ⟨⟨hUy_max, fun A' B' hm' => ?_⟩, hdeg_y⟩
      have hcost_eq : twoEdges G (U.erase y) = twoEdges G (U.erase x) := by omega
      rw [hcost_eq]; exact hopt_x.2 A' B' hm'
  have hprop : ∀ x ∈ C, Optimal G (U.erase x) B ∧ degIn G U x = 2 :=
    fun x hx => hprop_aux x ((mem_compIn G).1 hx).2
  have hhC : h ∈ C := self_mem_compIn G (Finset.mem_insert_self h A)
  have hconn_aux : ∀ x, ReachIn G U h x → ReachIn G C h x := by
    intro x hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y hr' hstep ih =>
      have hx' : x ∈ C := (mem_compIn G).2 ⟨hstep.1, hr'⟩
      have hy' : y ∈ C := compIn_closed_adj G hx' hstep.2.1 hstep.2.2
      exact ih.tail ⟨hx', hy', hstep.2.2⟩
  have hconn : ∀ x ∈ C, ReachIn G C h x := fun x hx => hconn_aux x ((mem_compIn G).1 hx).2
  have hreg : ∀ x ∈ C, degIn G C x = 2 := fun x hx => by
    rw [degIn_compIn_eq G hx]; exact (hprop x hx).2
  rcases cycle_of_two_reg G hhC hconn hreg with ⟨L, hnd, hlen3, ⟨h0, hhead⟩, hmem_iff, hadj_iff⟩
  have hC_not_bip : ¬ IsBip G C := by
    intro hCbip
    have hUC_bip : IsBip G (U \ C) := by
      have hsub : U \ C ⊆ A := by
        intro v hv
        rcases Finset.mem_sdiff.1 hv with ⟨hvU, hvC⟩
        exact (Finset.mem_insert.1 hvU).resolve_left (fun heq => hvC (heq ▸ hhC))
      exact isBip_subset G hsub hopt.1.1.2.1
    have hU_bip : IsBip G U := by
      have hunion : C ∪ (U \ C) = U := Finset.union_sdiff_of_subset (compIn_subset G U h)
      rw [← hunion]
      exact isBip_union_no_edges G Finset.disjoint_sdiff hCbip hUC_bip
        (fun u hu v hv => compIn_no_edges_out G hu hv)
    have hU_valid : ValidPair G U B :=
      ⟨Finset.disjoint_insert_left.2 ⟨hB, hopt.1.1.1⟩, hU_bip, hopt.1.1.2.2⟩
    have hle := hopt.1.2 U B hU_valid
    rw [Finset.card_insert_of_notMem hA] at hle
    omega
  have hodd : L.length % 2 = 1 := by
    by_contra heven
    have hmod0 : L.length % 2 = 0 := by omega
    refine hC_not_bip ⟨fun v => if h : v ∈ L then decide (L.idxOf v % 2 = 0) else false, ?_⟩
    intro u hu v hv ha
    have huL : u ∈ L := (hmem_iff u).2 hu
    have hvL : v ∈ L := (hmem_iff v).2 hv
    rcases List.getElem_of_mem huL with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem hvL with ⟨j, hj, rfl⟩
    simp only [huL, hvL, ↓reduceDIte, hnd.idxOf_getElem i hi, hnd.idxOf_getElem j hj,
      ne_eq, decide_eq_decide]
    have h1 := (hadj_iff ⟨i, hi⟩ ⟨j, hj⟩).1 ha
    change (i + 1) % L.length = j ∨ (j + 1) % L.length = i at h1
    rw [mod_succ_eq_of_lt hi, mod_succ_eq_of_lt hj] at h1
    rcases h1 with h1 | h2
    · split_ifs at h1 <;> omega
    · split_ifs at h2 <;> omega
  have hne3 : L.length ≠ 3 := by
    intro h3
    have ha01 : G.Adj (L[0]'(by omega)) (L[1]'(by omega)) :=
      (hadj_iff ⟨0, by omega⟩ ⟨1, by omega⟩).2 (Or.inl (by simp [h3]))
    have ha02 : G.Adj (L[0]'(by omega)) (L[2]'(by omega)) :=
      (hadj_iff ⟨0, by omega⟩ ⟨2, by omega⟩).2 (Or.inr (by simp [h3]))
    have ha12 : G.Adj (L[1]'(by omega)) (L[2]'(by omega)) :=
      (hadj_iff ⟨1, by omega⟩ ⟨2, by omega⟩).2 (Or.inl (by simp [h3]))
    exact cliqueFree_three_not_adj G htf ha01 ha02 ha12
  have hlen5 : 5 ≤ L.length := by omega
  let c : RecCycle G := ⟨L, hnd, hlen5, hadj_iff⟩
  have hent : c.entrant = h := hhead
  have hsite : c.siteSet = C := by
    ext v; rw [RecCycle.mem_siteSet]; exact hmem_iff v
  have hpunc : c.puncture ⊆ A := by
    intro v hv
    rcases Finset.mem_erase.1 hv with ⟨hne, hvC⟩
    rw [hsite] at hvC
    rw [hent] at hne
    exact (Finset.mem_insert.1 (compIn_subset G U h hvC)).resolve_left hne
  refine ⟨c, hent, hsite, hpunc, fun x hx => (hprop x (hsite ▸ hx)).1, ?_⟩
  intro u hu v hv
  have hvU : v ∈ U \ C := by
    rcases Finset.mem_sdiff.1 hv with ⟨hvA, hvp⟩
    refine Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hvA, fun hvC => hvp ?_⟩
    rw [RecCycle.puncture, hsite, hent]
    exact Finset.mem_erase.2 ⟨fun heq => hA (heq ▸ hvA), hvC⟩
  have huC : u ∈ C := hsite ▸ hu
  exact compIn_no_edges_out G huC hvU

/- ### Part 3: Forests of odd cycles, placements, and parent-chain routing -/

private def predIn {α : Type*} [DecidableEq α] : List α → α → Option α
  | [], _ => none
  | [_], _ => none
  | a :: b :: t, x => if b = x then some a else predIn (b :: t) x

private lemma predIn_some_mem_adj {α : Type*} [DecidableEq α] {R : α → α → Prop} :
    ∀ (L : List α), (∀ k (hk : k + 1 < L.length), R L[k] L[k + 1]) →
      ∀ {y c}, predIn L y = some c → R c y
  | [], _, _, _, h => by simp [predIn] at h
  | [_], _, _, _, h => by simp [predIn] at h
  | a :: b :: t, hR, y, c, h => by
    simp only [predIn] at h
    split_ifs at h with hby
    · injection h with hca; subst hca; subst hby
      exact hR 0 (by simp)
    · exact predIn_some_mem_adj (b :: t)
        (fun k hk => hR (k + 1) (by simp at hk ⊢; omega)) h

private lemma predIn_notMem {α : Type*} [DecidableEq α] :
    ∀ (L : List α) (a : α), a ∉ L → predIn L a = none
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | u :: v :: rest, a, hL => by
    simp only [predIn]
    have hva : v ≠ a := fun h => hL (by simp [h])
    rw [if_neg hva]
    exact predIn_notMem (v :: rest) a (fun h => hL (List.mem_cons_of_mem u h))

private lemma predIn_head_none {α : Type*} [DecidableEq α] :
    ∀ (a : α) (t : List α), (a :: t).Nodup → predIn (a :: t) a = none
  | a, [], _ => rfl
  | a, b :: t, hnd => by
    simp only [predIn]
    have hba : b ≠ a := fun h => (List.nodup_cons.1 hnd).1 (by simp [h])
    rw [if_neg hba]
    have hnot : a ∉ t := fun h => (List.nodup_cons.1 hnd).1 (by simp [h])
    exact predIn_notMem (b :: t) a (by simp [hba.symm, hnot])

private lemma predIn_of_consec {α : Type*} [DecidableEq α] :
    ∀ (L : List α), L.Nodup → ∀ {a b},
      (∃ (k : ℕ) (hk : k + 1 < L.length), L[k] = a ∧ L[k + 1] = b) →
      predIn L b = some a
  | [], _, _, _, ⟨_, hk, _⟩ => by simp at hk
  | [_], _, _, _, ⟨_, hk, _⟩ => by simp at hk
  | u :: v :: t, hnd, a, b, ⟨k, hk, hka, hkb⟩ => by
    simp only [predIn]
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hka hkb
      subst hka; subst hkb; simp
    | succ k' =>
      simp only [List.getElem_cons_succ] at hka hkb
      have hvb : v ≠ b := by
        intro heq; subst heq
        have hnd2 := (List.nodup_cons.1 hnd).2
        have hmem : v ∈ t := by
          rw [← hkb]; exact List.getElem_mem _
        exact (List.nodup_cons.1 hnd2).1 hmem
      rw [if_neg hvb]
      exact predIn_of_consec (v :: t) (List.nodup_cons.1 hnd).2
        ⟨k', by simp at hk ⊢; omega, hka, hkb⟩

private def ancList {m : ℕ} (par : Fin m → Option (Fin m))
    (hpar : ∀ i j, par i = some j → j.1 < i.1) (i : Fin m) : List (Fin m) :=
  match _h : par i with
  | none => [i]
  | some j => i :: ancList par hpar j
termination_by i.1
decreasing_by exact hpar i j _h

private lemma ancList_eq {m : ℕ} (par : Fin m → Option (Fin m))
    (hpar : ∀ i j, par i = some j → j.1 < i.1) (i : Fin m) :
    ancList par hpar i = match par i with | none => [i] | some j => i :: ancList par hpar j := by
  conv_lhs => unfold ancList
  cases par i <;> rfl

private lemma ancList_ne_nil {m : ℕ} (par : Fin m → Option (Fin m))
    (hpar : ∀ i j, par i = some j → j.1 < i.1) (i : Fin m) :
    ancList par hpar i ≠ [] := by
  rw [ancList_eq]
  cases par i <;> simp

private lemma ancList_head {m : ℕ} (par : Fin m → Option (Fin m))
    (hpar : ∀ i j, par i = some j → j.1 < i.1) (i : Fin m) :
    (ancList par hpar i).head (ancList_ne_nil par hpar i) = i := by
  have h := ancList_eq par hpar i
  cases hp : par i with
  | none => simp [h, hp]
  | some j => simp [h, hp]

private lemma ancList_mem_le {m : ℕ} (par : Fin m → Option (Fin m))
    (hpar : ∀ i j, par i = some j → j.1 < i.1) :
    ∀ (i x : Fin m), x ∈ ancList par hpar i → x.1 ≤ i.1 := by
  intro i
  induction hi : i.1 using Nat.strong_induction_on generalizing i with
  | h k ih =>
    intro x hx
    rw [ancList_eq] at hx
    cases hp : par i with
    | none =>
      rw [hp] at hx; simp at hx; subst hx; omega
    | some j =>
      rw [hp] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxj
      · omega
      · have hlt := hpar i j hp
        have hle := ih j.1 (by omega) j rfl x hxj
        omega

private lemma ancList_nodup {m : ℕ} (par : Fin m → Option (Fin m))
    (hpar : ∀ i j, par i = some j → j.1 < i.1) :
    ∀ i : Fin m, (ancList par hpar i).Nodup := by
  intro i
  induction hi : i.1 using Nat.strong_induction_on generalizing i with
  | h k ih =>
    rw [ancList_eq]
    cases hp : par i with
    | none => exact List.nodup_singleton i
    | some j =>
      have hlt := hpar i j hp
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, ih j.1 (by omega) j rfl⟩
      have hle := ancList_mem_le par hpar j i hmem
      omega

private lemma ancList_consec {m : ℕ} (par : Fin m → Option (Fin m))
    (hpar : ∀ i j, par i = some j → j.1 < i.1) :
    ∀ (i : Fin m) (k : ℕ) (hk : k + 1 < (ancList par hpar i).length),
      par ((ancList par hpar i)[k]'(by omega)) = some ((ancList par hpar i)[k + 1]'hk) := by
  intro i
  induction hi : i.1 using Nat.strong_induction_on generalizing i with
  | h n ih =>
    intro k hk
    have heq := ancList_eq par hpar i
    cases hp : par i with
    | none =>
      rw [hp] at heq
      have hlen : (ancList par hpar i).length = 1 := by rw [heq]; rfl
      omega
    | some j =>
      rw [hp] at heq
      cases k with
      | zero =>
        have h0 : (ancList par hpar i)[0]'(by omega) = i := by simp [heq]
        have h1 : (ancList par hpar i)[1]'hk = j := by
          have hne := ancList_ne_nil par hpar j
          have hpos : 0 < (ancList par hpar j).length := List.length_pos_iff_ne_nil.2 hne
          have hhead : (ancList par hpar j)[0]'hpos = j := by
            rw [← List.head_eq_getElem_zero hne, ancList_head]
          simp only [heq, List.getElem_cons_succ, hhead]
        rw [h0, h1, hp]
      | succ k' =>
        have hk' : k' + 1 < (ancList par hpar j).length := by
          have hlen : (ancList par hpar i).length = (ancList par hpar j).length + 1 := by
            rw [heq]; rfl
          omega
        have ha : (ancList par hpar i)[k' + 1]'(by omega) =
            (ancList par hpar j)[k']'(by omega) := by
          simp [heq]
        have hb : (ancList par hpar i)[k' + 2]'hk = (ancList par hpar j)[k' + 1]'hk' := by
          simp [heq]
        rw [ha, hb]
        exact ih j.1 (by have := hpar i j hp; omega) j rfl k' hk'

private lemma ancList_step_in {m : ℕ} (par : Fin m → Option (Fin m))
    (hpar : ∀ i j, par i = some j → j.1 < i.1) :
    ∀ (i x j : Fin m), x ∈ ancList par hpar i → par x = some j →
      ∃ (k : ℕ) (hk : k + 1 < (ancList par hpar i).length),
        (ancList par hpar i)[k] = x ∧ (ancList par hpar i)[k + 1] = j := by
  intro i
  induction hi : i.1 using Nat.strong_induction_on generalizing i with
  | h n ih =>
    intro x j hx hpx
    have heq := ancList_eq par hpar i
    cases hp : par i with
    | none =>
      rw [hp] at heq; rw [heq] at hx
      simp only [List.mem_singleton] at hx
      subst hx; rw [hp] at hpx; cases hpx
    | some p =>
      rw [hp] at heq; rw [heq] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxp
      · rw [hp] at hpx; injection hpx with hpj; subst hpj
        have hne := ancList_ne_nil par hpar p
        have hpos := List.length_pos_iff_ne_nil.2 hne
        have hlt : 1 < (ancList par hpar x).length := by rw [heq]; simp; omega
        refine ⟨0, hlt, ?_, ?_⟩
        · simp [heq]
        · have hhead : (ancList par hpar p)[0]'hpos = p := by
            rw [← List.head_eq_getElem_zero hne, ancList_head]
          simp [heq, hhead]
      · rcases ih p.1 (by have := hpar i p hp; omega) p rfl x j hxp hpx with
          ⟨k, hk, hkx, hkj⟩
        have hlt : k + 2 < (ancList par hpar i).length := by rw [heq]; simp; omega
        refine ⟨k + 1, hlt, ?_, ?_⟩
        · simp [heq, hkx]
        · simp [heq, hkj]

private lemma getElem_of_prefix {α : Type*} {P L : List α} (h : P <+: L) (k : ℕ)
    (hk : k < P.length) :
    L[k]'(lt_of_lt_of_le hk h.length_le) = P[k]'hk := by
  rcases h with ⟨rest, rfl⟩
  exact List.getElem_append_left hk

private lemma takeWhile_prefix_consec {α : Type*} [DecidableEq α]
    (L : List α) (p : α → Bool) (hnd : L.Nodup)
    (hTw_ne : (L.takeWhile p).length > 0)
    {x j : α} (hx : x ∈ L.takeWhile p)
    (hconsec : ∃ (k : ℕ) (hk : k + 1 < L.length), L[k] = x ∧ L[k + 1] = j) :
    (∃ (k : ℕ) (hk : k + 1 < (L.takeWhile p).length),
      (L.takeWhile p)[k] = x ∧ (L.takeWhile p)[k + 1] = j) ∨
    x = (L.takeWhile p)[(L.takeWhile p).length - 1]'(by omega) := by
  have hpref : L.takeWhile p <+: L := List.takeWhile_prefix p
  rcases List.getElem_of_mem hx with ⟨k1, hk1, hk1x⟩
  rcases hconsec with ⟨k2, hk2, hk2x, hk2j⟩
  have hk1L : k1 < L.length := lt_of_lt_of_le hk1 hpref.length_le
  have heq_k : L[k1]'hk1L = L[k2] := by
    rw [getElem_of_prefix hpref k1 hk1, hk1x, hk2x]
  have hk_eq : k1 = k2 := (hnd.getElem_inj_iff).1 heq_k
  subst hk_eq
  by_cases hlt : k1 + 1 < (L.takeWhile p).length
  · left
    refine ⟨k1, hlt, hk1x, ?_⟩
    rw [← getElem_of_prefix hpref (k1 + 1) hlt, hk2j]
  · right
    have hk_last : k1 = (L.takeWhile p).length - 1 := by omega
    rw [← hk1x]; congr 1

private structure CycleForest (S : Finset V) where
  cycles : List (RecCycle G)
  entrants_not_mem : ∀ c ∈ cycles, c.entrant G ∉ S
  puncture_sub : ∀ c ∈ cycles, c.puncture G ⊆ S
  pairwise_disj : ∀ (i j : Fin cycles.length), i ≠ j →
    Disjoint (cycles[i].siteSet G) (cycles[j].siteSet G)
  puncture_no_edges_other : ∀ c ∈ cycles, ∀ u ∈ c.puncture G,
    ∀ v ∈ S \ c.puncture G, ¬ G.Adj u v
  sep_untouched : ∀ c ∈ cycles, ∀ u ∈ c.siteSet G,
    ∀ v ∈ S \ (Finset.univ.biUnion (fun i : Fin cycles.length => cycles[i].siteSet G)),
    ¬ G.Adj u v
  forest_order : ∀ i : Fin cycles.length, ∃ u0 v0,
    ∀ (j : Fin cycles.length), j.1 < i.1 →
      ∀ u ∈ cycles[i].siteSet G, ∀ v ∈ cycles[j].siteSet G, G.Adj u v → u = u0 ∧ v = v0

private def CycleForest.unionSites {S : Finset V} (F : CycleForest G S) : Finset V :=
  (Finset.univ : Finset (Fin F.cycles.length)).biUnion (fun i => F.cycles[i].siteSet G)

private def CycleForest.entrants {S : Finset V} (F : CycleForest G S) : Finset V :=
  (Finset.univ : Finset (Fin F.cycles.length)).image (fun i => F.cycles[i].entrant G)

private def CycleForest.untouched {S : Finset V} (F : CycleForest G S) : Finset V :=
  S \ F.unionSites G

private def CycleForest.placedUnion {S : Finset V} (F : CycleForest G S)
    (σ : Fin F.cycles.length → V) : Finset V :=
  (Finset.univ : Finset (Fin F.cycles.length)).biUnion
    (fun i => (F.cycles[i].siteSet G).erase (σ i))

private def CycleForest.placedSet {S : Finset V} (F : CycleForest G S)
    (σ : Fin F.cycles.length → V) : Finset V :=
  F.untouched G ∪ F.placedUnion G σ

private noncomputable def CycleForest.uncoveredBridges {S : Finset V} (F : CycleForest G S)
    (σ : Fin F.cycles.length → V) : Finset (Fin F.cycles.length) := by
  classical
  exact Finset.univ.filter (fun i =>
    ∃ (j : Fin F.cycles.length), j.1 < i.1 ∧
      ∃ u ∈ (F.cycles[i].siteSet G).erase (σ i),
      ∃ v ∈ (F.cycles[j].siteSet G).erase (σ j), G.Adj u v)

private lemma CycleForest.disjoint_untouched_unionSites {S : Finset V} (F : CycleForest G S) :
    Disjoint (F.untouched G) (F.unionSites G) :=
  Finset.sdiff_disjoint

private lemma CycleForest.placedUnion_subset_unionSites {S : Finset V} (F : CycleForest G S)
    (σ : Fin F.cycles.length → V) : F.placedUnion G σ ⊆ F.unionSites G := by
  intro v hv
  rcases Finset.mem_biUnion.1 hv with ⟨i, hi, hvi⟩
  exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_of_mem_erase hvi⟩

private lemma CycleForest.placedSet_subset_union_entrants {S : Finset V} (F : CycleForest G S)
    (σ : Fin F.cycles.length → V) : F.placedSet G σ ⊆ S ∪ F.entrants G := by
  intro v hv
  rcases Finset.mem_union.1 hv with h1 | h2
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.1 h1).1
  · rcases Finset.mem_biUnion.1 h2 with ⟨i, _, hvi⟩
    have hv_site := Finset.mem_of_mem_erase hvi
    by_cases hve : v = F.cycles[i].entrant G
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hve.symm⟩)
    · exact Finset.mem_union_left _
        (F.puncture_sub _ (List.getElem_mem _) (Finset.mem_erase.2 ⟨hve, hv_site⟩))

private lemma CycleForest.eq_untouched_union_punctures {S : Finset V} (F : CycleForest G S) :
    S = F.untouched G ∪
      (Finset.univ : Finset (Fin F.cycles.length)).biUnion (fun i => F.cycles[i].puncture G) := by
  ext v
  simp only [CycleForest.untouched, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
    Finset.mem_univ, true_and, CycleForest.unionSites]
  constructor
  · intro hvS
    by_cases hu : ∃ i : Fin F.cycles.length, v ∈ F.cycles[i].siteSet G
    · rcases hu with ⟨i, hi⟩
      right
      refine ⟨i, Finset.mem_erase.2 ⟨fun hve => ?_, hi⟩⟩
      exact F.entrants_not_mem _ (List.getElem_mem _) (hve ▸ hvS)
    · left; exact ⟨hvS, hu⟩
  · rintro (⟨hvS, _⟩ | ⟨i, hvi⟩)
    · exact hvS
    · exact F.puncture_sub _ (List.getElem_mem _) hvi

private lemma CycleForest.card_placedSet {S : Finset V} (F : CycleForest G S)
    {σ : Fin F.cycles.length → V} (hσ : ∀ i, σ i ∈ F.cycles[i].siteSet G) :
    (F.placedSet G σ).card = S.card := by
  have hdisj1 : Disjoint (F.untouched G) (F.placedUnion G σ) :=
    Disjoint.mono_right (F.placedUnion_subset_unionSites G σ) (F.disjoint_untouched_unionSites G)
  have hdisj2 : Disjoint (F.untouched G)
      ((Finset.univ : Finset (Fin F.cycles.length)).biUnion (fun i => F.cycles[i].puncture G)) :=
    Disjoint.mono_right (fun v hv => by
      rcases Finset.mem_biUnion.1 hv with ⟨i, hi, hvi⟩
      exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_of_mem_erase hvi⟩)
      (F.disjoint_untouched_unionSites G)
  conv_rhs => rw [F.eq_untouched_union_punctures G]
  rw [CycleForest.placedSet, Finset.card_union_of_disjoint hdisj1,
    Finset.card_union_of_disjoint hdisj2]
  congr 1
  rw [CycleForest.placedUnion, Finset.card_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [RecCycle.puncture, Finset.card_erase_of_mem (hσ i),
      Finset.card_erase_of_mem (F.cycles[i].entrant_mem G)]
  · intro i _ j _ hij
    exact Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      (F.pairwise_disj i j hij)
  · intro i _ j _ hij
    exact Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      (F.pairwise_disj i j hij)

private lemma CycleForest.isBip_placedUnion {S : Finset V} (F : CycleForest G S)
    {σ : Fin F.cycles.length → V} (hσ : ∀ i, σ i ∈ F.cycles[i].siteSet G) :
    IsBip G (F.placedUnion G σ) := by
  let pref : ℕ → Finset V := fun k =>
    (Finset.univ.filter (fun i : Fin F.cycles.length => i.1 < k)).biUnion
      (fun i => (F.cycles[i].siteSet G).erase (σ i))
  have hpref : ∀ k ≤ F.cycles.length, IsBip G (pref k) := by
    intro k hk
    induction k with
    | zero =>
      have : pref 0 = ∅ := by simp [pref]
      rw [this]; exact isBip_empty G
    | succ k ih =>
      have hk' : k < F.cycles.length := by omega
      let ik : Fin F.cycles.length := ⟨k, hk'⟩
      have hunion : pref (k + 1) = pref k ∪ (F.cycles[ik].siteSet G).erase (σ ik) := by
        ext v
        simp only [pref, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, hvi⟩
          by_cases hlt : i.1 < k
          · exact Or.inl ⟨i, hlt, hvi⟩
          · have hik : i = ik := Fin.ext (show i.1 = k by omega)
            subst hik; exact Or.inr hvi
        · rintro (⟨i, hi, hvi⟩ | hvk)
          · exact ⟨i, by omega, hvi⟩
          · exact ⟨ik, show k < k + 1 by omega, hvk⟩
      have hdisj : Disjoint (pref k) ((F.cycles[ik].siteSet G).erase (σ ik)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_biUnion.1 hv1 with ⟨i, hi, hvi⟩
        have hlt : i.1 < k := (Finset.mem_filter.1 hi).2
        have hne : i ≠ ik := fun h => by
          have : i.1 = k := congrArg Fin.val h; omega
        exact Finset.disjoint_left.1 (F.pairwise_disj i ik hne)
          (Finset.mem_of_mem_erase hvi) (Finset.mem_of_mem_erase hv2)
      rcases F.forest_order ik with ⟨u0, v0, h0⟩
      rw [hunion]
      refine isBip_union_at_most_one_edge G hdisj (ih (by omega))
        (F.cycles[ik].isBip_erase G (hσ ik)) ⟨v0, u0, fun u hu v hv ha => ?_⟩
      rcases Finset.mem_biUnion.1 hu with ⟨j, hj, huj⟩
      have hlt : j.1 < ik.1 := (Finset.mem_filter.1 hj).2
      have hpair := h0 j hlt v (Finset.mem_of_mem_erase hv) u (Finset.mem_of_mem_erase huj) ha.symm
      exact ⟨hpair.2, hpair.1⟩
  have heq : pref F.cycles.length = F.placedUnion G σ := by
    ext v; simp [pref, CycleForest.placedUnion]
  rw [← heq]
  exact hpref F.cycles.length le_rfl

private lemma CycleForest.isBip_placedSet {S : Finset V} (F : CycleForest G S)
    (hS : IsBip G S) {σ : Fin F.cycles.length → V} (hσ : ∀ i, σ i ∈ F.cycles[i].siteSet G) :
    IsBip G (F.placedSet G σ) := by
  refine isBip_union_no_edges G
    (Disjoint.mono_right (F.placedUnion_subset_unionSites G σ) (F.disjoint_untouched_unionSites G))
    (isBip_subset G Finset.sdiff_subset hS) (F.isBip_placedUnion G hσ) ?_
  intro u hu v hv ha
  rcases Finset.mem_biUnion.1 hv with ⟨i, _, hvi⟩
  exact F.sep_untouched _ (List.getElem_mem _) v (Finset.mem_of_mem_erase hvi) u hu ha.symm

private lemma crossEdges_eq_ite_of_at_most_one {X Y : Finset V}
    (h1 : ∃ u0 v0, ∀ u ∈ X, ∀ v ∈ Y, G.Adj u v → u = u0 ∧ v = v0) :
    crossEdges G X Y = if ∃ u ∈ X, ∃ v ∈ Y, G.Adj u v then 1 else 0 := by
  classical
  rcases h1 with ⟨u0, v0, h0⟩
  split_ifs with hex
  · rcases hex with ⟨u1, hu1, v1, hv1, ha1⟩
    rcases h0 u1 hu1 v1 hv1 ha1 with ⟨rfl, rfl⟩
    unfold crossEdges
    rw [← Finset.add_sum_erase _ _ hu1]
    have hrest : (X.erase u1).sum (fun u => degIn G Y u) = 0 := by
      refine Finset.sum_eq_zero (fun u hu => ?_)
      rw [degIn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rcases (mem_nbrsIn G).1 hv with ⟨hvY, huv⟩
      exact (Finset.mem_erase.1 hu).1 (h0 u (Finset.mem_of_mem_erase hu) v hvY huv).1
    have hu1_deg : degIn G Y u1 = 1 := by
      unfold degIn
      have heq : nbrsIn G Y u1 = {v1} := by
        ext v; simp only [mem_nbrsIn, Finset.mem_singleton]
        exact ⟨fun ⟨hvY, huv⟩ => (h0 u1 hu1 v hvY huv).2, fun h => h ▸ ⟨hv1, ha1⟩⟩
      rw [heq, Finset.card_singleton]
    rw [hrest, hu1_deg, add_zero]
  · unfold crossEdges
    refine Finset.sum_eq_zero (fun u hu => ?_)
    rw [degIn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rcases (mem_nbrsIn G).1 hv with ⟨hvY, huv⟩
    exact hex ⟨u, hu, v, hvY, huv⟩

private lemma CycleForest.twoEdges_placedSet {S : Finset V} (F : CycleForest G S)
    {σ : Fin F.cycles.length → V} (hσ : ∀ i, σ i ∈ F.cycles[i].siteSet G) :
    twoEdges G (F.placedSet G σ) = twoEdges G S + 2 * (F.uncoveredBridges G σ).card := by
  let prefP : ℕ → Finset V := fun k =>
    F.untouched G ∪
      (Finset.univ.filter (fun i : Fin F.cycles.length => i.1 < k)).biUnion
        (fun i => (F.cycles[i].siteSet G).erase (σ i))
  let prefS : ℕ → Finset V := fun k =>
    F.untouched G ∪
      (Finset.univ.filter (fun i : Fin F.cycles.length => i.1 < k)).biUnion
        (fun i => F.cycles[i].puncture G)
  let prefB : ℕ → Finset (Fin F.cycles.length) := fun k =>
    (F.uncoveredBridges G σ).filter (fun i => i.1 < k)
  have hstep : ∀ k ≤ F.cycles.length,
      twoEdges G (prefP k) = twoEdges G (prefS k) + 2 * (prefB k).card := by
    intro k hk
    induction k with
    | zero =>
      have h1 : prefP 0 = F.untouched G := by simp [prefP]
      have h2 : prefS 0 = F.untouched G := by simp [prefS]
      have h3 : prefB 0 = ∅ := by simp [prefB]
      rw [h1, h2, h3]; simp
    | succ k ih =>
      have hk' : k < F.cycles.length := by omega
      let ik : Fin F.cycles.length := ⟨k, hk'⟩
      have hP_un : prefP (k + 1) = prefP k ∪ (F.cycles[ik].siteSet G).erase (σ ik) := by
        ext v
        simp only [prefP, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (hu | ⟨i, hi, hvi⟩)
          · exact Or.inl (Or.inl hu)
          · by_cases hlt : i.1 < k
            · exact Or.inl (Or.inr ⟨i, hlt, hvi⟩)
            · have hik : i = ik := Fin.ext (show i.1 = k by omega)
              subst hik; exact Or.inr hvi
        · rintro ((hu | ⟨i, hi, hvi⟩) | hvk)
          · exact Or.inl hu
          · exact Or.inr ⟨i, by omega, hvi⟩
          · exact Or.inr ⟨ik, show k < k + 1 by omega, hvk⟩
      have hS_un : prefS (k + 1) = prefS k ∪ F.cycles[ik].puncture G := by
        ext v
        simp only [prefS, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (hu | ⟨i, hi, hvi⟩)
          · exact Or.inl (Or.inl hu)
          · by_cases hlt : i.1 < k
            · exact Or.inl (Or.inr ⟨i, hlt, hvi⟩)
            · have hik : i = ik := Fin.ext (show i.1 = k by omega)
              subst hik; exact Or.inr hvi
        · rintro ((hu | ⟨i, hi, hvi⟩) | hvk)
          · exact Or.inl hu
          · exact Or.inr ⟨i, by omega, hvi⟩
          · exact Or.inr ⟨ik, show k < k + 1 by omega, hvk⟩
      have hdisjP : Disjoint (prefP k) ((F.cycles[ik].siteSet G).erase (σ ik)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have hv2s := Finset.mem_of_mem_erase hv2
        rcases Finset.mem_union.1 hv1 with hu | hb
        · exact (Finset.mem_sdiff.1 hu).2 (Finset.mem_biUnion.2 ⟨ik, Finset.mem_univ _, hv2s⟩)
        · rcases Finset.mem_biUnion.1 hb with ⟨i, hi, hvi⟩
          have hlt : i.1 < k := (Finset.mem_filter.1 hi).2
          have hne : i ≠ ik := fun h => by
            have : i.1 = k := congrArg Fin.val h; omega
          exact Finset.disjoint_left.1 (F.pairwise_disj i ik hne)
            (Finset.mem_of_mem_erase hvi) hv2s
      have hdisjS : Disjoint (prefS k) (F.cycles[ik].puncture G) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have hv2s := Finset.mem_of_mem_erase hv2
        rcases Finset.mem_union.1 hv1 with hu | hb
        · exact (Finset.mem_sdiff.1 hu).2 (Finset.mem_biUnion.2 ⟨ik, Finset.mem_univ _, hv2s⟩)
        · rcases Finset.mem_biUnion.1 hb with ⟨i, hi, hvi⟩
          have hlt : i.1 < k := (Finset.mem_filter.1 hi).2
          have hne : i ≠ ik := fun h => by
            have : i.1 = k := congrArg Fin.val h; omega
          exact Finset.disjoint_left.1 (F.pairwise_disj i ik hne)
            (Finset.mem_of_mem_erase hvi) hv2s
      have hcrossS : crossEdges G (prefS k) (F.cycles[ik].puncture G) = 0 := by
        unfold crossEdges
        refine Finset.sum_eq_zero (fun u hu => ?_)
        rw [degIn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rcases (mem_nbrsIn G).1 hv with ⟨hvp, huv⟩
        have huS : u ∈ S := by
          rcases Finset.mem_union.1 hu with h1 | h2
          · exact (Finset.mem_sdiff.1 h1).1
          · rcases Finset.mem_biUnion.1 h2 with ⟨i, _, hui⟩
            exact F.puncture_sub _ (List.getElem_mem _) hui
        have hu_not : u ∉ F.cycles[ik].puncture G := Finset.disjoint_left.1 hdisjS hu
        exact F.puncture_no_edges_other _ (List.getElem_mem _) v hvp u
          (Finset.mem_sdiff.2 ⟨huS, hu_not⟩) huv.symm
      have hcrossP : crossEdges G (prefP k) ((F.cycles[ik].siteSet G).erase (σ ik)) =
          if ik ∈ F.uncoveredBridges G σ then 1 else 0 := by
        rcases F.forest_order ik with ⟨u0, v0, h0⟩
        rw [crossEdges_eq_ite_of_at_most_one G ⟨v0, u0, fun u hu v hv ha => ?_⟩]
        · refine if_congr ?_ rfl rfl
          simp only [CycleForest.uncoveredBridges, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, hu, v, hv, ha⟩
            rcases Finset.mem_union.1 hu with h1 | h2
            · exact (F.sep_untouched _ (List.getElem_mem _) v
                (Finset.mem_of_mem_erase hv) u h1 ha.symm).elim
            · rcases Finset.mem_biUnion.1 h2 with ⟨j, hj, huj⟩
              exact ⟨j, (Finset.mem_filter.1 hj).2, v, hv, u, huj, ha.symm⟩
          · rintro ⟨j, hlt, u, hu, v, hv, ha⟩
            exact ⟨v, Finset.mem_union_right _ (Finset.mem_biUnion.2
              ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, hv⟩), u, hu, ha.symm⟩
        · rcases Finset.mem_union.1 hu with h1 | h2
          · exact (F.sep_untouched _ (List.getElem_mem _) v
              (Finset.mem_of_mem_erase hv) u h1 ha.symm).elim
          · rcases Finset.mem_biUnion.1 h2 with ⟨j, hj, huj⟩
            have hpair := h0 j (Finset.mem_filter.1 hj).2 v (Finset.mem_of_mem_erase hv)
              u (Finset.mem_of_mem_erase huj) ha.symm
            exact ⟨hpair.2, hpair.1⟩
      have hB_card : (prefB (k + 1)).card =
          (prefB k).card + if ik ∈ F.uncoveredBridges G σ then 1 else 0 := by
        by_cases hmem : ik ∈ F.uncoveredBridges G σ
        · rw [if_pos hmem]
          have heq : prefB (k + 1) = insert ik (prefB k) := by
            ext i; simp only [prefB, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hi, hlt⟩
              by_cases h : i.1 < k
              · exact Or.inr ⟨hi, h⟩
              · exact Or.inl (Fin.ext (show i.1 = k by omega))
            · rintro (rfl | ⟨hi, hlt⟩)
              · exact ⟨hmem, show k < k + 1 by omega⟩
              · exact ⟨hi, by omega⟩
          have hnot : ik ∉ prefB k := by simp [prefB, ik]
          rw [heq, Finset.card_insert_of_notMem hnot]
        · rw [if_neg hmem, add_zero]
          congr 1; ext i; simp only [prefB, Finset.mem_filter]
          exact ⟨fun ⟨hi, hlt⟩ => ⟨hi, by
            by_contra h; have hik : i = ik := Fin.ext (show i.1 = k by omega)
            exact hmem (hik ▸ hi)⟩, fun ⟨hi, hlt⟩ => ⟨hi, by omega⟩⟩
      have hteq : twoEdges G ((F.cycles[ik].siteSet G).erase (σ ik)) =
          twoEdges G (F.cycles[ik].puncture G) := by
        rw [RecCycle.twoEdges_erase G _ (hσ ik),
          RecCycle.puncture, RecCycle.twoEdges_erase G _ (F.cycles[ik].entrant_mem G)]
      rw [hP_un, hS_un, twoEdges_union_disjoint G hdisjP, twoEdges_union_disjoint G hdisjS,
        hcrossS, hcrossP, hteq, ih (by omega), hB_card]
      omega
  have h1 : prefP F.cycles.length = F.placedSet G σ := by
    ext v; simp [prefP, CycleForest.placedSet, CycleForest.placedUnion]
  have h2 : prefS F.cycles.length = S := by
    conv_rhs => rw [F.eq_untouched_union_punctures G]
    ext v; simp [prefS]
  have h3 : prefB F.cycles.length = F.uncoveredBridges G σ := by
    ext i; simp [prefB]
  have hfin := hstep F.cycles.length le_rfl
  rw [h1, h2, h3] at hfin
  exact hfin

private lemma CycleForest.bridge_data {S : Finset V} (F : CycleForest G S) :
    ∃ (par : Fin F.cycles.length → Option (Fin F.cycles.length))
      (bU bV : Fin F.cycles.length → V),
      (∀ i j, par i = some j → j.1 < i.1) ∧
      (∀ i j, par i = some j →
        bU i ∈ F.cycles[i].siteSet G ∧ bV i ∈ F.cycles[j].siteSet G ∧ G.Adj (bU i) (bV i)) ∧
      (∀ (i j : Fin F.cycles.length), j.1 < i.1 →
        ∀ u ∈ F.cycles[i].siteSet G, ∀ v ∈ F.cycles[j].siteSet G, G.Adj u v →
          par i = some j ∧ u = bU i ∧ v = bV i) := by
  classical
  let hasB : Fin F.cycles.length → Prop := fun i =>
    ∃ (j : Fin F.cycles.length), j.1 < i.1 ∧
      ∃ u ∈ F.cycles[i].siteSet G, ∃ v ∈ F.cycles[j].siteSet G, G.Adj u v
  let par : Fin F.cycles.length → Option (Fin F.cycles.length) := fun i =>
    if h : hasB i then some (Classical.choose h) else none
  let bU : Fin F.cycles.length → V := fun i =>
    if h : hasB i then Classical.choose (Classical.choose_spec h).2 else F.cycles[i].entrant G
  let bV : Fin F.cycles.length → V := fun i =>
    if h : hasB i then Classical.choose (Classical.choose_spec (Classical.choose_spec h).2).2
    else F.cycles[i].entrant G
  refine ⟨par, bU, bV, ?_, ?_, ?_⟩
  · intro i j hp
    dsimp only [par] at hp
    split_ifs at hp with h
    injection hp with hj; subst hj; exact (Classical.choose_spec h).1
  · intro i j hp
    dsimp only [par, bU, bV] at hp ⊢
    split_ifs at hp ⊢ with h
    injection hp with hj; subst hj
    have h1 := Classical.choose_spec (Classical.choose_spec h).2
    have h2 := Classical.choose_spec h1.2
    exact ⟨h1.1, h2.1, h2.2⟩
  · intro i j hlt u hu v hv ha
    have h : hasB i := ⟨j, hlt, u, hu, v, hv, ha⟩
    have hpar_eq : par i = some (Classical.choose h) := by simp [par, h]
    have hspec1 := Classical.choose_spec h
    have hspec2 := Classical.choose_spec hspec1.2
    have hspec3 := Classical.choose_spec hspec2.2
    rcases F.forest_order i with ⟨u0, v0, h0⟩
    have hp1 := h0 j hlt u hu v hv ha
    have hp2 := h0 (Classical.choose h) hspec1.1 _ hspec2.1 _ hspec3.1 hspec3.2
    have hu_eq : u = bU i := by simp only [bU, h, ↓reduceDIte]; exact hp1.1.trans hp2.1.symm
    have hv_eq : v = bV i := by simp only [bV, h, ↓reduceDIte]; exact hp1.2.trans hp2.2.symm
    have hj_eq : j = Classical.choose h := by
      by_contra hne
      have hv_in : v ∈ F.cycles[Classical.choose h].siteSet G := by
        rw [hp1.2, ← hp2.2]; exact hspec3.1
      exact Finset.disjoint_left.1 (F.pairwise_disj j (Classical.choose h) hne) hv hv_in
    subst hj_eq
    exact ⟨hpar_eq, hu_eq, hv_eq⟩

private lemma CycleForest.exists_covered_placement {S : Finset V} (F : CycleForest G S)
    (r : Fin F.cycles.length) {s : V} (hs : s ∈ F.cycles[r].siteSet G) :
    ∃ σ : Fin F.cycles.length → V,
      (∀ i, σ i ∈ F.cycles[i].siteSet G) ∧ σ r = s ∧ F.uncoveredBridges G σ = ∅ := by
  classical
  rcases F.bridge_data G with ⟨par, bU, bV, hpar, hspec, huniq⟩
  let L := ancList par hpar r
  let σ : Fin F.cycles.length → V := fun i =>
    if i = r then s
    else match predIn L i with
      | some c => bV c
      | none =>
        match par i with
        | some _ => bU i
        | none => F.cycles[i].entrant G
  have hσ_mem : ∀ i, σ i ∈ F.cycles[i].siteSet G := by
    intro i
    dsimp only [σ]
    split_ifs with hir
    · subst hir; exact hs
    · cases hpr : predIn L i with
      | some c =>
        have hpc : par c = some i :=
          predIn_some_mem_adj (R := fun a b => par a = some b) L (ancList_consec par hpar r) hpr
        exact (hspec c i hpc).2.1
      | none =>
        cases hpi : par i with
        | some j => exact (hspec i j hpi).1
        | none => exact F.cycles[i].entrant_mem G
  have hσ_r : σ r = s := by simp [σ]
  refine ⟨σ, hσ_mem, hσ_r, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  simp only [CycleForest.uncoveredBridges, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases hi with ⟨j, hlt, u, hu, v, hv, ha⟩
  rcases huniq i j hlt u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) ha with
    ⟨hpi, rfl, rfl⟩
  have hne_u : bU i ≠ σ i := (Finset.mem_erase.1 hu).1
  have hne_v : bV i ≠ σ j := (Finset.mem_erase.1 hv).1
  by_cases hiL : i ∈ L
  · have hconsec := ancList_step_in par hpar r i j hiL hpi
    have hpred : predIn L j = some i := predIn_of_consec L (ancList_nodup par hpar r) hconsec
    have hjr : j ≠ r := by
      intro heq; subst heq
      have hle := ancList_mem_le par hpar j i hiL
      have := hpar i j hpi; omega
    have hσj : σ j = bV i := by simp [σ, hjr, hpred]
    exact hne_v hσj.symm
  · have hir : i ≠ r := fun heq => hiL (by
      subst heq; rw [← ancList_head par hpar i]; exact List.head_mem _)
    have hpred_none : predIn L i = none := by
      cases hpr : predIn L i with
      | none => rfl
      | some c =>
        exfalso
        have hmem_L : ∀ (M : List (Fin F.cycles.length)) x y, predIn M x = some y → x ∈ M := by
          intro M
          induction M with
          | nil => intro x y h; simp [predIn] at h
          | cons a t ih =>
            cases t with
            | nil => intro x y h; simp [predIn] at h
            | cons b t' =>
              intro x y h; simp only [predIn] at h
              split_ifs at h with hbx
              · subst hbx; simp
              · exact List.mem_cons_of_mem a (ih x y h)
        exact hiL (hmem_L L i c hpr)
    have hσi : σ i = bU i := by simp [σ, hir, hpred_none, hpi]
    exact hne_u hσi.symm

private lemma CycleForest.exists_two_root_placement_lt {S : Finset V} (F : CycleForest G S)
    {r1 r2 : Fin F.cycles.length} (hlt12 : r1.1 < r2.1)
    {a d : V} (ha : a ∈ F.cycles[r1].siteSet G) (hd : d ∈ F.cycles[r2].siteSet G) :
    ∃ σ : Fin F.cycles.length → V,
      (∀ i, σ i ∈ F.cycles[i].siteSet G) ∧ σ r1 = a ∧ σ r2 = d ∧
      (F.uncoveredBridges G σ).card ≤ 1 := by
  classical
  rcases F.bridge_data G with ⟨par, bU, bV, hpar, hspec, huniq⟩
  let L1 := ancList par hpar r1
  let L2 := (ancList par hpar r2).takeWhile (fun x => decide (x ∉ L1))
  have hr2_not_L1 : r2 ∉ L1 := fun hmem => by
    have := ancList_mem_le par hpar r1 r2 hmem; omega
  have hL2_ne : L2 ≠ [] := by
    have hhead2 : (ancList par hpar r2).head (ancList_ne_nil par hpar r2) = r2 :=
      ancList_head par hpar r2
    cases h : ancList par hpar r2 with
    | nil => exact (ancList_ne_nil par hpar r2 h).elim
    | cons x t =>
      have hx : x = r2 := by simpa [h] using hhead2
      subst hx
      simp [L2, h, hr2_not_L1]
  have hL2_pos : 0 < L2.length := List.length_pos_iff_ne_nil.2 hL2_ne
  have hL2_pref : L2 <+: ancList par hpar r2 := List.takeWhile_prefix _
  have hL2_nd : L2.Nodup := (ancList_nodup par hpar r2).sublist hL2_pref.sublist
  have hL2_disj : ∀ x ∈ L2, x ∉ L1 := fun x hx =>
    of_decide_eq_true (List.mem_takeWhile_imp (p := fun y => decide (y ∉ L1)) hx)
  have hL2_consec : ∀ k (hk : k + 1 < L2.length), par L2[k] = some L2[k + 1] := by
    intro k hk
    have hk' : k + 1 < (ancList par hpar r2).length := lt_of_lt_of_le hk hL2_pref.length_le
    have h1 := ancList_consec par hpar r2 k hk'
    rw [getElem_of_prefix hL2_pref k (by omega), getElem_of_prefix hL2_pref (k + 1) hk] at h1
    exact h1
  have hpred_mem : ∀ (M : List (Fin F.cycles.length)) x y, predIn M x = some y → x ∈ M := by
    intro M
    induction M with
    | nil => intro x y h; simp [predIn] at h
    | cons u t ih =>
      cases t with
      | nil => intro x y h; simp [predIn] at h
      | cons v t' =>
        intro x y h; simp only [predIn] at h
        split_ifs at h with hvx
        · subst hvx; simp
        · exact List.mem_cons_of_mem u (ih x y h)
  let σ : Fin F.cycles.length → V := fun i =>
    if i = r1 then a
    else if i = r2 then d
    else match predIn L1 i with
      | some c => bV c
      | none =>
        match predIn L2 i with
        | some c => bV c
        | none =>
          match par i with
          | some _ => bU i
          | none => F.cycles[i].entrant G
  have hσ_mem : ∀ i, σ i ∈ F.cycles[i].siteSet G := by
    intro i; dsimp only [σ]
    split_ifs with h1 h2
    · subst h1; exact ha
    · subst h2; exact hd
    · cases hp1 : predIn L1 i with
      | some c =>
        exact (hspec c i (predIn_some_mem_adj (R := fun a b => par a = some b)
          L1 (ancList_consec par hpar r1) hp1)).2.1
      | none =>
        cases hp2 : predIn L2 i with
        | some c =>
          exact (hspec c i (predIn_some_mem_adj (R := fun a b => par a = some b)
            L2 hL2_consec hp2)).2.1
        | none =>
          cases hpi : par i with
          | some j => exact (hspec i j hpi).1
          | none => exact F.cycles[i].entrant_mem G
  have hr12 : r1 ≠ r2 := fun h => by rw [h] at hlt12; omega
  have hσ_r1 : σ r1 = a := by simp [σ]
  have hσ_r2 : σ r2 = d := by simp [σ, hr12.symm]
  let last2 : Fin F.cycles.length := L2[L2.length - 1]'(by omega)
  have hsub : F.uncoveredBridges G σ ⊆ {last2} := by
    intro i hi
    simp only [Finset.mem_singleton]
    simp only [CycleForest.uncoveredBridges, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨j, hlt, u, hu, v, hv, hadj⟩
    rcases huniq i j hlt u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hadj with
      ⟨hpi, rfl, rfl⟩
    have hne_u : bU i ≠ σ i := (Finset.mem_erase.1 hu).1
    have hne_v : bV i ≠ σ j := (Finset.mem_erase.1 hv).1
    by_cases hi1 : i ∈ L1
    · exfalso
      have hconsec := ancList_step_in par hpar r1 i j hi1 hpi
      have hpred : predIn L1 j = some i := predIn_of_consec L1 (ancList_nodup par hpar r1) hconsec
      have hjr1 : j ≠ r1 := fun heq => by
        subst heq; have := ancList_mem_le par hpar j i hi1; omega
      have hjr2 : j ≠ r2 := fun heq => by
        subst heq; exact hr2_not_L1 (hpred_mem L1 j i hpred)
      have hσj : σ j = bV i := by simp [σ, hjr1, hjr2, hpred]
      exact hne_v hσj.symm
    · by_cases hi2 : i ∈ L2
      · have hi_anc2 : i ∈ ancList par hpar r2 := hL2_pref.sublist.subset hi2
        have hconsec := ancList_step_in par hpar r2 i j hi_anc2 hpi
        rcases takeWhile_prefix_consec (ancList par hpar r2) (fun x => decide (x ∉ L1))
            (ancList_nodup par hpar r2) hL2_pos hi2 hconsec with h2c | hlast
        · exfalso
          have hpred2 : predIn L2 j = some i := predIn_of_consec L2 hL2_nd h2c
          have hj_in_L2 : j ∈ L2 := hpred_mem L2 j i hpred2
          have hj_not_L1 : j ∉ L1 := hL2_disj j hj_in_L2
          have hjr1 : j ≠ r1 := fun heq => hj_not_L1 (by
            subst heq; rw [← ancList_head par hpar j]; exact List.head_mem _)
          have hjr2 : j ≠ r2 := fun heq => by
            subst heq; have := ancList_mem_le par hpar j i hi_anc2; omega
          have hpred1 : predIn L1 j = none := by
            cases h : predIn L1 j with
            | none => rfl
            | some c => exact (hj_not_L1 (hpred_mem L1 j c h)).elim
          have hσj : σ j = bV i := by simp [σ, hjr1, hjr2, hpred1, hpred2]
          exact hne_v hσj.symm
        · exact hlast
      · exfalso
        have hir1 : i ≠ r1 := fun heq => hi1 (by
          subst heq; rw [← ancList_head par hpar i]; exact List.head_mem _)
        have hir2 : i ≠ r2 := fun heq => hi2 (by
          subst heq
          cases h : ancList par hpar i with
          | nil => exact (ancList_ne_nil par hpar i h).elim
          | cons x t =>
            have hx : x = i := by simpa [h] using ancList_head par hpar i
            subst hx; simp [L2, h, hr2_not_L1])
        have hp1 : predIn L1 i = none := by
          cases h : predIn L1 i with
          | none => rfl
          | some c => exact (hi1 (hpred_mem L1 i c h)).elim
        have hp2 : predIn L2 i = none := by
          cases h : predIn L2 i with
          | none => rfl
          | some c => exact (hi2 (hpred_mem L2 i c h)).elim
        have hσi : σ i = bU i := by simp [σ, hir1, hir2, hp1, hp2, hpi]
        exact hne_u hσi.symm
  refine ⟨σ, hσ_mem, hσ_r1, hσ_r2, ?_⟩
  calc (F.uncoveredBridges G σ).card ≤ ({last2} : Finset _).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton last2

private lemma CycleForest.exists_two_root_placement {S : Finset V} (F : CycleForest G S)
    {r1 r2 : Fin F.cycles.length} (hne : r1 ≠ r2)
    {a d : V} (ha : a ∈ F.cycles[r1].siteSet G) (hd : d ∈ F.cycles[r2].siteSet G) :
    ∃ σ : Fin F.cycles.length → V,
      (∀ i, σ i ∈ F.cycles[i].siteSet G) ∧ σ r1 = a ∧ σ r2 = d ∧
      (F.uncoveredBridges G σ).card ≤ 1 := by
  by_cases hlt : r1.1 < r2.1
  · exact F.exists_two_root_placement_lt G hlt ha hd
  · have hlt2 : r2.1 < r1.1 := by
      have : r1.1 ≠ r2.1 := fun h => hne (Fin.ext h)
      omega
    rcases F.exists_two_root_placement_lt G hlt2 hd ha with ⟨σ, h1, h2, h3, h4⟩
    exact ⟨σ, h1, h3, h2, h4⟩

private def CycleForest.empty (S : Finset V) : CycleForest G S where
  cycles := []
  entrants_not_mem := fun _ h => by simp at h
  puncture_sub := fun _ h => by simp at h
  pairwise_disj := fun i => Fin.elim0 i
  puncture_no_edges_other := fun _ h => by simp at h
  sep_untouched := fun _ h => by simp at h
  forest_order := fun i => Fin.elim0 i

private def CycleForest.append {S : Finset V} (F : CycleForest G S) (c : RecCycle G)
    (hent : c.entrant G ∉ S)
    (hpunc : c.puncture G ⊆ S)
    (hdisj : ∀ i : Fin F.cycles.length, Disjoint (c.siteSet G) (F.cycles[i].siteSet G))
    (hpunc_no : ∀ u ∈ c.puncture G, ∀ v ∈ S \ c.puncture G, ¬ G.Adj u v)
    (hsep : ∀ u ∈ c.siteSet G, ∀ v ∈ S \ (F.unionSites G ∪ c.siteSet G), ¬ G.Adj u v)
    (horder : ∃ u0 v0, ∀ (j : Fin F.cycles.length),
      ∀ u ∈ c.siteSet G, ∀ v ∈ F.cycles[j].siteSet G, G.Adj u v → u = u0 ∧ v = v0) :
    CycleForest G S where
  cycles := F.cycles ++ [c]
  entrants_not_mem := fun c' hc' => by
    simp only [List.mem_append, List.mem_singleton] at hc'
    rcases hc' with hc' | rfl; exact F.entrants_not_mem c' hc'; exact hent
  puncture_sub := fun c' hc' => by
    simp only [List.mem_append, List.mem_singleton] at hc'
    rcases hc' with hc' | rfl; exact F.puncture_sub c' hc'; exact hpunc
  pairwise_disj := fun i j hij => by
    have hlen : (F.cycles ++ [c]).length = F.cycles.length + 1 := by simp
    by_cases hi : i.1 < F.cycles.length <;> by_cases hj : j.1 < F.cycles.length
    · dsimp only [Fin.getElem_fin]
      rw [List.getElem_append_left hi, List.getElem_append_left hj]
      exact F.pairwise_disj ⟨i.1, hi⟩ ⟨j.1, hj⟩
        (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
    · have hj' : j.1 = F.cycles.length := by omega
      dsimp only [Fin.getElem_fin]
      rw [List.getElem_append_left hi]
      have hjeq : (F.cycles ++ [c])[j.1] = c := by simp [hj']
      rw [hjeq]
      exact (hdisj ⟨i.1, hi⟩).symm
    · have hi' : i.1 = F.cycles.length := by omega
      dsimp only [Fin.getElem_fin]
      rw [List.getElem_append_left hj]
      have hieq : (F.cycles ++ [c])[i.1] = c := by simp [hi']
      rw [hieq]
      exact hdisj ⟨j.1, hj⟩
    · exact (hij (Fin.ext (by omega))).elim
  puncture_no_edges_other := fun c' hc' => by
    simp only [List.mem_append, List.mem_singleton] at hc'
    rcases hc' with hc' | rfl; exact F.puncture_no_edges_other c' hc'; exact hpunc_no
  sep_untouched := fun c' hc' u hu v hv => by
    have hunion : (Finset.univ.biUnion fun i : Fin (F.cycles ++ [c]).length =>
        (F.cycles ++ [c])[i].siteSet G) = F.unionSites G ∪ c.siteSet G := by
      ext x
      simp only [CycleForest.unionSites, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hlt : i.1 < F.cycles.length
        · left; refine ⟨⟨i.1, hlt⟩, ?_⟩
          dsimp only [Fin.getElem_fin] at hi ⊢
          rwa [List.getElem_append_left hlt] at hi
        · right
          have heq : i.1 = F.cycles.length := by have := i.2; simp at this; omega
          have hieq : (F.cycles ++ [c])[i.1] = c := by simp [heq]
          simpa [Fin.getElem_fin, hieq] using hi
      · rintro (⟨i, hi⟩ | hc)
        · refine ⟨⟨i.1, by simp⟩, ?_⟩
          dsimp only [Fin.getElem_fin] at hi ⊢
          rwa [List.getElem_append_left i.2]
        · refine ⟨⟨F.cycles.length, by simp⟩, ?_⟩
          simpa [Fin.getElem_fin] using hc
    rw [hunion] at hv
    simp only [List.mem_append, List.mem_singleton] at hc'
    rcases hc' with hc' | rfl
    · have hv' : v ∈ S \ F.unionSites G :=
        Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hv).1,
          fun h => (Finset.mem_sdiff.1 hv).2 (Finset.mem_union_left _ h)⟩
      exact F.sep_untouched c' hc' u hu v hv'
    · exact hsep u hu v hv
  forest_order := fun i => by
    have hlen : (F.cycles ++ [c]).length = F.cycles.length + 1 := by simp
    by_cases hi : i.1 < F.cycles.length
    · rcases F.forest_order ⟨i.1, hi⟩ with ⟨u0, v0, h0⟩
      refine ⟨u0, v0, fun j hlt u hu v hv ha => ?_⟩
      have hj : j.1 < F.cycles.length := by omega
      dsimp only [Fin.getElem_fin] at hu hv
      rw [List.getElem_append_left hi] at hu
      rw [List.getElem_append_left hj] at hv
      exact h0 ⟨j.1, hj⟩ hlt u hu v hv ha
    · have hi' : i.1 = F.cycles.length := by omega
      rcases horder with ⟨u0, v0, h0⟩
      refine ⟨u0, v0, fun j hlt u hu v hv ha => ?_⟩
      have hj : j.1 < F.cycles.length := by omega
      have hieq : (F.cycles ++ [c])[i.1] = c := by simp [hi']
      dsimp only [Fin.getElem_fin] at hu hv
      rw [hieq] at hu
      rw [List.getElem_append_left hj] at hv
      exact h0 ⟨j.1, hj⟩ u hu v hv ha

/- ### Part 4: Two forests of odd cycles (Lemma 3) -/

private lemma CycleForest.entrants_append {S : Finset V} (F : CycleForest G S) (c : RecCycle G)
    (hent : c.entrant G ∉ S) (hpunc : c.puncture G ⊆ S)
    (hdisj : ∀ i : Fin F.cycles.length, Disjoint (c.siteSet G) (F.cycles[i].siteSet G))
    (hpunc_no : ∀ u ∈ c.puncture G, ∀ v ∈ S \ c.puncture G, ¬ G.Adj u v)
    (hsep : ∀ u ∈ c.siteSet G, ∀ v ∈ S \ (F.unionSites G ∪ c.siteSet G), ¬ G.Adj u v)
    (horder : ∃ u0 v0, ∀ (j : Fin F.cycles.length),
      ∀ u ∈ c.siteSet G, ∀ v ∈ F.cycles[j].siteSet G, G.Adj u v → u = u0 ∧ v = v0) :
    (F.append G c hent hpunc hdisj hpunc_no hsep horder).entrants G =
      insert (c.entrant G) (F.entrants G) := by
  ext x
  simp only [CycleForest.entrants, CycleForest.append, Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨i, _, hi⟩
    by_cases hlt : i.1 < F.cycles.length
    · right; refine ⟨⟨i.1, hlt⟩, Finset.mem_univ _, ?_⟩
      dsimp only [Fin.getElem_fin] at hi ⊢; rwa [List.getElem_append_left hlt] at hi
    · left
      have heq : i.1 = F.cycles.length := by have := i.2; simp at this; omega
      have hieq : (F.cycles ++ [c])[i.1] = c := by simp [heq]
      dsimp only [Fin.getElem_fin] at hi; rw [hieq] at hi; exact hi.symm
  · rintro (rfl | ⟨i, _, hi⟩)
    · refine ⟨⟨F.cycles.length, by simp⟩, Finset.mem_univ _, ?_⟩; simp [Fin.getElem_fin]
    · refine ⟨⟨i.1, by simp⟩, Finset.mem_univ _, ?_⟩
      dsimp only [Fin.getElem_fin] at hi ⊢; rwa [List.getElem_append_left i.2]

private lemma CycleForest.unionSites_subset {S : Finset V} (F : CycleForest G S) :
    F.unionSites G ⊆ S ∪ F.entrants G := by
  intro v hv
  rcases Finset.mem_biUnion.1 hv with ⟨i, _, hvi⟩
  by_cases hve : v = F.cycles[i].entrant G
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hve.symm⟩)
  · exact Finset.mem_union_left _ (F.puncture_sub _ (List.getElem_mem _)
      (Finset.mem_erase.2 ⟨hve, hvi⟩))

private lemma CycleForest.maxOrder_placedSet {A B : Finset V} (F : CycleForest G A)
    (hmax : MaxOrder G A B) (hdisjB : Disjoint (F.entrants G) B)
    {σ : Fin F.cycles.length → V} (hσ : ∀ i, σ i ∈ F.cycles[i].siteSet G) :
    MaxOrder G (F.placedSet G σ) B := by
  have hdisj : Disjoint (F.placedSet G σ) B :=
    Disjoint.mono_left (F.placedSet_subset_union_entrants G σ)
      (Finset.disjoint_union_left.2 ⟨hmax.1.1, hdisjB⟩)
  have hv : ValidPair G (F.placedSet G σ) B :=
    ⟨hdisj, F.isBip_placedSet G hmax.1.2.1 hσ, hmax.1.2.2⟩
  refine ⟨hv, fun A' B' h' => ?_⟩
  rw [F.card_placedSet G hσ]
  exact hmax.2 A' B' h'

private lemma CycleForest.optimal_placedSet {A B : Finset V} (F : CycleForest G A)
    (hopt : Optimal G A B) (hdisjB : Disjoint (F.entrants G) B)
    {σ : Fin F.cycles.length → V} (hσ : ∀ i, σ i ∈ F.cycles[i].siteSet G)
    (hcov : F.uncoveredBridges G σ = ∅) :
    Optimal G (F.placedSet G σ) B := by
  refine ⟨F.maxOrder_placedSet G hopt.1 hdisjB hσ, fun A' B' hm' => ?_⟩
  rw [F.twoEdges_placedSet G hσ, hcov, Finset.card_empty, mul_zero, add_zero]
  exact hopt.2 A' B' hm'

private lemma same_puncture_two_nbrs (htf : G.CliqueFree 3) (c c2 : RecCycle G)
    {z : V} (hz : z ∈ c2.siteSet G) (heq : c.puncture G = (c2.siteSet G).erase z) :
    ∃ x y, x ∈ c.puncture G ∧ y ∈ c.puncture G ∧ x ≠ y ∧
      ¬ G.Adj (c.entrant G) z ∧
      (∀ u ∈ (c.puncture G).erase x, G.Adj (c.entrant G) u → u = y) ∧
      (∀ u ∈ (c.puncture G).erase x, G.Adj z u → u = y) := by
  have hsame : ∀ u ∈ c.puncture G, G.Adj (c.entrant G) u ↔ G.Adj z u := by
    intro u hu
    have h1 := c.deg_one_iff_adj G (c.entrant_mem G) hu
    have h2 := c2.deg_one_iff_adj G hz (heq ▸ hu)
    rw [← RecCycle.puncture] at h1
    rw [← heq] at h2
    exact h1.symm.trans h2
  have hcard2 : (nbrsIn G (c.puncture G) (c.entrant G)).card = 2 := by
    change degIn G (c.puncture G) (c.entrant G) = 2
    rw [RecCycle.puncture, degIn_erase_self]
    exact c.degIn_siteSet G (c.entrant_mem G)
  rcases Finset.card_eq_two.1 hcard2 with ⟨x, y, hxy, hpair⟩
  have hx_mem : x ∈ nbrsIn G (c.puncture G) (c.entrant G) := by rw [hpair]; simp
  have hy_mem : y ∈ nbrsIn G (c.puncture G) (c.entrant G) := by rw [hpair]; simp
  rcases (mem_nbrsIn G).1 hx_mem with ⟨hxp, hax⟩
  rcases (mem_nbrsIn G).1 hy_mem with ⟨hyp, _⟩
  have hzx : G.Adj z x := (hsame x hxp).1 hax
  have hnot_adj : ¬ G.Adj (c.entrant G) z :=
    fun h => cliqueFree_three_not_adj G htf hax.symm hzx.symm h
  refine ⟨x, y, hxp, hyp, hxy, hnot_adj, ?_, ?_⟩
  · intro u hu hau
    have hup := Finset.mem_of_mem_erase hu
    have hux := (Finset.mem_erase.1 hu).1
    have hu_in : u ∈ nbrsIn G (c.puncture G) (c.entrant G) := (mem_nbrsIn G).2 ⟨hup, hau⟩
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hu_in
    exact hu_in.resolve_left hux
  · intro u hu hzu
    have hup := Finset.mem_of_mem_erase hu
    have hux := (Finset.mem_erase.1 hu).1
    have hau : G.Adj (c.entrant G) u := (hsame u hup).2 hzu
    have hu_in : u ∈ nbrsIn G (c.puncture G) (c.entrant G) := (mem_nbrsIn G).2 ⟨hup, hau⟩
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hu_in
    exact hu_in.resolve_left hux

private lemma reachIn_mono {S T : Finset V} (h : S ⊆ T) {x y : V}
    (hr : ReachIn G S x y) : ReachIn G T x y := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hs ih => exact ih.tail ⟨h hs.1, h hs.2.1, hs.2.2⟩

private lemma reachIn_subset_of_no_edges_out {S T : Finset V} (_hTS : T ⊆ S)
    (hno : ∀ u ∈ T, ∀ v ∈ S \ T, ¬ G.Adj u v) {x y : V} (hx : x ∈ T)
    (hr : ReachIn G S x y) : y ∈ T := by
  induction hr with
  | refl => exact hx
  | @tail a b _ hstep ih =>
    by_contra hb
    exact hno a ih b (Finset.mem_sdiff.2 ⟨hstep.2.1, hb⟩) hstep.2.2

private structure TwoForests (A B : Finset V) where
  FA : CycleForest G A
  FB : CycleForest G B
  disj_entrants : Disjoint (FA.entrants G) (FB.entrants G)
  entrants_A_not_B : Disjoint (FA.entrants G) B
  entrants_B_not_A : Disjoint (FB.entrants G) A

private def TwoForests.empty (A B : Finset V) : TwoForests G A B where
  FA := CycleForest.empty G A
  FB := CycleForest.empty G B
  disj_entrants := Finset.disjoint_left.2 (fun _ h => by
    rcases Finset.mem_image.1 h with ⟨i, _, _⟩; exact Fin.elim0 i)
  entrants_A_not_B := Finset.disjoint_left.2 (fun _ h => by
    rcases Finset.mem_image.1 h with ⟨i, _, _⟩; exact Fin.elim0 i)
  entrants_B_not_A := Finset.disjoint_left.2 (fun _ h => by
    rcases Finset.mem_image.1 h with ⟨i, _, _⟩; exact Fin.elim0 i)

private def TwoForests.swap {A B : Finset V} (tf : TwoForests G A B) : TwoForests G B A where
  FA := tf.FB
  FB := tf.FA
  disj_entrants := tf.disj_entrants.symm
  entrants_A_not_B := tf.entrants_B_not_A
  entrants_B_not_A := tf.entrants_A_not_B

private lemma degIn_partition [Fintype V] {A B : Finset V} (hdisj : Disjoint A B) (h : V) :
    degIn G A h + degIn G B h + degIn G (Finset.univ \ (A ∪ B)) h = G.degree h := by
  have h1 : Disjoint (A ∪ B) (Finset.univ \ (A ∪ B)) := Finset.disjoint_sdiff
  have hun : (A ∪ B) ∪ (Finset.univ \ (A ∪ B)) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hd1 := degIn_union_disjoint G h1 h
  rw [hun, degIn_union_disjoint G hdisj h] at hd1
  rw [← hd1]
  unfold degIn nbrsIn
  congr 1
  ext v; simp [SimpleGraph.mem_neighborFinset]

private lemma CycleForest.notMem_placedSet_of_eq {S : Finset V} (F : CycleForest G S)
    {σ : Fin F.cycles.length → V} (hσ : ∀ i, σ i ∈ F.cycles[i].siteSet G)
    (i : Fin F.cycles.length) : σ i ∉ F.placedSet G σ := by
  intro hm
  rcases Finset.mem_union.1 hm with hu | hp
  · exact (Finset.mem_sdiff.1 hu).2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hσ i⟩)
  · rcases Finset.mem_biUnion.1 hp with ⟨j, _, hj⟩
    by_cases hij : i = j
    · subst hij; exact (Finset.mem_erase.1 hj).1 rfl
    · exact Finset.disjoint_left.1 (F.pairwise_disj i j hij) (hσ i) (Finset.mem_of_mem_erase hj)

private lemma CycleForest.no_edges_between_covered {S : Finset V} (F : CycleForest G S)
    {σ : Fin F.cycles.length → V} (hcov : F.uncoveredBridges G σ = ∅)
    {i j : Fin F.cycles.length} (hij : i ≠ j)
    {u v : V} (hu : u ∈ (F.cycles[i].siteSet G).erase (σ i))
    (hv : v ∈ (F.cycles[j].siteSet G).erase (σ j)) : ¬ G.Adj u v := by
  intro ha
  have hlt : j.1 < i.1 ∨ i.1 < j.1 := by
    have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega
  rcases hlt with h | h
  · have hmem : i ∈ F.uncoveredBridges G σ := by
      simp only [CycleForest.uncoveredBridges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, h, u, hu, v, hv, ha⟩
    rw [hcov] at hmem; exact Finset.notMem_empty _ hmem
  · have hmem : j ∈ F.uncoveredBridges G σ := by
      simp only [CycleForest.uncoveredBridges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, h, v, hv, u, hu, ha.symm⟩
    rw [hcov] at hmem; exact Finset.notMem_empty _ hmem

private lemma CycleForest.at_most_one_edge_between {S : Finset V} (F : CycleForest G S)
    {i j : Fin F.cycles.length} (hij : i ≠ j) :
    ∃ u0 v0, ∀ u ∈ F.cycles[i].siteSet G, ∀ v ∈ F.cycles[j].siteSet G,
      G.Adj u v → u = u0 ∧ v = v0 := by
  have hlt : j.1 < i.1 ∨ i.1 < j.1 := by
    have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega
  rcases hlt with h | h
  · rcases F.forest_order i with ⟨u0, v0, h0⟩
    exact ⟨u0, v0, fun u hu v hv ha => h0 j h u hu v hv ha⟩
  · rcases F.forest_order j with ⟨u0, v0, h0⟩
    refine ⟨v0, u0, fun u hu v hv ha => ?_⟩
    have hp := h0 i h v hv u hu ha.symm
    exact ⟨hp.2, hp.1⟩

private lemma phase1_step_left {A B : Finset V} {h : V}
    (htf : G.CliqueFree 3) (hopt : Optimal G A B) (tf : TwoForests G A B)
    (hph1 : ∀ i : Fin tf.FA.cycles.length, degIn G A (tf.FA.cycles[i].entrant G) = 2)
    (hA : h ∉ A) (hB : h ∉ B)
    (hEA : h ∉ tf.FA.entrants G) (hEB : h ∉ tf.FB.entrants G)
    (hdegA : degIn G A h = 2) (hdegEA : degIn G (tf.FA.entrants G) h ≤ 1) :
    ∃ tf' : TwoForests G A B,
      tf'.FA.entrants G = insert h (tf.FA.entrants G) ∧ tf'.FB = tf.FB ∧
      (∀ i : Fin tf'.FA.cycles.length, degIn G A (tf'.FA.cycles[i].entrant G) = 2) := by
  rcases lemma2 G htf hopt hA hB hdegA with ⟨c, hent, _, hpunc, _, hc_no⟩
  have hdisj_punc : ∀ i : Fin tf.FA.cycles.length,
      Disjoint (c.puncture G) (tf.FA.cycles[i].puncture G) := by
    intro i
    rw [Finset.disjoint_left]
    intro x hxc hxi
    have hQi_sub : tf.FA.cycles[i].puncture G ⊆ c.puncture G := by
      intro y hy
      have hr := tf.FA.cycles[i].reachIn_erase G (tf.FA.cycles[i].entrant_mem G) x hxi y hy
      exact reachIn_subset_of_no_edges_out G hpunc
        (fun u hu v hv => hc_no u (Finset.mem_of_mem_erase hu) v hv) hxc
        (reachIn_mono G (tf.FA.puncture_sub _ (List.getElem_mem _)) hr)
    have hc_sub : c.puncture G ⊆ tf.FA.cycles[i].puncture G := by
      intro y hy
      have hr := c.reachIn_erase G (c.entrant_mem G) x hxc y hy
      exact reachIn_subset_of_no_edges_out G (tf.FA.puncture_sub _ (List.getElem_mem _))
        (tf.FA.puncture_no_edges_other _ (List.getElem_mem _)) hxi
        (reachIn_mono G hpunc hr)
    have heq_p : c.puncture G = tf.FA.cycles[i].puncture G := Finset.Subset.antisymm hc_sub hQi_sub
    rcases same_puncture_two_nbrs G htf c tf.FA.cycles[i] (tf.FA.cycles[i].entrant_mem G) heq_p
      with ⟨x0, y0, hx0p, _, _, hnot_adj, hx_ent, hx_z⟩
    let z := tf.FA.cycles[i].entrant G
    have hz_in_E : z ∈ tf.FA.entrants G := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    have hzA : z ∉ A := tf.FA.entrants_not_mem _ (List.getElem_mem _)
    have hzB : z ∉ B := Finset.disjoint_left.1 tf.entrants_A_not_B hz_in_E
    have hhz : h ≠ z := fun heq => hEA (heq ▸ hz_in_E)
    have hx0A : x0 ∈ A := hpunc hx0p
    have hA_bip : IsBip G (A.erase x0) := isBip_subset G (Finset.erase_subset x0 A) hopt.1.1.2.1
    have hnbr_z_eq : nbrsIn G (tf.FA.cycles[i].puncture G) z = nbrsIn G A z := by
      refine Finset.eq_of_subset_of_card_le
        (fun u hu => (mem_nbrsIn G).2 ⟨tf.FA.puncture_sub _ (List.getElem_mem _)
          ((mem_nbrsIn G).1 hu).1, ((mem_nbrsIn G).1 hu).2⟩) ?_
      change degIn G A z ≤ degIn G (tf.FA.cycles[i].puncture G) z
      rw [hph1 i, RecCycle.puncture, degIn_erase_self,
        tf.FA.cycles[i].degIn_siteSet G (tf.FA.cycles[i].entrant_mem G)]
    have hnew_bip : IsBip G (insert h (insert z (A.erase x0))) := by
      refine isBip_insert_two_same_nbr G (y0 := y0) hA_bip (hent ▸ hnot_adj) ?_ ?_
      · intro u hu hau
        have huA := Finset.mem_of_mem_erase hu
        have hup : u ∈ c.puncture G := by
          by_contra hnp
          exact hc_no h (hent ▸ c.entrant_mem G) u (Finset.mem_sdiff.2 ⟨huA, hnp⟩) hau
        exact hx_ent u (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hu).1, hup⟩) (hent.symm ▸ hau)
      · intro u hu hzu
        have huA := Finset.mem_of_mem_erase hu
        have hu_nb : u ∈ nbrsIn G (tf.FA.cycles[i].puncture G) z := by
          rw [hnbr_z_eq]; exact (mem_nbrsIn G).2 ⟨huA, hzu⟩
        have hup : u ∈ c.puncture G := heq_p ▸ ((mem_nbrsIn G).1 hu_nb).1
        exact hx_z u (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hu).1, hup⟩) hzu
    have hnew_disj : Disjoint (insert h (insert z (A.erase x0))) B :=
      Finset.disjoint_insert_left.2 ⟨hB, Finset.disjoint_insert_left.2 ⟨hzB,
        Disjoint.mono_left (Finset.erase_subset x0 A) hopt.1.1.1⟩⟩
    have hv : ValidPair G (insert h (insert z (A.erase x0))) B :=
      ⟨hnew_disj, hnew_bip, hopt.1.1.2.2⟩
    have hle := hopt.1.2 _ _ hv
    have hz_not : z ∉ A.erase x0 := fun hm => hzA (Finset.mem_of_mem_erase hm)
    have hh_not : h ∉ insert z (A.erase x0) := fun hm =>
      (Finset.mem_insert.1 hm).elim hhz (fun hm' => hA (Finset.mem_of_mem_erase hm'))
    rw [Finset.card_insert_of_notMem hh_not, Finset.card_insert_of_notMem hz_not,
      Finset.card_erase_of_mem hx0A] at hle
    have hpos : 0 < A.card := Finset.card_pos.2 ⟨x0, hx0A⟩
    omega
  have hpunc_sub_unt : c.puncture G ⊆ tf.FA.untouched G := by
    intro u hu
    refine Finset.mem_sdiff.2 ⟨hpunc hu, fun huU => ?_⟩
    rcases Finset.mem_biUnion.1 huU with ⟨i, _, hui⟩
    have hne : u ≠ tf.FA.cycles[i].entrant G :=
      fun heq => tf.FA.entrants_not_mem _ (List.getElem_mem _) (heq ▸ hpunc hu)
    exact Finset.disjoint_left.1 (hdisj_punc i) hu (Finset.mem_erase.2 ⟨hne, hui⟩)
  have hdisj_sites : ∀ i : Fin tf.FA.cycles.length,
      Disjoint (c.siteSet G) (tf.FA.cycles[i].siteSet G) := by
    intro i
    rw [Finset.disjoint_left]
    intro u huc hui
    by_cases huh : u = c.entrant G
    · subst huh
      by_cases hue : c.entrant G = tf.FA.cycles[i].entrant G
      · exact hEA (hent ▸ hue ▸ Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      · exact hA (hent ▸ tf.FA.puncture_sub _ (List.getElem_mem _)
          (Finset.mem_erase.2 ⟨hue, hui⟩))
    · have hup : u ∈ c.puncture G := Finset.mem_erase.2 ⟨huh, huc⟩
      exact (Finset.mem_sdiff.1 (hpunc_sub_unt hup)).2
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hui⟩)
  have horder : ∃ u0 v0, ∀ (j : Fin tf.FA.cycles.length),
      ∀ u ∈ c.siteSet G, ∀ v ∈ tf.FA.cycles[j].siteSet G, G.Adj u v → u = u0 ∧ v = v0 := by
    by_cases hne : (nbrsIn G (tf.FA.entrants G) h).Nonempty
    · rcases hne with ⟨v0, hv0⟩
      refine ⟨h, v0, fun j u hu v hv ha => ?_⟩
      have huh : u = h := by
        by_contra hne_u
        have hup : u ∈ c.puncture G := Finset.mem_erase.2 ⟨hent.symm ▸ hne_u, hu⟩
        exact tf.FA.sep_untouched _ (List.getElem_mem _) v hv u (hpunc_sub_unt hup) ha.symm
      subst huh
      have hve : v ∈ tf.FA.entrants G := by
        by_contra hne_v
        have hvp : v ∈ tf.FA.cycles[j].puncture G :=
          Finset.mem_erase.2
            ⟨fun heq => hne_v (heq ▸ Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩), hv⟩
        have hv_out : v ∈ A \ c.puncture G := Finset.mem_sdiff.2
          ⟨tf.FA.puncture_sub _ (List.getElem_mem _) hvp,
            fun hcp => Finset.disjoint_left.1 (hdisj_punc j) hcp hvp⟩
        exact hc_no u hu v hv_out ha
      have hv_nb : v ∈ nbrsIn G (tf.FA.entrants G) u := (mem_nbrsIn G).2 ⟨hve, ha⟩
      have hcard1 : (nbrsIn G (tf.FA.entrants G) u).card = 1 :=
        le_antisymm hdegEA (Finset.card_pos.2 ⟨v0, hv0⟩)
      rcases Finset.card_eq_one.1 hcard1 with ⟨w, hw⟩
      rw [hw, Finset.mem_singleton] at hv0 hv_nb
      exact ⟨rfl, hv_nb.trans hv0.symm⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨h, h, fun j u hu v hv ha => ?_⟩
      exfalso
      have huh : u = h := by
        by_contra hne_u
        have hup : u ∈ c.puncture G := Finset.mem_erase.2 ⟨hent.symm ▸ hne_u, hu⟩
        exact tf.FA.sep_untouched _ (List.getElem_mem _) v hv u (hpunc_sub_unt hup) ha.symm
      subst huh
      by_cases hve : v ∈ tf.FA.entrants G
      · have : v ∈ nbrsIn G (tf.FA.entrants G) u := (mem_nbrsIn G).2 ⟨hve, ha⟩
        rw [hne] at this; exact Finset.notMem_empty _ this
      · have hvp : v ∈ tf.FA.cycles[j].puncture G :=
          Finset.mem_erase.2 ⟨fun heq => hve (heq ▸ Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩),
            hv⟩
        have hv_out : v ∈ A \ c.puncture G := Finset.mem_sdiff.2
          ⟨tf.FA.puncture_sub _ (List.getElem_mem _) hvp,
            fun hcp => Finset.disjoint_left.1 (hdisj_punc j) hcp hvp⟩
        exact hc_no u hu v hv_out ha
  let FA' := tf.FA.append G c (hent.symm ▸ hA) hpunc hdisj_sites
    (fun u hu v hv => hc_no u (Finset.mem_of_mem_erase hu) v hv)
    (fun u hu v hv => hc_no u hu v (Finset.mem_sdiff.2
      ⟨(Finset.mem_sdiff.1 hv).1, fun hcp =>
        (Finset.mem_sdiff.1 hv).2 (Finset.mem_union_right _ (Finset.mem_of_mem_erase hcp))⟩))
    horder
  have hE' : FA'.entrants G = insert h (tf.FA.entrants G) := by
    rw [CycleForest.entrants_append, hent]
  have hph1' : ∀ i : Fin FA'.cycles.length, degIn G A (FA'.cycles[i].entrant G) = 2 := by
    intro i
    change degIn G A ((tf.FA.cycles ++ [c])[i.1].entrant G) = 2
    by_cases hlt : i.1 < tf.FA.cycles.length
    · rw [List.getElem_append_left hlt]; exact hph1 ⟨i.1, hlt⟩
    · have hi2 : i.1 < tf.FA.cycles.length + 1 := by simpa [FA', CycleForest.append] using i.2
      have heq : i.1 = tf.FA.cycles.length := by omega
      have hieq : (tf.FA.cycles ++ [c])[i.1] = c := by simp [heq]
      rw [hieq, hent]; exact hdegA
  refine ⟨⟨FA', tf.FB, ?_, ?_, tf.entrants_B_not_A⟩, hE', rfl, hph1'⟩
  · rw [hE']; exact Finset.disjoint_insert_left.2 ⟨hEB, tf.disj_entrants⟩
  · rw [hE']; exact Finset.disjoint_insert_left.2 ⟨hB, tf.entrants_A_not_B⟩

private lemma phase1_build [Fintype V] {A B : Finset V}
    (htf : G.CliqueFree 3) (hdeg6 : ∀ v : V, G.degree v ≤ 6) (hopt : Optimal G A B) :
    ∃ tf : TwoForests G A B,
      ∀ h ∈ Finset.univ \ (A ∪ B), h ∉ tf.FA.entrants G ∪ tf.FB.entrants G →
        degIn G A h = 3 ∧ degIn G B h = 3 ∧ degIn G (Finset.univ \ (A ∪ B)) h = 0 := by
  let holes := Finset.univ \ (A ∪ B)
  let T := holes.filter (fun h => degIn G A h = 2 ∨ degIn G B h = 2)
  have hmain : ∀ k, ∀ tf : TwoForests G A B,
      (∀ i : Fin tf.FA.cycles.length, degIn G A (tf.FA.cycles[i].entrant G) = 2) →
      (∀ i : Fin tf.FB.cycles.length, degIn G B (tf.FB.cycles[i].entrant G) = 2) →
      (T \ (tf.FA.entrants G ∪ tf.FB.entrants G)).card = k →
      ∃ tf' : TwoForests G A B, T ⊆ tf'.FA.entrants G ∪ tf'.FB.entrants G := by
    intro k
    induction k with
    | zero =>
      intro tf _ _ hk
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
      exact ⟨tf, hk⟩
    | succ k ih =>
      intro tf hphA hphB hk
      have hne : (T \ (tf.FA.entrants G ∪ tf.FB.entrants G)).Nonempty :=
        Finset.card_pos.1 (by omega)
      rcases hne with ⟨h, hh⟩
      rcases Finset.mem_sdiff.1 hh with ⟨hhT, hhE⟩
      rcases Finset.mem_filter.1 hhT with ⟨hhH, hdeg2⟩
      have hA : h ∉ A := fun hm => (Finset.mem_sdiff.1 hhH).2 (Finset.mem_union_left _ hm)
      have hB : h ∉ B := fun hm => (Finset.mem_sdiff.1 hhH).2 (Finset.mem_union_right _ hm)
      have hEA : h ∉ tf.FA.entrants G := fun hm => hhE (Finset.mem_union_left _ hm)
      have hEB : h ∉ tf.FB.entrants G := fun hm => hhE (Finset.mem_union_right _ hm)
      have hgeA : 2 ≤ degIn G A h := hole_deg_ge_two_left G hopt.1 hA hB
      have hgeB : 2 ≤ degIn G B h := hole_deg_ge_two_right G hopt.1 hA hB
      have hpart : degIn G A h + degIn G B h + degIn G holes h = G.degree h :=
        degIn_partition G hopt.1.1.1 h
      have hle6 := hdeg6 h
      have hEA_sub : tf.FA.entrants G ⊆ holes := by
        intro x hx
        refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hm => ?_⟩
        rcases Finset.mem_union.1 hm with hxA | hxB
        · rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
          exact tf.FA.entrants_not_mem _ (List.getElem_mem _) hxA
        · exact Finset.disjoint_left.1 tf.entrants_A_not_B hx hxB
      have hEB_sub : tf.FB.entrants G ⊆ holes := by
        intro x hx
        refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hm => ?_⟩
        rcases Finset.mem_union.1 hm with hxA | hxB
        · exact Finset.disjoint_left.1 tf.entrants_B_not_A hx hxA
        · rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
          exact tf.FB.entrants_not_mem _ (List.getElem_mem _) hxB
      have hsumE : degIn G (tf.FA.entrants G) h + degIn G (tf.FB.entrants G) h ≤
          degIn G holes h := by
        rw [← degIn_union_disjoint G tf.disj_entrants h]
        exact degIn_mono G (Finset.union_subset hEA_sub hEB_sub) h
      have hchoice : (degIn G A h = 2 ∧ degIn G (tf.FA.entrants G) h ≤ 1) ∨
          (degIn G B h = 2 ∧ degIn G (tf.FB.entrants G) h ≤ 1) := by
        rcases hdeg2 with h2A | h2B
        · by_cases h2B : degIn G B h = 2
          · by_cases hle1 : degIn G (tf.FA.entrants G) h ≤ 1
            · exact Or.inl ⟨h2A, hle1⟩
            · exact Or.inr ⟨h2B, by omega⟩
          · exact Or.inl ⟨h2A, by omega⟩
        · by_cases h2A : degIn G A h = 2
          · by_cases hle1 : degIn G (tf.FA.entrants G) h ≤ 1
            · exact Or.inl ⟨h2A, hle1⟩
            · exact Or.inr ⟨h2B, by omega⟩
          · exact Or.inr ⟨h2B, by omega⟩
      have htr : ∀ {S : Finset V} {F1 F2 : CycleForest G S}, F1 = F2 →
          (∀ i : Fin F2.cycles.length, degIn G S (F2.cycles[i].entrant G) = 2) →
          (∀ i : Fin F1.cycles.length, degIn G S (F1.cycles[i].entrant G) = 2) := by
        rintro _ _ _ rfl h; exact h
      rcases hchoice with ⟨h2A, hleEA⟩ | ⟨h2B, hleEB⟩
      · rcases phase1_step_left G htf hopt tf hphA hA hB hEA hEB h2A hleEA with
          ⟨tf', hE', hFB', hphA'⟩
        have hcard' : (T \ (tf'.FA.entrants G ∪ tf'.FB.entrants G)).card = k := by
          have heq : T \ (tf'.FA.entrants G ∪ tf'.FB.entrants G) =
              (T \ (tf.FA.entrants G ∪ tf.FB.entrants G)).erase h := by
            rw [hE', hFB']; ext x; simp only [Finset.mem_sdiff, Finset.mem_union,
              Finset.mem_insert, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem hh, hk]; omega
        exact ih tf' hphA' (htr hFB' hphB) hcard'
      · rcases phase1_step_left G htf (optimal_symm G hopt) tf.swap hphB hB hA hEB hEA h2B hleEB
          with ⟨tf1, hE', hFA', hphB'⟩
        let tf' := tf1.swap
        have hcard' : (T \ (tf'.FA.entrants G ∪ tf'.FB.entrants G)).card = k := by
          have heq : T \ (tf'.FA.entrants G ∪ tf'.FB.entrants G) =
              (T \ (tf.FA.entrants G ∪ tf.FB.entrants G)).erase h := by
            have h1 : tf'.FA = tf.FA := hFA'
            have h2 : tf'.FB.entrants G = insert h (tf.FB.entrants G) := hE'
            rw [h1, h2]; ext x; simp only [Finset.mem_sdiff, Finset.mem_union,
              Finset.mem_insert, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem hh, hk]; omega
        exact ih tf' (htr hFA' hphA) hphB' hcard'
  let tf0 := TwoForests.empty G A B
  rcases hmain (T \ (tf0.FA.entrants G ∪ tf0.FB.entrants G)).card tf0
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) rfl with ⟨tf, hsub⟩
  refine ⟨tf, fun h hhH hhE => ?_⟩
  have hA : h ∉ A := fun hm => (Finset.mem_sdiff.1 hhH).2 (Finset.mem_union_left _ hm)
  have hB : h ∉ B := fun hm => (Finset.mem_sdiff.1 hhH).2 (Finset.mem_union_right _ hm)
  have hgeA : 2 ≤ degIn G A h := hole_deg_ge_two_left G hopt.1 hA hB
  have hgeB : 2 ≤ degIn G B h := hole_deg_ge_two_right G hopt.1 hA hB
  have hnotT : h ∉ T := fun hm => hhE (hsub hm)
  have hneA : degIn G A h ≠ 2 := fun h2 => hnotT (Finset.mem_filter.2 ⟨hhH, Or.inl h2⟩)
  have hneB : degIn G B h ≠ 2 := fun h2 => hnotT (Finset.mem_filter.2 ⟨hhH, Or.inr h2⟩)
  have hpart := degIn_partition G hopt.1.1.1 h
  have hle6 := hdeg6 h
  omega

private lemma phase2_step_left [Fintype V] {A B : Finset V} {r v : V}
    (htf : G.CliqueFree 3) (hopt : Optimal G A B) (tf : TwoForests G A B)
    (hrH : r ∈ Finset.univ \ (A ∪ B))
    (hrE : r ∉ tf.FA.entrants G ∪ tf.FB.entrants G)
    (hdegA : degIn G A r = 3)
    (hdegH : degIn G (Finset.univ \ (A ∪ B)) r = 0)
    (i0 : Fin tf.FA.cycles.length) (hv : v ∈ tf.FA.cycles[i0].siteSet G) (hrv : G.Adj r v) :
    ∃ tf' : TwoForests G A B,
      tf'.FA.entrants G = insert r (tf.FA.entrants G) ∧ tf'.FB = tf.FB := by
  let holes := Finset.univ \ (A ∪ B)
  have hrA : r ∉ A := fun hm => (Finset.mem_sdiff.1 hrH).2 (Finset.mem_union_left _ hm)
  have hrB : r ∉ B := fun hm => (Finset.mem_sdiff.1 hrH).2 (Finset.mem_union_right _ hm)
  have hrEA : r ∉ tf.FA.entrants G := fun hm => hrE (Finset.mem_union_left _ hm)
  have hrEB : r ∉ tf.FB.entrants G := fun hm => hrE (Finset.mem_union_right _ hm)
  have hno_hole : ∀ w ∈ holes, ¬ G.Adj r w := fun w hw ha => by
    have hm : w ∈ nbrsIn G holes r := (mem_nbrsIn G).2 ⟨hw, ha⟩
    have hpos : 0 < degIn G (Finset.univ \ (A ∪ B)) r := Finset.card_pos.2 ⟨w, hm⟩
    omega
  have hEA_sub : tf.FA.entrants G ⊆ holes := by
    intro x hx
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hm => ?_⟩
    rcases Finset.mem_union.1 hm with hxA | hxB
    · rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
      exact tf.FA.entrants_not_mem _ (List.getElem_mem _) hxA
    · exact Finset.disjoint_left.1 tf.entrants_A_not_B hx hxB
  have hno_EA : ∀ w ∈ tf.FA.entrants G, ¬ G.Adj r w := fun w hw => hno_hole w (hEA_sub hw)
  have hv_not_E : v ∉ tf.FA.entrants G := fun hm => hno_EA v hm hrv
  have hvp : v ∈ tf.FA.cycles[i0].puncture G :=
    Finset.mem_erase.2 ⟨fun heq => hv_not_E (heq ▸ Finset.mem_image.2 ⟨i0, Finset.mem_univ _, rfl⟩),
      hv⟩
  have hvA : v ∈ A := tf.FA.puncture_sub _ (List.getElem_mem _) hvp
  rcases tf.FA.exists_covered_placement G i0 hv with ⟨σ, hσ, hσ0, hcov⟩
  let Aσ := tf.FA.placedSet G σ
  have hopt_σ : Optimal G Aσ B := tf.FA.optimal_placedSet G hopt tf.entrants_A_not_B hσ hcov
  have hrAσ : r ∉ Aσ := fun hm =>
    (Finset.mem_union.1 (tf.FA.placedSet_subset_union_entrants G σ hm)).elim hrA hrEA
  have hv_not_Aσ : v ∉ Aσ := hσ0 ▸ tf.FA.notMem_placedSet_of_eq G hσ i0
  have hdegAσ : degIn G Aσ r = 2 := by
    have hge : 2 ≤ degIn G Aσ r := hole_deg_ge_two_left G hopt_σ.1 hrAσ hrB
    have hsub : nbrsIn G Aσ r ⊆ nbrsIn G (A.erase v) r := by
      intro u hu
      rcases (mem_nbrsIn G).1 hu with ⟨huAσ, hru⟩
      have huA : u ∈ A :=
        (Finset.mem_union.1 (tf.FA.placedSet_subset_union_entrants G σ huAσ)).resolve_right
          (fun hE => hno_EA u hE hru)
      have huv : u ≠ v := fun heq => hv_not_Aσ (heq ▸ huAσ)
      exact (mem_nbrsIn G).2 ⟨Finset.mem_erase.2 ⟨huv, huA⟩, hru⟩
    have hle : degIn G Aσ r ≤ degIn G (A.erase v) r := Finset.card_le_card hsub
    have hev := degIn_erase_of_mem G (S := A) (x := v) (y := r) hvA
    rw [if_pos hrv] at hev
    omega
  rcases lemma2 G htf hopt_σ hrAσ hrB hdegAσ with ⟨c, hent, _, hpunc_σ, _, hc_no⟩
  have hQ_nonempty : (c.puncture G).Nonempty := by
    have hlt : 1 < c.verts.length := by have := c.len_ge_five; omega
    refine ⟨c.verts[1]'hlt,
      Finset.mem_erase.2 ⟨?_, (RecCycle.mem_siteSet G).2 (List.getElem_mem _)⟩⟩
    intro heq
    have h01 : (1 : ℕ) = 0 := (c.nodup.getElem_inj_iff (i := 1) (j := 0)).1 heq
    omega
  rcases hQ_nonempty with ⟨x1, hx1⟩
  have hpunc_sub_unt : c.puncture G ⊆ tf.FA.untouched G := by
    rcases Finset.mem_union.1 (hpunc_σ hx1) with hx1_unt | hx1_pl
    · intro y hy
      have hr := c.reachIn_erase G (c.entrant_mem G) x1 hx1 y hy
      refine reachIn_subset_of_no_edges_out G Finset.subset_union_left (fun u hu w hw => ?_)
        hx1_unt (reachIn_mono G hpunc_σ hr)
      rcases Finset.mem_sdiff.1 hw with ⟨hwAσ, hw_nunt⟩
      have hw_pl : w ∈ tf.FA.placedUnion G σ := (Finset.mem_union.1 hwAσ).resolve_left hw_nunt
      rcases Finset.mem_biUnion.1 hw_pl with ⟨j, _, hwj⟩
      exact fun ha => tf.FA.sep_untouched _ (List.getElem_mem _) w (Finset.mem_of_mem_erase hwj)
        u hu ha.symm
    · exfalso
      rcases Finset.mem_biUnion.1 hx1_pl with ⟨k, _, hx1k⟩
      let Qk := (tf.FA.cycles[k].siteSet G).erase (σ k)
      have hQk_sub : Qk ⊆ Aσ := fun u hu =>
        Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hu⟩)
      have hQk_no_out : ∀ u ∈ Qk, ∀ w ∈ Aσ \ Qk, ¬ G.Adj u w := by
        intro u hu w hw
        rcases Finset.mem_sdiff.1 hw with ⟨hwAσ, hwnk⟩
        rcases Finset.mem_union.1 hwAσ with hw_unt | hw_pl
        · exact tf.FA.sep_untouched _ (List.getElem_mem _) u (Finset.mem_of_mem_erase hu) w hw_unt
        · rcases Finset.mem_biUnion.1 hw_pl with ⟨j, _, hwj⟩
          have hjk : k ≠ j := fun heq => hwnk (by subst heq; exact hwj)
          exact tf.FA.no_edges_between_covered G hcov hjk hu hwj
      have hQk_sub_p : Qk ⊆ c.puncture G := by
        intro y hy
        have hr := tf.FA.cycles[k].reachIn_erase G (hσ k) x1 hx1k y hy
        exact reachIn_subset_of_no_edges_out G hpunc_σ
          (fun u hu w hw => hc_no u (Finset.mem_of_mem_erase hu) w hw) hx1
          (reachIn_mono G hQk_sub hr)
      have hp_sub_Qk : c.puncture G ⊆ Qk := by
        intro y hy
        have hr := c.reachIn_erase G (c.entrant_mem G) x1 hx1 y hy
        exact reachIn_subset_of_no_edges_out G hQk_sub hQk_no_out hx1k
          (reachIn_mono G hpunc_σ hr)
      have heq_p : c.puncture G = Qk := Finset.Subset.antisymm hp_sub_Qk hQk_sub_p
      let z := σ k
      have hz_site : z ∈ tf.FA.cycles[k].siteSet G := hσ k
      have hzAσ : z ∉ Aσ := tf.FA.notMem_placedSet_of_eq G hσ k
      have hzB : z ∉ B := by
        have hzu : z ∈ tf.FA.unionSites G := Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hz_site⟩
        exact Finset.disjoint_left.1
          (Disjoint.mono_left (tf.FA.unionSites_subset G)
            (Finset.disjoint_union_left.2 ⟨hopt.1.1.1, tf.entrants_A_not_B⟩)) hzu
      have hrz : r ≠ z := fun heq => by
        have hzu : z ∈ tf.FA.unionSites G := Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hz_site⟩
        exact (Finset.mem_union.1 (tf.FA.unionSites_subset G hzu)).elim
          (fun h => hrA (heq ▸ h)) (fun h => hrEA (heq ▸ h))
      rcases same_puncture_two_nbrs G htf c tf.FA.cycles[k] hz_site heq_p
        with ⟨x0, y0, hx0p, _, _, hnot_adj, hx_ent, hx_z⟩
      have hx0Aσ : x0 ∈ Aσ := hpunc_σ hx0p
      let S0 := insert r (insert z (Qk.erase x0))
      have hS0_bip : IsBip G S0 := by
        refine isBip_insert_two_same_nbr G (y0 := y0)
          (isBip_subset G (Finset.erase_subset x0 Qk) (tf.FA.cycles[k].isBip_erase G hz_site))
          (hent ▸ hnot_adj) ?_ ?_
        · intro u hu hru
          exact hx_ent u (heq_p ▸ hu) (hent.symm ▸ hru)
        · intro u hu hzu
          exact hx_z u (heq_p ▸ hu) hzu
      let S1 := S0 ∪ tf.FA.untouched G
      have hS0_disj_unt : Disjoint S0 (tf.FA.untouched G) := by
        rw [Finset.disjoint_left]
        intro u hu hunt
        have huA := (Finset.mem_sdiff.1 hunt).1
        have hu_nU := (Finset.mem_sdiff.1 hunt).2
        rcases Finset.mem_insert.1 hu with rfl | hu1
        · exact hrA huA
        · rcases Finset.mem_insert.1 hu1 with rfl | hu2
          · exact hu_nU (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hz_site⟩)
          · exact hu_nU (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _,
              Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu2)⟩)
      have hS1_bip : IsBip G S1 := by
        refine isBip_union_no_edges G hS0_disj_unt hS0_bip
          (isBip_subset G Finset.sdiff_subset hopt.1.1.2.1) ?_
        intro u hu w hw ha
        rcases Finset.mem_insert.1 hu with rfl | hu1
        · have hw_out : w ∈ Aσ \ c.puncture G := Finset.mem_sdiff.2
            ⟨Finset.mem_union_left _ hw, fun hwp => (Finset.mem_sdiff.1 hw).2
              (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _,
                Finset.mem_of_mem_erase (heq_p ▸ hwp)⟩)⟩
          exact hc_no u (hent ▸ c.entrant_mem G) w hw_out ha
        · rcases Finset.mem_insert.1 hu1 with rfl | hu2
          · exact tf.FA.sep_untouched _ (List.getElem_mem _) z hz_site w hw ha
          · exact tf.FA.sep_untouched _ (List.getElem_mem _) u
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu2)) w hw ha
      have hbuild : ∀ T : Finset (Fin tf.FA.cycles.length), k ∉ T →
          IsBip G (S1 ∪ T.biUnion (fun j => (tf.FA.cycles[j].siteSet G).erase (σ j))) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simpa using hS1_bip
        | @insert j T' hjT ih =>
          intro hk_not
          have hjk : j ≠ k := fun heq => hk_not (heq ▸ Finset.mem_insert_self j T')
          have hkT' : k ∉ T' := fun hm => hk_not (Finset.mem_insert_of_mem hm)
          let Qj := (tf.FA.cycles[j].siteSet G).erase (σ j)
          have hun : S1 ∪ (insert j T').biUnion (fun i => (tf.FA.cycles[i].siteSet G).erase (σ i)) =
              (S1 ∪ T'.biUnion (fun i => (tf.FA.cycles[i].siteSet G).erase (σ i))) ∪ Qj := by
            rw [Finset.biUnion_insert, ← Finset.union_assoc, Finset.union_right_comm]
          rw [hun]
          have hdisj_j : Disjoint
              (S1 ∪ T'.biUnion (fun i => (tf.FA.cycles[i].siteSet G).erase (σ i))) Qj := by
            rw [Finset.disjoint_left]
            intro u hu huj
            have hus := Finset.mem_of_mem_erase huj
            rcases Finset.mem_union.1 hu with hu1 | huT
            · rcases Finset.mem_union.1 hu1 with hu0 | hunt
              · rcases Finset.mem_insert.1 hu0 with rfl | hu0'
                · have hru : u ∈ tf.FA.unionSites G :=
                    Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hus⟩
                  exact (Finset.mem_union.1 (tf.FA.unionSites_subset G hru)).elim hrA hrEA
                · rcases Finset.mem_insert.1 hu0' with rfl | hu0''
                  · exact Finset.disjoint_left.1 (tf.FA.pairwise_disj k j hjk.symm) hz_site hus
                  · exact Finset.disjoint_left.1 (tf.FA.pairwise_disj k j hjk.symm)
                      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu0'')) hus
              · exact (Finset.mem_sdiff.1 hunt).2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hus⟩)
            · rcases Finset.mem_biUnion.1 huT with ⟨i, hiT', hui⟩
              have hij : i ≠ j := fun heq => hjT (heq ▸ hiT')
              exact Finset.disjoint_left.1 (tf.FA.pairwise_disj i j hij)
                (Finset.mem_of_mem_erase hui) hus
          rcases tf.FA.at_most_one_edge_between G hjk.symm with ⟨u0, v0, h0⟩
          refine isBip_union_at_most_one_edge G hdisj_j (ih hkT')
            (tf.FA.cycles[j].isBip_erase G (hσ j)) ⟨u0, v0, fun u hu w hw ha => ?_⟩
          have huz : u = z := by
            rcases Finset.mem_union.1 hu with hu1 | huT
            · rcases Finset.mem_union.1 hu1 with hu0 | hunt
              · rcases Finset.mem_insert.1 hu0 with rfl | hu0'
                · exfalso
                  have hw_out : w ∈ Aσ \ c.puncture G := Finset.mem_sdiff.2
                    ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hw⟩),
                      fun hwp => Finset.disjoint_left.1 (tf.FA.pairwise_disj k j hjk.symm)
                        (Finset.mem_of_mem_erase (heq_p ▸ hwp)) (Finset.mem_of_mem_erase hw)⟩
                  exact hc_no u (hent ▸ c.entrant_mem G) w hw_out ha
                · rcases Finset.mem_insert.1 hu0' with rfl | hu0''
                  · rfl
                  · exfalso
                    exact tf.FA.no_edges_between_covered G hcov hjk.symm
                      (Finset.mem_of_mem_erase hu0'') hw ha
              · exfalso
                exact tf.FA.sep_untouched _ (List.getElem_mem _) w
                  (Finset.mem_of_mem_erase hw) u hunt ha.symm
            · exfalso
              rcases Finset.mem_biUnion.1 huT with ⟨i, hiT', hui⟩
              have hij : i ≠ j := fun heq => hjT (heq ▸ hiT')
              exact tf.FA.no_edges_between_covered G hcov hij hui hw ha
          subst huz
          exact h0 z hz_site w (Finset.mem_of_mem_erase hw) ha
      have hnew_eq : S1 ∪ (Finset.univ.erase k).biUnion
          (fun j => (tf.FA.cycles[j].siteSet G).erase (σ j)) =
          insert r (insert z (Aσ.erase x0)) := by
        ext u
        simp only [S1, S0, Qk, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion,
          Finset.mem_erase, Finset.mem_univ, true_and, and_true, Aσ, CycleForest.placedSet,
          CycleForest.placedUnion]
        constructor
        · rintro (((rfl | rfl | ⟨hux, huk⟩) | hunt) | ⟨j, hjk, huj⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hux, Or.inr ⟨k, huk⟩⟩)
          · have hux : u ≠ x0 := fun heq =>
              (Finset.mem_sdiff.1 hunt).2 (Finset.mem_biUnion.2
                ⟨k, Finset.mem_univ _, Finset.mem_of_mem_erase (heq ▸ heq_p ▸ hx0p)⟩)
            exact Or.inr (Or.inr ⟨hux, Or.inl hunt⟩)
          · have hux : u ≠ x0 := fun heq =>
              Finset.disjoint_left.1 (tf.FA.pairwise_disj j k hjk)
                huj.2 (Finset.mem_of_mem_erase (heq ▸ heq_p ▸ hx0p))
            exact Or.inr (Or.inr ⟨hux, Or.inr ⟨j, huj⟩⟩)
        · rintro (rfl | rfl | ⟨hux, hunt | ⟨j, huj⟩⟩)
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr hunt)
          · by_cases hjk : j = k
            · subst hjk; exact Or.inl (Or.inl (Or.inr (Or.inr ⟨hux, huj⟩)))
            · exact Or.inr ⟨j, hjk, huj⟩
      have hnew_bip : IsBip G (insert r (insert z (Aσ.erase x0))) := by
        rw [← hnew_eq]; exact hbuild (Finset.univ.erase k) (Finset.notMem_erase k _)
      have hnew_disj : Disjoint (insert r (insert z (Aσ.erase x0))) B :=
        Finset.disjoint_insert_left.2 ⟨hrB, Finset.disjoint_insert_left.2 ⟨hzB,
          Disjoint.mono_left (Finset.erase_subset x0 Aσ) hopt_σ.1.1.1⟩⟩
      have hv_new : ValidPair G (insert r (insert z (Aσ.erase x0))) B :=
        ⟨hnew_disj, hnew_bip, hopt_σ.1.1.2.2⟩
      have hle := hopt_σ.1.2 _ _ hv_new
      have hz_not : z ∉ Aσ.erase x0 := fun hm => hzAσ (Finset.mem_of_mem_erase hm)
      have hr_not : r ∉ insert z (Aσ.erase x0) := fun hm =>
        (Finset.mem_insert.1 hm).elim hrz (fun hm' => hrAσ (Finset.mem_of_mem_erase hm'))
      rw [Finset.card_insert_of_notMem hr_not, Finset.card_insert_of_notMem hz_not,
        Finset.card_erase_of_mem hx0Aσ] at hle
      have hpos : 0 < Aσ.card := Finset.card_pos.2 ⟨x0, hx0Aσ⟩
      omega
  have hpunc_A : c.puncture G ⊆ A := hpunc_sub_unt.trans Finset.sdiff_subset
  have hdisj_sites : ∀ i : Fin tf.FA.cycles.length,
      Disjoint (c.siteSet G) (tf.FA.cycles[i].siteSet G) := by
    intro i
    rw [Finset.disjoint_left]
    intro u huc hui
    by_cases hur : u = c.entrant G
    · subst hur
      have huu : c.entrant G ∈ tf.FA.unionSites G :=
        Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hui⟩
      exact (Finset.mem_union.1 (tf.FA.unionSites_subset G huu)).elim
        (fun h => hrA (hent ▸ h)) (fun h => hrEA (hent ▸ h))
    · exact (Finset.mem_sdiff.1 (hpunc_sub_unt (Finset.mem_erase.2 ⟨hur, huc⟩))).2
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hui⟩)
  have hpunc_no : ∀ u ∈ c.puncture G, ∀ w ∈ A \ c.puncture G, ¬ G.Adj u w := by
    intro u hu w hw
    rcases Finset.mem_sdiff.1 hw with ⟨hwA, hwnp⟩
    by_cases hwu : w ∈ tf.FA.unionSites G
    · rcases Finset.mem_biUnion.1 hwu with ⟨j, _, hwj⟩
      exact fun ha => tf.FA.sep_untouched _ (List.getElem_mem _) w hwj u (hpunc_sub_unt hu) ha.symm
    · have hwAσ : w ∈ Aσ \ c.puncture G := Finset.mem_sdiff.2
        ⟨Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hwA, hwu⟩), hwnp⟩
      exact hc_no u (Finset.mem_of_mem_erase hu) w hwAσ
  have hsep : ∀ u ∈ c.siteSet G, ∀ w ∈ A \ (tf.FA.unionSites G ∪ c.siteSet G), ¬ G.Adj u w := by
    intro u hu w hw
    rcases Finset.mem_sdiff.1 hw with ⟨hwA, hwn⟩
    have hwAσ : w ∈ Aσ \ c.puncture G := Finset.mem_sdiff.2
      ⟨Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hwA, fun h => hwn (Finset.mem_union_left _ h)⟩),
        fun hcp => hwn (Finset.mem_union_right _ (Finset.mem_of_mem_erase hcp))⟩
    exact hc_no u hu w hwAσ
  have horder : ∃ u0 v0, ∀ (j : Fin tf.FA.cycles.length),
      ∀ u ∈ c.siteSet G, ∀ w ∈ tf.FA.cycles[j].siteSet G, G.Adj u w → u = u0 ∧ w = v0 := by
    refine ⟨r, v, fun j u hu w hw ha => ?_⟩
    have hur : u = r := by
      by_contra hne_u
      have hup : u ∈ c.puncture G := Finset.mem_erase.2 ⟨hent.symm ▸ hne_u, hu⟩
      exact tf.FA.sep_untouched _ (List.getElem_mem _) w hw u (hpunc_sub_unt hup) ha.symm
    subst hur
    have hw_not_E : w ∉ tf.FA.entrants G := fun hm => hno_EA w hm ha
    have hwp : w ∈ tf.FA.cycles[j].puncture G :=
      Finset.mem_erase.2
        ⟨fun heq => hw_not_E (heq ▸ Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩), hw⟩
    have hwA : w ∈ A := tf.FA.puncture_sub _ (List.getElem_mem _) hwp
    have hsub3 : insert v (nbrsIn G (c.puncture G) u) ⊆ nbrsIn G A u := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hxp
      · exact (mem_nbrsIn G).2 ⟨hvA, hrv⟩
      · rcases (mem_nbrsIn G).1 hxp with ⟨hxp', hux⟩
        exact (mem_nbrsIn G).2 ⟨hpunc_A hxp', hux⟩
    have hv_not_p : v ∉ nbrsIn G (c.puncture G) u := fun hm =>
      (Finset.mem_sdiff.1 (hpunc_sub_unt ((mem_nbrsIn G).1 hm).1)).2
        (Finset.mem_biUnion.2 ⟨i0, Finset.mem_univ _, hv⟩)
    have hcard_p : (nbrsIn G (c.puncture G) u).card = 2 := by
      change degIn G (c.puncture G) u = 2
      rw [← hent, RecCycle.puncture, degIn_erase_self]
      exact c.degIn_siteSet G (c.entrant_mem G)
    have heq3 : insert v (nbrsIn G (c.puncture G) u) = nbrsIn G A u := by
      refine Finset.eq_of_subset_of_card_le hsub3 ?_
      rw [Finset.card_insert_of_notMem hv_not_p, hcard_p]
      change degIn G A u ≤ 2 + 1; omega
    have hw_in : w ∈ insert v (nbrsIn G (c.puncture G) u) := by
      rw [heq3]; exact (mem_nbrsIn G).2 ⟨hwA, ha⟩
    have hw_not_p : w ∉ nbrsIn G (c.puncture G) u := fun hm =>
      (Finset.mem_sdiff.1 (hpunc_sub_unt ((mem_nbrsIn G).1 hm).1)).2
        (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hw⟩)
    exact ⟨rfl, (Finset.mem_insert.1 hw_in).resolve_right hw_not_p⟩
  let FA' := tf.FA.append G c (hent.symm ▸ hrA) hpunc_A hdisj_sites hpunc_no hsep horder
  have hE' : FA'.entrants G = insert r (tf.FA.entrants G) := by
    rw [CycleForest.entrants_append, hent]
  refine ⟨⟨FA', tf.FB, ?_, ?_, tf.entrants_B_not_A⟩, hE', rfl⟩
  · rw [hE']; exact Finset.disjoint_insert_left.2 ⟨hrEB, tf.disj_entrants⟩
  · rw [hE']; exact Finset.disjoint_insert_left.2 ⟨hrB, tf.entrants_A_not_B⟩

private lemma lemma3 [Fintype V] {A B : Finset V}
    (htf : G.CliqueFree 3) (hdeg6 : ∀ v : V, G.degree v ≤ 6) (hopt : Optimal G A B) :
    ∃ tf : TwoForests G A B,
      let U := (Finset.univ \ (A ∪ B)) \ (tf.FA.entrants G ∪ tf.FB.entrants G)
      (∀ r ∈ U, ∀ w ∈ tf.FA.unionSites G ∪ tf.FB.unionSites G, ¬ G.Adj r w) ∧
      (∀ r1 ∈ U, ∀ r2 ∈ U, ¬ G.Adj r1 r2) := by
  classical
  let holes := Finset.univ \ (A ∪ B)
  rcases phase1_build G htf hdeg6 hopt with ⟨tf0, htf0⟩
  have hmain : ∀ k, ∀ tf : TwoForests G A B,
      (∀ h ∈ holes, h ∉ tf.FA.entrants G ∪ tf.FB.entrants G →
        degIn G A h = 3 ∧ degIn G B h = 3 ∧ degIn G holes h = 0) →
      (holes \ (tf.FA.entrants G ∪ tf.FB.entrants G)).card = k →
      ∃ tf' : TwoForests G A B,
        let U := holes \ (tf'.FA.entrants G ∪ tf'.FB.entrants G)
        (∀ r ∈ U, ∀ w ∈ tf'.FA.unionSites G ∪ tf'.FB.unionSites G, ¬ G.Adj r w) ∧
        (∀ r1 ∈ U, ∀ r2 ∈ U, ¬ G.Adj r1 r2) := by
    intro k
    induction k with
    | zero =>
      intro tf _ hk
      rw [Finset.card_eq_zero] at hk
      refine ⟨tf, ?_, ?_⟩
      · intro r hr; rw [hk] at hr; exact (Finset.notMem_empty _ hr).elim
      · intro r1 hr1; rw [hk] at hr1; exact (Finset.notMem_empty _ hr1).elim
    | succ k ih =>
      intro tf hdeg3 hk
      let U := holes \ (tf.FA.entrants G ∪ tf.FB.entrants G)
      by_cases hex : ∃ r ∈ U, ∃ w ∈ tf.FA.unionSites G ∪ tf.FB.unionSites G, G.Adj r w
      · rcases hex with ⟨r, hrU, w, hwU, hrw⟩
        rcases Finset.mem_sdiff.1 hrU with ⟨hrH, hrE⟩
        rcases hdeg3 r hrH hrE with ⟨hdA, hdB, hdH⟩
        rcases Finset.mem_union.1 hwU with hwA | hwB
        · rcases Finset.mem_biUnion.1 hwA with ⟨i0, _, hwi0⟩
          rcases phase2_step_left G htf hopt tf hrH hrE hdA hdH i0 hwi0 hrw with ⟨tf', hE', hFB'⟩
          have hcard' : (holes \ (tf'.FA.entrants G ∪ tf'.FB.entrants G)).card = k := by
            have heq : holes \ (tf'.FA.entrants G ∪ tf'.FB.entrants G) = U.erase r := by
              rw [hE', hFB']; ext x; simp only [U, Finset.mem_sdiff, Finset.mem_union,
                Finset.mem_insert, Finset.mem_erase]; tauto
            rw [heq, Finset.card_erase_of_mem hrU, hk]; omega
          refine ih tf' (fun h hhH hhE' => hdeg3 h hhH (fun hm => hhE' ?_)) hcard'
          rw [hE', hFB']; rcases Finset.mem_union.1 hm with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h1)
          · exact Finset.mem_union_right _ h2
        · rcases Finset.mem_biUnion.1 hwB with ⟨i0, _, hwi0⟩
          have hrH' : r ∈ Finset.univ \ (B ∪ A) := by
            simpa [holes, Finset.union_comm] using hrH
          have hrE' : r ∉ tf.swap.FA.entrants G ∪ tf.swap.FB.entrants G := by
            simpa [TwoForests.swap, Finset.union_comm] using hrE
          have hdH' : degIn G (Finset.univ \ (B ∪ A)) r = 0 := by
            simpa [holes, Finset.union_comm] using hdH
          rcases phase2_step_left G htf (optimal_symm G hopt) tf.swap hrH' hrE' hdB hdH' i0 hwi0 hrw
            with ⟨tf1, hE', hFA'⟩
          let tf' := tf1.swap
          have hcard' : (holes \ (tf'.FA.entrants G ∪ tf'.FB.entrants G)).card = k := by
            have heq : holes \ (tf'.FA.entrants G ∪ tf'.FB.entrants G) = U.erase r := by
              have h1 : tf'.FA = tf.FA := hFA'
              have h2 : tf'.FB.entrants G = insert r (tf.FB.entrants G) := hE'
              rw [h1, h2]; ext x; simp only [U, Finset.mem_sdiff, Finset.mem_union,
                Finset.mem_insert, Finset.mem_erase]; tauto
            rw [heq, Finset.card_erase_of_mem hrU, hk]; omega
          refine ih tf' (fun h hhH hhE' => hdeg3 h hhH (fun hm => hhE' ?_)) hcard'
          have h1 : tf'.FA = tf.FA := hFA'
          have h2 : tf'.FB.entrants G = insert r (tf.FB.entrants G) := hE'
          rw [h1, h2]; rcases Finset.mem_union.1 hm with ha | hb
          · exact Finset.mem_union_left _ ha
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hb)
      · push Not at hex
        refine ⟨tf, hex, fun r1 hr1 r2 hr2 ha => ?_⟩
        rcases Finset.mem_sdiff.1 hr1 with ⟨hr1H, hr1E⟩
        rcases Finset.mem_sdiff.1 hr2 with ⟨hr2H, _⟩
        have hd0 := (hdeg3 r1 hr1H hr1E).2.2
        have hpos : 0 < degIn G holes r1 :=
          Finset.card_pos.2 ⟨r2, (mem_nbrsIn G).2 ⟨hr2H, ha⟩⟩
        omega
  exact hmain (holes \ (tf0.FA.entrants G ∪ tf0.FB.entrants G)).card tf0 htf0 rfl

/- ### Part 5: Third extremal choice and contact bounds (Lemma 4) -/

private lemma isBip_insert_union_no_edges {U P : Finset V} {s : V}
    (hdisj : Disjoint U P) (hsU : s ∉ U) (hsP : s ∉ P)
    (hU : IsBip G (insert s U)) (hP : IsBip G (insert s P))
    (hno : ∀ u ∈ U, ∀ v ∈ P, ¬ G.Adj u v) :
    IsBip G (insert s (U ∪ P)) := by
  rcases hU with ⟨cU, hcU⟩
  rcases hP with ⟨cP0, hcP0⟩
  let cP : V → Bool := fun v => if cP0 s = cU s then cP0 v else !(cP0 v)
  have hcP : ∀ u ∈ insert s P, ∀ v ∈ insert s P, G.Adj u v → cP u ≠ cP v := by
    intro u hu v hv ha
    have h0 := hcP0 u hu v hv ha
    dsimp only [cP]; split_ifs
    · exact h0
    · cases h1 : cP0 u <;> cases h2 : cP0 v <;> simp_all
  have hcs : cP s = cU s := by
    dsimp only [cP]; split_ifs with h
    · exact h
    · cases h1 : cP0 s <;> cases h2 : cU s <;> simp_all
  refine ⟨fun v => if v ∈ insert s U then cU v else cP v, fun u hu v hv ha => ?_⟩
  have hmem : ∀ x, x ∈ insert s (U ∪ P) → x ∈ insert s U ∨ x ∈ P := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hup
    · exact Or.inl (Finset.mem_insert_self _ _)
    · rcases Finset.mem_union.1 hup with hxU | hxP
      · exact Or.inl (Finset.mem_insert_of_mem hxU)
      · exact Or.inr hxP
  have hnot : ∀ x ∈ P, x ∉ insert s U := fun x hx hm =>
    (Finset.mem_insert.1 hm).elim (fun h => hsP (h ▸ hx))
      (fun h => Finset.disjoint_left.1 hdisj h hx)
  rcases hmem u hu with huU | huP <;> rcases hmem v hv with hvU | hvP
  · simp only [huU, hvU, ↓reduceIte]; exact hcU u huU v hvU ha
  · simp only [huU, hnot v hvP, ↓reduceIte]
    rcases Finset.mem_insert.1 huU with rfl | huU'
    · rw [← hcs]; exact hcP u (Finset.mem_insert_self _ _) v (Finset.mem_insert_of_mem hvP) ha
    · exact (hno u huU' v hvP ha).elim
  · simp only [hnot u huP, hvU, ↓reduceIte]
    rcases Finset.mem_insert.1 hvU with rfl | hvU'
    · rw [← hcs]; exact hcP u (Finset.mem_insert_of_mem huP) v (Finset.mem_insert_self _ _) ha
    · exact (hno v hvU' u huP ha.symm).elim
  · simp only [hnot u huP, hnot v hvP, ↓reduceIte]
    exact hcP u (Finset.mem_insert_of_mem huP) v (Finset.mem_insert_of_mem hvP) ha

private lemma TwoForests.disjoint_spans {A B : Finset V} (hAB : Disjoint A B)
    (tf : TwoForests G A B) :
    Disjoint (A ∪ tf.FA.entrants G) (B ∪ tf.FB.entrants G) :=
  Finset.disjoint_union_left.2
    ⟨Finset.disjoint_union_right.2 ⟨hAB, tf.entrants_B_not_A.symm⟩,
     Finset.disjoint_union_right.2 ⟨tf.entrants_A_not_B, tf.disj_entrants⟩⟩

private lemma TwoForests.disjoint_placedSets {A B : Finset V} (hAB : Disjoint A B)
    (tf : TwoForests G A B)
    (σA : Fin tf.FA.cycles.length → V) (σB : Fin tf.FB.cycles.length → V) :
    Disjoint (tf.FA.placedSet G σA) (tf.FB.placedSet G σB) :=
  Disjoint.mono (tf.FA.placedSet_subset_union_entrants G σA)
    (tf.FB.placedSet_subset_union_entrants G σB) (tf.disjoint_spans G hAB)

private lemma TwoForests.maxOrder_placedSets {A B : Finset V}
    (hmax : MaxOrder G A B) (tf : TwoForests G A B)
    {σA : Fin tf.FA.cycles.length → V} (hσA : ∀ i, σA i ∈ tf.FA.cycles[i].siteSet G)
    {σB : Fin tf.FB.cycles.length → V} (hσB : ∀ j, σB j ∈ tf.FB.cycles[j].siteSet G) :
    MaxOrder G (tf.FA.placedSet G σA) (tf.FB.placedSet G σB) := by
  have hv : ValidPair G (tf.FA.placedSet G σA) (tf.FB.placedSet G σB) :=
    ⟨tf.disjoint_placedSets G hmax.1.1 σA σB,
     tf.FA.isBip_placedSet G hmax.1.2.1 hσA,
     tf.FB.isBip_placedSet G hmax.1.2.2 hσB⟩
  refine ⟨hv, fun A' B' h' => ?_⟩
  rw [tf.FA.card_placedSet G hσA, tf.FB.card_placedSet G hσB]
  exact hmax.2 A' B' h'

private lemma CycleForest.highVerts_subset_untouched {S : Finset V} (F : CycleForest G S)
    {x : V} (hx : x ∈ highVerts G S) :
    x ∈ F.untouched G ∧ ∀ y ∈ nbrsIn G S x, y ∈ F.untouched G := by
  rcases Finset.mem_filter.1 hx with ⟨hxS, hdeg3⟩
  have hx_unt : x ∈ F.untouched G := by
    refine Finset.mem_sdiff.2 ⟨hxS, fun hxu => ?_⟩
    rcases Finset.mem_biUnion.1 hxu with ⟨i, _, hxi⟩
    have hxp : x ∈ F.cycles[i].puncture G :=
      Finset.mem_erase.2 ⟨fun heq => F.entrants_not_mem _ (List.getElem_mem _) (heq ▸ hxS), hxi⟩
    have hsub : nbrsIn G S x ⊆ nbrsIn G (F.cycles[i].siteSet G) x := by
      intro y hy
      rcases (mem_nbrsIn G).1 hy with ⟨hyS, hxy⟩
      have hyp : y ∈ F.cycles[i].puncture G := by
        by_contra hnp
        exact F.puncture_no_edges_other _ (List.getElem_mem _) x hxp y
          (Finset.mem_sdiff.2 ⟨hyS, hnp⟩) hxy
      exact (mem_nbrsIn G).2 ⟨Finset.mem_of_mem_erase hyp, hxy⟩
    have hle : degIn G S x ≤ degIn G (F.cycles[i].siteSet G) x := Finset.card_le_card hsub
    rw [F.cycles[i].degIn_siteSet G hxi] at hle
    omega
  refine ⟨hx_unt, fun y hy => ?_⟩
  rcases (mem_nbrsIn G).1 hy with ⟨hyS, hxy⟩
  refine Finset.mem_sdiff.2 ⟨hyS, fun hyu => ?_⟩
  rcases Finset.mem_biUnion.1 hyu with ⟨i, _, hyi⟩
  exact F.sep_untouched _ (List.getElem_mem _) y hyi x hx_unt hxy.symm

private lemma CycleForest.highVerts_subset_of_untouched_sub {S S' : Finset V} (F : CycleForest G S)
    (hsub : F.untouched G ⊆ S') : highVerts G S ⊆ highVerts G S' := by
  intro x hx
  rcases F.highVerts_subset_untouched G hx with ⟨hx_unt, hnbr_unt⟩
  refine Finset.mem_filter.2 ⟨hsub hx_unt, ?_⟩
  have hge := (Finset.mem_filter.1 hx).2
  have hnb : nbrsIn G S x ⊆ nbrsIn G S' x := fun y hy =>
    (mem_nbrsIn G).2 ⟨hsub (hnbr_unt y hy), ((mem_nbrsIn G).1 hy).2⟩
  exact le_trans hge (Finset.card_le_card hnb)

private lemma lemma4_part1 [Fintype V] {A B : Finset V}
    (hdeg6 : ∀ v : V, G.degree v ≤ 6) (hmax : MaxOrder G A B) (tf : TwoForests G A B)
    (i0 : Fin tf.FA.cycles.length) {s : V} (hs : s ∈ tf.FA.cycles[i0].siteSet G) :
    (Finset.univ.filter (fun j : Fin tf.FB.cycles.length =>
      (nbrsIn G (tf.FB.cycles[j].siteSet G) s).Nonempty)).card ≤ 2 := by
  let M : Finset (Fin tf.FB.cycles.length) :=
    Finset.univ.filter (fun j => (nbrsIn G (tf.FB.cycles[j].siteSet G) s).Nonempty)
  let σA : Fin tf.FA.cycles.length → V := fun i =>
    if i = i0 then s else tf.FA.cycles[i].entrant G
  have hσA : ∀ i, σA i ∈ tf.FA.cycles[i].siteSet G := by
    intro i; dsimp only [σA]; split_ifs with h
    · subst h; exact hs
    · exact tf.FA.cycles[i].entrant_mem G
  let σB : Fin tf.FB.cycles.length → V := fun j =>
    if h : (nbrsIn G (tf.FB.cycles[j].siteSet G) s).Nonempty then h.choose
    else tf.FB.cycles[j].entrant G
  have hσB : ∀ j, σB j ∈ tf.FB.cycles[j].siteSet G := by
    intro j; dsimp only [σB]; split_ifs with h
    · exact ((mem_nbrsIn G).1 h.choose_spec).1
    · exact tf.FB.cycles[j].entrant_mem G
  let A' := tf.FA.placedSet G σA
  let B' := tf.FB.placedSet G σB
  have hmax' : MaxOrder G A' B' := tf.maxOrder_placedSets G hmax hσA hσB
  have hsA' : s ∉ A' := by
    have heq : σA i0 = s := by simp [σA]
    rw [← heq]; exact tf.FA.notMem_placedSet_of_eq G hσA i0
  have hsB' : s ∉ B' := by
    have hsu : s ∈ tf.FA.unionSites G := Finset.mem_biUnion.2 ⟨i0, Finset.mem_univ _, hs⟩
    exact Finset.disjoint_left.1
      (Disjoint.mono (tf.FA.unionSites_subset G) (tf.FB.placedSet_subset_union_entrants G σB)
        (tf.disjoint_spans G hmax.1.1)) hsu
  have hgeA : 2 ≤ degIn G A' s := hole_deg_ge_two_left G hmax' hsA' hsB'
  have hgeB : 2 ≤ degIn G B' s := hole_deg_ge_two_right G hmax' hsA' hsB'
  let O := M.image σB
  have hσB_inj : Function.Injective σB := by
    intro j1 j2 heq
    by_contra hne
    exact Finset.disjoint_left.1 (tf.FB.pairwise_disj j1 j2 hne) (hσB j1) (heq ▸ hσB j2)
  have hO_card : O.card = M.card := Finset.card_image_of_injective M hσB_inj
  have hO_adj : ∀ x ∈ O, G.Adj s x := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨j, hjM, rfl⟩
    have hex : (nbrsIn G (tf.FB.cycles[j].siteSet G) s).Nonempty := (Finset.mem_filter.1 hjM).2
    dsimp only [σB]; rw [dif_pos hex]
    exact ((mem_nbrsIn G).1 hex.choose_spec).2
  have hdegO : degIn G O s = M.card := by
    rw [← hO_card]; unfold degIn; congr 1
    ext x; simp only [mem_nbrsIn]; exact ⟨fun h => h.1, fun h => ⟨h, hO_adj x h⟩⟩
  have hO_disj_A' : Disjoint O A' := by
    rw [Finset.disjoint_left]
    intro x hxO hxA'
    rcases Finset.mem_image.1 hxO with ⟨j, _, rfl⟩
    have hxu : σB j ∈ tf.FB.unionSites G := Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hσB j⟩
    exact Finset.disjoint_left.1
      (Disjoint.mono (tf.FA.placedSet_subset_union_entrants G σA) (tf.FB.unionSites_subset G)
        (tf.disjoint_spans G hmax.1.1)) hxA' hxu
  have hO_disj_B' : Disjoint O B' := by
    rw [Finset.disjoint_left]
    intro x hxO hxB'
    rcases Finset.mem_image.1 hxO with ⟨j, _, rfl⟩
    exact tf.FB.notMem_placedSet_of_eq G hσB j hxB'
  have hsum : degIn G A' s + degIn G B' s + degIn G O s ≤ G.degree s := by
    rw [← degIn_union_disjoint G hmax'.1.1 s,
      ← degIn_union_disjoint G (Finset.disjoint_union_left.2 ⟨hO_disj_A'.symm, hO_disj_B'.symm⟩) s]
    have hsub : nbrsIn G ((A' ∪ B') ∪ O) s ⊆ G.neighborFinset s := fun x hx =>
      (SimpleGraph.mem_neighborFinset G s x).2 ((mem_nbrsIn G).1 hx).2
    exact Finset.card_le_card hsub
  have hle6 := hdeg6 s
  change M.card ≤ 2
  omega

private lemma lemma4_part2 [Fintype V] {A B : Finset V}
    (htf : G.CliqueFree 3) (hdeg6 : ∀ v : V, G.degree v ≤ 6)
    (hso : SuperOptimal G A B) (tf : TwoForests G A B)
    (i0 : Fin tf.FA.cycles.length) {s : V} (hs : s ∈ tf.FA.cycles[i0].siteSet G)
    {jC jD : Fin tf.FB.cycles.length} (hCD : jC ≠ jD)
    {a b d : V}
    (ha : a ∈ tf.FB.cycles[jC].siteSet G) (hb : b ∈ tf.FB.cycles[jC].siteSet G)
    (hab : a ≠ b) (hsa : G.Adj s a) (hsb : G.Adj s b)
    (hd : d ∈ tf.FB.cycles[jD].siteSet G) (hsd : G.Adj s d) : False := by
  have had : a ≠ d := fun h => Finset.disjoint_left.1 (tf.FB.pairwise_disj jC jD hCD) ha (h ▸ hd)
  have hbd : b ≠ d := fun h => Finset.disjoint_left.1 (tf.FB.pairwise_disj jC jD hCD) hb (h ▸ hd)
  have hdisj_spans := tf.disjoint_spans G hso.1.1.1.1
  have hsuA : s ∈ tf.FA.unionSites G := Finset.mem_biUnion.2 ⟨i0, Finset.mem_univ _, hs⟩
  -- Step 1: Existence of a 4th contact w on tf.FB.unionSites G
  have hex_w : ∃ w ∈ tf.FB.unionSites G, w ≠ a ∧ w ≠ b ∧ w ≠ d ∧ G.Adj s w := by
    by_contra hno_w
    push Not at hno_w
    let σA : Fin tf.FA.cycles.length → V := fun i =>
      if i = i0 then s else tf.FA.cycles[i].entrant G
    have hσA : ∀ i, σA i ∈ tf.FA.cycles[i].siteSet G := by
      intro i; dsimp only [σA]; split_ifs with h
      · subst h; exact hs
      · exact tf.FA.cycles[i].entrant_mem G
    let σB : Fin tf.FB.cycles.length → V := fun j =>
      if j = jC then a else if j = jD then d else tf.FB.cycles[j].entrant G
    have hσB : ∀ j, σB j ∈ tf.FB.cycles[j].siteSet G := by
      intro j; dsimp only [σB]; split_ifs with h1 h2
      · subst h1; exact ha
      · subst h2; exact hd
      · exact tf.FB.cycles[j].entrant_mem G
    let A1 := tf.FA.placedSet G σA
    let B1 := tf.FB.placedSet G σB
    have hmax1 : MaxOrder G A1 B1 := tf.maxOrder_placedSets G hso.1.1 hσA hσB
    have hsA1 : s ∉ A1 := by
      have heq : σA i0 = s := by simp [σA]
      rw [← heq]; exact tf.FA.notMem_placedSet_of_eq G hσA i0
    have hsB1 : s ∉ B1 := Finset.disjoint_left.1
      (Disjoint.mono (tf.FA.unionSites_subset G) (tf.FB.placedSet_subset_union_entrants G σB)
        hdisj_spans) hsuA
    have haB1 : a ∉ B1 := by
      have heq : σB jC = a := by simp [σB]
      rw [← heq]; exact tf.FB.notMem_placedSet_of_eq G hσB jC
    have hdB1 : d ∉ B1 := by
      have heq : σB jD = d := by simp [σB, hCD.symm]
      rw [← heq]; exact tf.FB.notMem_placedSet_of_eq G hσB jD
    have hb_pl : b ∈ tf.FB.placedUnion G σB :=
      Finset.mem_biUnion.2 ⟨jC, Finset.mem_univ _,
        Finset.mem_erase.2 ⟨by simp [σB, hab.symm], hb⟩⟩
    have hgeA1 : 2 ≤ degIn G A1 s := hole_deg_ge_two_left G hmax1 hsA1 hsB1
    have hdeg_pl : degIn G (tf.FB.placedUnion G σB) s ≤ 1 := by
      have hsub : nbrsIn G (tf.FB.placedUnion G σB) s ⊆ {b} := by
        intro x hx
        rcases (mem_nbrsIn G).1 hx with ⟨hxpl, hsx⟩
        have hxu : x ∈ tf.FB.unionSites G := tf.FB.placedUnion_subset_unionSites G σB hxpl
        have hxB1 : x ∈ B1 := Finset.mem_union_right _ hxpl
        have hxa : x ≠ a := fun h => haB1 (h ▸ hxB1)
        have hxd : x ≠ d := fun h => hdB1 (h ▸ hxB1)
        rw [Finset.mem_singleton]
        by_contra hxb
        exact hno_w x hxu hxa hxb hxd hsx
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hdeg_unt : degIn G (tf.FB.untouched G) s ≤ 1 := by
      have hdisj_ad_A1 : Disjoint ({a, d} : Finset V) A1 := by
        rw [Finset.disjoint_left]
        intro x hx hxA1
        have hxu : x ∈ tf.FB.unionSites G := by
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact Finset.mem_biUnion.2 ⟨jC, Finset.mem_univ _, ha⟩
          · rw [Finset.mem_singleton.1 hx']
            exact Finset.mem_biUnion.2 ⟨jD, Finset.mem_univ _, hd⟩
        exact Finset.disjoint_left.1
          (Disjoint.mono (tf.FA.placedSet_subset_union_entrants G σA) (tf.FB.unionSites_subset G)
            hdisj_spans) hxA1 hxu
      have hdisj_ad_B1 : Disjoint ({a, d} : Finset V) B1 := by
        rw [Finset.disjoint_left]
        intro x hx hxB1
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact haB1 hxB1
        · rw [Finset.mem_singleton.1 hx'] at hxB1; exact hdB1 hxB1
      have hsum : degIn G A1 s + degIn G B1 s + degIn G ({a, d} : Finset V) s ≤ G.degree s := by
        rw [← degIn_union_disjoint G hmax1.1.1 s,
          ← degIn_union_disjoint G
            (Finset.disjoint_union_left.2 ⟨hdisj_ad_A1.symm, hdisj_ad_B1.symm⟩) s]
        exact Finset.card_le_card (fun x hx =>
          (SimpleGraph.mem_neighborFinset G s x).2 ((mem_nbrsIn G).1 hx).2)
      have hdeg_ad : degIn G ({a, d} : Finset V) s = 2 := by
        have heq : nbrsIn G ({a, d} : Finset V) s = {a, d} := by
          ext x; simp only [mem_nbrsIn, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h.elim (fun e => e ▸ hsa) (fun e => e ▸ hsd)⟩⟩
        unfold degIn; rw [heq, Finset.card_pair had]
      have hB1_split : degIn G B1 s =
          degIn G (tf.FB.untouched G) s + degIn G (tf.FB.placedUnion G σB) s :=
        degIn_union_disjoint G (Disjoint.mono_right
          (tf.FB.placedUnion_subset_unionSites G σB) (tf.FB.disjoint_untouched_unionSites G)) s
      have hb_deg : 1 ≤ degIn G (tf.FB.placedUnion G σB) s :=
        Finset.card_pos.2 ⟨b, (mem_nbrsIn G).2 ⟨hb_pl, hsb⟩⟩
      have hle6 := hdeg6 s
      omega
    have hs_nunt : s ∉ tf.FB.untouched G := fun h => hsB1 (Finset.mem_union_left _ h)
    have hs_npl : s ∉ tf.FB.placedUnion G σB := fun h => hsB1 (Finset.mem_union_right _ h)
    have hB1_ins_bip : IsBip G (insert s B1) := by
      refine isBip_insert_union_no_edges G
        (Disjoint.mono_right (tf.FB.placedUnion_subset_unionSites G σB)
          (tf.FB.disjoint_untouched_unionSites G))
        hs_nunt hs_npl
        (isBip_insert_of_deg_le_one G (isBip_subset G Finset.sdiff_subset hso.1.1.1.2.2) hdeg_unt)
        (isBip_insert_of_deg_le_one G (tf.FB.isBip_placedUnion G hσB) hdeg_pl) ?_
      intro u hu v hv ha'
      rcases Finset.mem_biUnion.1 hv with ⟨j, _, hvj⟩
      exact tf.FB.sep_untouched _ (List.getElem_mem _) v (Finset.mem_of_mem_erase hvj) u hu ha'.symm
    have hv1 : ValidPair G A1 (insert s B1) :=
      ⟨Finset.disjoint_insert_right.2 ⟨hsA1, hmax1.1.1⟩, hmax1.1.2.1, hB1_ins_bip⟩
    have hle := hmax1.2 _ _ hv1
    rw [Finset.card_insert_of_notMem hsB1] at hle
    omega
  rcases hex_w with ⟨w, hwu, hwa, hwb, hwd, hsw⟩
  rcases Finset.mem_biUnion.1 hwu with ⟨jW, _, hwjW⟩
  -- Step 2: Pin down jW ∈ {jC, jD} and exhaust all 6 neighbors of s
  have hjW_cases : jW = jC ∨ jW = jD := by
    let M : Finset (Fin tf.FB.cycles.length) :=
      Finset.univ.filter (fun j => (nbrsIn G (tf.FB.cycles[j].siteSet G) s).Nonempty)
    have hM2 : M.card ≤ 2 := lemma4_part1 G hdeg6 hso.1.1 tf i0 hs
    have hjC_M : jC ∈ M := Finset.mem_filter.2 ⟨Finset.mem_univ _, a, (mem_nbrsIn G).2 ⟨ha, hsa⟩⟩
    have hjD_M : jD ∈ M := Finset.mem_filter.2 ⟨Finset.mem_univ _, d, (mem_nbrsIn G).2 ⟨hd, hsd⟩⟩
    have hjW_M : jW ∈ M := Finset.mem_filter.2 ⟨Finset.mem_univ _, w, (mem_nbrsIn G).2 ⟨hwjW, hsw⟩⟩
    by_contra hneither
    push Not at hneither
    have hsub : ({jC, jD, jW} : Finset _) ⊆ M := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl; exact hjC_M; exact hjD_M; exact hjW_M
    have hcard3 : ({jC, jD, jW} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hneither.2.symm]
      simp [hCD, hneither.1.symm]
    have := Finset.card_le_card hsub
    omega
  -- Exhaust s's 6 neighbors: 2 in cycle i0 and {a, b, d, w}
  have hs_nbrs_Bspan : ∀ x ∈ B ∪ tf.FB.entrants G, G.Adj s x →
      x = a ∨ x = b ∨ x = d ∨ x = w := by
    intro x hx hsx
    by_contra hnone
    push Not at hnone
    let S4 : Finset V := {a, b, d, w}
    have hS4_sub_B : S4 ⊆ B ∪ tf.FB.entrants G := by
      intro y hy
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hy
      refine tf.FB.unionSites_subset G ?_
      rcases hy with rfl | rfl | rfl | rfl
      · exact Finset.mem_biUnion.2 ⟨jC, Finset.mem_univ _, ha⟩
      · exact Finset.mem_biUnion.2 ⟨jC, Finset.mem_univ _, hb⟩
      · exact Finset.mem_biUnion.2 ⟨jD, Finset.mem_univ _, hd⟩
      · exact hwu
    have hS4_card : S4.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hwd.symm]
      · simp [hbd, hwb.symm]
      · simp [hab, had, hwa.symm]
    have hx_not_S4 : x ∉ S4 := by simp [S4, hnone]
    let S5 := insert x S4
    have hS5_card : S5.card = 5 := by rw [Finset.card_insert_of_notMem hx_not_S4, hS4_card]
    have hS5_sub_B : S5 ⊆ B ∪ tf.FB.entrants G := Finset.insert_subset_iff.2 ⟨hx, hS4_sub_B⟩
    have hS5_adj : ∀ y ∈ S5, G.Adj s y := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy4
      · exact hsx
      · simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hy4
        rcases hy4 with rfl | rfl | rfl | rfl; exact hsa; exact hsb; exact hsd; exact hsw
    have hdisj_i0 : Disjoint (nbrsIn G (tf.FA.cycles[i0].siteSet G) s) S5 := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hyA : y ∈ A ∪ tf.FA.entrants G := tf.FA.unionSites_subset G
        (Finset.mem_biUnion.2 ⟨i0, Finset.mem_univ _, ((mem_nbrsIn G).1 hy1).1⟩)
      exact Finset.disjoint_left.1 hdisj_spans hyA (hS5_sub_B hy2)
    have hsub_G : nbrsIn G (tf.FA.cycles[i0].siteSet G) s ∪ S5 ⊆ G.neighborFinset s := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_union.1 hy with h1 | h2
      · exact ((mem_nbrsIn G).1 h1).2
      · exact hS5_adj y h2
    have hcard_le := Finset.card_le_card hsub_G
    rw [Finset.card_union_of_disjoint hdisj_i0, hS5_card] at hcard_le
    have h2 : (nbrsIn G (tf.FA.cycles[i0].siteSet G) s).card = 2 :=
      tf.FA.cycles[i0].degIn_siteSet G hs
    have hle6 : (G.neighborFinset s).card ≤ 6 := hdeg6 s
    omega
  -- Step 3: Build improved optimal pair (A', B') with more high vertices
  rcases tf.FA.exists_covered_placement G i0 hs with ⟨σA, hσA, hσA0, hcovA⟩
  rcases tf.FB.exists_two_root_placement G hCD ha hd with ⟨σB, hσB, hσBC, hσBD, huncB⟩
  let A' := tf.FA.placedSet G σA
  let B0 := tf.FB.placedSet G σB
  let B' := insert s (B0.erase b)
  have hsA' : s ∉ A' := hσA0 ▸ tf.FA.notMem_placedSet_of_eq G hσA i0
  have hsB0 : s ∉ B0 := Finset.disjoint_left.1
    (Disjoint.mono (tf.FA.unionSites_subset G) (tf.FB.placedSet_subset_union_entrants G σB)
      hdisj_spans) hsuA
  have haB0 : a ∉ B0 := hσBC ▸ tf.FB.notMem_placedSet_of_eq G hσB jC
  have hdB0 : d ∉ B0 := hσBD ▸ tf.FB.notMem_placedSet_of_eq G hσB jD
  have hbB0 : b ∈ B0 := Finset.mem_union_right _ (Finset.mem_biUnion.2
    ⟨jC, Finset.mem_univ _, Finset.mem_erase.2 ⟨hσBC.symm ▸ hab.symm, hb⟩⟩)
  have hwB0 : w ∈ B0 := by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨jW, Finset.mem_univ _,
      Finset.mem_erase.2 ⟨?_, hwjW⟩⟩)
    rcases hjW_cases with rfl | rfl
    · rw [hσBC]; exact hwa
    · rw [hσBD]; exact hwd
  have hw_in_eb : w ∈ B0.erase b := Finset.mem_erase.2 ⟨hwb, hwB0⟩
  have hnbr_s_B0eb : nbrsIn G (B0.erase b) s = {w} := by
    ext x; simp only [mem_nbrsIn, Finset.mem_singleton]
    constructor
    · rintro ⟨hxeb, hsx⟩
      have hxB0 := Finset.mem_of_mem_erase hxeb
      have hxb := (Finset.mem_erase.1 hxeb).1
      rcases hs_nbrs_Bspan x (tf.FB.placedSet_subset_union_entrants G σB hxB0) hsx with
        rfl | rfl | rfl | rfl
      · exact (haB0 hxB0).elim
      · exact (hxb rfl).elim
      · exact (hdB0 hxB0).elim
      · rfl
    · rintro rfl; exact ⟨hw_in_eb, hsw⟩
  have hdeg_s_eb : degIn G (B0.erase b) s = 1 := by
    unfold degIn; rw [hnbr_s_B0eb, Finset.card_singleton]
  have hB'_bip : IsBip G B' :=
    isBip_insert_of_deg_le_one G
      (isBip_subset G (Finset.erase_subset b B0) (tf.FB.isBip_placedSet G hso.1.1.1.2.2 hσB))
      (by omega)
  have hA'_disj_B' : Disjoint A' B' :=
    Finset.disjoint_insert_right.2 ⟨hsA',
      Disjoint.mono_right (Finset.erase_subset b B0) (tf.disjoint_placedSets G hso.1.1.1.1 σA σB)⟩
  have hB'_card : B'.card = B.card := by
    have hs_neb : s ∉ B0.erase b := fun h => hsB0 (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hs_neb, Finset.card_erase_of_mem hbB0,
      tf.FB.card_placedSet G hσB]
    have hpos : 0 < B.card := by
      rw [← tf.FB.card_placedSet G hσB]; exact Finset.card_pos.2 ⟨b, hbB0⟩
    omega
  have hmax' : MaxOrder G A' B' := by
    refine ⟨⟨hA'_disj_B', tf.FA.isBip_placedSet G hso.1.1.1.2.1 hσA, hB'_bip⟩, fun X Y hv => ?_⟩
    rw [tf.FA.card_placedSet G hσA, hB'_card]
    exact hso.1.1.2 X Y hv
  have hdeg_b_B0 : 2 ≤ degIn G B0 b := by
    have hsub : nbrsIn G (tf.FB.cycles[jC].siteSet G) b ⊆ nbrsIn G B0 b := by
      intro x hx
      rcases (mem_nbrsIn G).1 hx with ⟨hxC, hbx⟩
      have hxa : x ≠ a := fun h => cliqueFree_three_not_adj G htf hsb hsa (h ▸ hbx)
      refine (mem_nbrsIn G).2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨jC, Finset.mem_univ _, Finset.mem_erase.2 ⟨hσBC.symm ▸ hxa, hxC⟩⟩), hbx⟩
    have hle := Finset.card_le_card hsub
    have h2 : (nbrsIn G (tf.FB.cycles[jC].siteSet G) b).card = 2 :=
      tf.FB.cycles[jC].degIn_siteSet G hb
    exact h2 ▸ hle
  have hte_A' : twoEdges G A' = twoEdges G A := by
    rw [tf.FA.twoEdges_placedSet G hσA, hcovA, Finset.card_empty, mul_zero, add_zero]
  have hte_B' : twoEdges G B' ≤ twoEdges G B := by
    have hs_neb : s ∉ B0.erase b := fun h => hsB0 (Finset.mem_of_mem_erase h)
    have h1 : twoEdges G B' = twoEdges G (B0.erase b) + 2 * degIn G (B0.erase b) s :=
      twoEdges_insert G hs_neb
    have h2 := twoEdges_erase G hbB0
    have h3 : twoEdges G B0 = twoEdges G B + 2 * (tf.FB.uncoveredBridges G σB).card :=
      tf.FB.twoEdges_placedSet G hσB
    omega
  have hopt' : Optimal G A' B' :=
    ⟨hmax', fun X Y hm => by
      have := hso.1.2 X Y hm; omega⟩
  have hhighA : highVerts G A ⊆ highVerts G A' :=
    tf.FA.highVerts_subset_of_untouched_sub G Finset.subset_union_left
  have hhighB : highVerts G B ⊆ highVerts G B' := by
    refine tf.FB.highVerts_subset_of_untouched_sub G (fun x hx => ?_)
    have hxb : x ≠ b := fun h =>
      (Finset.mem_sdiff.1 hx).2 (h ▸ Finset.mem_biUnion.2 ⟨jC, Finset.mem_univ _, hb⟩)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxb, Finset.mem_union_left _ hx⟩)
  have hw_not_highB : w ∉ highVerts G B := fun h =>
    (Finset.mem_sdiff.1 (tf.FB.highVerts_subset_untouched G h).1).2 hwu
  have hw_highB' : w ∈ highVerts G B' := by
    refine Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hw_in_eb, ?_⟩
    have hsub : insert s (nbrsIn G (tf.FB.cycles[jW].siteSet G) w) ⊆ nbrsIn G B' w := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hxw
      · exact (mem_nbrsIn G).2 ⟨Finset.mem_insert_self _ _, hsw.symm⟩
      · rcases (mem_nbrsIn G).1 hxw with ⟨hxW, hwx⟩
        have hxb : x ≠ b := fun h => cliqueFree_three_not_adj G htf hsw hsb (h ▸ hwx)
        have hxσ : x ≠ σB jW := by
          rcases hjW_cases with rfl | rfl
          · rw [hσBC]; exact fun h => cliqueFree_three_not_adj G htf hsw hsa (h ▸ hwx)
          · rw [hσBD]; exact fun h => cliqueFree_three_not_adj G htf hsw hsd (h ▸ hwx)
        have hxB0 : x ∈ B0 := Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨jW, Finset.mem_univ _, Finset.mem_erase.2 ⟨hxσ, hxW⟩⟩)
        exact (mem_nbrsIn G).2 ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxb, hxB0⟩), hwx⟩
    have hs_not_W : s ∉ nbrsIn G (tf.FB.cycles[jW].siteSet G) w := fun hm =>
      Finset.disjoint_left.1 hdisj_spans (tf.FA.unionSites_subset G hsuA)
        (tf.FB.unionSites_subset G (Finset.mem_biUnion.2
          ⟨jW, Finset.mem_univ _, ((mem_nbrsIn G).1 hm).1⟩))
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hs_not_W] at hcard_le
    have h2 : (nbrsIn G (tf.FB.cycles[jW].siteSet G) w).card = 2 :=
      tf.FB.cycles[jW].degIn_siteSet G hwjW
    change 3 ≤ (nbrsIn G B' w).card
    omega
  have hlt_B : (highVerts G B).card < (highVerts G B').card := by
    have hsub : insert w (highVerts G B) ⊆ highVerts G B' :=
      Finset.insert_subset_iff.2 ⟨hw_highB', hhighB⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hw_not_highB] at hle
    omega
  have hle_A : (highVerts G A).card ≤ (highVerts G A').card := Finset.card_le_card hhighA
  have hso_le := hso.2 A' B' hopt'
  omega

end FiniteGraph

/- ### Part 6a: Degree-two Haxell Independent Transversal (Lemma 5) -/

section IndepTransversal

private lemma exists_indep_transversal_deg_le_two
    {W ι : Type*} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (P : ι → Finset W)
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hcard4 : ∀ i, (P i).card = 4)
    (hdeg2 : ∀ v : W, H.degree v ≤ 2) :
    ∀ S : Finset ι, ∃ R : Finset W,
      (∀ u ∈ R, ∀ v ∈ R, ¬ H.Adj u v) ∧
      (∀ i ∈ S, (R ∩ P i).card = 1) ∧
      R ⊆ S.biUnion P := by
  classical
  intro S
  induction hcard : S.card generalizing S with
  | zero =>
    have hSe : S = ∅ := Finset.card_eq_zero.1 hcard
    subst hSe
    exact ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim, Finset.empty_subset _⟩
  | succ k ih =>
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    rcases hSne with ⟨uPart, huPart⟩
    let S' := S.erase uPart
    have hS'card : S'.card = k := by rw [Finset.card_erase_of_mem huPart, hcard]; omega
    rcases ih S' hS'card with ⟨R0, hR0_ind, hR0_trans, hR0_sub⟩
    by_contra hno
    let IsTrans : Finset W → Prop := fun R =>
      (∀ u ∈ R, ∀ v ∈ R, ¬ H.Adj u v) ∧
      (∀ i ∈ S', (R ∩ P i).card = 1) ∧
      R ⊆ S'.biUnion P
    have htrans_card : ∀ R, IsTrans R → R.card = S'.card := by
      intro R hR
      have heq : R = S'.biUnion (fun i => R ∩ P i) := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · intro hv
          rcases Finset.mem_biUnion.1 (hR.2.2 hv) with ⟨i, hi, hvi⟩
          exact ⟨i, hi, hv, hvi⟩
        · rintro ⟨_, _, hv, _⟩; exact hv
      conv_lhs => rw [heq]
      rw [Finset.card_biUnion]
      · rw [Finset.sum_congr rfl (fun i hi => hR.2.1 i hi), Finset.sum_const, smul_eq_mul, mul_one]
      · intro i _ j _ hij
        exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj hij)
    let StageInv : ℕ → Prop := fun n =>
      ∃ (xs : Fin n → W) (Ys : Fin n → Finset W),
        (∃ R, IsTrans R ∧ ∀ j : Fin n, H.neighborFinset (xs j) ∩ R = Ys j) ∧
        (∀ j : Fin n, (Ys j).Nonempty) ∧
        (∀ j1 j2 : Fin n, j1 ≠ j2 → Disjoint (Ys j1) (Ys j2)) ∧
        (∀ j : Fin n, ∀ R, IsTrans R →
          (∀ l : Fin n, l.1 < j.1 → H.neighborFinset (xs l) ∩ R = Ys l) →
          (Ys j).card ≤ (H.neighborFinset (xs j) ∩ R).card)
    have hstage : ∀ n, StageInv n := by
      intro n
      induction n with
      | zero =>
        exact ⟨Fin.elim0, Fin.elim0, ⟨R0, ⟨hR0_ind, hR0_trans, hR0_sub⟩, fun j => Fin.elim0 j⟩,
          fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
      | succ n ih_n =>
        rcases ih_n with ⟨xs, Ys, ⟨R_cur, hR_cur_tr, hR_cur_eq⟩, hYne, hYdisj, hYmin⟩
        let Y : Finset W := Finset.univ.biUnion Ys
        have hY_sub_R : Y ⊆ R_cur := by
          intro y hy
          rcases Finset.mem_biUnion.1 hy with ⟨j, _, hyj⟩
          rw [← hR_cur_eq j] at hyj
          exact (Finset.mem_inter.1 hyj).2
        have hY_card_ge : n ≤ Y.card := by
          have h1 : Y.card = ∑ j : Fin n, (Ys j).card :=
            Finset.card_biUnion (fun a _ b _ hab => hYdisj a b hab)
          rw [h1]
          calc n = ∑ _j : Fin n, 1 := by simp
            _ ≤ ∑ j : Fin n, (Ys j).card :=
              Finset.sum_le_sum (fun j _ => Finset.card_pos.2 (hYne j))
        let partsY : Finset ι := S'.filter (fun i => (Y ∩ P i).Nonempty)
        have hpartsY_card : partsY.card = Y.card := by
          have hbij : ∀ y ∈ Y, ∃! i ∈ partsY, y ∈ P i := by
            intro y hy
            rcases Finset.mem_biUnion.1 (hR_cur_tr.2.2 (hY_sub_R hy)) with ⟨i, hiS', hyi⟩
            refine ⟨i, ⟨Finset.mem_filter.2 ⟨hiS', ⟨y, Finset.mem_inter.2 ⟨hy, hyi⟩⟩⟩, hyi⟩, ?_⟩
            rintro i' ⟨_, hyi'⟩
            by_contra hne
            exact Finset.disjoint_left.1 (hdisj hne) hyi' hyi
          have hle1 : Y.card ≤ partsY.card := by
            have hinj : ∀ (y1 : {y // y ∈ Y}) (y2 : {y // y ∈ Y}),
                Classical.choose (hbij y1.1 y1.2) = Classical.choose (hbij y2.1 y2.2) →
                y1 = y2 := by
              intro y1 y2 heq
              apply Subtype.ext
              have h1 := (Classical.choose_spec (hbij y1.1 y1.2)).1
              have h2 := (Classical.choose_spec (hbij y2.1 y2.2)).1
              rw [← heq] at h2
              have hiS' := (Finset.mem_filter.1 h1.1).1
              have hc1 := hR_cur_tr.2.1 _ hiS'
              rcases Finset.card_eq_one.1 hc1 with ⟨z, hz⟩
              have hz1 : y1.1 ∈ R_cur ∩ P (Classical.choose (hbij y1.1 y1.2)) :=
                Finset.mem_inter.2 ⟨hY_sub_R y1.2, h1.2⟩
              have hz2 : y2.1 ∈ R_cur ∩ P (Classical.choose (hbij y1.1 y1.2)) :=
                Finset.mem_inter.2 ⟨hY_sub_R y2.2, h2.2⟩
              rw [hz, Finset.mem_singleton] at hz1 hz2
              exact hz1.trans hz2.symm
            calc Y.card = (Y.attach.image (fun y => Classical.choose (hbij y.1 y.2))).card := by
                  rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
              _ ≤ partsY.card := Finset.card_le_card (fun i hi => by
                  rcases Finset.mem_image.1 hi with ⟨y, _, rfl⟩
                  exact (Classical.choose_spec (hbij y.1 y.2)).1.1)
          have hle2 : partsY.card ≤ Y.card := by
            have hchoose : ∀ i ∈ partsY, ∃ y ∈ Y, y ∈ P i := fun i hi => by
              rcases (Finset.mem_filter.1 hi).2 with ⟨y, hy⟩
              exact ⟨y, (Finset.mem_inter.1 hy).1, (Finset.mem_inter.1 hy).2⟩
            have hinj : ∀ (a b : {i // i ∈ partsY}),
                Classical.choose (hchoose a.1 a.2) = Classical.choose (hchoose b.1 b.2) →
                a = b := by
              intro a b h
              apply Subtype.ext
              by_contra hne
              have ha := Classical.choose_spec (hchoose a.1 a.2)
              have hb := Classical.choose_spec (hchoose b.1 b.2)
              rw [← h] at hb
              exact Finset.disjoint_left.1 (hdisj hne) ha.2 hb.2
            calc partsY.card =
                  (partsY.attach.image (fun i => Classical.choose (hchoose i.1 i.2))).card := by
                  rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
              _ ≤ Y.card := Finset.card_le_card (fun y hy => by
                  rcases Finset.mem_image.1 hy with ⟨i, _, rfl⟩
                  exact (Classical.choose_spec (hchoose i.1 i.2)).1)
          omega
        let regParts : Finset ι := insert uPart partsY
        have hu_not : uPart ∉ partsY := fun h =>
          (Finset.notMem_erase uPart S) (Finset.mem_filter.1 h).1
        let Reg : Finset W := regParts.biUnion P
        have hReg_card : Reg.card = 4 * (1 + Y.card) := by
          rw [Finset.card_biUnion (fun a _ b _ hab => hdisj hab),
            Finset.sum_congr rfl (fun i _ => hcard4 i), Finset.sum_const, smul_eq_mul,
            Finset.card_insert_of_notMem hu_not, hpartsY_card]
          omega
        let Bad : Finset W :=
          (Finset.univ.biUnion (fun j : Fin n => H.neighborFinset (xs j))) ∪
          (Y.biUnion (fun y => H.neighborFinset y))
        have hBad_card : Bad.card ≤ 2 * n + 2 * Y.card := by
          calc Bad.card
              ≤ (Finset.univ.biUnion (fun j : Fin n => H.neighborFinset (xs j))).card +
                (Y.biUnion (fun y => H.neighborFinset y)).card := Finset.card_union_le _ _
            _ ≤ (∑ j : Fin n, (H.neighborFinset (xs j)).card) +
                (∑ y ∈ Y, (H.neighborFinset y).card) :=
                Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
            _ ≤ (∑ _j : Fin n, 2) + (∑ _y ∈ Y, 2) := by
                refine Nat.add_le_add (Finset.sum_le_sum fun j _ => ?_)
                  (Finset.sum_le_sum fun y _ => ?_)
                · rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg2 _
                · rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg2 _
            _ = 2 * n + 2 * Y.card := by simp [mul_comm]
        have hdiff_ne : (Reg \ Bad).Nonempty := by
          rw [← Finset.card_pos]
          have h1 : Reg.card - Bad.card ≤ (Reg \ Bad).card := Finset.le_card_sdiff Bad Reg
          omega
        rcases hdiff_ne with ⟨x_new, hx_new⟩
        rcases Finset.mem_sdiff.1 hx_new with ⟨hx_reg, hx_not_bad⟩
        have hx_no_xs : ∀ j : Fin n, ¬ H.Adj x_new (xs j) := by
          intro j ha
          apply hx_not_bad
          exact Finset.mem_union_left _ (Finset.mem_biUnion.2
            ⟨j, Finset.mem_univ j, (SimpleGraph.mem_neighborFinset H _ _).2 ha.symm⟩)
        have hx_no_Y : ∀ y ∈ Y, ¬ H.Adj x_new y := by
          intro y hy ha
          apply hx_not_bad
          exact Finset.mem_union_right _ (Finset.mem_biUnion.2
            ⟨y, hy, (SimpleGraph.mem_neighborFinset H _ _).2 ha.symm⟩)
        let F_n : Finset (Finset W) :=
          Finset.univ.filter (fun R => IsTrans R ∧
            ∀ j : Fin n, H.neighborFinset (xs j) ∩ R = Ys j)
        have hFn_ne : F_n.Nonempty :=
          ⟨R_cur, Finset.mem_filter.2 ⟨Finset.mem_univ _, hR_cur_tr, hR_cur_eq⟩⟩
        rcases Finset.exists_min_image F_n (fun R => (H.neighborFinset x_new ∩ R).card) hFn_ne with
          ⟨R_min, hR_min_mem, hR_min_le⟩
        rcases (Finset.mem_filter.1 hR_min_mem).2 with ⟨hR_min_tr, hR_min_eq⟩
        let Y_new : Finset W := H.neighborFinset x_new ∩ R_min
        have hY_new_disj : ∀ j : Fin n, Disjoint (Ys j) Y_new := by
          intro j
          rw [Finset.disjoint_left]
          intro y hyj hynew
          have hyY : y ∈ Y := Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hyj⟩
          have hadj : H.Adj x_new y :=
            (SimpleGraph.mem_neighborFinset H _ _).1 (Finset.mem_inter.1 hynew).1
          exact hx_no_Y y hyY hadj
        have hY_new_ne : Y_new.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hx_no_Rmin : ∀ v ∈ R_min, ¬ H.Adj x_new v := by
            intro v hv ha
            have : v ∈ Y_new := Finset.mem_inter.2
              ⟨(SimpleGraph.mem_neighborFinset H _ _).2 ha, hv⟩
            rw [hempty] at this; exact Finset.notMem_empty _ this
          rcases Finset.mem_biUnion.1 hx_reg with ⟨i_x, hi_x, hx_in_P⟩
          rcases Finset.mem_insert.1 hi_x with hixu | hi_partsY
          · subst hixu
            apply hno
            refine ⟨insert x_new R_min, ?_, ?_, ?_⟩
            · intro u hu v hv ha
              rcases Finset.mem_insert.1 hu with rfl | huR <;>
                rcases Finset.mem_insert.1 hv with rfl | hvR
              · exact H.ne_of_adj ha rfl
              · exact hx_no_Rmin v hvR ha
              · exact hx_no_Rmin u huR ha.symm
              · exact hR_min_tr.1 u huR v hvR ha
            · intro i hiS
              by_cases hiu : i = i_x
              · subst hiu
                have hdisj_u : R_min ∩ P i = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]
                  intro v hv
                  rcases Finset.mem_inter.1 hv with ⟨hvR, hvu⟩
                  rcases Finset.mem_biUnion.1 (hR_min_tr.2.2 hvR) with ⟨i', hi', hvi'⟩
                  exact Finset.disjoint_left.1
                    (hdisj (Finset.ne_of_mem_erase hi')) hvi' hvu
                have heq : insert x_new R_min ∩ P i = {x_new} := by
                  ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | hvR, hvu⟩
                    · rfl
                    · exfalso
                      have : v ∈ R_min ∩ P i := Finset.mem_inter.2 ⟨hvR, hvu⟩
                      rw [hdisj_u] at this; exact Finset.notMem_empty _ this
                  · rintro rfl; exact ⟨Or.inl rfl, hx_in_P⟩
                rw [heq, Finset.card_singleton]
              · have hiS' : i ∈ S' := Finset.mem_erase.2 ⟨hiu, hiS⟩
                have hx_not_Pi : x_new ∉ P i :=
                  Finset.disjoint_left.1 (hdisj (Ne.symm hiu)) hx_in_P
                have heq : insert x_new R_min ∩ P i = R_min ∩ P i := by
                  ext v; simp only [Finset.mem_inter, Finset.mem_insert]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun h => hx_not_Pi (h ▸ h2)), h2⟩,
                    fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
                rw [heq]; exact hR_min_tr.2.1 i hiS'
            · intro v hv
              rcases Finset.mem_insert.1 hv with rfl | hvR
              · exact Finset.mem_biUnion.2 ⟨i_x, huPart, hx_in_P⟩
              · rcases Finset.mem_biUnion.1 (hR_min_tr.2.2 hvR) with ⟨i, hiS', hvi⟩
                exact Finset.mem_biUnion.2 ⟨i, Finset.mem_of_mem_erase hiS', hvi⟩
          · rcases (Finset.mem_filter.1 hi_partsY).2 with ⟨y, hy⟩
            rcases Finset.mem_inter.1 hy with ⟨hyY, hy_in_P⟩
            rcases Finset.mem_biUnion.1 hyY with ⟨j, _, hy_Yj⟩
            have hy_Rmin : y ∈ R_min := by
              rw [← hR_min_eq j] at hy_Yj; exact (Finset.mem_inter.1 hy_Yj).2
            let R' : Finset W := insert x_new (R_min.erase y)
            have hi_x_S' : i_x ∈ S' := (Finset.mem_filter.1 hi_partsY).1
            have hR'_tr : IsTrans R' := by
              refine ⟨?_, ?_, ?_⟩
              · intro u hu v hv ha
                rcases Finset.mem_insert.1 hu with rfl | hu' <;>
                  rcases Finset.mem_insert.1 hv with rfl | hv'
                · exact H.ne_of_adj ha rfl
                · exact hx_no_Rmin v (Finset.mem_of_mem_erase hv') ha
                · exact hx_no_Rmin u (Finset.mem_of_mem_erase hu') ha.symm
                · exact hR_min_tr.1 u (Finset.mem_of_mem_erase hu')
                    v (Finset.mem_of_mem_erase hv') ha
              · intro i hiS'
                by_cases hix : i = i_x
                · subst hix
                  have huniq := hR_min_tr.2.1 i hiS'
                  rcases Finset.card_eq_one.1 huniq with ⟨z, hz⟩
                  have hyz : y = z := by
                    have : y ∈ R_min ∩ P i := Finset.mem_inter.2 ⟨hy_Rmin, hy_in_P⟩
                    rw [hz, Finset.mem_singleton] at this; exact this
                  subst hyz
                  have heq : R' ∩ P i = {x_new} := by
                    ext v; simp only [R', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase,
                      Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | ⟨hvy, hvR⟩, hvi⟩
                      · rfl
                      · exfalso
                        have : v ∈ R_min ∩ P i := Finset.mem_inter.2 ⟨hvR, hvi⟩
                        rw [hz, Finset.mem_singleton] at this; exact hvy this
                    · rintro rfl; exact ⟨Or.inl rfl, hx_in_P⟩
                  rw [heq, Finset.card_singleton]
                · have hx_not : x_new ∉ P i :=
                    Finset.disjoint_left.1 (hdisj (Ne.symm hix)) hx_in_P
                  have hy_not : y ∉ P i :=
                    Finset.disjoint_left.1 (hdisj (Ne.symm hix)) hy_in_P
                  have heq : R' ∩ P i = R_min ∩ P i := by
                    ext v; simp only [R', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
                    exact ⟨fun ⟨h1, h2⟩ => ⟨(h1.resolve_left (fun h => hx_not (h ▸ h2))).2, h2⟩,
                      fun ⟨h1, h2⟩ => ⟨Or.inr ⟨fun h => hy_not (h ▸ h2), h1⟩, h2⟩⟩
                  rw [heq]; exact hR_min_tr.2.1 i hiS'
              · intro v hv
                rcases Finset.mem_insert.1 hv with rfl | hv'
                · exact Finset.mem_biUnion.2 ⟨i_x, hi_x_S', hx_in_P⟩
                · exact hR_min_tr.2.2 (Finset.mem_of_mem_erase hv')
            have hR'_prev : ∀ l : Fin n, l.1 < j.1 → H.neighborFinset (xs l) ∩ R' = Ys l := by
              intro l hlj
              have hlj_ne : l ≠ j := fun h => by subst h; omega
              have hy_not_Yl : y ∉ Ys l := Finset.disjoint_right.1 (hYdisj l j hlj_ne) hy_Yj
              ext v
              simp only [R', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
              rw [← hR_min_eq l, Finset.mem_inter]
              constructor
              · rintro ⟨hvnb, rfl | ⟨_, hvR⟩⟩
                · exact (hx_no_xs l ((SimpleGraph.mem_neighborFinset H _ _).1 hvnb).symm).elim
                · exact ⟨hvnb, hvR⟩
              · rintro ⟨hvnb, hvR⟩
                refine ⟨hvnb, Or.inr ⟨fun hvy => hy_not_Yl ?_, hvR⟩⟩
                rw [← hR_min_eq l]; exact Finset.mem_inter.2 ⟨hvy ▸ hvnb, hvy ▸ hvR⟩
            have hR'_j : H.neighborFinset (xs j) ∩ R' = (Ys j).erase y := by
              ext v
              simp only [R', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
              rw [← hR_min_eq j, Finset.mem_inter]
              constructor
              · rintro ⟨hvnb, rfl | ⟨hvy, hvR⟩⟩
                · exact (hx_no_xs j ((SimpleGraph.mem_neighborFinset H _ _).1 hvnb).symm).elim
                · exact ⟨hvy, hvnb, hvR⟩
              · rintro ⟨hvy, hvnb, hvR⟩
                exact ⟨hvnb, Or.inr ⟨hvy, hvR⟩⟩
            have hge := hYmin j R' hR'_tr hR'_prev
            rw [hR'_j, Finset.card_erase_of_mem hy_Yj] at hge
            have hpos : 0 < (Ys j).card := Finset.card_pos.2 (hYne j)
            omega
        let xs' : Fin (n + 1) → W := Fin.snoc xs x_new
        let Ys' : Fin (n + 1) → Finset W := Fin.snoc Ys Y_new
        have hnb_eq : ∀ u v : W, u = v → H.neighborFinset u = H.neighborFinset v := by
          rintro u _ rfl; rfl
        have hxs_last : H.neighborFinset (xs' (Fin.last n)) = H.neighborFinset x_new :=
          hnb_eq _ _ (by simp [xs'])
        have hxs_cast : ∀ j0 : Fin n,
            H.neighborFinset (xs' j0.castSucc) = H.neighborFinset (xs j0) :=
          fun j0 => hnb_eq _ _ (by simp [xs'])
        refine ⟨xs', Ys', ⟨R_min, hR_min_tr, ?_⟩, ?_, ?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · rw [hxs_last]; simp only [Ys', Fin.snoc_last]; rfl
          · intro j0; rw [hxs_cast j0]; simp only [Ys', Fin.snoc_castSucc]; exact hR_min_eq j0
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simp only [Ys', Fin.snoc_last]; exact hY_new_ne
          · intro j0; simp only [Ys', Fin.snoc_castSucc]; exact hYne j0
        · intro j1 j2 hne
          refine Fin.lastCases (motive := fun a => a ≠ j2 → Disjoint (Ys' a) (Ys' j2))
            ?_ (fun a => ?_) j1 hne
          · refine Fin.lastCases
              (motive := fun b => Fin.last n ≠ b → Disjoint (Ys' (Fin.last n)) (Ys' b))
              (fun h => (h rfl).elim) (fun b _ => ?_) j2
            simp only [Ys', Fin.snoc_last, Fin.snoc_castSucc]
            exact (hY_new_disj b).symm
          · refine Fin.lastCases
              (motive := fun b => a.castSucc ≠ b → Disjoint (Ys' a.castSucc) (Ys' b))
              (fun _ => ?_) (fun b h => ?_) j2
            · simp only [Ys', Fin.snoc_castSucc, Fin.snoc_last]
              exact hY_new_disj a
            · simp only [Ys', Fin.snoc_castSucc]
              exact hYdisj a b (fun heq => h (congrArg Fin.castSucc heq))
        · intro j R hR_tr hR_prev
          refine Fin.lastCases
            (motive := fun a =>
              (∀ l : Fin (n + 1), l.1 < a.1 → H.neighborFinset (xs' l) ∩ R = Ys' l) →
              (Ys' a).card ≤ (H.neighborFinset (xs' a) ∩ R).card)
            (fun hprev => ?_) (fun j0 hprev => ?_) j hR_prev
          · rw [hxs_last]; simp only [Ys', Fin.snoc_last]
            refine hR_min_le R (Finset.mem_filter.2 ⟨Finset.mem_univ _, hR_tr, fun l => ?_⟩)
            have h1 := hprev l.castSucc l.isLt
            rw [hxs_cast l] at h1
            simpa only [Ys', Fin.snoc_castSucc] using h1
          · rw [hxs_cast j0]; simp only [Ys', Fin.snoc_castSucc]
            refine hYmin j0 R hR_tr (fun l hlt => ?_)
            have h1 := hprev l.castSucc (by simpa using hlt)
            rw [hxs_cast l] at h1
            simpa only [Ys', Fin.snoc_castSucc] using h1
    rcases hstage (S'.card + 1) with ⟨xs, Ys, ⟨R, hR_tr, hR_eq⟩, hYne, hYdisj, _⟩
    let Y : Finset W := Finset.univ.biUnion Ys
    have hY_sub : Y ⊆ R := by
      intro y hy
      rcases Finset.mem_biUnion.1 hy with ⟨j, _, hyj⟩
      rw [← hR_eq j] at hyj; exact (Finset.mem_inter.1 hyj).2
    have h1 : S'.card + 1 ≤ Y.card := by
      rw [Finset.card_biUnion (fun a _ b _ hab => hYdisj a b hab)]
      calc S'.card + 1 = ∑ _j : Fin (S'.card + 1), 1 := by simp
        _ ≤ ∑ j : Fin (S'.card + 1), (Ys j).card :=
          Finset.sum_le_sum (fun j _ => Finset.card_pos.2 (hYne j))
    have h2 : Y.card ≤ R.card := Finset.card_le_card hY_sub
    rw [htrans_card R hR_tr] at h2
    omega

end IndepTransversal

/- ### Part 6b: Finite 5-colorability (Meloux's Theorem 1) -/

section FiniteMain

private lemma deg_part4_le_two_side {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (htf : G.CliqueFree 3) (hdeg6 : ∀ v : V, G.degree v ≤ 6)
    (hso : SuperOptimal G A B) (tf : TwoForests G A B)
    (i0 : Fin tf.FA.cycles.length) {v : V} (hv : v ∈ tf.FA.cycles[i0].part4 G) :
    (((Finset.univ : Finset (Fin tf.FB.cycles.length)).biUnion
      (fun j => tf.FB.cycles[j].part4 G)).filter (fun w => G.Adj v w)).card ≤ 2 := by
  have hvp : v ∈ tf.FA.cycles[i0].puncture G := tf.FA.cycles[i0].part4_subset_puncture G hv
  have hvs : v ∈ tf.FA.cycles[i0].siteSet G := Finset.mem_of_mem_erase hvp
  let M : Finset (Fin tf.FB.cycles.length) :=
    Finset.univ.filter (fun j => (nbrsIn G (tf.FB.cycles[j].siteSet G) v).Nonempty)
  have hM2 : M.card ≤ 2 := lemma4_part1 G hdeg6 hso.1.1 tf i0 hvs
  let N := ((Finset.univ : Finset (Fin tf.FB.cycles.length)).biUnion
    (fun j => tf.FB.cycles[j].part4 G)).filter (fun w => G.Adj v w)
  have hN_in_M : ∀ w ∈ N, ∃ j ∈ M, w ∈ tf.FB.cycles[j].part4 G := by
    intro w hw
    rcases Finset.mem_filter.1 hw with ⟨hwU, hvw⟩
    rcases Finset.mem_biUnion.1 hwU with ⟨j, _, hwj⟩
    have hwjs : w ∈ tf.FB.cycles[j].siteSet G :=
      Finset.mem_of_mem_erase (tf.FB.cycles[j].part4_subset_puncture G hwj)
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, w, (mem_nbrsIn G).2 ⟨hwjs, hvw⟩⟩, hwj⟩
  by_cases hM_eq2 : M.card = 2
  · rcases Finset.card_eq_two.1 hM_eq2 with ⟨j1, j2, hj12, hM_pair⟩
    have hj1_M : j1 ∈ M := by rw [hM_pair]; simp
    have hj2_M : j2 ∈ M := by rw [hM_pair]; simp
    rcases (Finset.mem_filter.1 hj1_M).2 with ⟨b1, hb1'⟩
    rcases (mem_nbrsIn G).1 hb1' with ⟨hb1, hvb1⟩
    rcases (Finset.mem_filter.1 hj2_M).2 with ⟨b2, hb2'⟩
    rcases (mem_nbrsIn G).1 hb2' with ⟨hb2, hvb2⟩
    have hle1 : ∀ j ∈ M, (N ∩ tf.FB.cycles[j].part4 G).card ≤ 1 := by
      intro j hjM
      rw [Finset.card_le_one]
      intro w1 hw1 w2 hw2
      by_contra hne
      rcases Finset.mem_inter.1 hw1 with ⟨hw1N, hw1p⟩
      rcases Finset.mem_inter.1 hw2 with ⟨hw2N, hw2p⟩
      have hw1s : w1 ∈ tf.FB.cycles[j].siteSet G :=
        Finset.mem_of_mem_erase (tf.FB.cycles[j].part4_subset_puncture G hw1p)
      have hw2s : w2 ∈ tf.FB.cycles[j].siteSet G :=
        Finset.mem_of_mem_erase (tf.FB.cycles[j].part4_subset_puncture G hw2p)
      have hvw1 : G.Adj v w1 := (Finset.mem_filter.1 hw1N).2
      have hvw2 : G.Adj v w2 := (Finset.mem_filter.1 hw2N).2
      rw [hM_pair, Finset.mem_insert, Finset.mem_singleton] at hjM
      rcases hjM with rfl | rfl
      · exact lemma4_part2 G htf hdeg6 hso tf i0 hvs hj12 hw1s hw2s hne hvw1 hvw2 hb2 hvb2
      · exact lemma4_part2 G htf hdeg6 hso tf i0 hvs hj12.symm hw1s hw2s hne hvw1 hvw2 hb1 hvb1
    have hsub : N ⊆ (N ∩ tf.FB.cycles[j1].part4 G) ∪ (N ∩ tf.FB.cycles[j2].part4 G) := by
      intro w hw
      rcases hN_in_M w hw with ⟨j, hjM, hwj⟩
      rw [hM_pair, Finset.mem_insert, Finset.mem_singleton] at hjM
      rcases hjM with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hw, hwj⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hw, hwj⟩)
    calc N.card ≤ ((N ∩ tf.FB.cycles[j1].part4 G) ∪ (N ∩ tf.FB.cycles[j2].part4 G)).card :=
          Finset.card_le_card hsub
      _ ≤ (N ∩ tf.FB.cycles[j1].part4 G).card + (N ∩ tf.FB.cycles[j2].part4 G).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (hle1 j1 hj1_M) (hle1 j2 hj2_M)
  · by_cases hM_empty : M = ∅
    · have hNe : N = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rcases hN_in_M w hw with ⟨j, hjM, _⟩
        rw [hM_empty] at hjM; exact Finset.notMem_empty _ hjM
      change N.card ≤ 2
      rw [hNe]; simp
    · have hM_card1 : M.card = 1 := by
        have hpos : 0 < M.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hM_empty)
        omega
      rcases Finset.card_eq_one.1 hM_card1 with ⟨j0, hM_eq⟩
      rcases tf.FB.cycles[j0].part4_pairs_adj G with ⟨a1, a2, b1, b2, hp4, ha12, hb12⟩
      have hsub : N ⊆ (N ∩ ({a1, a2} : Finset V)) ∪ (N ∩ ({b1, b2} : Finset V)) := by
        intro w hw
        rcases hN_in_M w hw with ⟨j, hjM, hwj⟩
        rw [hM_eq, Finset.mem_singleton] at hjM; subst hjM
        rw [hp4] at hwj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwj
        rcases hwj with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hw, by simp⟩)
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hw, by simp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hw, by simp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hw, by simp⟩)
      have hpair_le : ∀ x y : V, G.Adj x y → (N ∩ ({x, y} : Finset V)).card ≤ 1 := by
        intro x y hxy
        rw [Finset.card_le_one]
        intro u hu w hw
        rcases Finset.mem_inter.1 hu with ⟨huN, huxy⟩
        rcases Finset.mem_inter.1 hw with ⟨hwN, hwxy⟩
        have hvu : G.Adj v u := (Finset.mem_filter.1 huN).2
        have hvw : G.Adj v w := (Finset.mem_filter.1 hwN).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at huxy hwxy
        rcases huxy with rfl | rfl <;> rcases hwxy with rfl | rfl
        · rfl
        · exact (cliqueFree_three_not_adj G htf hvu hvw hxy).elim
        · exact (cliqueFree_three_not_adj G htf hvw hvu hxy).elim
        · rfl
      calc N.card ≤ ((N ∩ ({a1, a2} : Finset V)) ∪ (N ∩ ({b1, b2} : Finset V))).card :=
            Finset.card_le_card hsub
        _ ≤ (N ∩ ({a1, a2} : Finset V)).card + (N ∩ ({b1, b2} : Finset V)).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (hpair_le a1 a2 ha12) (hpair_le b1 b2 hb12)

/-- Every finite triangle-free graph with maximum degree at most 6 is 5-colorable
(following Gaël Meloux's elementary proof). -/
private lemma finite_five_colorable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (hdeg6 : ∀ v : V, G.degree v ≤ 6) :
    G.Colorable 5 := by
  classical
  rcases exists_superOptimal G with ⟨A, B, hso⟩
  rcases lemma3 G htf hdeg6 hso.1 with ⟨tf, hU_no_sites, hU_ind⟩
  let ι := Fin tf.FA.cycles.length ⊕ Fin tf.FB.cycles.length
  let P : ι → Finset V :=
    Sum.elim (fun i => tf.FA.cycles[i].part4 G) (fun j => tf.FB.cycles[j].part4 G)
  have hP_sub_A : ∀ i, P (Sum.inl i) ⊆ tf.FA.cycles[i].siteSet G := fun i =>
    (tf.FA.cycles[i].part4_subset_puncture G).trans (Finset.erase_subset _ _)
  have hP_sub_B : ∀ j, P (Sum.inr j) ⊆ tf.FB.cycles[j].siteSet G := fun j =>
    (tf.FB.cycles[j].part4_subset_puncture G).trans (Finset.erase_subset _ _)
  have hdisj_spans := tf.disjoint_spans G hso.1.1.1.1
  have hP_sub_Aspan : ∀ i, P (Sum.inl i) ⊆ A ∪ tf.FA.entrants G := fun i =>
    (hP_sub_A i).trans (Finset.Subset.trans
      (fun v hv => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hv⟩)
      (tf.FA.unionSites_subset G))
  have hP_sub_Bspan : ∀ j, P (Sum.inr j) ⊆ B ∪ tf.FB.entrants G := fun j =>
    (hP_sub_B j).trans (Finset.Subset.trans
      (fun v hv => Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hv⟩)
      (tf.FB.unionSites_subset G))
  have hP_disj : Pairwise (fun x y : ι => Disjoint (P x) (P y)) := by
    intro x y hxy
    cases x with
    | inl i1 =>
      cases y with
      | inl i2 =>
        have hi : i1 ≠ i2 := fun h => hxy (congrArg Sum.inl h)
        exact Disjoint.mono (hP_sub_A i1) (hP_sub_A i2) (tf.FA.pairwise_disj i1 i2 hi)
      | inr j2 =>
        exact Disjoint.mono (hP_sub_Aspan i1) (hP_sub_Bspan j2) hdisj_spans
    | inr j1 =>
      cases y with
      | inl i2 =>
        exact (Disjoint.mono (hP_sub_Aspan i2) (hP_sub_Bspan j1) hdisj_spans).symm
      | inr j2 =>
        have hj : j1 ≠ j2 := fun h => hxy (congrArg Sum.inr h)
        exact Disjoint.mono (hP_sub_B j1) (hP_sub_B j2) (tf.FB.pairwise_disj j1 j2 hj)
  have hP_card4 : ∀ x : ι, (P x).card = 4 := by
    intro x; cases x with
    | inl i => exact tf.FA.cycles[i].card_part4 G
    | inr j => exact tf.FB.cycles[j].card_part4 G
  let H : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ ∃ x y : ι, x ≠ y ∧ u ∈ P x ∧ v ∈ P y
    symm := ⟨fun _ _ ⟨ha, x, y, hxy, hx, hy⟩ => ⟨ha.symm, y, x, hxy.symm, hy, hx⟩⟩
    loopless := ⟨fun _ ⟨ha, _⟩ => G.ne_of_adj ha rfl⟩
  }
  have hH_deg2 : ∀ v : V, H.degree v ≤ 2 := by
    intro v
    by_cases hex : ∃ x : ι, v ∈ P x
    · rcases hex with ⟨x0, hvx0⟩
      cases x0 with
      | inl i0 =>
        have hsub : H.neighborFinset v ⊆
            ((Finset.univ : Finset (Fin tf.FB.cycles.length)).biUnion
              (fun j => tf.FB.cycles[j].part4 G)).filter (fun w => G.Adj v w) := by
          intro w hw
          rcases (SimpleGraph.mem_neighborFinset H v w).1 hw with ⟨hvw, x, y, hxy, hvx, hwy⟩
          have hx_eq : x = Sum.inl i0 := by
            by_contra hne; exact Finset.disjoint_left.1 (hP_disj hne) hvx hvx0
          subst hx_eq
          cases y with
          | inl i1 =>
            exfalso
            have hi : i0 ≠ i1 := fun h => hxy (congrArg Sum.inl h)
            have hvp : v ∈ tf.FA.cycles[i0].puncture G :=
              tf.FA.cycles[i0].part4_subset_puncture G hvx0
            have hwp : w ∈ tf.FA.cycles[i1].puncture G :=
              tf.FA.cycles[i1].part4_subset_puncture G hwy
            have hwA : w ∈ A \ tf.FA.cycles[i0].puncture G := Finset.mem_sdiff.2
              ⟨tf.FA.puncture_sub _ (List.getElem_mem _) hwp,
                fun h => Finset.disjoint_left.1 (tf.FA.pairwise_disj i0 i1 hi)
                  (Finset.mem_of_mem_erase h) (Finset.mem_of_mem_erase hwp)⟩
            exact tf.FA.puncture_no_edges_other _ (List.getElem_mem _) v hvp w hwA hvw
          | inr j1 =>
            exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨j1, Finset.mem_univ _, hwy⟩, hvw⟩
        exact le_trans (Finset.card_le_card hsub)
          (deg_part4_le_two_side G htf hdeg6 hso tf i0 hvx0)
      | inr j0 =>
        have hsub : H.neighborFinset v ⊆
            ((Finset.univ : Finset (Fin tf.FA.cycles.length)).biUnion
              (fun i => tf.FA.cycles[i].part4 G)).filter (fun w => G.Adj v w) := by
          intro w hw
          rcases (SimpleGraph.mem_neighborFinset H v w).1 hw with ⟨hvw, x, y, hxy, hvx, hwy⟩
          have hx_eq : x = Sum.inr j0 := by
            by_contra hne; exact Finset.disjoint_left.1 (hP_disj hne) hvx hvx0
          subst hx_eq
          cases y with
          | inr j1 =>
            exfalso
            have hj : j0 ≠ j1 := fun h => hxy (congrArg Sum.inr h)
            have hvp : v ∈ tf.FB.cycles[j0].puncture G :=
              tf.FB.cycles[j0].part4_subset_puncture G hvx0
            have hwp : w ∈ tf.FB.cycles[j1].puncture G :=
              tf.FB.cycles[j1].part4_subset_puncture G hwy
            have hwB : w ∈ B \ tf.FB.cycles[j0].puncture G := Finset.mem_sdiff.2
              ⟨tf.FB.puncture_sub _ (List.getElem_mem _) hwp,
                fun h => Finset.disjoint_left.1 (tf.FB.pairwise_disj j0 j1 hj)
                  (Finset.mem_of_mem_erase h) (Finset.mem_of_mem_erase hwp)⟩
            exact tf.FB.puncture_no_edges_other _ (List.getElem_mem _) v hvp w hwB hvw
          | inl i1 =>
            exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨i1, Finset.mem_univ _, hwy⟩, hvw⟩
        exact le_trans (Finset.card_le_card hsub)
          (deg_part4_le_two_side G htf hdeg6 (superOptimal_symm G hso) tf.swap j0 hvx0)
    · have hempty : H.neighborFinset v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rcases (SimpleGraph.mem_neighborFinset H v w).1 hw with ⟨_, x, _, _, hvx, _⟩
        exact hex ⟨x, hvx⟩
      rw [SimpleGraph.degree, hempty]; simp
  rcases exists_indep_transversal_deg_le_two H P hP_disj hP_card4 hH_deg2 Finset.univ with
    ⟨R, hR_indH, hR_trans, hR_sub⟩
  have hR_indG : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v := by
    intro u hu v hv ha
    rcases Finset.mem_biUnion.1 (hR_sub hu) with ⟨x, _, hux⟩
    rcases Finset.mem_biUnion.1 (hR_sub hv) with ⟨y, _, hvy⟩
    by_cases hxy : x = y
    · subst hxy
      have hcard1 := hR_trans x (Finset.mem_univ x)
      rcases Finset.card_eq_one.1 hcard1 with ⟨w, hw⟩
      have huw : u = w := Finset.mem_singleton.1 (hw ▸ Finset.mem_inter.2 ⟨hu, hux⟩)
      have hvw : v = w := Finset.mem_singleton.1 (hw ▸ Finset.mem_inter.2 ⟨hv, hvy⟩)
      exact G.ne_of_adj ha (huw.trans hvw.symm)
    · exact hR_indH u hu v hv ⟨ha, x, y, hxy, hux, hvy⟩
  have hpick : ∀ x : ι, ∃ v, v ∈ R ∧ v ∈ P x := by
    intro x
    rcases Finset.card_pos.1 (by rw [hR_trans x (Finset.mem_univ x)]; omega) with ⟨v, hv⟩
    exact ⟨v, Finset.mem_inter.1 hv⟩
  let σA : Fin tf.FA.cycles.length → V := fun i => Classical.choose (hpick (Sum.inl i))
  let σB : Fin tf.FB.cycles.length → V := fun j => Classical.choose (hpick (Sum.inr j))
  have hσA_R : ∀ i, σA i ∈ R := fun i => (Classical.choose_spec (hpick (Sum.inl i))).1
  have hσB_R : ∀ j, σB j ∈ R := fun j => (Classical.choose_spec (hpick (Sum.inr j))).1
  have hσA : ∀ i, σA i ∈ tf.FA.cycles[i].siteSet G :=
    fun i => hP_sub_A i (Classical.choose_spec (hpick (Sum.inl i))).2
  have hσB : ∀ j, σB j ∈ tf.FB.cycles[j].siteSet G :=
    fun j => hP_sub_B j (Classical.choose_spec (hpick (Sum.inr j))).2
  let A' := tf.FA.placedSet G σA
  let B' := tf.FB.placedSet G σB
  have hdisj_AB' : Disjoint A' B' := tf.disjoint_placedSets G hso.1.1.1.1 σA σB
  rcases tf.FA.isBip_placedSet G hso.1.1.1.2.1 hσA with ⟨cA, hcA⟩
  rcases tf.FB.isBip_placedSet G hso.1.1.1.2.2 hσB with ⟨cB, hcB⟩
  let U := (Finset.univ \ (A ∪ B)) \ (tf.FA.entrants G ∪ tf.FB.entrants G)
  have hR_sub_sites : R ⊆ tf.FA.unionSites G ∪ tf.FB.unionSites G := by
    intro v hv
    rcases Finset.mem_biUnion.1 (hR_sub hv) with ⟨x, _, hvx⟩
    cases x with
    | inl i =>
      exact Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hP_sub_A i hvx⟩)
    | inr j =>
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hP_sub_B j hvx⟩)
  have hrest_in : ∀ v : V, v ∉ A' → v ∉ B' → v ∈ R ∪ U := by
    intro v hvA' hvB'
    by_cases hvFA : v ∈ tf.FA.unionSites G
    · rcases Finset.mem_biUnion.1 hvFA with ⟨i, _, hvi⟩
      have hveq : v = σA i := by
        by_contra hne
        exact hvA' (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨i, Finset.mem_univ _, Finset.mem_erase.2 ⟨hne, hvi⟩⟩))
      exact Finset.mem_union_left _ (hveq ▸ hσA_R i)
    · by_cases hvFB : v ∈ tf.FB.unionSites G
      · rcases Finset.mem_biUnion.1 hvFB with ⟨j, _, hvj⟩
        have hveq : v = σB j := by
          by_contra hne
          exact hvB' (Finset.mem_union_right _ (Finset.mem_biUnion.2
            ⟨j, Finset.mem_univ _, Finset.mem_erase.2 ⟨hne, hvj⟩⟩))
        exact Finset.mem_union_left _ (hveq ▸ hσB_R j)
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2
          ⟨Finset.mem_univ _, fun hAB => ?_⟩, fun hE => ?_⟩)
        · rcases Finset.mem_union.1 hAB with hvA | hvB
          · exact hvA' (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hvA, hvFA⟩))
          · exact hvB' (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hvB, hvFB⟩))
        · rcases Finset.mem_union.1 hE with hvEA | hvEB
          · rcases Finset.mem_image.1 hvEA with ⟨i, _, rfl⟩
            exact hvFA (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, tf.FA.cycles[i].entrant_mem G⟩)
          · rcases Finset.mem_image.1 hvEB with ⟨j, _, rfl⟩
            exact hvFB (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, tf.FB.cycles[j].entrant_mem G⟩)
  have hRU_ind : ∀ u ∈ R ∪ U, ∀ v ∈ R ∪ U, ¬ G.Adj u v := by
    intro u hu v hv ha
    rcases Finset.mem_union.1 hu with huR | huU <;> rcases Finset.mem_union.1 hv with hvR | hvU
    · exact hR_indG u huR v hvR ha
    · exact hU_no_sites v hvU u (hR_sub_sites huR) ha.symm
    · exact hU_no_sites u huU v (hR_sub_sites hvR) ha
    · exact hU_ind u huU v hvU ha
  let f : V → Fin 5 := fun v =>
    if v ∈ A' then (if cA v then 0 else 1)
    else if v ∈ B' then (if cB v then 2 else 3)
    else 4
  refine ⟨SimpleGraph.Coloring.mk f (fun {u v} ha => ?_)⟩
  dsimp only [f]
  by_cases huA : u ∈ A' <;> by_cases hvA : v ∈ A'
  · rw [if_pos huA, if_pos hvA]
    have hne := hcA u huA v hvA ha
    cases h1 : cA u <;> cases h2 : cA v
    · exact (hne (h1.trans h2.symm)).elim
    · decide
    · decide
    · exact (hne (h1.trans h2.symm)).elim
  · rw [if_pos huA, if_neg hvA]
    by_cases hvB : v ∈ B'
    · rw [if_pos hvB]; cases cA u <;> cases cB v <;> decide
    · rw [if_neg hvB]; cases cA u <;> decide
  · rw [if_neg huA, if_pos hvA]
    by_cases huB : u ∈ B'
    · rw [if_pos huB]; cases cB u <;> cases cA v <;> decide
    · rw [if_neg huB]; cases cA v <;> decide
  · rw [if_neg huA, if_neg hvA]
    by_cases huB : u ∈ B' <;> by_cases hvB : v ∈ B'
    · rw [if_pos huB, if_pos hvB]
      have hne := hcB u huB v hvB ha
      cases h1 : cB u <;> cases h2 : cB v
      · exact (hne (h1.trans h2.symm)).elim
      · decide
      · decide
      · exact (hne (h1.trans h2.symm)).elim
    · rw [if_pos huB, if_neg hvB]; cases cB u <;> decide
    · rw [if_neg huB, if_pos hvB]; cases cB v <;> decide
    · exact (hRU_ind u (hrest_in u huA huB) v (hrest_in v hvA hvB) ha).elim

end FiniteMain

/- ### Part 7: Infinite-to-finite compactness reduction -/

section Compactness

private lemma cliqueFree_three_of_emaxDegree_six_cliqueNum_two
    {V : Type} (G : SimpleGraph V) (hΔ : G.emaxDegree = 6) (hω : G.cliqueNum = 2) :
    G.CliqueFree 3 := by
  classical
  intro s hs
  have hbdd : BddAbove {n : ℕ | ∃ t : Finset V, G.IsNClique n t} := by
    refine ⟨7, ?_⟩
    rintro n ⟨t, ht⟩
    by_cases hn : n = 0
    · omega
    · have hne : t.Nonempty := Finset.card_pos.1 (by rw [ht.2]; omega)
      rcases hne with ⟨v, hv⟩
      have hsub : ((t.erase v : Finset V) : Set V) ⊆ G.neighborSet v := by
        intro w hw
        rcases Finset.mem_erase.1 hw with ⟨hwv, hwt⟩
        exact ht.1 hv hwt (Ne.symm hwv)
      have henc : ((t.erase v : Finset V) : Set V).encard ≤ 6 := by
        calc ((t.erase v : Finset V) : Set V).encard
            ≤ (G.neighborSet v).encard := Set.encard_le_encard hsub
          _ = G.edegree v := rfl
          _ ≤ G.emaxDegree := le_iSup G.edegree v
          _ = 6 := hΔ
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem hv, ht.2] at henc
      have hnat : n - 1 ≤ 6 := ENat.natCast_le_natCast.1 henc
      omega
  have h3le : 3 ≤ G.cliqueNum := le_csSup hbdd ⟨s, hs⟩
  omega

private lemma colorable_of_finite_induced {V : Type} (G : SimpleGraph V)
    (hfin : ∀ S : Finset V, (G.induce (S : Set V)).Colorable 5) :
    G.Colorable 5 := by
  classical
  let t : Finset V → Set (V → Fin 5) :=
    fun S => {f | ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v}
  have hdir : Directed (fun s1 s2 => s1 ⊇ s2) t := by
    intro S1 S2
    refine ⟨S1 ∪ S2, ?_, ?_⟩
    · intro f hf u hu v hv ha
      exact hf u (Finset.mem_union_left S2 hu) v (Finset.mem_union_left S2 hv) ha
    · intro f hf u hu v hv ha
      exact hf u (Finset.mem_union_right S1 hu) v (Finset.mem_union_right S1 hv) ha
  have hne : ∀ S : Finset V, (t S).Nonempty := by
    intro S
    rcases hfin S with ⟨c⟩
    refine ⟨fun v => if hv : v ∈ S then c ⟨v, hv⟩ else 0, fun u hu v hv ha => ?_⟩
    simp only [hu, hv, ↓reduceDIte]
    exact c.valid ha
  have hclosed : ∀ S : Finset V, IsClosed (t S) := by
    intro S
    have heq : t S = ⋂ u ∈ S, ⋂ v ∈ S, ⋂ (_ : G.Adj u v), {f : V → Fin 5 | f u ≠ f v} := by
      ext f; simp [t]
    rw [heq]
    refine isClosed_biInter fun u _ => isClosed_biInter fun v _ => isClosed_iInter fun _ => ?_
    have hcont : Continuous (fun f : V → Fin 5 => (f u, f v)) :=
      (continuous_apply u).prodMk (continuous_apply v)
    exact IsClosed.preimage hcont (isClosed_discrete {p : Fin 5 × Fin 5 | p.1 ≠ p.2})
  have hcomp : ∀ S : Finset V, IsCompact (t S) :=
    fun S => (hclosed S).isCompact
  rcases IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      t hdir hne hcomp hclosed with ⟨f, hf⟩
  refine ⟨SimpleGraph.Coloring.mk f (fun {u v} ha => ?_)⟩
  have hmem : f ∈ t {u, v} := Set.mem_iInter.1 hf {u, v}
  exact hmem u (Finset.mem_insert_self u {v}) v
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) ha

end Compactness

end ReedOmegaDeltaChiPrivate

end PrivateHelpers

@[expose] public section

open scoped Finset

namespace ReedOmegaDeltaChi

/--
The simplest open case of Reed's conjecture is when $\Delta(G) = 6$ and $\omega(G) = 2$.
-/
theorem reed_conjecture_Δ_6_ω_2_proof :
  ∀ {V : Type} (G : SimpleGraph V), G.emaxDegree = 6 ∧ G.cliqueNum = 2 → G.chromaticNumber ≤ 5 := by
  -- Follows Gaël Meloux's elementary proof for finite graphs plus De Bruijn–Erdős compactness.
  intro V G ⟨hΔ, hω⟩
  have htf : G.CliqueFree 3 :=
    ReedOmegaDeltaChiPrivate.cliqueFree_three_of_emaxDegree_six_cliqueNum_two G hΔ hω
  have hcol : G.Colorable 5 := by
    refine ReedOmegaDeltaChiPrivate.colorable_of_finite_induced G (fun S => ?_)
    classical
    refine ReedOmegaDeltaChiPrivate.finite_five_colorable (G.induce (S : Set V)) ?_ ?_
    · intro t ht
      refine htf (t.map (Function.Embedding.subtype _)) ⟨?_, by simp [ht.card_eq]⟩
      intro x hx y hy hxy
      rcases Finset.mem_map.1 hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.1 hy with ⟨b, hb, rfl⟩
      exact ht.1 ha hb (fun hab => hxy (congrArg Subtype.val hab))
    · intro v
      have hle_ed : G.edegree v.1 ≤ 6 := by
        calc G.edegree v.1 ≤ G.emaxDegree := le_iSup G.edegree v.1
          _ = 6 := hΔ
      have hcast : (((G.induce (S : Set V)).degree v : ℕ) : ℕ∞) ≤ 6 := by
        let Nv : Set (S : Set V) := ((G.induce (S : Set V)).neighborFinset v : Set (S : Set V))
        have hsub : Subtype.val '' Nv ⊆ G.neighborSet v.1 := by
          rintro _ ⟨w, hw, rfl⟩
          exact (SimpleGraph.mem_neighborFinset (G.induce (S : Set V)) v w).1 hw
        calc (((G.induce (S : Set V)).degree v : ℕ) : ℕ∞)
            = Nv.encard := by
              rw [SimpleGraph.degree, Set.encard_coe_eq_coe_finsetCard]
          _ = (Subtype.val '' Nv).encard :=
              (Subtype.val_injective.encard_image _).symm
          _ ≤ (G.neighborSet v.1).encard := Set.encard_le_encard hsub
          _ = G.edegree v.1 := rfl
          _ ≤ 6 := hle_ed
      exact ENat.natCast_le_natCast.1 hcast
  exact hcol.chromaticNumber_le

end ReedOmegaDeltaChi
