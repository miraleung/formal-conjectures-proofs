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

public import WowII84.Defs
public import WowII84.Ws56Blowup

/-!
# Extremal classification for `s = 2` and Branch A (`s = 3` and `s ≥ 4`) of Conjecture 84

This file proves:
1. `extremal_s2`: every finite connected graph with `rad(G) = 2` and `tree(G) = 3` is a pure
   clique blowup of a cocktail party graph `K_{2,…,2}` (`k ≥ 2`).
2. Reusable induced dominating `C_{2s}` machinery for all `s ≥ 3`: constructing `C_{2s}` from a
   minimum CDS inducing `P_{2s-2}`, the Rotation Lemma, non-containment in adjacent pairs,
   broom exclusion, and the 3-arc clique-blowup theorem `cycle_blowup_of_three_arcs`.
3. `extremal_branchA_ge4`: for `s ≥ 4`, a minimum CDS inducing `P_{2s-2}` forces `G` to be a
   pure clique blowup of `C_{2s}`.
4. `s3_branchA_cycle_or_Q3`: for `s = 3`, a minimum CDS inducing `P_4` forces either a pure
   clique blowup of `C_6` or an induced dominating `Q_3` (`crownGraph 4`).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture84

open SimpleGraph

/-! ### 1. Extremal classification for `s = 2` -/

section ExtremalS2

/-- Every finite connected graph with `rad(G) = 2` and `largestInducedTreeSize G = 3` is a
pure clique blowup of a cocktail party graph `K_{2,…,2}` (`k ≥ 2`). -/
theorem extremal_s2 {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (hG : G.Connected) (hrad : G.radius.toNat = 2)
    (htree : largestInducedTreeSize G = 3) :
    IsExtremalGraph 2 G := by
  classical
  have hp4 : ¬ HasInducedPath G 4 := by
    intro hp
    have h4 := hp.le_largestInducedTreeSize
    omega
  have hno_claw : ∀ c a b d : α, a ≠ b → a ≠ d → b ≠ d →
      G.Adj c a → G.Adj c b → G.Adj c d → G.Adj a b ∨ G.Adj a d ∨ G.Adj b d := by
    intro c a b d hab had hbd hca hcb hcd
    by_contra hnone
    push Not at hnone
    obtain ⟨hnab, hnad, hnbd⟩ := hnone
    have hnba : ¬ G.Adj b a := fun h => hnab h.symm
    have hnda : ¬ G.Adj d a := fun h => hnad h.symm
    have hndb : ¬ G.Adj d b := fun h => hnbd h.symm
    have hca_ne : c ≠ a := hca.ne
    have hcb_ne : c ≠ b := hcb.ne
    have hcd_ne : c ≠ d := hcd.ne
    let f : Fin 4 → α := ![c, a, b, d]
    let p : Fin 4 → Fin 4 := ![0, 0, 0, 0]
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [f, hca_ne, hca_ne.symm, hcb_ne, hcb_ne.symm, hcd_ne, hcd_ne.symm,
          hab, hab.symm, had, had.symm, hbd, hbd.symm] at hij ⊢
    have h4 : 4 ≤ largestInducedTreeSize G := by
      apply card_le_largestInducedTreeSize_of_parent (by omega) f p hfinj
      · intro i hi; fin_cases i <;> simp [p] at hi ⊢
      · intro i hi; fin_cases i <;> simp [f, p, hca.symm, hcb.symm, hcd.symm] at hi ⊢
      · intro i j hij hadj
        fin_cases i <;> fin_cases j <;>
          simp [f, p, hnba, hnda, hndb] at hij hadj ⊢
    omega
  have hno_univ : ∀ u : α, ∃ v : α, Gᶜ.Adj u v := by
    intro u
    by_contra hall
    push Not at hall
    have hecc1 : G.eccent u ≤ 1 := by
      rw [SimpleGraph.eccent_le_iff]
      intro v
      by_cases hvu : v = u
      · subst hvu; simp
      · have huv : G.Adj u v := by
          by_contra hno
          exact hall v ⟨Ne.symm hvu, hno⟩
        exact edist_le_one_of_adj huv
    have hrad1 : G.radius ≤ 1 := G.radius_le_eccent.trans hecc1
    rw [radius_eq_coe_toNat hG, hrad] at hrad1
    exact absurd hrad1 (by decide)
  have hcard3 : 3 ≤ Fintype.card α := three_le_card_of_two_le_radius hG (by omega)
  obtain ⟨A, B, hAne, hBne, hdisj, hunion, hjoin⟩ :=
    cograph_join_of_connected hG (by omega) hp4
  have hreach_same_side : ∀ {x y : α}, Gᶜ.Reachable x y → (x ∈ A ↔ y ∈ A) := by
    intro x y ⟨p⟩
    induction p with
    | nil => exact Iff.rfl
    | @cons u v w huv _ ih =>
        have hstep : u ∈ A ↔ v ∈ A := by
          have huAB : u ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ u
          have hvAB : v ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ v
          rcases Finset.mem_union.mp huAB with huA | huB <;>
            rcases Finset.mem_union.mp hvAB with hvA | hvB
          · exact iff_of_true huA hvA
          · exact (huv.2 (hjoin u huA v hvB)).elim
          · exact (huv.2 (hjoin v hvA u huB).symm).elim
          · exact iff_of_false (Finset.disjoint_right.mp hdisj huB)
              (Finset.disjoint_right.mp hdisj hvB)
        exact hstep.trans ih
  have hcompl_tri_free : ∀ a b d : α, Gᶜ.Adj a b → Gᶜ.Adj a d → ¬ Gᶜ.Adj b d := by
    intro a b d hab had hbd
    have hreach_ab : Gᶜ.Reachable a b := hab.reachable
    have hreach_ad : Gᶜ.Reachable a d := had.reachable
    have hc_exists : ∃ c : α, G.Adj c a ∧ G.Adj c b ∧ G.Adj c d := by
      have haAB : a ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ a
      rcases Finset.mem_union.mp haAB with haA | haB
      · have hbA : b ∈ A := (hreach_same_side hreach_ab).mp haA
        have hdA : d ∈ A := (hreach_same_side hreach_ad).mp haA
        obtain ⟨c, hcB⟩ := hBne
        exact ⟨c, (hjoin a haA c hcB).symm, (hjoin b hbA c hcB).symm, (hjoin d hdA c hcB).symm⟩
      · have haNotA : a ∉ A := Finset.disjoint_right.mp hdisj haB
        have hbNotA : b ∉ A := mt (hreach_same_side hreach_ab).mpr haNotA
        have hdNotA : d ∉ A := mt (hreach_same_side hreach_ad).mpr haNotA
        have hbB : b ∈ B := by
          have hv : b ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ b
          exact (Finset.mem_union.mp hv).resolve_left hbNotA
        have hdB : d ∈ B := by
          have hv : d ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ d
          exact (Finset.mem_union.mp hv).resolve_left hdNotA
        obtain ⟨c, hcA⟩ := hAne
        exact ⟨c, hjoin c hcA a haB, hjoin c hcA b hbB, hjoin c hcA d hdB⟩
    obtain ⟨c, hca, hcb, hcd⟩ := hc_exists
    rcases hno_claw c a b d hab.1 had.1 hbd.1 hca hcb hcd with h | h | h
    · exact hab.2 h
    · exact had.2 h
    · exact hbd.2 h
  let comp : α → Finset α := fun u => Finset.univ.filter (fun v => Gᶜ.Reachable u v)
  have hmem_comp : ∀ u v : α, v ∈ comp u ↔ Gᶜ.Reachable u v := by
    intro u v; simp [comp]
  have hcomp_self : ∀ u : α, u ∈ comp u := fun u => (hmem_comp u u).mpr (Reachable.refl u)
  have hcomp_eq : ∀ {u v : α}, Gᶜ.Reachable u v → comp u = comp v := by
    intro u v huv
    ext w
    simp only [hmem_comp]
    exact ⟨fun huw => huv.symm.trans huw, fun hvw => huv.trans hvw⟩
  have hcomp_eq_iff : ∀ u v : α, comp u = comp v ↔ Gᶜ.Reachable u v := by
    intro u v
    refine ⟨fun h => ?_, hcomp_eq⟩
    have hv : v ∈ comp u := h ▸ hcomp_self v
    exact (hmem_comp u v).mp hv
  let comps : Finset (Finset α) := Finset.univ.image comp
  have hcomp_mem_comps : ∀ u : α, comp u ∈ comps := fun u =>
    Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
  let k : ℕ := comps.card
  have hk2 : 2 ≤ k := by
    obtain ⟨a, haA⟩ := hAne
    obtain ⟨b, hbB⟩ := hBne
    have hne : comp a ≠ comp b := by
      intro heq
      have hreach : Gᶜ.Reachable a b := (hcomp_eq_iff a b).mp heq
      exact Finset.disjoint_right.mp hdisj hbB ((hreach_same_side hreach).mp haA)
    have hsub : ({comp a, comp b} : Finset (Finset α)) ⊆ comps := by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl <;> exact hcomp_mem_comps _
    calc 2 = ({comp a, comp b} : Finset (Finset α)).card := (Finset.card_pair hne).symm
      _ ≤ comps.card := Finset.card_le_card hsub
  have hcomp_bipart : ∀ C ∈ comps,
      ∃ X Y : Finset α, X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ X ∪ Y = C ∧
        ∀ x ∈ X, ∀ y ∈ Y, Gᶜ.Adj x y := by
    intro C hC
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hC
    have hconn_C : (Gᶜ.induce ((comp u : Finset α) : Set α)).Connected := by
      have : Nonempty ↥((comp u : Finset α) : Set α) := ⟨⟨u, hcomp_self u⟩⟩
      refine ⟨fun x y => ?_⟩
      have hreach : Gᶜ.Reachable x.1 y.1 :=
        ((hmem_comp u x.1).mp x.2).symm.trans ((hmem_comp u y.1).mp y.2)
      obtain ⟨p⟩ := hreach
      have hp_mem : ∀ z ∈ p.support, z ∈ ((comp u : Finset α) : Set α) := by
        intro z hz
        have hxz : Gᶜ.Reachable x.1 z := ⟨p.takeUntil z hz⟩
        exact (hmem_comp u z).mpr (((hmem_comp u x.1).mp x.2).trans hxz)
      exact ⟨p.induce ((comp u : Finset α) : Set α) hp_mem⟩
    have hcard_C : 2 ≤ Fintype.card ↥((comp u : Finset α) : Set α) := by
      have hcard_eq : Fintype.card ↥((comp u : Finset α) : Set α) = (comp u).card :=
        Fintype.card_coe (comp u)
      rw [hcard_eq]
      obtain ⟨v, huv⟩ := hno_univ u
      have hv_mem : v ∈ comp u := (hmem_comp u v).mpr huv.reachable
      have hsub : ({u, v} : Finset α) ⊆ comp u := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwu | hwv
        · exact hwu ▸ hcomp_self u
        · exact hwv ▸ hv_mem
      calc 2 = ({u, v} : Finset α).card := (Finset.card_pair huv.1).symm
        _ ≤ (comp u).card := Finset.card_le_card hsub
    have hp4_C : ¬ HasInducedPath (Gᶜ.induce ((comp u : Finset α) : Set α)) 4 := by
      rintro ⟨g, hginj, hgadj⟩
      apply hp4
      rw [← hasInducedPath_four_compl_iff]
      exact ⟨fun i => (g i).1, fun i j h => hginj (Subtype.ext h), hgadj⟩
    obtain ⟨X₀, Y₀, hX₀ne, hY₀ne, hX₀Y₀disj, hX₀Y₀union, hX₀Y₀join⟩ :=
      cograph_join_of_connected hconn_C hcard_C hp4_C
    refine ⟨X₀.image Subtype.val, Y₀.image Subtype.val, hX₀ne.image _, hY₀ne.image _, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro w hwX hwY
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hwX
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hwY
      exact Finset.disjoint_left.mp hX₀Y₀disj hx (Subtype.ext hxy ▸ hy)
    · ext w
      simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨x, -, rfl⟩ | ⟨y, -, rfl⟩)
        · exact x.2
        · exact y.2
      · intro hw
        have hmem : (⟨w, hw⟩ : ↥((comp u : Finset α) : Set α)) ∈ X₀ ∪ Y₀ := by
          rw [hX₀Y₀union]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hmem with h | h
        · exact Or.inl ⟨⟨w, hw⟩, h, rfl⟩
        · exact Or.inr ⟨⟨w, hw⟩, h, rfl⟩
    · intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      exact hX₀Y₀join x' hx' y' hy'
  choose X Y hXne hYne hXYdisj hXYunion hXYjoin using hcomp_bipart
  let Yof : Finset α → Finset α := fun C => if h : C ∈ comps then Y C h else ∅
  have hYof_eq : ∀ C (hC : C ∈ comps), Yof C = Y C hC := fun C hC => dite_eq_left hC
  let e : ↥(comps : Set (Finset α)) ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe comps)
  let f : α → Fin k × Bool := fun u => (e ⟨comp u, hcomp_mem_comps u⟩, decide (u ∈ Yof (comp u)))
  refine ⟨k, hk2, f, ?_, ?_⟩
  · rintro ⟨i, b⟩
    let Csub := e.symm i
    let C : Finset α := Csub.1
    have hC : C ∈ comps := Csub.2
    have hcomp_of_mem : ∀ u ∈ C, comp u = C := by
      intro u huC
      obtain ⟨w, -, hwC⟩ := Finset.mem_image.mp hC
      have hwu : Gᶜ.Reachable w u := (hmem_comp w u).mp (hwC.symm ▸ huC)
      exact (hcomp_eq hwu).symm.trans hwC
    cases b with
    | false =>
        obtain ⟨u, huX⟩ := hXne C hC
        have huC : u ∈ C := hXYunion C hC ▸ Finset.mem_union_left _ huX
        have hcomp_u : comp u = C := hcomp_of_mem u huC
        refine ⟨u, Prod.ext ?_ ?_⟩
        · dsimp [f]
          have hsub : (⟨comp u, hcomp_mem_comps u⟩ : ↥(comps : Set (Finset α))) = Csub :=
            Subtype.ext hcomp_u
          rw [hsub]
          exact e.apply_symm_apply i
        · dsimp [f]
          rw [hcomp_u, hYof_eq C hC, decide_eq_false_iff_not]
          exact Finset.disjoint_left.mp (hXYdisj C hC) huX
    | true =>
        obtain ⟨u, huY⟩ := hYne C hC
        have huC : u ∈ C := hXYunion C hC ▸ Finset.mem_union_right _ huY
        have hcomp_u : comp u = C := hcomp_of_mem u huC
        refine ⟨u, Prod.ext ?_ ?_⟩
        · dsimp [f]
          have hsub : (⟨comp u, hcomp_mem_comps u⟩ : ↥(comps : Set (Finset α))) = Csub :=
            Subtype.ext hcomp_u
          rw [hsub]
          exact e.apply_symm_apply i
        · dsimp [f]
          rw [hcomp_u, hYof_eq C hC, decide_eq_true_iff]
          exact huY
  · intro u v
    by_cases hcomp_uv : comp u = comp v
    · have hf1 : (f u).1 = (f v).1 := by
        dsimp [f]
        congr 1
        exact Subtype.ext hcomp_uv
      have hnot_cock : ¬ (cocktailGraph k).Adj (f u) (f v) := by
        simp [cocktailGraph, hf1]
      have hC : comp u ∈ comps := hcomp_mem_comps u
      have hv_in : v ∈ comp u := hcomp_uv ▸ hcomp_self v
      have hfu2 : (f u).2 = decide (u ∈ Y (comp u) hC) := by
        dsimp [f]; rw [hYof_eq (comp u) hC]
      have hfv2 : (f v).2 = decide (v ∈ Y (comp u) hC) := by
        dsimp [f]; rw [← hcomp_uv, hYof_eq (comp u) hC]
      have hX_indep : ∀ a ∈ X (comp u) hC, ∀ b ∈ X (comp u) hC, ¬ Gᶜ.Adj a b := by
        intro a ha b hb hab
        obtain ⟨y, hy⟩ := hYne (comp u) hC
        exact hcompl_tri_free a b y hab (hXYjoin (comp u) hC a ha y hy)
          (hXYjoin (comp u) hC b hb y hy)
      have hY_indep : ∀ a ∈ Y (comp u) hC, ∀ b ∈ Y (comp u) hC, ¬ Gᶜ.Adj a b := by
        intro a ha b hb hab
        obtain ⟨x, hx⟩ := hXne (comp u) hC
        exact hcompl_tri_free a b x hab (hXYjoin (comp u) hC x hx a ha).symm
          (hXYjoin (comp u) hC x hx b hb).symm
      have hu_mem : u ∈ X (comp u) hC ∨ u ∈ Y (comp u) hC := by
        have h : u ∈ X (comp u) hC ∪ Y (comp u) hC := by
          rw [hXYunion (comp u) hC]; exact hcomp_self u
        exact Finset.mem_union.mp h
      have hv_mem : v ∈ X (comp u) hC ∨ v ∈ Y (comp u) hC := by
        have h : v ∈ X (comp u) hC ∪ Y (comp u) hC := by
          rw [hXYunion (comp u) hC]; exact hv_in
        exact Finset.mem_union.mp h
      constructor
      · intro huv
        refine ⟨huv.ne, Or.inl ?_⟩
        apply Prod.ext hf1
        rw [hfu2, hfv2]
        rcases hu_mem with huX | huY <;> rcases hv_mem with hvX | hvY
        · have huNotY : u ∉ Y (comp u) hC := Finset.disjoint_left.mp (hXYdisj (comp u) hC) huX
          have hvNotY : v ∉ Y (comp u) hC := Finset.disjoint_left.mp (hXYdisj (comp u) hC) hvX
          simp [huNotY, hvNotY]
        · exact ((hXYjoin (comp u) hC u huX v hvY).2 huv).elim
        · exact ((hXYjoin (comp u) hC v hvX u huY).2 huv.symm).elim
        · simp [huY, hvY]
      · rintro ⟨huv_ne, hfeq | hcock⟩
        · have h2eq : (f u).2 = (f v).2 := congrArg Prod.snd hfeq
          rw [hfu2, hfv2] at h2eq
          by_contra hnadj
          have hc_adj : Gᶜ.Adj u v := ⟨huv_ne, hnadj⟩
          rcases hu_mem with huX | huY <;> rcases hv_mem with hvX | hvY
          · exact hX_indep u huX v hvX hc_adj
          · have huNotY : u ∉ Y (comp u) hC := Finset.disjoint_left.mp (hXYdisj (comp u) hC) huX
            simp [huNotY, hvY] at h2eq
          · have hvNotY : v ∉ Y (comp u) hC := Finset.disjoint_left.mp (hXYdisj (comp u) hC) hvX
            simp [huY, hvNotY] at h2eq
          · exact hY_indep u huY v hvY hc_adj
        · exact (hnot_cock hcock).elim
    · have huv_ne : u ≠ v := fun h => hcomp_uv (congrArg comp h)
      have hcock : (cocktailGraph k).Adj (f u) (f v) := by
        intro hf1
        apply hcomp_uv
        exact congrArg Subtype.val (e.injective hf1)
      have huv_adj : G.Adj u v := by
        by_contra hnadj
        exact hcomp_uv ((hcomp_eq_iff u v).mpr (SimpleGraph.Adj.reachable ⟨huv_ne, hnadj⟩))
      exact ⟨fun _ => ⟨huv_ne, Or.inr hcock⟩, fun _ => huv_adj⟩

end ExtremalS2

/-! ### 2. Reusable induced dominating `C_{2s}` machinery for `s ≥ 3` -/

section CycleMachinery

/-- Triangle inequality for `SimpleGraph.dist` in a connected graph. -/
lemma dist_triangle_of_connected {α : Type*} {G : SimpleGraph α} (hG : G.Connected)
    (u v w : α) : G.dist u w ≤ G.dist u v + G.dist v w := by
  have h : G.edist u w ≤ G.edist u v + G.edist v w := G.edist_triangle
  rw [← (hG.preconnected u w).coe_dist_eq_edist,
      ← (hG.preconnected u v).coe_dist_eq_edist,
      ← (hG.preconnected v w).coe_dist_eq_edist] at h
  exact_mod_cast h

/-- Helper on `ZMod m` (`m ≥ 3`): `j = i + 1` iff either `i.val + 1 = j.val` or
`i.val = m - 1 ∧ j.val = 0`. -/
lemma zmod_eq_add_one_iff {m : ℕ} (hm : 3 ≤ m) (i j : ZMod m) :
    j = i + 1 ↔ i.val + 1 = j.val ∨ (i.val = m - 1 ∧ j.val = 0) := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have hi : i.val < m := ZMod.val_lt i
  have hj : j.val < m := ZMod.val_lt j
  have h1 : (1 : ZMod m).val = 1 := ZMod.val_one m
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_add, h1] at hv
    by_cases hlt : i.val + 1 < m
    · left; rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · right
      have him : i.val + 1 = m := by omega
      rw [him, Nat.mod_self] at hv
      omega
  · rintro (h | ⟨hi', hj'⟩)
    · apply ZMod.val_injective m
      rw [ZMod.val_add, h1, Nat.mod_eq_of_lt (by omega)]
      omega
    · apply ZMod.val_injective m
      rw [ZMod.val_add, h1, hi', hj']
      have : m - 1 + 1 = m := by omega
      rw [this, Nat.mod_self]

/-- Distance along an induced cycle `c : ZMod m → α` is at most distance in `cycleGraph m`. -/
lemma induced_cycle_dist_le {α : Type*} {G : SimpleGraph α} {m : ℕ} (hm : 3 ≤ m)
    (hG : G.Connected) {c : ZMod m → α}
    (hc_adj : ∀ i j : ZMod m, G.Adj (c i) (c j) ↔ (cycleGraph m).Adj i j)
    (i j : ZMod m) :
    G.dist (c i) (c j) ≤ (cycleGraph m).dist i j := by
  have hed : G.edist (c i) (c j) ≤ (cycleGraph m).edist i j := by
    rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    apply le_sInf
    rintro _ ⟨p, rfl⟩
    let φ : cycleGraph m →g G := ⟨c, fun h => (hc_adj _ _).mpr h⟩
    exact sInf_le ⟨p.map φ, by simp⟩
  rw [← (hG.preconnected (c i) (c j)).coe_dist_eq_edist,
    ← ((cycleGraph_connected hm).preconnected i j).coe_dist_eq_edist] at hed
  exact_mod_cast hed

/-- From a minimum CDS `D` inducing `P_{2s-2}` (`s ≥ 3`) when `tree(G) = 2s - 1`, we obtain an
induced `2s`-cycle `c : ZMod (2 * s) → α` whose every `(2s - 2)`-arc is a minimum CDS of `G`. -/
lemma exists_induced_dominating_cycle {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {s : ℕ} (hs : 3 ≤ s)
    (htree : largestInducedTreeSize G = 2 * s - 1)
    {D : Finset α} (hD : IsMinCDS G D)
    (q : Fin (2 * s - 2) → α) (hq_inj : Function.Injective q)
    (hq_img : Finset.univ.image q = D)
    (hq_adj : ∀ i j : Fin (2 * s - 2), G.Adj (q i) (q j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    ∃ c : ZMod (2 * s) → α, Function.Injective c ∧
      (∀ i j : ZMod (2 * s), G.Adj (c i) (c j) ↔ (cycleGraph (2 * s)).Adj i j) ∧
      ∀ r : ZMod (2 * s),
        IsMinCDS G ((Finset.univ : Finset (Fin (2 * s - 2))).image
          (fun k => c (r + (k.val : ZMod (2 * s))))) := by
  have : NeZero (2 * s) := ⟨by omega⟩
  have hDcard : D.card = 2 * s - 2 := by
    rw [← hq_img, Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin]
  have hq_mem : ∀ i : Fin (2 * s - 2), q i ∈ D := fun i =>
    hq_img ▸ Finset.mem_image_of_mem q (Finset.mem_univ i)
  let e0 : Fin (2 * s - 2) := ⟨0, by omega⟩
  let e1 : Fin (2 * s - 2) := ⟨2 * s - 3, by omega⟩
  have hconn_erase0 : (G.induce ((D.erase (q e0) : Finset α) : Set α)).Connected := by
    have hq1_mem : q ⟨1, by omega⟩ ∈ D.erase (q e0) :=
      Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (hq_inj h); dsimp [e0] at this; omega,
        hq_mem _⟩
    have : Nonempty ↥((D.erase (q e0) : Finset α) : Set α) := ⟨⟨q ⟨1, by omega⟩, hq1_mem⟩⟩
    have hmem_pos : ∀ k : ℕ, 1 ≤ k → (hk : k < 2 * s - 2) → q ⟨k, hk⟩ ∈ D.erase (q e0) := by
      intro k hk1 hk
      refine Finset.mem_erase.mpr ⟨fun h => ?_, hq_mem _⟩
      have := congrArg Fin.val (hq_inj h)
      dsimp [e0] at this
      omega
    have hreach : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hk : k < 2 * s - 2) →
        (G.induce ((D.erase (q e0) : Finset α) : Set α)).Reachable
          ⟨q ⟨1, by omega⟩, hq1_mem⟩ ⟨q ⟨k, hk⟩, hmem_pos k hk1 hk⟩ := by
      intro k hk1 hk
      induction k with
      | zero => omega
      | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0; exact Reachable.refl _
          · have ih' := ih (by omega) (by omega)
            have hstep : (G.induce ((D.erase (q e0) : Finset α) : Set α)).Adj
                ⟨q ⟨k, by omega⟩, hmem_pos k (by omega) (by omega)⟩
                ⟨q ⟨k + 1, hk⟩, hmem_pos (k + 1) hk1 hk⟩ := (hq_adj _ _).mpr (Or.inl rfl)
            exact ih'.trans hstep.reachable
    refine ⟨fun x y => ?_⟩
    have hto : ∀ z : ↥((D.erase (q e0) : Finset α) : Set α),
        (G.induce ((D.erase (q e0) : Finset α) : Set α)).Reachable
          ⟨q ⟨1, by omega⟩, hq1_mem⟩ z := by
      intro ⟨z, hz⟩
      obtain ⟨hzne, hzD⟩ := Finset.mem_erase.mp hz
      rw [← hq_img] at hzD
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hzD
      have hi1 : 1 ≤ i.val := by
        by_contra h0
        apply hzne
        congr 1
        exact Fin.ext (by dsimp [e0]; omega)
      exact hreach i.val hi1 i.isLt
    exact (hto x).symm.trans (hto y)
  have hconn_erase1 : (G.induce ((D.erase (q e1) : Finset α) : Set α)).Connected := by
    have hq0_mem : q e0 ∈ D.erase (q e1) :=
      Finset.mem_erase.mpr ⟨fun h => by
        have := congrArg Fin.val (hq_inj h); dsimp [e0, e1] at this; omega, hq_mem _⟩
    have : Nonempty ↥((D.erase (q e1) : Finset α) : Set α) := ⟨⟨q e0, hq0_mem⟩⟩
    have hmem_lt : ∀ k : ℕ, (hk : k < 2 * s - 3) → q ⟨k, by omega⟩ ∈ D.erase (q e1) := by
      intro k hk
      refine Finset.mem_erase.mpr ⟨fun h => ?_, hq_mem _⟩
      have := congrArg Fin.val (hq_inj h)
      dsimp [e1] at this
      omega
    have hreach : ∀ k : ℕ, (hk : k < 2 * s - 3) →
        (G.induce ((D.erase (q e1) : Finset α) : Set α)).Reachable
          ⟨q e0, hq0_mem⟩ ⟨q ⟨k, by omega⟩, hmem_lt k hk⟩ := by
      intro k hk
      induction k with
      | zero => exact Reachable.refl _
      | succ k ih =>
          have ih' := ih (by omega)
          have hstep : (G.induce ((D.erase (q e1) : Finset α) : Set α)).Adj
              ⟨q ⟨k, by omega⟩, hmem_lt k (by omega)⟩
              ⟨q ⟨k + 1, by omega⟩, hmem_lt (k + 1) hk⟩ := (hq_adj _ _).mpr (Or.inl rfl)
          exact ih'.trans hstep.reachable
    refine ⟨fun x y => ?_⟩
    have hto : ∀ z : ↥((D.erase (q e1) : Finset α) : Set α),
        (G.induce ((D.erase (q e1) : Finset α) : Set α)).Reachable ⟨q e0, hq0_mem⟩ z := by
      intro ⟨z, hz⟩
      obtain ⟨hzne, hzD⟩ := Finset.mem_erase.mp hz
      rw [← hq_img] at hzD
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hzD
      have hilt : i.val < 2 * s - 3 := by
        by_contra hge
        apply hzne
        congr 1
        exact Fin.ext (by dsimp [e1]; omega)
      exact hreach i.val hilt
    exact (hto x).symm.trans (hto y)
  obtain ⟨y₀, hy₀_notD, hy₀_adj⟩ :=
    hD.exists_private_neighbor (by omega) (hq_mem e0) hconn_erase0
  obtain ⟨y₁, hy₁_notD, hy₁_adj⟩ :=
    hD.exists_private_neighbor (by omega) (hq_mem e1) hconn_erase1
  have hy₀_ne_y₁ : y₀ ≠ y₁ := by
    intro heq
    have h1 : G.Adj y₀ (q e1) := heq ▸ (hy₁_adj (q e1) (hq_mem e1)).mpr rfl
    have h2 : q e1 = q e0 := (hy₀_adj (q e1) (hq_mem e1)).mp h1
    have h3 := congrArg Fin.val (hq_inj h2)
    dsimp [e0, e1] at h3
    omega
  have hy₀_adj_y₁ : G.Adj y₀ y₁ := by
    by_contra hnadj
    let p : Fin (2 * s) → α := fun i =>
      if i.val = 0 then y₀
      else if h : i.val ≤ 2 * s - 2 then q ⟨i.val - 1, by omega⟩
      else y₁
    have hp_inj : Function.Injective p := by
      intro i j hij
      apply Fin.ext
      dsimp [p] at hij
      split_ifs at hij with hi0 hj0 hi1 hj1 hj0' hj1'
      · omega
      · exact (hy₀_notD (hij ▸ hq_mem _)).elim
      · exact (hy₀_ne_y₁ hij).elim
      · exact (hy₀_notD (hij.symm ▸ hq_mem _)).elim
      · have := congrArg Fin.val (hq_inj hij); dsimp at this; omega
      · exact (hy₁_notD (hij ▸ hq_mem _)).elim
      · exact (hy₀_ne_y₁ hij.symm).elim
      · exact (hy₁_notD (hij.symm ▸ hq_mem _)).elim
      · omega
    have hp_adj : ∀ i j : Fin (2 * s), G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
      intro i j
      dsimp [p]
      split_ifs with hi0 hj0 hi1 hj1 hj0' hj1'
      · simp [hi0, hj0]
      · rw [hy₀_adj _ (hq_mem _)]
        constructor
        · intro h; have := congrArg Fin.val (hq_inj h); dsimp [e0] at this; omega
        · intro h; congr 1; exact Fin.ext (by dsimp [e0]; omega)
      · simp [hnadj]; omega
      · rw [SimpleGraph.adj_comm, hy₀_adj _ (hq_mem _)]
        constructor
        · intro h; have := congrArg Fin.val (hq_inj h); dsimp [e0] at this; omega
        · intro h; congr 1; exact Fin.ext (by dsimp [e0]; omega)
      · rw [hq_adj]; dsimp; omega
      · rw [SimpleGraph.adj_comm, hy₁_adj _ (hq_mem _)]
        constructor
        · intro h; have := congrArg Fin.val (hq_inj h); dsimp [e1] at this; omega
        · intro h; congr 1; exact Fin.ext (by dsimp [e1]; omega)
      · simp [SimpleGraph.adj_comm, hnadj]; omega
      · rw [hy₁_adj _ (hq_mem _)]
        constructor
        · intro h; have := congrArg Fin.val (hq_inj h); dsimp [e1] at this; omega
        · intro h; congr 1; exact Fin.ext (by dsimp [e1]; omega)
      · simp; omega
    have h2s : 2 * s ≤ largestInducedTreeSize G :=
      HasInducedPath.le_largestInducedTreeSize ⟨p, hp_inj, hp_adj⟩
    omega
  let c : ZMod (2 * s) → α := fun i =>
    if h : i.val < 2 * s - 2 then q ⟨i.val, h⟩
    else if i.val = 2 * s - 2 then y₁
    else y₀
  have hc_inj : Function.Injective c := by
    intro i j hij
    apply ZMod.val_injective (2 * s)
    have hi : i.val < 2 * s := ZMod.val_lt i
    have hj : j.val < 2 * s := ZMod.val_lt j
    dsimp [c] at hij
    split_ifs at hij with hi1 hj1 hi2 hj2 hj1' hj2'
    · exact congrArg Fin.val (hq_inj hij)
    · exact (hy₁_notD (hij ▸ hq_mem _)).elim
    · exact (hy₀_notD (hij ▸ hq_mem _)).elim
    · exact (hy₁_notD (hij.symm ▸ hq_mem _)).elim
    · omega
    · exact (hy₀_ne_y₁ hij.symm).elim
    · exact (hy₀_notD (hij.symm ▸ hq_mem _)).elim
    · exact (hy₀_ne_y₁ hij).elim
    · omega
  have hc_adj : ∀ i j : ZMod (2 * s), G.Adj (c i) (c j) ↔ (cycleGraph (2 * s)).Adj i j := by
    intro i j
    have hi : i.val < 2 * s := ZMod.val_lt i
    have hj : j.val < 2 * s := ZMod.val_lt j
    have hne_iff : i ≠ j ↔ i.val ≠ j.val := (ZMod.val_injective (2 * s)).ne_iff.symm
    have hcyc : (cycleGraph (2 * s)).Adj i j ↔
        i.val ≠ j.val ∧
          ((i.val + 1 = j.val ∨ (i.val = 2 * s - 1 ∧ j.val = 0)) ∨
           (j.val + 1 = i.val ∨ (j.val = 2 * s - 1 ∧ i.val = 0))) := by
      change (i ≠ j ∧ (j = i + 1 ∨ i = j + 1)) ↔ _
      rw [hne_iff, zmod_eq_add_one_iff (by omega) i j, zmod_eq_add_one_iff (by omega) j i]
    rw [hcyc]
    dsimp [c]
    split_ifs with hi1 hj1 hi2 hj2 hj1' hj2'
    · rw [hq_adj]; dsimp; omega
    · rw [SimpleGraph.adj_comm, hy₁_adj _ (hq_mem _)]
      constructor
      · intro h; have := congrArg Fin.val (hq_inj h); dsimp [e1] at this; omega
      · intro h; congr 1; exact Fin.ext (by dsimp [e1]; omega)
    · rw [SimpleGraph.adj_comm, hy₀_adj _ (hq_mem _)]
      constructor
      · intro h; have := congrArg Fin.val (hq_inj h); dsimp [e0] at this; omega
      · intro h; congr 1; exact Fin.ext (by dsimp [e0]; omega)
    · rw [hy₁_adj _ (hq_mem _)]
      constructor
      · intro h; have := congrArg Fin.val (hq_inj h); dsimp [e1] at this; omega
      · intro h; congr 1; exact Fin.ext (by dsimp [e1]; omega)
    · simp; omega
    · simp [hy₀_adj_y₁.symm]; omega
    · rw [hy₀_adj _ (hq_mem _)]
      constructor
      · intro h; have := congrArg Fin.val (hq_inj h); dsimp [e0] at this; omega
      · intro h; congr 1; exact Fin.ext (by dsimp [e0]; omega)
    · simp [hy₀_adj_y₁]; omega
    · simp; omega
  -- Rotation Lemma: every `(2s - 2)`-arc is a minimum CDS.
  let Darc : ZMod (2 * s) → Finset α := fun r =>
    (Finset.univ : Finset (Fin (2 * s - 2))).image (fun k => c (r + (k.val : ZMod (2 * s))))
  have hDarc_inj : ∀ r : ZMod (2 * s),
      Function.Injective (fun k : Fin (2 * s - 2) => c (r + (k.val : ZMod (2 * s)))) := by
    intro r k₁ k₂ h
    have h1 := hc_inj h
    have h2 : (k₁.val : ZMod (2 * s)) = (k₂.val : ZMod (2 * s)) := by
      have := congrArg (fun x => x - r) h1
      simpa using this
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
    exact Fin.ext hv
  have hDarc_card : ∀ r : ZMod (2 * s), (Darc r).card = 2 * s - 2 := fun r => by
    rw [Finset.card_image_of_injective _ (hDarc_inj r), Finset.card_univ, Fintype.card_fin]
  have hDarc_mem : ∀ r : ZMod (2 * s), ∀ k : Fin (2 * s - 2),
      c (r + (k.val : ZMod (2 * s))) ∈ Darc r := fun r k =>
    Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hDarc_conn : ∀ r : ZMod (2 * s), (G.induce ((Darc r : Finset α) : Set α)).Connected := by
    intro r
    have h0 : c (r + ((0 : ℕ) : ZMod (2 * s))) ∈ Darc r := hDarc_mem r ⟨0, by omega⟩
    have : Nonempty ↥((Darc r : Finset α) : Set α) := ⟨⟨c (r + ((0 : ℕ) : ZMod (2 * s))), h0⟩⟩
    have hreach : ∀ k : ℕ, (hk : k < 2 * s - 2) →
        (G.induce ((Darc r : Finset α) : Set α)).Reachable
          ⟨c (r + ((0 : ℕ) : ZMod (2 * s))), h0⟩
          ⟨c (r + (k : ZMod (2 * s))), hDarc_mem r ⟨k, hk⟩⟩ := by
      intro k hk
      induction k with
      | zero => exact Reachable.refl _
      | succ k ih =>
          have ih' := ih (by omega)
          have hstep : (G.induce ((Darc r : Finset α) : Set α)).Adj
              ⟨c (r + (k : ZMod (2 * s))), hDarc_mem r ⟨k, by omega⟩⟩
              ⟨c (r + ((k + 1 : ℕ) : ZMod (2 * s))), hDarc_mem r ⟨k + 1, hk⟩⟩ := by
            change G.Adj (c (r + (k : ZMod (2 * s)))) (c (r + ((k + 1 : ℕ) : ZMod (2 * s))))
            rw [hc_adj]
            simpa [Nat.cast_add, add_assoc] using
              cycleGraph_adj_add_one (by omega : 3 ≤ 2 * s) (r + (k : ZMod (2 * s)))
          exact ih'.trans hstep.reachable
    refine ⟨fun x y => ?_⟩
    have hto : ∀ z : ↥((Darc r : Finset α) : Set α),
        (G.induce ((Darc r : Finset α) : Set α)).Reachable
          ⟨c (r + ((0 : ℕ) : ZMod (2 * s))), h0⟩ z := by
      intro ⟨z, hz⟩
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
      exact hreach k.val k.isLt
    exact (hto x).symm.trans (hto y)
  have hDarc0 : Darc 0 = D := by
    rw [← hq_img]
    ext z
    simp only [Darc, Finset.mem_image, Finset.mem_univ, true_and]
    refine exists_congr fun k => ?_
    have hkval : ((0 : ZMod (2 * s)) + (k.val : ZMod (2 * s))).val = k.val := by
      rw [zero_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hc_eq : c ((0 : ZMod (2 * s)) + (k.val : ZMod (2 * s))) = q k := by
      dsimp [c]
      rw [dite_eq_left (hkval.symm ▸ k.isLt)]
      congr 1
      exact Fin.ext hkval
    rw [hc_eq]
  have hstep_rot : ∀ r : ZMod (2 * s), IsMinCDS G (Darc r) → IsMinCDS G (Darc (r + 1)) := by
    intro r hr
    have hdom : ∀ v : α, v ∈ Darc (r + 1) ∨ ∃ d ∈ Darc (r + 1), G.Adj v d := by
      intro v
      by_contra hnot
      push Not at hnot
      obtain ⟨hv_not, hv_nadj⟩ := hnot
      have hv_ne_cr : v ≠ c r := by
        intro heq
        subst heq
        have hmem1 : c (r + 1) ∈ Darc (r + 1) := by
          simpa using hDarc_mem (r + 1) ⟨0, by omega⟩
        exact hv_nadj (c (r + 1)) hmem1
          ((hc_adj r (r + 1)).mpr (cycleGraph_adj_add_one (by omega) r))
      have hcast_succ : ∀ n : ℕ, 1 ≤ n →
          (n : ZMod (2 * s)) = 1 + ((n - 1 : ℕ) : ZMod (2 * s)) := by
        intro n hn
        have hnat : n = 1 + (n - 1) := by omega
        calc (n : ZMod (2 * s)) = ((1 + (n - 1) : ℕ) : ZMod (2 * s)) := by rw [← hnat]
          _ = 1 + ((n - 1 : ℕ) : ZMod (2 * s)) := by push_cast; rfl
      have hv_not_Dr : v ∉ Darc r := by
        intro hvDr
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hvDr
        by_cases hk0 : k.val = 0
        · apply hv_ne_cr
          simp [hk0]
        · apply hv_not
          refine Finset.mem_image.mpr ⟨⟨k.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          congr 1
          rw [hcast_succ k.val (by omega), add_assoc]
      have hv_adj_cr : G.Adj v (c r) := by
        rcases hr.1.2.2 v with hvDr | ⟨d, hdDr, hvd⟩
        · exact (hv_not_Dr hvDr).elim
        · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hdDr
          by_cases hk0 : k.val = 0
          · simpa [hk0] using hvd
          · exfalso
            have hd_in : c (r + (k.val : ZMod (2 * s))) ∈ Darc (r + 1) := by
              refine Finset.mem_image.mpr ⟨⟨k.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              congr 1
              rw [hcast_succ k.val (by omega), add_assoc]
            exact hv_nadj _ hd_in hvd
      -- Build an induced `P_{2s}`: `v - c r - c(r+1) - ... - c(r + 2s - 2)`.
      let p : Fin (2 * s) → α := fun i =>
        if i.val = 0 then v else c (r + ((i.val - 1 : ℕ) : ZMod (2 * s)))
      have hp_mem_Dr1 : ∀ i : Fin (2 * s), 2 ≤ i.val →
          c (r + ((i.val - 1 : ℕ) : ZMod (2 * s))) ∈ Darc (r + 1) := by
        intro i hi
        refine Finset.mem_image.mpr ⟨⟨i.val - 2, by omega⟩, Finset.mem_univ _, ?_⟩
        congr 1
        have h := hcast_succ (i.val - 1) (by omega)
        have h2 : i.val - 1 - 1 = i.val - 2 := by omega
        rw [h2] at h
        rw [h, add_assoc]
      have hp_inj : Function.Injective p := by
        intro i j hij
        apply Fin.ext
        dsimp [p] at hij
        split_ifs at hij with hi0 hj0
        · omega
        · by_cases hj1 : j.val = 1
          · exact (hv_ne_cr (by simpa [hj1] using hij)).elim
          · exact (hv_not (hij ▸ hp_mem_Dr1 j (by omega))).elim
        · by_cases hi1 : i.val = 1
          · exact (hv_ne_cr (by simpa [hi1] using hij.symm)).elim
          · exact (hv_not (hij.symm ▸ hp_mem_Dr1 i (by omega))).elim
        · have h1 := hc_inj hij
          have h2 : ((i.val - 1 : ℕ) : ZMod (2 * s)) = ((j.val - 1 : ℕ) : ZMod (2 * s)) := by
            have := congrArg (fun x => x - r) h1
            simpa using this
          have hv := congrArg ZMod.val h2
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hv
          omega
      have hp_adj : ∀ i j : Fin (2 * s), G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
        intro i j
        dsimp [p]
        split_ifs with hi0 hj0 hj0'
        · simp [hi0, hj0]
        · by_cases hj1 : j.val = 1
          · simp [hi0, hj1, hv_adj_cr]
          · have hnot' : ¬ G.Adj v (c (r + ((j.val - 1 : ℕ) : ZMod (2 * s)))) :=
              hv_nadj _ (hp_mem_Dr1 j (by omega))
            simp [hnot']; omega
        · by_cases hi1 : i.val = 1
          · simp [hi1, hj0', hv_adj_cr.symm]
          · have hnot' : ¬ G.Adj (c (r + ((i.val - 1 : ℕ) : ZMod (2 * s)))) v := fun h =>
              hv_nadj _ (hp_mem_Dr1 i (by omega)) h.symm
            simp [hnot']; omega
        · rw [hc_adj]
          change (r + ((i.val - 1 : ℕ) : ZMod (2 * s)) ≠ r + ((j.val - 1 : ℕ) : ZMod (2 * s)) ∧
            (r + ((j.val - 1 : ℕ) : ZMod (2 * s)) = r + ((i.val - 1 : ℕ) : ZMod (2 * s)) + 1 ∨
             r + ((i.val - 1 : ℕ) : ZMod (2 * s)) = r + ((j.val - 1 : ℕ) : ZMod (2 * s)) + 1)) ↔ _
          have hshift : ∀ a b : ℕ, a < 2 * s - 1 → b < 2 * s - 1 →
              (r + (b : ZMod (2 * s)) = r + (a : ZMod (2 * s)) + 1 ↔ a + 1 = b) := by
            intro a b ha hb
            constructor
            · intro h
              have h' : (b : ZMod (2 * s)) = ((a + 1 : ℕ) : ZMod (2 * s)) := by
                have := congrArg (fun x => x - r) h
                simpa [Nat.cast_add, add_assoc] using this
              have hv := congrArg ZMod.val h'
              rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)] at hv
              omega
            · intro h; subst h; push_cast; ring
          have hne' : r + ((i.val - 1 : ℕ) : ZMod (2 * s)) ≠ r + ((j.val - 1 : ℕ) : ZMod (2 * s)) ↔
              i.val ≠ j.val := by
            constructor
            · intro h heq; exact h (by rw [heq])
            · intro h heq
              have h2 : ((i.val - 1 : ℕ) : ZMod (2 * s)) = ((j.val - 1 : ℕ) : ZMod (2 * s)) := by
                have := congrArg (fun x => x - r) heq; simpa using this
              have hv := congrArg ZMod.val h2
              rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)] at hv
              omega
          rw [hne', hshift (i.val - 1) (j.val - 1) (by omega) (by omega),
            hshift (j.val - 1) (i.val - 1) (by omega) (by omega)]
          omega
      have h2s : 2 * s ≤ largestInducedTreeSize G :=
        HasInducedPath.le_largestInducedTreeSize ⟨p, hp_inj, hp_adj⟩
      omega
    have hcds : IsCDS G (Darc (r + 1)) :=
      ⟨⟨c (r + 1), by simpa using hDarc_mem (r + 1) ⟨0, by omega⟩⟩, hDarc_conn (r + 1), hdom⟩
    refine ⟨hcds, fun D' hD' => ?_⟩
    rw [hDarc_card (r + 1), ← hDarc_card r]
    exact hr.2 D' hD'
  have hrot_nat : ∀ n : ℕ, IsMinCDS G (Darc (n : ZMod (2 * s))) := by
    intro n
    induction n with
    | zero => simpa [hDarc0] using hD
    | succ n ih => simpa [Nat.cast_add] using hstep_rot (n : ZMod (2 * s)) ih
  refine ⟨c, hc_inj, hc_adj, fun r => ?_⟩
  simpa [ZMod.natCast_zmod_val] using hrot_nat r.val

/-- Fact 1: Every vertex outside the induced dominating `C_{2s}` has a neighbor outside any
adjacent pair `{c j, c (j + 1)}`. -/
lemma cycle_outside_not_sub_pair {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {s : ℕ} (hs : 3 ≤ s) {c : ZMod (2 * s) → α}
    (hrot : ∀ r : ZMod (2 * s),
      IsMinCDS G ((Finset.univ : Finset (Fin (2 * s - 2))).image
        (fun k => c (r + (k.val : ZMod (2 * s))))))
    {u : α} (hu : u ∉ Set.range c) (j : ZMod (2 * s)) :
    ∃ i : ZMod (2 * s), G.Adj u (c i) ∧ i ≠ j ∧ i ≠ j + 1 := by
  have : NeZero (2 * s) := ⟨by omega⟩
  have hdom := (hrot (j + 2)).1.2.2 u
  rcases hdom with hu_in | ⟨d, hd_in, hud⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hu_in
    exact (hu ⟨_, hk⟩).elim
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hd_in
    refine ⟨j + 2 + (k.val : ZMod (2 * s)), hud, ?_, ?_⟩
    · intro h
      have h0 : ((k.val + 2 : ℕ) : ZMod (2 * s)) = 0 := by
        have := congrArg (fun x => x - j) h
        push_cast
        simpa [add_assoc, add_comm, add_left_comm] using this
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · intro h
      have h0 : ((k.val + 1 : ℕ) : ZMod (2 * s)) = 0 := by
        have := congrArg (fun x => x - (j + 1)) h
        have h' : j + 2 + (k.val : ZMod (2 * s)) - (j + 1) = ((k.val + 1 : ℕ) : ZMod (2 * s)) := by
          push_cast; ring
        rw [h'] at this
        simpa using this
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
      omega

/-- Fact 2 (Broom Lemma): No vertex outside the induced `C_{2s}` can have exact cycle
neighborhood `{i - 1, i + 1}` when `tree(G) = 2s - 1`. -/
lemma cycle_outside_ne_two_gap {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {s : ℕ} (hs : 3 ≤ s)
    (htree : largestInducedTreeSize G = 2 * s - 1)
    {c : ZMod (2 * s) → α} (hc_inj : Function.Injective c)
    (hc_adj : ∀ i j : ZMod (2 * s), G.Adj (c i) (c j) ↔ (cycleGraph (2 * s)).Adj i j)
    {u : α} (hu : u ∉ Set.range c) (i : ZMod (2 * s)) :
    ¬ (∀ j : ZMod (2 * s), G.Adj u (c j) ↔ j = i - 1 ∨ j = i + 1) := by
  have : NeZero (2 * s) := ⟨by omega⟩
  intro hS
  let f : Fin (2 * s) → α := fun k =>
    if k.val < 2 * s - 1 then c (i + 2 + (k.val : ZMod (2 * s))) else u
  let p : Fin (2 * s) → Fin (2 * s) := fun k =>
    if k.val < 2 * s - 1 then ⟨k.val - 1, by omega⟩ else ⟨2 * s - 3, by omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    dsimp [f] at hab
    split_ifs at hab with ha hb
    · have h1 := hc_inj hab
      have h2 : (a.val : ZMod (2 * s)) = (b.val : ZMod (2 * s)) := by
        have := congrArg (fun x => x - (i + 2)) h1; simpa using this
      have hv := congrArg ZMod.val h2
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv
      exact hv
    · exact (hu ⟨_, hab⟩).elim
    · exact (hu ⟨_, hab.symm⟩).elim
    · omega
  have hlast_idx : i + 2 + ((2 * s - 3 : ℕ) : ZMod (2 * s)) = i - 1 := by
    have h2s : ((2 * s : ℕ) : ZMod (2 * s)) = 0 := ZMod.natCast_self (2 * s)
    have hnat : 2 + (2 * s - 3) + 1 = 2 * s := by omega
    have hcast : (2 : ZMod (2 * s)) + ((2 * s - 3 : ℕ) : ZMod (2 * s)) + 1 = 0 := by
      have : ((2 + (2 * s - 3) + 1 : ℕ) : ZMod (2 * s)) = 0 := by rw [hnat, h2s]
      simpa [Nat.cast_add] using this
    calc i + 2 + ((2 * s - 3 : ℕ) : ZMod (2 * s))
        = i + (2 + ((2 * s - 3 : ℕ) : ZMod (2 * s)) + 1) - 1 := by ring
      _ = i + 0 - 1 := by rw [hcast]
      _ = i - 1 := by ring
  have h2s : 2 * s ≤ largestInducedTreeSize G := by
    apply card_le_largestInducedTreeSize_of_parent (by omega) f p hfinj
    · intro k hk; dsimp [p]; split_ifs <;> dsimp <;> omega
    · intro k hk
      by_cases hk1 : k.val < 2 * s - 1
      · have hfk : f k = c (i + 2 + (k.val : ZMod (2 * s))) := ite_eq_left hk1
        have hpk : p k = ⟨k.val - 1, by omega⟩ := ite_eq_left hk1
        have hfpk : f (p k) = c (i + 2 + ((k.val - 1 : ℕ) : ZMod (2 * s))) := by
          rw [hpk]; exact ite_eq_left (by dsimp; omega)
        rw [hfk, hfpk, hc_adj]
        have hstep : i + 2 + (k.val : ZMod (2 * s)) =
            i + 2 + ((k.val - 1 : ℕ) : ZMod (2 * s)) + 1 := by
          have hnat : k.val = (k.val - 1) + 1 := by omega
          calc i + 2 + (k.val : ZMod (2 * s))
              = i + 2 + (((k.val - 1) + 1 : ℕ) : ZMod (2 * s)) := by rw [← hnat]
            _ = i + 2 + ((k.val - 1 : ℕ) : ZMod (2 * s)) + 1 := by push_cast; ring
        rw [hstep]
        exact (cycleGraph_adj_add_one (by omega) _).symm
      · have hfk : f k = u := ite_eq_right hk1
        have hpk : p k = ⟨2 * s - 3, by omega⟩ := ite_eq_right hk1
        have hfpk : f (p k) = c (i - 1) := by
          rw [hpk]; dsimp [f]; rw [ite_eq_left (by omega), hlast_idx]
        rw [hfk, hfpk, hS]
        exact Or.inl rfl
    · intro a b hba hadj
      apply Fin.ext
      by_cases ha : a.val < 2 * s - 1
      · have hb : b.val < 2 * s - 1 := by omega
        have hfa : f a = c (i + 2 + (a.val : ZMod (2 * s))) := ite_eq_left ha
        have hfb : f b = c (i + 2 + (b.val : ZMod (2 * s))) := ite_eq_left hb
        have hpa : (p a).val = a.val - 1 := by dsimp [p]; rw [ite_eq_left ha]
        rw [hpa]
        rw [hfa, hfb, hc_adj] at hadj
        rcases hadj.2 with h1 | h1
        · have hdiff : ((a.val + 1 : ℕ) : ZMod (2 * s)) = (b.val : ZMod (2 * s)) := by
            have := congrArg (fun x => x - (i + 2)) h1
            simpa [Nat.cast_add, add_assoc] using this.symm
          have hv := congrArg ZMod.val hdiff
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hv
          omega
        · have hdiff : (a.val : ZMod (2 * s)) = ((b.val + 1 : ℕ) : ZMod (2 * s)) := by
            have := congrArg (fun x => x - (i + 2)) h1
            simpa [Nat.cast_add, add_assoc] using this
          have hv := congrArg ZMod.val hdiff
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hv
          omega
      · have hb : b.val < 2 * s - 1 := by omega
        have hfa : f a = u := ite_eq_right ha
        have hfb : f b = c (i + 2 + (b.val : ZMod (2 * s))) := ite_eq_left hb
        have hpa : (p a).val = 2 * s - 3 := by dsimp [p]; rw [ite_eq_right ha]
        rw [hpa]
        rw [hfa, hfb, hS] at hadj
        rcases hadj with h1 | h1
        · have h0 : ((b.val + 3 : ℕ) : ZMod (2 * s)) = 0 := by
            have := congrArg (fun x => x - (i - 1)) h1
            have hlhs : i + 2 + (b.val : ZMod (2 * s)) - (i - 1) =
                ((b.val + 3 : ℕ) : ZMod (2 * s)) := by push_cast; ring
            rw [hlhs, sub_self] at this
            exact this
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast, ZMod.val_zero] at hv
          by_cases hlt' : b.val + 3 < 2 * s
          · rw [Nat.mod_eq_of_lt hlt'] at hv; omega
          · have : b.val + 3 = 2 * s ∨ b.val + 3 = 2 * s + 1 := by omega
            rcases this with heq | heq
            · omega
            · rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · have h0 : ((b.val + 1 : ℕ) : ZMod (2 * s)) = 0 := by
            have := congrArg (fun x => x - (i + 1)) h1
            have hlhs : i + 2 + (b.val : ZMod (2 * s)) - (i + 1) =
                ((b.val + 1 : ℕ) : ZMod (2 * s)) := by push_cast; ring
            rw [hlhs, sub_self] at this
            exact this
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
          omega
  omega

/-- If every vertex outside an induced `C_{2s}` (`s ≥ 3`) attaches to an exact 3-arc
`{i - 1, i, i + 1}` of `C_{2s}`, then `G` is a pure clique blowup of `C_{2s}`. -/
lemma cycle_blowup_of_three_arcs {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {s : ℕ} (hs : 3 ≤ s) (hG : G.Connected) (hrad : G.radius.toNat = s)
    (htree : largestInducedTreeSize G = 2 * s - 1)
    {c : ZMod (2 * s) → α} (hc_inj : Function.Injective c)
    (hc_adj : ∀ i j : ZMod (2 * s), G.Adj (c i) (c j) ↔ (cycleGraph (2 * s)).Adj i j)
    (h3arc : ∀ u : α, u ∉ Set.range c →
      ∃ i : ZMod (2 * s), ∀ j : ZMod (2 * s), G.Adj u (c j) ↔ j = i - 1 ∨ j = i ∨ j = i + 1) :
    IsCliqueBlowup G (cycleGraph (2 * s)) := by
  classical
  have : NeZero (2 * s) := ⟨by omega⟩
  let f : α → ZMod (2 * s) := fun u =>
    if h : u ∈ Set.range c then Classical.choose h else Classical.choose (h3arc u h)
  have hf_c : ∀ i : ZMod (2 * s), f (c i) = i := by
    intro i
    have hmem : c i ∈ Set.range c := ⟨i, rfl⟩
    dsimp [f]
    rw [dite_eq_left hmem]
    exact hc_inj (Classical.choose_spec hmem)
  have hf_surj : Function.Surjective f := fun i => ⟨c i, hf_c i⟩
  have hf_out : ∀ {u : α}, u ∉ Set.range c →
      ∀ j : ZMod (2 * s), G.Adj u (c j) ↔ j = f u - 1 ∨ j = f u ∨ j = f u + 1 := by
    intro u hu j
    dsimp [f]
    rw [dite_eq_right hu]
    exact Classical.choose_spec (h3arc u hu) j
  have hf_adj_c : ∀ u : α, ∀ j : ZMod (2 * s),
      G.Adj u (c j) ↔ u ≠ c j ∧ (f u = j ∨ (cycleGraph (2 * s)).Adj (f u) j) := by
    intro u j
    by_cases hu : u ∈ Set.range c
    · obtain ⟨i, rfl⟩ := hu
      rw [hf_c, hc_adj]
      constructor
      · intro h; exact ⟨fun heq => h.1 (hc_inj heq), Or.inr h⟩
      · rintro ⟨hne, rfl | hadj⟩
        · exact (hne rfl).elim
        · exact hadj
    · rw [hf_out hu]
      have hne : u ≠ c j := fun h => hu ⟨j, h.symm⟩
      rw [and_iff_right hne]
      change (j = f u - 1 ∨ j = f u ∨ j = f u + 1) ↔
        (f u = j ∨ (f u ≠ j ∧ (j = f u + 1 ∨ f u = j + 1)))
      have h1 : f u ≠ f u + 1 := (cycleGraph_adj_add_one (by omega) (f u)).1
      have h2 : f u ≠ f u - 1 := (cycleGraph_adj_sub_one (by omega) (f u)).1
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inr ⟨h2, Or.inr (by ring)⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, Or.inl rfl⟩
      · rintro (heq | ⟨_, heq | heq⟩)
        · exact Or.inr (Or.inl heq.symm)
        · exact Or.inr (Or.inr heq)
        · exact Or.inl (by rw [heq]; ring)
  -- Step 1: Same-bag vertices are adjacent (every bag is a clique).
  have hsame_bag : ∀ u v : α, u ≠ v → f u = f v → G.Adj u v := by
    intro u v huv hfuv
    by_cases hu : u ∈ Set.range c
    · obtain ⟨i, rfl⟩ := hu
      have hfv : f v = i := hfuv.symm.trans (hf_c i)
      exact ((hf_adj_c v i).mpr ⟨huv.symm, Or.inl hfv⟩).symm
    · by_cases hv : v ∈ Set.range c
      · obtain ⟨i, rfl⟩ := hv
        have hfu : f u = i := hfuv.trans (hf_c i)
        exact (hf_adj_c u i).mpr ⟨huv, Or.inl hfu⟩
      · by_contra hnadj
        set i : ZMod (2 * s) := f u
        have hfu_adj : ∀ j : ZMod (2 * s), G.Adj u (c j) ↔ j = i - 1 ∨ j = i ∨ j = i + 1 :=
          hf_out hu
        have hfv_adj : ∀ j : ZMod (2 * s), G.Adj v (c j) ↔ j = i - 1 ∨ j = i ∨ j = i + 1 := by
          simpa [i, hfuv] using hf_out hv
        let g : Fin (2 * s) → α := fun k =>
          if k.val < 2 * s - 2 then c (i + 2 + (k.val : ZMod (2 * s)))
          else if k.val = 2 * s - 2 then u else v
        let p : Fin (2 * s) → Fin (2 * s) := fun k =>
          if k.val < 2 * s - 2 then ⟨k.val - 1, by omega⟩ else ⟨2 * s - 3, by omega⟩
        have hlast : i + 2 + ((2 * s - 3 : ℕ) : ZMod (2 * s)) = i - 1 := by
          have h2s : ((2 * s : ℕ) : ZMod (2 * s)) = 0 := ZMod.natCast_self (2 * s)
          have hnat : 2 + (2 * s - 3) + 1 = 2 * s := by omega
          have hcast : (2 : ZMod (2 * s)) + ((2 * s - 3 : ℕ) : ZMod (2 * s)) + 1 = 0 := by
            have : ((2 + (2 * s - 3) + 1 : ℕ) : ZMod (2 * s)) = 0 := by rw [hnat, h2s]
            simpa [Nat.cast_add] using this
          calc i + 2 + ((2 * s - 3 : ℕ) : ZMod (2 * s))
              = i + (2 + ((2 * s - 3 : ℕ) : ZMod (2 * s)) + 1) - 1 := by ring
            _ = i + 0 - 1 := by rw [hcast]
            _ = i - 1 := by ring
        have hginj : Function.Injective g := by
          intro a b hab
          apply Fin.ext
          dsimp [g] at hab
          split_ifs at hab with ha hb ha2 hb2 hb' hb2'
          · have h1 := hc_inj hab
            have h2 : (a.val : ZMod (2 * s)) = (b.val : ZMod (2 * s)) := by
              have := congrArg (fun x => x - (i + 2)) h1; simpa using this
            have hv' := congrArg ZMod.val h2
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at hv'
            exact hv'
          · exact (hu ⟨_, hab⟩).elim
          · exact (hv ⟨_, hab⟩).elim
          · exact (hu ⟨_, hab.symm⟩).elim
          · omega
          · exact (huv hab).elim
          · exact (hv ⟨_, hab.symm⟩).elim
          · exact (huv hab.symm).elim
          · omega
        have honly_last : ∀ b : Fin (2 * s), b.val < 2 * s - 2 →
            (i + 2 + (b.val : ZMod (2 * s)) = i - 1 ∨
             i + 2 + (b.val : ZMod (2 * s)) = i ∨
             i + 2 + (b.val : ZMod (2 * s)) = i + 1) → b.val = 2 * s - 3 := by
          intro b hb h
          rcases h with h1 | h1 | h1
          · have h0 : ((b.val + 3 : ℕ) : ZMod (2 * s)) = 0 := by
              have := congrArg (fun x => x - (i - 1)) h1
              have hlhs : i + 2 + (b.val : ZMod (2 * s)) - (i - 1) =
                  ((b.val + 3 : ℕ) : ZMod (2 * s)) := by push_cast; ring
              rw [hlhs, sub_self] at this; exact this
            have hv' := congrArg ZMod.val h0
            rw [ZMod.val_natCast, ZMod.val_zero] at hv'
            by_cases hlt : b.val + 3 < 2 * s
            · rw [Nat.mod_eq_of_lt hlt] at hv'; omega
            · omega
          · have h0 : ((b.val + 2 : ℕ) : ZMod (2 * s)) = 0 := by
              have := congrArg (fun x => x - i) h1
              have hlhs : i + 2 + (b.val : ZMod (2 * s)) - i =
                  ((b.val + 2 : ℕ) : ZMod (2 * s)) := by push_cast; ring
              rw [hlhs, sub_self] at this; exact this
            have hv' := congrArg ZMod.val h0
            rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv'
            omega
          · have h0 : ((b.val + 1 : ℕ) : ZMod (2 * s)) = 0 := by
              have := congrArg (fun x => x - (i + 1)) h1
              have hlhs : i + 2 + (b.val : ZMod (2 * s)) - (i + 1) =
                  ((b.val + 1 : ℕ) : ZMod (2 * s)) := by push_cast; ring
              rw [hlhs, sub_self] at this; exact this
            have hv' := congrArg ZMod.val h0
            rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv'
            omega
        have h2s : 2 * s ≤ largestInducedTreeSize G := by
          apply card_le_largestInducedTreeSize_of_parent (by omega) g p hginj
          · intro k hk; dsimp [p]; split_ifs <;> dsimp <;> omega
          · intro k hk
            by_cases hk1 : k.val < 2 * s - 2
            · have hgk : g k = c (i + 2 + (k.val : ZMod (2 * s))) := ite_eq_left hk1
              have hpk : p k = ⟨k.val - 1, by omega⟩ := ite_eq_left hk1
              have hgpk : g (p k) = c (i + 2 + ((k.val - 1 : ℕ) : ZMod (2 * s))) := by
                rw [hpk]; exact ite_eq_left (by dsimp; omega)
              rw [hgk, hgpk, hc_adj]
              have hstep : i + 2 + (k.val : ZMod (2 * s)) =
                  i + 2 + ((k.val - 1 : ℕ) : ZMod (2 * s)) + 1 := by
                have hnat : k.val = (k.val - 1) + 1 := by omega
                calc i + 2 + (k.val : ZMod (2 * s))
                    = i + 2 + (((k.val - 1) + 1 : ℕ) : ZMod (2 * s)) := by rw [← hnat]
                  _ = i + 2 + ((k.val - 1 : ℕ) : ZMod (2 * s)) + 1 := by push_cast; ring
              rw [hstep]
              exact (cycleGraph_adj_add_one (by omega) _).symm
            · have hpk : p k = ⟨2 * s - 3, by omega⟩ := ite_eq_right hk1
              have hgpk : g (p k) = c (i - 1) := by
                rw [hpk]; dsimp [g]; rw [ite_eq_left (by omega), hlast]
              by_cases hk2 : k.val = 2 * s - 2
              · have hgk : g k = u := by dsimp [g]; rw [ite_eq_right hk1, ite_eq_left hk2]
                rw [hgk, hgpk, hfu_adj]; exact Or.inl rfl
              · have hgk : g k = v := by dsimp [g]; rw [ite_eq_right hk1, ite_eq_right hk2]
                rw [hgk, hgpk, hfv_adj]; exact Or.inl rfl
          · intro a b hba hadj
            apply Fin.ext
            by_cases ha : a.val < 2 * s - 2
            · have hb : b.val < 2 * s - 2 := by omega
              have hga : g a = c (i + 2 + (a.val : ZMod (2 * s))) := ite_eq_left ha
              have hgb : g b = c (i + 2 + (b.val : ZMod (2 * s))) := ite_eq_left hb
              have hpa : (p a).val = a.val - 1 := by dsimp [p]; rw [ite_eq_left ha]
              rw [hpa]
              rw [hga, hgb, hc_adj] at hadj
              rcases hadj.2 with h1 | h1
              · have hdiff : ((a.val + 1 : ℕ) : ZMod (2 * s)) = (b.val : ZMod (2 * s)) := by
                  have := congrArg (fun x => x - (i + 2)) h1
                  simpa [Nat.cast_add, add_assoc] using this.symm
                have hv' := congrArg ZMod.val hdiff
                rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)] at hv'
                omega
              · have hdiff : (a.val : ZMod (2 * s)) = ((b.val + 1 : ℕ) : ZMod (2 * s)) := by
                  have := congrArg (fun x => x - (i + 2)) h1
                  simpa [Nat.cast_add, add_assoc] using this
                have hv' := congrArg ZMod.val hdiff
                rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)] at hv'
                omega
            · have hpa : (p a).val = 2 * s - 3 := by dsimp [p]; rw [ite_eq_right ha]
              rw [hpa]
              by_cases ha2 : a.val = 2 * s - 2
              · have hb : b.val < 2 * s - 2 := by omega
                have hga : g a = u := by dsimp [g]; rw [ite_eq_right ha, ite_eq_left ha2]
                have hgb : g b = c (i + 2 + (b.val : ZMod (2 * s))) := ite_eq_left hb
                rw [hga, hgb] at hadj
                exact honly_last b hb ((hfu_adj _).mp hadj)
              · have hga : g a = v := by dsimp [g]; rw [ite_eq_right ha, ite_eq_right ha2]
                by_cases hb : b.val < 2 * s - 2
                · have hgb : g b = c (i + 2 + (b.val : ZMod (2 * s))) := ite_eq_left hb
                  rw [hga, hgb] at hadj
                  exact honly_last b hb ((hfv_adj _).mp hadj)
                · have hb2 : b.val = 2 * s - 2 := by omega
                  have hgb : g b = u := by dsimp [g]; rw [ite_eq_right hb, ite_eq_left hb2]
                  rw [hga, hgb] at hadj
                  exact (hnadj hadj.symm).elim
        omega
  -- Step 2: Adjacent-bag vertices are adjacent.
  have hadj_bag_add : ∀ u v : α, f v = f u + 1 → G.Adj u v := by
    intro u v hfv
    by_cases hu : u ∈ Set.range c
    · obtain ⟨i, rfl⟩ := hu
      have hfv' : f v = i + 1 := hfv.trans (by rw [hf_c])
      have hv_ne : v ≠ c i := by
        intro h
        have h1 : i = i + 1 := (hf_c i).symm.trans ((congrArg f h.symm).trans hfv')
        exact (cycleGraph_adj_add_one (by omega) i).1 h1
      exact ((hf_adj_c v i).mpr ⟨hv_ne, Or.inr (hfv' ▸ (cycleGraph_adj_add_one (by omega) i).symm)⟩).symm
    · by_cases hv : v ∈ Set.range c
      · obtain ⟨j, rfl⟩ := hv
        have hj : j = f u + 1 := (hf_c j).symm.trans hfv
        have hu_ne : u ≠ c j := fun h => hu ⟨j, h.symm⟩
        exact (hf_adj_c u j).mpr ⟨hu_ne, Or.inr (hj ▸ cycleGraph_adj_add_one (by omega) (f u))⟩
      · by_contra hnadj
        set i : ZMod (2 * s) := f u
        have huv : u ≠ v := by
          intro h
          have h1 : i = i + 1 := (congrArg f h).trans hfv
          exact (cycleGraph_adj_add_one (by omega) i).1 h1
        have hfu_adj : ∀ j : ZMod (2 * s), G.Adj u (c j) ↔ j = i - 1 ∨ j = i ∨ j = i + 1 :=
          hf_out hu
        have hfv_adj : ∀ j : ZMod (2 * s), G.Adj v (c j) ↔ j = i ∨ j = i + 1 ∨ j = i + 2 := by
          intro j
          have h := hf_out hv j
          rw [hfv] at h
          have h1 : i + 1 - 1 = i := by ring
          have h2 : i + 1 + 1 = i + 2 := by ring
          rwa [h1, h2] at h
        let g : Fin (2 * s) → α := fun k =>
          if k.val = 0 then v
          else if k.val ≤ 2 * s - 2 then c (i + 2 + ((k.val - 1 : ℕ) : ZMod (2 * s)))
          else u
        have hginj : Function.Injective g := by
          intro a b hab
          apply Fin.ext
          dsimp [g] at hab
          split_ifs at hab with ha0 hb0 ha1 hb1 hb0' hb1'
          · omega
          · exact (hv ⟨_, hab.symm⟩).elim
          · exact (huv hab.symm).elim
          · exact (hv ⟨_, hab⟩).elim
          · have h1 := hc_inj hab
            have h2 : ((a.val - 1 : ℕ) : ZMod (2 * s)) = ((b.val - 1 : ℕ) : ZMod (2 * s)) := by
              have := congrArg (fun x => x - (i + 2)) h1; simpa using this
            have hv' := congrArg ZMod.val h2
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at hv'
            omega
          · exact (hu ⟨_, hab⟩).elim
          · exact (huv hab).elim
          · exact (hu ⟨_, hab.symm⟩).elim
          · omega
        have hv_only_first : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * s - 2 →
            (G.Adj v (c (i + 2 + ((k - 1 : ℕ) : ZMod (2 * s)))) ↔ k = 1) := by
          intro k hk1 hk2
          rw [hfv_adj]
          constructor
          · rintro (h | h | h)
            · have h0 : ((k + 1 : ℕ) : ZMod (2 * s)) = 0 := by
                have := congrArg (fun x => x - i) h
                have hlhs : i + 2 + ((k - 1 : ℕ) : ZMod (2 * s)) - i =
                    ((k + 1 : ℕ) : ZMod (2 * s)) := by
                  have hnat : 2 + (k - 1) = k + 1 := by omega
                  calc i + 2 + ((k - 1 : ℕ) : ZMod (2 * s)) - i
                      = ((2 + (k - 1) : ℕ) : ZMod (2 * s)) := by push_cast; ring
                    _ = ((k + 1 : ℕ) : ZMod (2 * s)) := by rw [hnat]
                rw [hlhs, sub_self] at this; exact this
              have hv' := congrArg ZMod.val h0
              rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv'
              omega
            · have h0 : (k : ZMod (2 * s)) = 0 := by
                have := congrArg (fun x => x - (i + 1)) h
                have hlhs : i + 2 + ((k - 1 : ℕ) : ZMod (2 * s)) - (i + 1) =
                    (k : ZMod (2 * s)) := by
                  have hnat : 1 + (k - 1) = k := by omega
                  calc i + 2 + ((k - 1 : ℕ) : ZMod (2 * s)) - (i + 1)
                      = ((1 + (k - 1) : ℕ) : ZMod (2 * s)) := by push_cast; ring
                    _ = (k : ZMod (2 * s)) := by rw [hnat]
                rw [hlhs, sub_self] at this; exact this
              have hv' := congrArg ZMod.val h0
              rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv'
              omega
            · have h0 : ((k - 1 : ℕ) : ZMod (2 * s)) = 0 := by
                have := congrArg (fun x => x - (i + 2)) h; simpa using this
              have hv' := congrArg ZMod.val h0
              rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv'
              omega
          · intro hk; subst hk; right; right; simp
        have hu_only_last : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * s - 2 →
            (G.Adj u (c (i + 2 + ((k - 1 : ℕ) : ZMod (2 * s)))) ↔ k = 2 * s - 2) := by
          intro k hk1 hk2
          rw [hfu_adj]
          constructor
          · rintro (h | h | h)
            · have h0 : ((k + 2 : ℕ) : ZMod (2 * s)) = 0 := by
                have := congrArg (fun x => x - (i - 1)) h
                have hlhs : i + 2 + ((k - 1 : ℕ) : ZMod (2 * s)) - (i - 1) =
                    ((k + 2 : ℕ) : ZMod (2 * s)) := by
                  have hnat : 3 + (k - 1) = k + 2 := by omega
                  calc i + 2 + ((k - 1 : ℕ) : ZMod (2 * s)) - (i - 1)
                      = ((3 + (k - 1) : ℕ) : ZMod (2 * s)) := by push_cast; ring
                    _ = ((k + 2 : ℕ) : ZMod (2 * s)) := by rw [hnat]
                rw [hlhs, sub_self] at this; exact this
              have hv' := congrArg ZMod.val h0
              rw [ZMod.val_natCast, ZMod.val_zero] at hv'
              by_cases hlt : k + 2 < 2 * s
              · rw [Nat.mod_eq_of_lt hlt] at hv'; omega
              · omega
            · have h0 : ((k + 1 : ℕ) : ZMod (2 * s)) = 0 := by
                have := congrArg (fun x => x - i) h
                have hlhs : i + 2 + ((k - 1 : ℕ) : ZMod (2 * s)) - i =
                    ((k + 1 : ℕ) : ZMod (2 * s)) := by
                  have hnat : 2 + (k - 1) = k + 1 := by omega
                  calc i + 2 + ((k - 1 : ℕ) : ZMod (2 * s)) - i
                      = ((2 + (k - 1) : ℕ) : ZMod (2 * s)) := by push_cast; ring
                    _ = ((k + 1 : ℕ) : ZMod (2 * s)) := by rw [hnat]
                rw [hlhs, sub_self] at this; exact this
              have hv' := congrArg ZMod.val h0
              rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv'
              omega
            · have h0 : (k : ZMod (2 * s)) = 0 := by
                have := congrArg (fun x => x - (i + 1)) h
                have hlhs : i + 2 + ((k - 1 : ℕ) : ZMod (2 * s)) - (i + 1) =
                    (k : ZMod (2 * s)) := by
                  have hnat : 1 + (k - 1) = k := by omega
                  calc i + 2 + ((k - 1 : ℕ) : ZMod (2 * s)) - (i + 1)
                      = ((1 + (k - 1) : ℕ) : ZMod (2 * s)) := by push_cast; ring
                    _ = (k : ZMod (2 * s)) := by rw [hnat]
                rw [hlhs, sub_self] at this; exact this
              have hv' := congrArg ZMod.val h0
              rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv'
              omega
          · intro hk; subst hk; left
            have h2s : ((2 * s : ℕ) : ZMod (2 * s)) = 0 := ZMod.natCast_self (2 * s)
            have hnat : 2 + (2 * s - 2 - 1) + 1 = 2 * s := by omega
            have hcast : (2 : ZMod (2 * s)) + ((2 * s - 2 - 1 : ℕ) : ZMod (2 * s)) + 1 = 0 := by
              have : ((2 + (2 * s - 2 - 1) + 1 : ℕ) : ZMod (2 * s)) = 0 := by rw [hnat, h2s]
              simpa [Nat.cast_add] using this
            calc i + 2 + ((2 * s - 2 - 1 : ℕ) : ZMod (2 * s))
                = i + (2 + ((2 * s - 2 - 1 : ℕ) : ZMod (2 * s)) + 1) - 1 := by ring
              _ = i + 0 - 1 := by rw [hcast]
              _ = i - 1 := by ring
        have hgadj : ∀ a b : Fin (2 * s), G.Adj (g a) (g b) ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
          intro a b
          by_cases ha0 : a.val = 0
          · have hga : g a = v := ite_eq_left ha0
            by_cases hb0 : b.val = 0
            · have hgb : g b = v := ite_eq_left hb0
              rw [hga, hgb]; simp [ha0, hb0]
            · by_cases hb1 : b.val ≤ 2 * s - 2
              · have hgb : g b = c (i + 2 + ((b.val - 1 : ℕ) : ZMod (2 * s))) := by
                  dsimp [g]; rw [ite_eq_right hb0, ite_eq_left hb1]
                rw [hga, hgb, hv_only_first b.val (by omega) hb1]; omega
              · have hgb : g b = u := by dsimp [g]; rw [ite_eq_right hb0, ite_eq_right hb1]
                rw [hga, hgb]; simp [SimpleGraph.adj_comm, hnadj]; omega
          · by_cases ha1 : a.val ≤ 2 * s - 2
            · have hga : g a = c (i + 2 + ((a.val - 1 : ℕ) : ZMod (2 * s))) := by
                dsimp [g]; rw [ite_eq_right ha0, ite_eq_left ha1]
              by_cases hb0 : b.val = 0
              · have hgb : g b = v := ite_eq_left hb0
                rw [hga, hgb, SimpleGraph.adj_comm, hv_only_first a.val (by omega) ha1]; omega
              · by_cases hb1 : b.val ≤ 2 * s - 2
                · have hgb : g b = c (i + 2 + ((b.val - 1 : ℕ) : ZMod (2 * s))) := by
                    dsimp [g]; rw [ite_eq_right hb0, ite_eq_left hb1]
                  rw [hga, hgb, hc_adj]
                  change (i + 2 + ((a.val - 1 : ℕ) : ZMod (2 * s)) ≠
                          i + 2 + ((b.val - 1 : ℕ) : ZMod (2 * s)) ∧
                    (i + 2 + ((b.val - 1 : ℕ) : ZMod (2 * s)) =
                      i + 2 + ((a.val - 1 : ℕ) : ZMod (2 * s)) + 1 ∨
                     i + 2 + ((a.val - 1 : ℕ) : ZMod (2 * s)) =
                      i + 2 + ((b.val - 1 : ℕ) : ZMod (2 * s)) + 1)) ↔ _
                  have hshift : ∀ x y : ℕ, x < 2 * s - 2 → y < 2 * s - 2 →
                      (i + 2 + (y : ZMod (2 * s)) = i + 2 + (x : ZMod (2 * s)) + 1 ↔ x + 1 = y) := by
                    intro x y hx hy
                    constructor
                    · intro h
                      have h' : (y : ZMod (2 * s)) = ((x + 1 : ℕ) : ZMod (2 * s)) := by
                        have := congrArg (fun z => z - (i + 2)) h
                        simpa [Nat.cast_add, add_assoc] using this
                      have hv' := congrArg ZMod.val h'
                      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
                        Nat.mod_eq_of_lt (by omega)] at hv'
                      omega
                    · intro h; subst h; push_cast; ring
                  have hne' : i + 2 + ((a.val - 1 : ℕ) : ZMod (2 * s)) ≠
                      i + 2 + ((b.val - 1 : ℕ) : ZMod (2 * s)) ↔ a.val ≠ b.val := by
                    constructor
                    · intro h heq; exact h (by rw [heq])
                    · intro h heq
                      have h2 : ((a.val - 1 : ℕ) : ZMod (2 * s)) = ((b.val - 1 : ℕ) : ZMod (2 * s)) := by
                        have := congrArg (fun z => z - (i + 2)) heq; simpa using this
                      have hv' := congrArg ZMod.val h2
                      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
                        Nat.mod_eq_of_lt (by omega)] at hv'
                      omega
                  rw [hne', hshift (a.val - 1) (b.val - 1) (by omega) (by omega),
                    hshift (b.val - 1) (a.val - 1) (by omega) (by omega)]
                  omega
                · have hgb : g b = u := by dsimp [g]; rw [ite_eq_right hb0, ite_eq_right hb1]
                  rw [hga, hgb, SimpleGraph.adj_comm, hu_only_last a.val (by omega) ha1]; omega
            · have hga : g a = u := by dsimp [g]; rw [ite_eq_right ha0, ite_eq_right ha1]
              by_cases hb0 : b.val = 0
              · have hgb : g b = v := ite_eq_left hb0
                rw [hga, hgb]; simp [hnadj]; omega
              · by_cases hb1 : b.val ≤ 2 * s - 2
                · have hgb : g b = c (i + 2 + ((b.val - 1 : ℕ) : ZMod (2 * s))) := by
                    dsimp [g]; rw [ite_eq_right hb0, ite_eq_left hb1]
                  rw [hga, hgb, hu_only_last b.val (by omega) hb1]; omega
                · have hgb : g b = u := by dsimp [g]; rw [ite_eq_right hb0, ite_eq_right hb1]
                  rw [hga, hgb]; simp; omega
        have h2s : 2 * s ≤ largestInducedTreeSize G :=
          HasInducedPath.le_largestInducedTreeSize ⟨g, hginj, hgadj⟩
        omega
  have hadj_bag : ∀ u v : α, (cycleGraph (2 * s)).Adj (f u) (f v) → G.Adj u v := by
    intro u v h
    rcases h.2 with h1 | h1
    · exact hadj_bag_add u v h1
    · exact (hadj_bag_add v u h1).symm
  -- Step 3: Distance upper bound between vertices in distinct bags.
  have hdist_le_cycle : ∀ u w : α, f u ≠ f w → G.dist u w ≤ (cycleGraph (2 * s)).dist (f u) (f w) := by
    intro u w hne
    have hlift : ∀ {a b : ZMod (2 * s)} (p : (cycleGraph (2 * s)).Walk a b),
        1 ≤ p.length → ∀ x y : α, f x = a → f y = b → G.edist x y ≤ (p.length : ℕ∞) := by
      intro a b p
      induction p with
      | nil => intro hlen; simp at hlen
      | @cons a b d hab p ih =>
          intro _ x y hfx hfy
          cases p with
          | nil =>
              have hxy : G.Adj x y := hadj_bag x y (by rw [hfx, hfy]; exact hab)
              exact (edist_le_one_of_adj hxy).trans (by simp)
          | @cons _ e _ hbe q =>
              have hxb : G.Adj x (c b) := hadj_bag x (c b) (by rw [hfx, hf_c]; exact hab)
              have hrest := ih (by simp) (c b) y (hf_c b) hfy
              calc G.edist x y
                  ≤ G.edist x (c b) + G.edist (c b) y := G.edist_triangle
                _ ≤ 1 + ((Walk.cons hbe q).length : ℕ∞) := add_le_add (edist_le_one_of_adj hxb) hrest
                _ = ((Walk.cons hab (Walk.cons hbe q)).length : ℕ∞) := by simp [add_comm]
    obtain ⟨p, -, hp_len⟩ := (cycleGraph_connected (by omega)).exists_path_of_dist (f u) (f w)
    have hp_pos : 1 ≤ p.length := by
      cases hp0 : p.length with
      | zero => exact (hne (Walk.eq_of_length_eq_zero hp0)).elim
      | succ _ => omega
    have hed := hlift p hp_pos u w rfl rfl
    rw [hp_len, ← (hG.preconnected u w).coe_dist_eq_edist] at hed
    exact_mod_cast hed
  -- Step 4: Non-adjacent bags have no edges between them.
  have hnadj_bag : ∀ u v : α, f u ≠ f v → ¬ (cycleGraph (2 * s)).Adj (f u) (f v) → ¬ G.Adj u v := by
    intro u v hne hnadj huv
    set i : ZMod (2 * s) := f u
    set j : ZMod (2 * s) := f v
    obtain ⟨w, hw⟩ := exists_dist_ge_radius hG u
    rw [hrad] at hw
    have hfw_anti : f w = i + (s : ZMod (2 * s)) := by
      by_contra hnot
      by_cases hfw_eq : f w = i
      · by_cases hwu : w = u
        · subst hwu; simp at hw; omega
        · have hadj_uw : G.Adj u w := hsame_bag u w (Ne.symm hwu) hfw_eq.symm
          have h1 : G.dist u w = 1 := dist_eq_one_of_adj hadj_uw
          omega
      · have h1 : G.dist u w ≤ (cycleGraph (2 * s)).dist i (f w) := hdist_le_cycle u w (Ne.symm hfw_eq)
        have h2 := (cycleGraph_even_antipode hs i).2 (f w) hnot
        omega
    by_cases hj_anti : j = i + (s : ZMod (2 * s))
    · by_cases hvw : v = w
      · subst hvw
        have h1 : G.dist u v = 1 := dist_eq_one_of_adj huv
        omega
      · have hvw_adj : G.Adj v w := hsame_bag v w hvw (hj_anti.trans hfw_anti.symm)
        have htri : G.dist u w ≤ G.dist u v + G.dist v w := dist_triangle_of_connected hG u v w
        rw [dist_eq_one_of_adj huv, dist_eq_one_of_adj hvw_adj] at htri
        omega
    · have hj_dist : (cycleGraph (2 * s)).dist j (i + (s : ZMod (2 * s))) ≤ s - 2 := by
        rw [cycleGraph_dist_eq (by omega)]
        set d : ℕ := (j - i).val
        have hd_lt : d < 2 * s := ZMod.val_lt _
        have hd_ne0 : d ≠ 0 := by
          intro h0
          exact hne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).symm
        have hd_ne1 : d ≠ 1 := by
          intro h1
          apply hnadj
          refine ⟨hne, Or.inl ?_⟩
          have hji : j - i = 1 := by
            have hval : (j - i).val = 1 := h1
            rw [← ZMod.natCast_zmod_val (j - i), hval]; simp
          calc j = i + (j - i) := by ring
            _ = i + 1 := by rw [hji]
        have hd_ne_top : d ≠ 2 * s - 1 := by
          intro htop
          apply hnadj
          refine ⟨hne, Or.inr ?_⟩
          have h2s : ((2 * s : ℕ) : ZMod (2 * s)) = 0 := ZMod.natCast_self (2 * s)
          have hji : j - i = -1 := by
            have hnat : (2 * s - 1) + 1 = 2 * s := by omega
            have hcast : ((2 * s - 1 : ℕ) : ZMod (2 * s)) + 1 = 0 := by
              have : (((2 * s - 1) + 1 : ℕ) : ZMod (2 * s)) = 0 := by rw [hnat, h2s]
              simpa [Nat.cast_add] using this
            have hval : (j - i).val = 2 * s - 1 := htop
            have h1 : j - i = ((2 * s - 1 : ℕ) : ZMod (2 * s)) := by
              rw [← ZMod.natCast_zmod_val (j - i), hval]
            rw [h1]
            exact eq_neg_of_add_eq_zero_left hcast
          calc i = j - (j - i) := by ring
            _ = j - (-1) := by rw [hji]
            _ = j + 1 := by ring
        by_cases hds : d ≤ s
        · apply le_trans (min_le_left _ _)
          have hsub : i + (s : ZMod (2 * s)) - j = ((s - d : ℕ) : ZMod (2 * s)) := by
            have hji : (d : ZMod (2 * s)) = j - i := ZMod.natCast_zmod_val (j - i)
            have hnat : (s - d) + d = s := by omega
            have hcast : ((s - d : ℕ) : ZMod (2 * s)) + (d : ZMod (2 * s)) = (s : ZMod (2 * s)) := by
              rw [← Nat.cast_add, hnat]
            calc i + (s : ZMod (2 * s)) - j = (s : ZMod (2 * s)) - (j - i) := by ring
              _ = (s : ZMod (2 * s)) - (d : ZMod (2 * s)) := by rw [hji]
              _ = ((s - d : ℕ) : ZMod (2 * s)) := by rw [← hcast]; ring
          rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          omega
        · apply le_trans (min_le_right _ _)
          have hsub : j - (i + (s : ZMod (2 * s))) = ((d - s : ℕ) : ZMod (2 * s)) := by
            have hji : (d : ZMod (2 * s)) = j - i := ZMod.natCast_zmod_val (j - i)
            have hnat : (d - s) + s = d := by omega
            have hcast : ((d - s : ℕ) : ZMod (2 * s)) + (s : ZMod (2 * s)) = (d : ZMod (2 * s)) := by
              rw [← Nat.cast_add, hnat]
            calc j - (i + (s : ZMod (2 * s))) = (j - i) - (s : ZMod (2 * s)) := by ring
              _ = (d : ZMod (2 * s)) - (s : ZMod (2 * s)) := by rw [hji]
              _ = ((d - s : ℕ) : ZMod (2 * s)) := by rw [← hcast]; ring
          rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          omega
      have hvw_dist : G.dist v w ≤ s - 2 := by
        have h1 : G.dist v w ≤ (cycleGraph (2 * s)).dist j (f w) :=
          hdist_le_cycle v w (by rw [hfw_anti]; exact hj_anti)
        rw [hfw_anti] at h1
        exact h1.trans hj_dist
      have htri : G.dist u w ≤ G.dist u v + G.dist v w := dist_triangle_of_connected hG u v w
      rw [dist_eq_one_of_adj huv] at htri
      omega
  refine ⟨f, hf_surj, fun u v => ?_⟩
  constructor
  · intro huv
    refine ⟨huv.ne, ?_⟩
    by_cases hfeq : f u = f v
    · exact Or.inl hfeq
    · right
      by_contra hnadj
      exact hnadj_bag u v hfeq hnadj huv
  · rintro ⟨huv_ne, hfeq | hadj⟩
    · exact hsame_bag u v huv_ne hfeq
    · exact hadj_bag u v hadj

end CycleMachinery

/-! ### 3. Branch A for `s ≥ 4`: pure clique blowup of `C_{2s}` -/

section BranchAGe4

/-- For `s ≥ 4`, if a minimum CDS induces `P_{2s-2}` in a graph with `rad(G) = s` and
`tree(G) = 2s - 1`, then `G` is extremal (a pure clique blowup of `C_{2s}`). -/
theorem extremal_branchA_ge4 {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {s : ℕ} (hs : 4 ≤ s) (hG : G.Connected) (hrad : G.radius.toNat = s)
    (htree : largestInducedTreeSize G = 2 * s - 1)
    {D : Finset α} (hD : IsMinCDS G D)
    (q : Fin (2 * s - 2) → α) (hq_inj : Function.Injective q)
    (hq_img : Finset.univ.image q = D)
    (hq_adj : ∀ i j : Fin (2 * s - 2), G.Adj (q i) (q j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    IsExtremalGraph s G := by
  have : NeZero (2 * s) := ⟨by omega⟩
  obtain ⟨c, hc_inj, hc_adj, hrot⟩ :=
    exists_induced_dominating_cycle (by omega) htree hD q hq_inj hq_img hq_adj
  have hcyc_dist : ∀ i j : ZMod (2 * s), G.dist (c i) (c j) ≤ (cycleGraph (2 * s)).dist i j :=
    induced_cycle_dist_le (by omega) hG hc_adj
  have h2s_zero : ((2 * s : ℕ) : ZMod (2 * s)) = 0 := ZMod.natCast_self (2 * s)
  -- Helper: vertices of `C_{2s}` at cycle-distance `≥ s - 1` from `a` lie in `{a+s-1, a+s, a+s+1}`.
  have hfar_set : ∀ a m : ZMod (2 * s), s - 1 ≤ (cycleGraph (2 * s)).dist a m →
      m = (a + (s : ZMod (2 * s))) - 1 ∨ m = a + (s : ZMod (2 * s)) ∨
      m = (a + (s : ZMod (2 * s))) + 1 := by
    intro a m hdist
    rw [cycleGraph_dist_eq (by omega)] at hdist
    have hma_ne : m - a ≠ 0 := by
      intro h0
      rw [h0, ZMod.val_zero] at hdist
      have := min_le_left 0 (a - m).val
      omega
    have hcomp : (m - a).val + (a - m).val = 2 * s := by
      have : NeZero (m - a) := ⟨hma_ne⟩
      have hneg : a - m = -(m - a) := by ring
      rw [hneg, ZMod.val_neg_of_ne_zero (m - a)]
      have hlt : (m - a).val < 2 * s := ZMod.val_lt _
      omega
    have hval_cases : (m - a).val = s - 1 ∨ (m - a).val = s ∨ (m - a).val = s + 1 := by
      have h1 : s - 1 ≤ (m - a).val := le_trans hdist (min_le_left _ _)
      have h2 : s - 1 ≤ (a - m).val := le_trans hdist (min_le_right _ _)
      omega
    have hma_eq : m = a + ((m - a).val : ZMod (2 * s)) := by
      rw [ZMod.natCast_zmod_val]; ring
    rcases hval_cases with hv | hv | hv
    · left
      rw [hma_eq, hv]
      have hnat : (s - 1) + 1 = s := by omega
      have hcast : ((s - 1 : ℕ) : ZMod (2 * s)) + 1 = (s : ZMod (2 * s)) := by
        have : (((s - 1) + 1 : ℕ) : ZMod (2 * s)) = (s : ZMod (2 * s)) := by rw [hnat]
        simpa [Nat.cast_add] using this
      calc a + ((s - 1 : ℕ) : ZMod (2 * s))
          = a + (((s - 1 : ℕ) : ZMod (2 * s)) + 1) - 1 := by ring
        _ = (a + (s : ZMod (2 * s))) - 1 := by rw [hcast]
    · right; left; rw [hma_eq, hv]
    · right; right; rw [hma_eq, hv]; push_cast; ring
  -- Helper: vertices of `C_{2s}` at cycle-distance `≤ 2` from `a`.
  have hnear_set : ∀ a b : ZMod (2 * s), (cycleGraph (2 * s)).dist a b ≤ 2 →
      b = a - 2 ∨ b = a - 1 ∨ b = a ∨ b = a + 1 ∨ b = a + 2 := by
    intro a b hdist
    rw [cycleGraph_dist_eq (by omega)] at hdist
    rcases min_le_iff.mp hdist with hba | hab
    · have hv : (b - a).val = 0 ∨ (b - a).val = 1 ∨ (b - a).val = 2 := by omega
      have hbeq : b = a + ((b - a).val : ZMod (2 * s)) := by rw [ZMod.natCast_zmod_val]; ring
      rcases hv with h | h | h
      · right; right; left; rw [hbeq, h]; simp
      · right; right; right; left; rw [hbeq, h]; simp
      · right; right; right; right; rw [hbeq, h]; simp
    · have hv : (a - b).val = 0 ∨ (a - b).val = 1 ∨ (a - b).val = 2 := by omega
      have hbeq : b = a - ((a - b).val : ZMod (2 * s)) := by rw [ZMod.natCast_zmod_val]; ring
      rcases hv with h | h | h
      · right; right; left; rw [hbeq, h]; simp
      · right; left; rw [hbeq, h]; simp
      · left; rw [hbeq, h]; simp
  -- Key claim: any two cycle-neighbors of `u ∉ range c` have cycle distance `≤ 2`.
  have hdiam_le_two : ∀ u : α, u ∉ Set.range c →
      ∀ a b : ZMod (2 * s), G.Adj u (c a) → G.Adj u (c b) →
      (cycleGraph (2 * s)).dist a b ≤ 2 := by
    intro u _ a b hua hub
    by_contra hgt
    push Not at hgt
    set d : ℕ := (cycleGraph (2 * s)).dist a b
    have hd3 : 3 ≤ d := by omega
    have hds : d ≤ s := by
      by_cases hba : b = a + (s : ZMod (2 * s))
      · rw [show d = (cycleGraph (2 * s)).dist a b from rfl, hba,
          (cycleGraph_even_antipode (by omega) a).1]
      · have := (cycleGraph_even_antipode (by omega) a).2 b hba
        omega
    have hshort : ∀ m : ZMod (2 * s), G.dist (c a) (c m) ≤ 2 + (cycleGraph (2 * s)).dist b m := by
      intro m
      have h1 := dist_triangle_of_connected hG (c a) u (c m)
      have h2 := dist_triangle_of_connected hG u (c b) (c m)
      have h3 := hcyc_dist b m
      rw [dist_eq_one_of_adj hua.symm] at h1
      rw [dist_eq_one_of_adj hub] at h2
      omega
    have hdeq : d = min (b - a).val (a - b).val := cycleGraph_dist_eq (by omega) a b
    have hb_dir : b = a + (d : ZMod (2 * s)) ∨ b = a - (d : ZMod (2 * s)) := by
      rcases min_cases (b - a).val (a - b).val with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · left
        have hv : (b - a).val = d := hmin.symm.trans hdeq.symm
        calc b = a + ((b - a).val : ZMod (2 * s)) := by rw [ZMod.natCast_zmod_val]; ring
          _ = a + (d : ZMod (2 * s)) := by rw [hv]
      · right
        have hv : (a - b).val = d := hmin.symm.trans hdeq.symm
        calc b = a - ((a - b).val : ZMod (2 * s)) := by rw [ZMod.natCast_zmod_val]; ring
          _ = a - (d : ZMod (2 * s)) := by rw [hv]
    have hdist_b_anti : (cycleGraph (2 * s)).dist b (a + (s : ZMod (2 * s))) ≤ s - d := by
      rw [cycleGraph_dist_eq (by omega)]
      rcases hb_dir with hb_eq | hb_eq
      · rw [hb_eq]
        apply le_trans (min_le_left _ _)
        have hsub : a + (s : ZMod (2 * s)) - (a + (d : ZMod (2 * s))) =
            ((s - d : ℕ) : ZMod (2 * s)) := by
          have hnat : (s - d) + d = s := by omega
          have hcast : ((s - d : ℕ) : ZMod (2 * s)) + (d : ZMod (2 * s)) = (s : ZMod (2 * s)) := by
            rw [← Nat.cast_add, hnat]
          calc a + (s : ZMod (2 * s)) - (a + (d : ZMod (2 * s)))
              = (s : ZMod (2 * s)) - (d : ZMod (2 * s)) := by ring
            _ = ((s - d : ℕ) : ZMod (2 * s)) := by rw [← hcast]; ring
        rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      · rw [hb_eq]
        apply le_trans (min_le_right _ _)
        have hsub : a - (d : ZMod (2 * s)) - (a + (s : ZMod (2 * s))) =
            ((s - d : ℕ) : ZMod (2 * s)) := by
          have hnat : (s - d) + (s + d) = 2 * s := by omega
          have hcast : ((s - d : ℕ) : ZMod (2 * s)) + (s : ZMod (2 * s)) + (d : ZMod (2 * s)) = 0 := by
            have : (((s - d) + (s + d) : ℕ) : ZMod (2 * s)) = 0 := by rw [hnat, h2s_zero]
            simpa [Nat.cast_add, add_assoc] using this
          calc a - (d : ZMod (2 * s)) - (a + (s : ZMod (2 * s)))
              = -((s : ZMod (2 * s)) + (d : ZMod (2 * s))) := by ring
            _ = ((s - d : ℕ) : ZMod (2 * s)) := by
                have := congrArg (fun x => x - ((s : ZMod (2 * s)) + (d : ZMod (2 * s)))) hcast
                simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this.symm
        rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨z, hz⟩ := exists_dist_ge_radius hG (c a)
    rw [hrad] at hz
    have hz_not : z ∉ Set.range c := by
      rintro ⟨m, rfl⟩
      by_cases hm : m = a + (s : ZMod (2 * s))
      · subst hm
        have h1 := hshort (a + (s : ZMod (2 * s)))
        omega
      · have h1 := hcyc_dist a m
        have h2 := (cycleGraph_even_antipode (by omega) a).2 m hm
        omega
    have hz_far : ∀ m : ZMod (2 * s), G.Adj z (c m) →
        m = (a + (s : ZMod (2 * s))) - 1 ∨ m = a + (s : ZMod (2 * s)) ∨
        m = (a + (s : ZMod (2 * s))) + 1 := by
      intro m hzm
      have htri := dist_triangle_of_connected hG (c a) (c m) z
      rw [dist_eq_one_of_adj hzm.symm] at htri
      have hcm := hcyc_dist a m
      exact hfar_set a m (by omega)
    have hz_not_near_b : ∀ m : ZMod (2 * s),
        (cycleGraph (2 * s)).dist b m ≤ s - 4 → ¬ G.Adj z (c m) := by
      intro m hbm hzm
      have htri := dist_triangle_of_connected hG (c a) (c m) z
      rw [dist_eq_one_of_adj hzm.symm] at htri
      have hs' := hshort m
      omega
    by_cases hdeq_s : d = s
    · -- `d = s`, so `b = a + s` and `G.dist (c a) (c (a + s)) ≤ 2 < s - 1`.
      have hz_no_anti : ¬ G.Adj z (c (a + (s : ZMod (2 * s)))) := by
        intro hzm
        have htri := dist_triangle_of_connected hG (c a) (c (a + (s : ZMod (2 * s)))) z
        rw [dist_eq_one_of_adj hzm.symm] at htri
        have hs' := hshort (a + (s : ZMod (2 * s)))
        omega
      -- Every neighbor of `z` is `(a + s) - 1` or `(a + s) + 1`, and by Fact 1 BOTH must occur.
      have hzm_sub : ∀ m : ZMod (2 * s), G.Adj z (c m) →
          m = (a + (s : ZMod (2 * s))) - 1 ∨ m = (a + (s : ZMod (2 * s))) + 1 := by
        intro m hzm
        rcases hz_far m hzm with h | h | h
        · exact Or.inl h
        · exact (hz_no_anti (h ▸ hzm)).elim
        · exact Or.inr h
      have h1 : G.Adj z (c ((a + (s : ZMod (2 * s))) + 1)) := by
        obtain ⟨m, hzm, hm1, hm2⟩ :=
          cycle_outside_not_sub_pair (by omega) hrot hz_not ((a + (s : ZMod (2 * s))) - 1)
        rcases hzm_sub m hzm with h | h
        · exact (hm1 h).elim
        · exact h ▸ hzm
      have h2 : G.Adj z (c ((a + (s : ZMod (2 * s))) - 1)) := by
        obtain ⟨m, hzm, hm1, hm2⟩ :=
          cycle_outside_not_sub_pair (by omega) hrot hz_not (a + (s : ZMod (2 * s)))
        rcases hzm_sub m hzm with h | h
        · exact h ▸ hzm
        · exact (hm2 h).elim
      exact cycle_outside_ne_two_gap (by omega) htree hc_inj hc_adj hz_not
        (a + (s : ZMod (2 * s))) (fun m => ⟨hzm_sub m, by rintro (rfl | rfl); exact h2; exact h1⟩)
    · -- `3 ≤ d ≤ s - 1`.
      rcases hb_dir with hb_eq | hb_eq
      · have hbm : (cycleGraph (2 * s)).dist b
            ((a + (s : ZMod (2 * s))) - 1) ≤ s - 4 := by
          rw [hb_eq, cycleGraph_dist_eq (by omega)]
          apply le_trans (min_le_left _ _)
          have hsub : (a + (s : ZMod (2 * s))) - 1 - (a + (d : ZMod (2 * s))) =
              ((s - 1 - d : ℕ) : ZMod (2 * s)) := by
            have hnat : (s - 1 - d) + d + 1 = s := by omega
            have hcast : ((s - 1 - d : ℕ) : ZMod (2 * s)) + (d : ZMod (2 * s)) + 1 =
                (s : ZMod (2 * s)) := by
              have : (((s - 1 - d) + d + 1 : ℕ) : ZMod (2 * s)) = (s : ZMod (2 * s)) := by
                rw [hnat]
              simpa [Nat.cast_add, add_assoc] using this
            calc (a + (s : ZMod (2 * s))) - 1 - (a + (d : ZMod (2 * s)))
                = (s : ZMod (2 * s)) - (d : ZMod (2 * s)) - 1 := by ring
              _ = ((s - 1 - d : ℕ) : ZMod (2 * s)) := by rw [← hcast]; ring
          rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          omega
        have hno := hz_not_near_b ((a + (s : ZMod (2 * s))) - 1) hbm
        obtain ⟨m, hzm, hm1, hm2⟩ :=
          cycle_outside_not_sub_pair (by omega) hrot hz_not (a + (s : ZMod (2 * s)))
        rcases hz_far m hzm with h | h | h
        · exact hno (h ▸ hzm)
        · exact hm1 h
        · exact hm2 h
      · have hbm : (cycleGraph (2 * s)).dist b
            ((a + (s : ZMod (2 * s))) + 1) ≤ s - 4 := by
          rw [hb_eq, cycleGraph_dist_eq (by omega)]
          apply le_trans (min_le_right _ _)
          have hsub : a - (d : ZMod (2 * s)) - ((a + (s : ZMod (2 * s))) + 1) =
              ((s - 1 - d : ℕ) : ZMod (2 * s)) := by
            have hnat : (s - 1 - d) + (s + d + 1) = 2 * s := by omega
            have hcast : ((s - 1 - d : ℕ) : ZMod (2 * s)) + (s : ZMod (2 * s)) +
                (d : ZMod (2 * s)) + 1 = 0 := by
              have : (((s - 1 - d) + (s + d + 1) : ℕ) : ZMod (2 * s)) = 0 := by
                rw [hnat, h2s_zero]
              simpa [Nat.cast_add, add_assoc] using this
            calc a - (d : ZMod (2 * s)) - ((a + (s : ZMod (2 * s))) + 1)
                = -((s : ZMod (2 * s)) + (d : ZMod (2 * s)) + 1) := by ring
              _ = ((s - 1 - d : ℕ) : ZMod (2 * s)) := by
                  have := congrArg (fun x => x - ((s : ZMod (2 * s)) + (d : ZMod (2 * s)) + 1)) hcast
                  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this.symm
          rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          omega
        have hno := hz_not_near_b ((a + (s : ZMod (2 * s))) + 1) hbm
        obtain ⟨m, hzm, hm1, hm2⟩ :=
          cycle_outside_not_sub_pair (by omega) hrot hz_not ((a + (s : ZMod (2 * s))) - 1)
        rcases hz_far m hzm with h | h | h
        · exact hm1 h
        · exact hm2 (by rw [h]; ring)
        · exact hno (h ▸ hzm)
  -- Deduce every `u ∉ range c` has exact 3-arc neighborhood `{i - 1, i, i + 1}`.
  have hdist_ge3_3 : ∀ x : ZMod (2 * s), ¬ (cycleGraph (2 * s)).dist x (x + 3) ≤ 2 := by
    intro x hle
    rw [cycleGraph_dist_eq (by omega)] at hle
    have h1 : (x + 3 - x).val = 3 := by
      have : x + 3 - x = ((3 : ℕ) : ZMod (2 * s)) := by push_cast; ring
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have h2 : (x - (x + 3)).val = 2 * s - 3 := by
      have hnat : (2 * s - 3) + 3 = 2 * s := by omega
      have hcast : ((2 * s - 3 : ℕ) : ZMod (2 * s)) + 3 = 0 := by
        have : (((2 * s - 3) + 3 : ℕ) : ZMod (2 * s)) = 0 := by rw [hnat, h2s_zero]
        simpa [Nat.cast_add] using this
      have : x - (x + 3) = ((2 * s - 3 : ℕ) : ZMod (2 * s)) := by
        have := congrArg (fun t => t - 3) hcast
        simpa [sub_eq_add_neg] using this.symm
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hle
    have := le_min (by omega : 3 ≤ 3) (by omega : 3 ≤ 2 * s - 3)
    omega
  have hdist_ge3_4 : ∀ x : ZMod (2 * s), ¬ (cycleGraph (2 * s)).dist x (x + 4) ≤ 2 := by
    intro x hle
    rw [cycleGraph_dist_eq (by omega)] at hle
    have h1 : (x + 4 - x).val = 4 := by
      have : x + 4 - x = ((4 : ℕ) : ZMod (2 * s)) := by push_cast; ring
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have h2 : (x - (x + 4)).val = 2 * s - 4 := by
      have hnat : (2 * s - 4) + 4 = 2 * s := by omega
      have hcast : ((2 * s - 4 : ℕ) : ZMod (2 * s)) + 4 = 0 := by
        have : (((2 * s - 4) + 4 : ℕ) : ZMod (2 * s)) = 0 := by rw [hnat, h2s_zero]
        simpa [Nat.cast_add] using this
      have : x - (x + 4) = ((2 * s - 4 : ℕ) : ZMod (2 * s)) := by
        have := congrArg (fun t => t - 4) hcast
        simpa [sub_eq_add_neg] using this.symm
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hle
    have := le_min (by omega : 4 ≤ 4) (by omega : 4 ≤ 2 * s - 4)
    omega
  have h3arc : ∀ u : α, u ∉ Set.range c →
      ∃ i : ZMod (2 * s), ∀ j : ZMod (2 * s), G.Adj u (c j) ↔ j = i - 1 ∨ j = i ∨ j = i + 1 := by
    intro u hu
    -- Helper: once `S(u) ⊆ {i - 1, i, i + 1}`, Fact 1 & Fact 2 force equality.
    have hsub_to_eq : ∀ i : ZMod (2 * s),
        (∀ j : ZMod (2 * s), G.Adj u (c j) → j = i - 1 ∨ j = i ∨ j = i + 1) →
        ∀ j : ZMod (2 * s), G.Adj u (c j) ↔ j = i - 1 ∨ j = i ∨ j = i + 1 := by
      intro i hsub
      have hm1 : G.Adj u (c (i - 1)) := by
        obtain ⟨j, huj, hj1, hj2⟩ := cycle_outside_not_sub_pair (by omega) hrot hu i
        rcases hsub j huj with rfl | rfl | rfl
        · exact huj
        · exact (hj1 rfl).elim
        · exact (hj2 rfl).elim
      have hp1 : G.Adj u (c (i + 1)) := by
        obtain ⟨j, huj, hj1, hj2⟩ := cycle_outside_not_sub_pair (by omega) hrot hu (i - 1)
        rcases hsub j huj with rfl | rfl | rfl
        · exact (hj1 rfl).elim
        · exact (hj2 (by ring)).elim
        · exact huj
      have h0 : G.Adj u (c i) := by
        by_contra hno
        apply cycle_outside_ne_two_gap (by omega) htree hc_inj hc_adj hu i
        intro j
        constructor
        · intro huj
          rcases hsub j huj with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (hno huj).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl); exact hm1; exact hp1
      intro j
      refine ⟨hsub j, ?_⟩
      rintro (rfl | rfl | rfl)
      · exact hm1
      · exact h0
      · exact hp1
    -- Helper: if `u` touches both `x` and `x + 2`, then `S(u) ⊆ {x, x + 1, x + 2}`.
    have hpair2 : ∀ x : ZMod (2 * s), G.Adj u (c x) → G.Adj u (c (x + 2)) →
        ∀ j : ZMod (2 * s), G.Adj u (c j) → j = (x + 1) - 1 ∨ j = x + 1 ∨ j = (x + 1) + 1 := by
      intro x hux hux2 j huj
      have h1 := hnear_set x j (hdiam_le_two u hu x j hux huj)
      have h2 := hdiam_le_two u hu j (x + 2) huj hux2
      rcases h1 with rfl | rfl | rfl | rfl | rfl
      · exfalso
        have h4 : x + 2 = (x - 2) + 4 := by ring
        rw [h4] at h2
        exact hdist_ge3_4 (x - 2) h2
      · exfalso
        have h3 : x + 2 = (x - 1) + 3 := by ring
        rw [h3] at h2
        exact hdist_ge3_3 (x - 1) h2
      · left; ring
      · right; left; rfl
      · right; right; ring
    obtain ⟨a, hua, -, -⟩ := cycle_outside_not_sub_pair (by omega) hrot hu 0
    obtain ⟨b₁, hub₁, hb₁_ne0, hb₁_ne1⟩ := cycle_outside_not_sub_pair (by omega) hrot hu a
    rcases hnear_set a b₁ (hdiam_le_two u hu a b₁ hua hub₁) with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(a - 2) + 1, hsub_to_eq _ (hpair2 (a - 2) hub₁ (by simpa using hua))⟩
    · obtain ⟨b₂, hub₂, hb₂_ne0, hb₂_ne1⟩ := cycle_outside_not_sub_pair (by omega) hrot hu (a - 1)
      rcases hnear_set a b₂ (hdiam_le_two u hu a b₂ hua hub₂) with rfl | rfl | rfl | rfl | rfl
      · refine ⟨(a - 2) + 1, hsub_to_eq _ (hpair2 (a - 2) hub₂ (by simpa using hua))⟩
      · exact (hb₂_ne0 rfl).elim
      · exact (hb₂_ne1 (by ring)).elim
      · refine ⟨(a - 1) + 1, hsub_to_eq _ (hpair2 (a - 1) hub₁ (by
          have h : (a - 1 : ZMod (2 * s)) + 2 = a + 1 := by ring
          rw [h]; exact hub₂))⟩
      · exfalso
        have h3 : a + 2 = (a - 1) + 3 := by ring
        have hd := hdiam_le_two u hu (a - 1) (a + 2) hub₁ hub₂
        rw [h3] at hd
        exact hdist_ge3_3 (a - 1) hd
    · exact (hb₁_ne0 rfl).elim
    · exact (hb₁_ne1 rfl).elim
    · refine ⟨a + 1, hsub_to_eq _ (hpair2 a hua hub₁)⟩
  have hblow : IsCliqueBlowup G (cycleGraph (2 * s)) :=
    cycle_blowup_of_three_arcs (by omega) hG hrad htree hc_inj hc_adj h3arc
  match s, hs, hblow with
  | n + 4, hs', hblow' => exact ⟨hs', hblow'⟩

end BranchAGe4

/-! ### 4. Branch A for `s = 3`: blowup of `C_6` or induced dominating `Q_3` -/

section BranchAS3

/-- Classification of 3-element subsets of `ZMod 6`. -/
lemma zmod6_card3_cases (T : Finset (ZMod 6)) (hcard : T.card = 3) :
    (∃ i : ZMod 6, T = {i - 1, i, i + 1}) ∨
    (∃ i : ZMod 6, T = {i, i + 1, i + 3}) ∨
    (∃ i : ZMod 6, T = {i, i + 2, i + 3}) ∨
    T = {0, 2, 4} ∨ T = {1, 3, 5} := by
  revert T
  decide

/-- Translation invariance of adjacency in `cycleGraph m`. -/
lemma cycleGraph_adj_add_left {m : ℕ} (a x y : ZMod m) :
    (cycleGraph m).Adj (a + x) (a + y) ↔ (cycleGraph m).Adj x y := by
  change (a + x ≠ a + y ∧ (a + y = a + x + 1 ∨ a + x = a + y + 1)) ↔
    (x ≠ y ∧ (y = x + 1 ∨ x = y + 1))
  constructor
  · rintro ⟨hne, h1 | h1⟩
    · exact ⟨fun h => hne (by rw [h]), Or.inl (by
        have := congrArg (fun t => t - a) h1
        simpa [add_assoc, add_comm, add_left_comm] using this)⟩
    · exact ⟨fun h => hne (by rw [h]), Or.inr (by
        have := congrArg (fun t => t - a) h1
        simpa [add_assoc, add_comm, add_left_comm] using this)⟩
  · rintro ⟨hne, h1 | h1⟩
    · exact ⟨fun h => hne (add_left_cancel h), Or.inl (by rw [h1]; ring)⟩
    · exact ⟨fun h => hne (add_left_cancel h), Or.inr (by rw [h1]; ring)⟩

/-- Unfolding of adjacency in `cycleGraph m` for decidable evaluation. -/
lemma cycleGraph_adj_iff (m : ℕ) (x y : ZMod m) :
    (cycleGraph m).Adj x y ↔ x ≠ y ∧ (y = x + 1 ∨ x = y + 1) := Iff.rfl

/-- If an outside vertex `u` attaches to `{a, a + 3}` on an induced `C_6`, then `G` contains an
induced 6-tree (built by omitting `c (a + 3)` and attaching `u` to `c a`). -/
lemma zmod6_tree_antipodal_pair {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {c : ZMod 6 → α} (hc_inj : Function.Injective c)
    (hc_adj : ∀ i j : ZMod 6, G.Adj (c i) (c j) ↔ (cycleGraph 6).Adj i j)
    {u : α} (hu : u ∉ Set.range c) {a : ZMod 6}
    (hiff : ∀ j : ZMod 6, G.Adj u (c j) ↔ j = a ∨ j = a + 3) :
    6 ≤ largestInducedTreeSize G := by
  let idx : Fin 5 → ZMod 6 := ![4, 5, 0, 1, 2]
  have hidx_inj : Function.Injective idx := by decide
  have hidx_adj : ∀ i j : Fin 5,
      (cycleGraph 6).Adj (idx i) (idx j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    simp only [cycleGraph_adj_iff]; decide
  have hidx_u : ∀ i : Fin 5, (idx i = 0 ∨ idx i = 3) ↔ i.val = 2 := by decide
  let f : Fin 6 → α := fun i => if h : i.val < 5 then c (a + idx ⟨i.val, h⟩) else u
  let p : Fin 6 → Fin 6 := ![0, 0, 1, 2, 3, 2]
  have hp_lt : ∀ i : Fin 6, 0 < i.val → (p i).val < i.val := by
    intro i hi; fin_cases i <;> simp [p] at hi ⊢
  have hp_val : ∀ i : Fin 6, 0 < i.val → i.val < 5 → (p i).val = i.val - 1 := by
    intro i hi h5; fin_cases i <;> simp [p] at hi h5 ⊢
  have hfinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
    · have hfi : f i = c (a + idx ⟨i.val, hi⟩) := dite_eq_left hi
      have hfj : f j = c (a + idx ⟨j.val, hj⟩) := dite_eq_left hj
      rw [hfi, hfj] at hij
      exact congrArg (Fin.val : Fin 5 → ℕ) (hidx_inj (add_left_cancel (hc_inj hij)))
    · have hfi : f i = c (a + idx ⟨i.val, hi⟩) := dite_eq_left hi
      have hfj : f j = u := dite_eq_right hj
      rw [hfi, hfj] at hij
      exact (hu ⟨_, hij⟩).elim
    · have hfi : f i = u := dite_eq_right hi
      have hfj : f j = c (a + idx ⟨j.val, hj⟩) := dite_eq_left hj
      rw [hfi, hfj] at hij
      exact (hu ⟨_, hij.symm⟩).elim
    · omega
  apply card_le_largestInducedTreeSize_of_parent (by omega) f p hfinj hp_lt
  · intro i hi
    by_cases hi5 : i.val < 5
    · have hpi := hp_val i hi hi5
      have hpi5 : (p i).val < 5 := by omega
      have hfi : f i = c (a + idx ⟨i.val, hi5⟩) := dite_eq_left hi5
      have hfpi : f (p i) = c (a + idx ⟨(p i).val, hpi5⟩) := dite_eq_left hpi5
      rw [hfi, hfpi, hc_adj, cycleGraph_adj_add_left, hidx_adj]
      dsimp; omega
    · have hi_eq : i = 5 := Fin.ext (by omega)
      subst hi_eq
      have hfi : f 5 = u := dite_eq_right (by decide)
      have hfpi : f (p 5) = c (a + 0) := by
        change (if h : (2 : Fin 6).val < 5 then c (a + idx ⟨(2 : Fin 6).val, h⟩) else u) = c (a + 0)
        rw [dite_eq_left (by decide)]; rfl
      rw [hfi, hfpi, add_zero, hiff]
      exact Or.inl rfl
  · intro i j hij hadj
    by_cases hi5 : i.val < 5
    · have hj5 : j.val < 5 := by omega
      have hfi : f i = c (a + idx ⟨i.val, hi5⟩) := dite_eq_left hi5
      have hfj : f j = c (a + idx ⟨j.val, hj5⟩) := dite_eq_left hj5
      rw [hfi, hfj, hc_adj, cycleGraph_adj_add_left, hidx_adj] at hadj
      have hpi := hp_val i (by omega) hi5
      dsimp at hadj; exact Fin.ext (by omega)
    · have hi_eq : i = 5 := Fin.ext (by omega)
      subst hi_eq
      have hj5 : j.val < 5 := by omega
      have hfi : f 5 = u := dite_eq_right (by decide)
      have hfj : f j = c (a + idx ⟨j.val, hj5⟩) := dite_eq_left hj5
      rw [hfi, hfj, hiff] at hadj
      have h03 : idx ⟨j.val, hj5⟩ = 0 ∨ idx ⟨j.val, hj5⟩ = 3 := by
        rcases hadj with h | h
        · left; simpa using h
        · right; exact add_left_cancel h
      have hj2 : j.val = 2 := (hidx_u ⟨j.val, hj5⟩).mp h03
      exact Fin.ext (by simpa [p] using hj2)

/-- Given an induced 4-path `t` inside an induced `C_6` and two non-adjacent outside vertices `w, u`
attaching uniquely to `t 0` and `t 2` respectively, `G` contains an induced 6-tree. -/
lemma zmod6_tree_two_out {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {c : ZMod 6 → α} (hc_inj : Function.Injective c)
    (hc_adj : ∀ i j : ZMod 6, G.Adj (c i) (c j) ↔ (cycleGraph 6).Adj i j)
    {t : Fin 4 → ZMod 6} (ht_inj : Function.Injective t)
    (ht_adj : ∀ a b : Fin 4, (cycleGraph 6).Adj (t a) (t b) ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val)
    {w u : α} (hw : w ∉ Set.range c) (hu : u ∉ Set.range c)
    (hne : w ≠ u) (hnadj : ¬ G.Adj w u)
    (hw_t : ∀ k : Fin 4, G.Adj w (c (t k)) ↔ k.val = 0)
    (hu_t : ∀ k : Fin 4, G.Adj u (c (t k)) ↔ k.val = 2) :
    6 ≤ largestInducedTreeSize G := by
  let f : Fin 6 → α := fun k =>
    if k.val = 0 then w
    else if h : k.val ≤ 4 then c (t ⟨k.val - 1, by omega⟩)
    else u
  let p : Fin 6 → Fin 6 := ![0, 0, 1, 2, 3, 3]
  have hp_lt : ∀ k : Fin 6, 0 < k.val → (p k).val < k.val := by
    intro k hk; fin_cases k <;> simp [p] at hk ⊢
  have hp_val : ∀ k : Fin 6, 0 < k.val → k.val ≤ 4 → (p k).val = k.val - 1 := by
    intro k hk h4; fin_cases k <;> simp [p] at hk h4 ⊢
  have hf0 : f 0 = w := ite_eq_left rfl
  have hf5 : f 5 = u := rfl
  have hf_mid : ∀ k : Fin 6, k.val ≠ 0 → (h : k.val ≤ 4) → f k = c (t ⟨k.val - 1, by omega⟩) := by
    intro k hk0 hk4; dsimp [f]; rw [ite_eq_right hk0, dite_eq_left hk4]
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    by_cases ha0 : a.val = 0
    · have hfa : f a = w := ite_eq_left ha0
      by_cases hb0 : b.val = 0
      · omega
      · by_cases hb4 : b.val ≤ 4
        · rw [hfa, hf_mid b hb0 hb4] at hab; exact (hw ⟨_, hab.symm⟩).elim
        · have hfb : f b = u := by dsimp [f]; rw [ite_eq_right hb0, dite_eq_right hb4]
          rw [hfa, hfb] at hab; exact (hne hab).elim
    · by_cases ha4 : a.val ≤ 4
      · have hfa := hf_mid a ha0 ha4
        by_cases hb0 : b.val = 0
        · have hfb : f b = w := ite_eq_left hb0
          rw [hfa, hfb] at hab; exact (hw ⟨_, hab⟩).elim
        · by_cases hb4 : b.val ≤ 4
          · rw [hfa, hf_mid b hb0 hb4] at hab
            have := congrArg Fin.val (ht_inj (hc_inj hab))
            dsimp at this; omega
          · have hfb : f b = u := by dsimp [f]; rw [ite_eq_right hb0, dite_eq_right hb4]
            rw [hfa, hfb] at hab; exact (hu ⟨_, hab⟩).elim
      · have hfa : f a = u := by dsimp [f]; rw [ite_eq_right ha0, dite_eq_right ha4]
        by_cases hb0 : b.val = 0
        · have hfb : f b = w := ite_eq_left hb0
          rw [hfa, hfb] at hab; exact (hne hab.symm).elim
        · by_cases hb4 : b.val ≤ 4
          · rw [hfa, hf_mid b hb0 hb4] at hab; exact (hu ⟨_, hab.symm⟩).elim
          · omega
  apply card_le_largestInducedTreeSize_of_parent (by omega) f p hfinj hp_lt
  · intro a ha
    by_cases ha1 : a.val = 1
    · have ha_eq : a = 1 := Fin.ext ha1
      subst ha_eq
      rw [hf_mid 1 (by decide) (by decide), show p 1 = 0 from rfl, hf0, SimpleGraph.adj_comm, hw_t]
      rfl
    · by_cases ha4 : a.val ≤ 4
      · have hpa := hp_val a ha ha4
        rw [hf_mid a (by omega) ha4, hf_mid (p a) (by omega) (by omega), hc_adj, ht_adj]
        dsimp; omega
      · have ha_eq : a = 5 := Fin.ext (by omega)
        subst ha_eq
        rw [hf5, show p 5 = 3 from rfl, hf_mid 3 (by decide) (by decide), hu_t]
        rfl
  · intro a b hba hadj
    by_cases ha4 : a.val ≤ 4
    · have hfa := hf_mid a (by omega) ha4
      by_cases hb0 : b.val = 0
      · have hfb : f b = w := ite_eq_left hb0
        rw [hfa, hfb, SimpleGraph.adj_comm, hw_t] at hadj
        have ha1 : a.val = 1 := by dsimp at hadj; omega
        have hpa := hp_val a (by omega) ha4
        exact Fin.ext (by omega)
      · have hfb := hf_mid b hb0 (by omega)
        rw [hfa, hfb, hc_adj, ht_adj] at hadj
        have hpa := hp_val a (by omega) ha4
        dsimp at hadj; exact Fin.ext (by omega)
    · have ha_eq : a = 5 := Fin.ext (by omega)
      subst ha_eq
      by_cases hb0 : b.val = 0
      · have hfb : f b = w := ite_eq_left hb0
        rw [hf5, hfb] at hadj
        exact (hnadj hadj.symm).elim
      · have hfb := hf_mid b hb0 (by omega)
        rw [hf5, hfb, hu_t] at hadj
        have hb3 : b.val = 3 := by dsimp at hadj; omega
        exact Fin.ext (by simpa [p] using hb3)

/-- Indexing of the 6 cycle vertices inside `Q_3 = crownGraph 4`. -/
def q3Cyc : Bool → Fin 3 → ZMod 6
  | false, 0 => 0
  | false, 1 => 2
  | false, 2 => 4
  | true, 0 => 3
  | true, 1 => 5
  | true, 2 => 1

/-- For `s = 3`, if a minimum CDS induces `P_4` in a graph with `rad(G) = 3` and `tree(G) = 5`,
then either `G` is a pure clique blowup of `C_6`, or `G` contains an induced dominating `Q_3`
(`crownGraph 4`). -/
theorem s3_branchA_cycle_or_Q3 {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (hG : G.Connected) (hrad : G.radius.toNat = 3)
    (htree : largestInducedTreeSize G = 5)
    {D : Finset α} (hD : IsMinCDS G D)
    (q : Fin 4 → α) (hq_inj : Function.Injective q)
    (hq_img : Finset.univ.image q = D)
    (hq_adj : ∀ i j : Fin 4, G.Adj (q i) (q j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    IsCliqueBlowup G (cycleGraph 6) ∨
      ∃ c : Bool × Fin 4 → α, Function.Injective c ∧
        (∀ x y, G.Adj (c x) (c y) ↔ (crownGraph 4).Adj x y) ∧
        (∀ v : α, v ∈ Set.range c ∨ ∃ x, G.Adj v (c x)) := by
  classical
  obtain ⟨c, hc_inj, hc_adj, hrot⟩ :=
    exists_induced_dominating_cycle (s := 3) (by omega) htree hD q hq_inj hq_img hq_adj
  have hcyc_dist : ∀ i j : ZMod 6, G.dist (c i) (c j) ≤ (cycleGraph 6).dist i j :=
    induced_cycle_dist_le (by omega) hG hc_adj
  let S : α → Finset (ZMod 6) := fun u => Finset.univ.filter (fun j => G.Adj u (c j))
  have hmem_S : ∀ u j, j ∈ S u ↔ G.Adj u (c j) := fun u j => by simp [S]
  -- Step 1: Every `u ∉ range c` has `3 ≤ (S u).card`.
  have hcard_ge3 : ∀ u : α, u ∉ Set.range c → 3 ≤ (S u).card := by
    intro u hu
    by_contra hlt
    have hcard_le2 : (S u).card ≤ 2 := by omega
    obtain ⟨a₀, hua₀, -, -⟩ := cycle_outside_not_sub_pair (s := 3) (by omega) hrot hu 0
    have hSne : (S u).Nonempty := ⟨a₀, (hmem_S u a₀).mpr hua₀⟩
    have hpos : 1 ≤ (S u).card := Finset.card_pos.mpr hSne
    have hcases : (S u).card = 1 ∨ (S u).card = 2 := by omega
    rcases hcases with h1 | h2
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      obtain ⟨j, huj, hja, -⟩ := cycle_outside_not_sub_pair (s := 3) (by omega) hrot hu a
      have hj : j ∈ ({a} : Finset (ZMod 6)) := ha ▸ (hmem_S u j).mpr huj
      exact hja (Finset.mem_singleton.mp hj)
    · obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp h2
      have hiff : ∀ j : ZMod 6, G.Adj u (c j) ↔ j = a ∨ j = b := fun j => by
        rw [← hmem_S, hSab, Finset.mem_insert, Finset.mem_singleton]
      have hdiff_cases : b = a + 1 ∨ b = a + 2 ∨ b = a + 3 ∨ b = a + 4 ∨ b = a + 5 := by
        have h : ∀ x y : ZMod 6, x ≠ y →
            y = x + 1 ∨ y = x + 2 ∨ y = x + 3 ∨ y = x + 4 ∨ y = x + 5 := by decide
        exact h a b hab
      rcases hdiff_cases with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨j, huj, hj1, hj2⟩ := cycle_outside_not_sub_pair (s := 3) (by omega) hrot hu a
        rcases (hiff j).mp huj with h | h
        · exact hj1 h
        · exact hj2 h
      · apply cycle_outside_ne_two_gap (s := 3) (by omega) htree hc_inj hc_adj hu (a + 1)
        intro j
        rw [hiff j]
        have h1 : (a + 1 : ZMod 6) - 1 = a := by ring
        have h2 : (a + 1 : ZMod 6) + 1 = a + 2 := by ring
        rw [h1, h2]
      · have h6 := zmod6_tree_antipodal_pair hc_inj hc_adj hu hiff
        omega
      · apply cycle_outside_ne_two_gap (s := 3) (by omega) htree hc_inj hc_adj hu (a + 5)
        intro j
        rw [hiff j]
        have h1 : (a + 5 : ZMod 6) - 1 = a + 4 := by ring
        have h2 : (a + 5 : ZMod 6) + 1 = a := by
          have : (5 : ZMod 6) + 1 = 0 := by decide
          calc (a + 5 : ZMod 6) + 1 = a + (5 + 1) := by ring
            _ = a + 0 := by rw [this]
            _ = a := by ring
        rw [h1, h2, or_comm]
      · obtain ⟨j, huj, hj1, hj2⟩ := cycle_outside_not_sub_pair (s := 3) (by omega) hrot hu (a + 5)
        rcases (hiff j).mp huj with h | h
        · exact hj2 (by
            have : (5 : ZMod 6) + 1 = 0 := by decide
            calc j = a := h
              _ = a + 0 := by ring
              _ = a + (5 + 1) := by rw [this]
              _ = (a + 5) + 1 := by ring)
        · exact hj1 h
  -- Step 2: Every `u ∉ range c` has `(S u).card ≤ 3`, hence `(S u).card = 3`.
  have hcard_eq3 : ∀ u : α, u ∉ Set.range c → (S u).card = 3 := by
    intro u hu
    have hge := hcard_ge3 u hu
    suffices hle : (S u).card ≤ 3 by omega
    by_contra hgt
    have h4 : 4 ≤ (S u).card := by omega
    have hdist_u_c : ∀ j : ZMod 6, G.dist u (c j) ≤ 2 := by
      intro j
      by_cases hj : j ∈ S u
      · rw [dist_eq_one_of_adj ((hmem_S u j).mp hj)]; omega
      · have hnb : (j - 1 ∈ S u) ∨ (j + 1 ∈ S u) := by
          by_contra hboth
          push Not at hboth
          have hsub : S u ⊆ (Finset.univ : Finset (ZMod 6)) \ {j - 1, j, j + 1} := by
            intro x hx
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h => hboth.1 (h ▸ hx), fun h => hj (h ▸ hx), fun h => hboth.2 (h ▸ hx)⟩
          have h3card : ({j - 1, j, j + 1} : Finset (ZMod 6)).card = 3 :=
            (by decide : ∀ x : ZMod 6, ({x - 1, x, x + 1} : Finset (ZMod 6)).card = 3) j
          have hle3 : ((Finset.univ : Finset (ZMod 6)) \ {j - 1, j, j + 1}).card = 3 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, h3card]
          have := Finset.card_le_card hsub
          omega
        rcases hnb with h | h
        · have htri := dist_triangle_of_connected hG u (c (j - 1)) (c j)
          rw [dist_eq_one_of_adj ((hmem_S u _).mp h),
            dist_eq_one_of_adj ((hc_adj _ _).mpr (cycleGraph_adj_sub_one (by omega) j).symm)] at htri
          omega
        · have htri := dist_triangle_of_connected hG u (c (j + 1)) (c j)
          rw [dist_eq_one_of_adj ((hmem_S u _).mp h),
            dist_eq_one_of_adj ((hc_adj _ _).mpr (cycleGraph_adj_add_one (by omega) j).symm)] at htri
          omega
    obtain ⟨z, hz⟩ := exists_dist_ge_radius hG u
    rw [hrad] at hz
    have hz_not : z ∉ Set.range c := by
      rintro ⟨j, rfl⟩
      have := hdist_u_c j
      omega
    have hdisj : Disjoint (S u) (S z) := by
      rw [Finset.disjoint_left]
      intro j hju hjz
      have htri := dist_triangle_of_connected hG u (c j) z
      rw [dist_eq_one_of_adj ((hmem_S u j).mp hju),
        dist_eq_one_of_adj ((hmem_S z j).mp hjz).symm] at htri
      omega
    have hsum : (S u).card + (S z).card ≤ 6 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc (S u ∪ S z).card ≤ (Finset.univ : Finset (ZMod 6)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 6 := by simp
    have hz3 := hcard_ge3 z hz_not
    omega
  -- Step 3: Exclude `{i, i + 1, i + 3}` and `{i, i + 2, i + 3}`.
  have hno_asym1 : ∀ u : α, u ∉ Set.range c → ∀ i : ZMod 6, S u ≠ {i, i + 1, i + 3} := by
    intro u hu i hSu
    have hu_iff : ∀ j : ZMod 6, G.Adj u (c j) ↔ j = i ∨ j = i + 1 ∨ j = i + 3 := fun j => by
      rw [← hmem_S, hSu]; simp
    have hdist_anti : ∀ j : ZMod 6, G.dist (c (i + 3)) (c j) ≤ 2 := by
      intro j
      by_cases hj : j = i
      · rw [hj]
        have htri := dist_triangle_of_connected hG (c (i + 3)) u (c i)
        rw [dist_eq_one_of_adj ((hu_iff (i + 3)).mpr (Or.inr (Or.inr rfl))).symm,
          dist_eq_one_of_adj ((hu_iff i).mpr (Or.inl rfl))] at htri
        omega
      · have hne : j ≠ (i + 3) + (3 : ZMod 6) := by
          have : (i + 3) + (3 : ZMod 6) = i :=
            (by decide : ∀ x : ZMod 6, (x + 3) + 3 = x) i
          rwa [this]
        exact (hcyc_dist (i + 3) j).trans ((cycleGraph_even_antipode (s := 3) (by omega) (i + 3)).2 j hne)
    obtain ⟨w, hw⟩ := exists_dist_ge_radius hG (c (i + 3))
    rw [hrad] at hw
    have hw_not : w ∉ Set.range c := by
      rintro ⟨j, rfl⟩; have := hdist_anti j; omega
    have hnw_u : ¬ G.Adj w u := by
      intro hwu
      have htri := dist_triangle_of_connected hG (c (i + 3)) u w
      rw [dist_eq_one_of_adj ((hu_iff (i + 3)).mpr (Or.inr (Or.inr rfl))).symm,
        dist_eq_one_of_adj hwu.symm] at htri
      omega
    have hw_ne_u : w ≠ u := by
      intro hEq; subst hEq
      have h1 : G.dist (c (i + 3)) w = 1 :=
        dist_eq_one_of_adj ((hu_iff (i + 3)).mpr (Or.inr (Or.inr rfl))).symm
      omega
    have hSw_sub : S w ⊆ {i - 1, i, i + 1} := by
      intro j hj
      have htri := dist_triangle_of_connected hG (c (i + 3)) (c j) w
      rw [dist_eq_one_of_adj ((hmem_S w j).mp hj).symm] at htri
      have h2 : 2 ≤ (cycleGraph 6).dist (i + 3) j := le_trans (by omega) (hcyc_dist (i + 3) j)
      have hfar : ∀ x y : ZMod 6, 2 ≤ (cycleGraph 6).dist (x + 3) y →
          y ∈ ({x - 1, x, x + 1} : Finset (ZMod 6)) := by
        intro x y hd
        rw [cycleGraph_dist_eq (by omega)] at hd
        revert x y hd; decide
      exact hfar i j h2
    have hSw_eq : S w = {i - 1, i, i + 1} := by
      apply Finset.eq_of_subset_of_card_le hSw_sub
      have h3 : ({i - 1, i, i + 1} : Finset (ZMod 6)).card = 3 :=
        (by decide : ∀ x : ZMod 6, ({x - 1, x, x + 1} : Finset (ZMod 6)).card = 3) i
      rw [h3, hcard_eq3 w hw_not]
    have hw_iff : ∀ j : ZMod 6, G.Adj w (c j) ↔ j = i - 1 ∨ j = i ∨ j = i + 1 := fun j => by
      rw [← hmem_S, hSw_eq]; simp
    let d : Fin 4 → ZMod 6 := ![5, 4, 3, 2]
    have hd_inj : Function.Injective d := by decide
    have hd_adj : ∀ a b : Fin 4,
        (cycleGraph 6).Adj (d a) (d b) ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
      simp only [cycleGraph_adj_iff]; decide
    have hd_w : ∀ k : Fin 4, (d k = 5 ∨ d k = 0 ∨ d k = 1) ↔ k.val = 0 := by decide
    have hd_u : ∀ k : Fin 4, (d k = 0 ∨ d k = 1 ∨ d k = 3) ↔ k.val = 2 := by decide
    have h6 : 6 ≤ largestInducedTreeSize G := by
      refine zmod6_tree_two_out hc_inj hc_adj (t := fun k => i + d k)
        (fun a b h => hd_inj (add_left_cancel h))
        (fun a b => by rw [cycleGraph_adj_add_left, hd_adj])
        hw_not hu hw_ne_u hnw_u ?_ ?_
      · intro k
        rw [hw_iff, ← hd_w k]
        have hsub : i - 1 = i + (5 : ZMod 6) :=
          (by decide : ∀ x : ZMod 6, x - 1 = x + 5) i
        rw [hsub]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (add_left_cancel h)
          · exact Or.inr (Or.inl (by simpa using h))
          · exact Or.inr (Or.inr (add_left_cancel h))
        · rintro (h | h | h) <;> rw [h]
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (add_zero i))
          · exact Or.inr (Or.inr rfl)
      · intro k
        rw [hu_iff, ← hd_u k]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (by simpa using h)
          · exact Or.inr (Or.inl (add_left_cancel h))
          · exact Or.inr (Or.inr (add_left_cancel h))
        · rintro (h | h | h) <;> rw [h]
          · exact Or.inl (add_zero i)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
    omega
  have hno_asym2 : ∀ u : α, u ∉ Set.range c → ∀ i : ZMod 6, S u ≠ {i, i + 2, i + 3} := by
    intro u hu i hSu
    have hu_iff : ∀ j : ZMod 6, G.Adj u (c j) ↔ j = i ∨ j = i + 2 ∨ j = i + 3 := fun j => by
      rw [← hmem_S, hSu]; simp
    have hdist_anti : ∀ j : ZMod 6, G.dist (c i) (c j) ≤ 2 := by
      intro j
      by_cases hj : j = i + 3
      · subst hj
        have htri := dist_triangle_of_connected hG (c i) u (c (i + 3))
        rw [dist_eq_one_of_adj ((hu_iff i).mpr (Or.inl rfl)).symm,
          dist_eq_one_of_adj ((hu_iff (i + 3)).mpr (Or.inr (Or.inr rfl)))] at htri
        omega
      · exact (hcyc_dist i j).trans ((cycleGraph_even_antipode (s := 3) (by omega) i).2 j hj)
    obtain ⟨w, hw⟩ := exists_dist_ge_radius hG (c i)
    rw [hrad] at hw
    have hw_not : w ∉ Set.range c := by
      rintro ⟨j, rfl⟩; have := hdist_anti j; omega
    have hnw_u : ¬ G.Adj w u := by
      intro hwu
      have htri := dist_triangle_of_connected hG (c i) u w
      rw [dist_eq_one_of_adj ((hu_iff i).mpr (Or.inl rfl)).symm,
        dist_eq_one_of_adj hwu.symm] at htri
      omega
    have hw_ne_u : w ≠ u := by
      intro hEq; subst hEq
      have h1 : G.dist (c i) w = 1 :=
        dist_eq_one_of_adj ((hu_iff i).mpr (Or.inl rfl)).symm
      omega
    have hSw_sub : S w ⊆ {i + 2, i + 3, i + 4} := by
      intro j hj
      have htri := dist_triangle_of_connected hG (c i) (c j) w
      rw [dist_eq_one_of_adj ((hmem_S w j).mp hj).symm] at htri
      have h2 : 2 ≤ (cycleGraph 6).dist i j := le_trans (by omega) (hcyc_dist i j)
      have hfar : ∀ x y : ZMod 6, 2 ≤ (cycleGraph 6).dist x y →
          y ∈ ({x + 2, x + 3, x + 4} : Finset (ZMod 6)) := by
        intro x y hd
        rw [cycleGraph_dist_eq (by omega)] at hd
        revert x y hd; decide
      exact hfar i j h2
    have hSw_eq : S w = {i + 2, i + 3, i + 4} := by
      apply Finset.eq_of_subset_of_card_le hSw_sub
      have h3 : ({i + 2, i + 3, i + 4} : Finset (ZMod 6)).card = 3 :=
        (by decide : ∀ x : ZMod 6, ({x + 2, x + 3, x + 4} : Finset (ZMod 6)).card = 3) i
      rw [h3, hcard_eq3 w hw_not]
    have hw_iff : ∀ j : ZMod 6, G.Adj w (c j) ↔ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := fun j => by
      rw [← hmem_S, hSw_eq]; simp
    let d : Fin 4 → ZMod 6 := ![4, 5, 0, 1]
    have hd_inj : Function.Injective d := by decide
    have hd_adj : ∀ a b : Fin 4,
        (cycleGraph 6).Adj (d a) (d b) ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
      simp only [cycleGraph_adj_iff]; decide
    have hd_w : ∀ k : Fin 4, (d k = 2 ∨ d k = 3 ∨ d k = 4) ↔ k.val = 0 := by decide
    have hd_u : ∀ k : Fin 4, (d k = 0 ∨ d k = 2 ∨ d k = 3) ↔ k.val = 2 := by decide
    have h6 : 6 ≤ largestInducedTreeSize G := by
      refine zmod6_tree_two_out hc_inj hc_adj (t := fun k => i + d k)
        (fun a b h => hd_inj (add_left_cancel h))
        (fun a b => by rw [cycleGraph_adj_add_left, hd_adj])
        hw_not hu hw_ne_u hnw_u ?_ ?_
      · intro k
        rw [hw_iff, ← hd_w k]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (add_left_cancel h)
          · exact Or.inr (Or.inl (add_left_cancel h))
          · exact Or.inr (Or.inr (add_left_cancel h))
        · rintro (h | h | h) <;> rw [h]
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      · intro k
        rw [hu_iff, ← hd_u k]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (by simpa using h)
          · exact Or.inr (Or.inl (add_left_cancel h))
          · exact Or.inr (Or.inr (add_left_cancel h))
        · rintro (h | h | h) <;> rw [h]
          · exact Or.inl (add_zero i)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
    omega
  -- Step 4: Branch on whether any `u ∉ range c` has alternating triple `{0, 2, 4}` or `{1, 3, 5}`.
  by_cases halt : ∃ a : α, a ∉ Set.range c ∧ (S a = {0, 2, 4} ∨ S a = {1, 3, 5})
  · right
    obtain ⟨a, ha_not, ha_trip⟩ := halt
    -- Shift `c` by `0` or `1` so `a` attaches to `{0, 2, 4}` on the shifted cycle `c'`.
    let shift : ZMod 6 := if S a = {0, 2, 4} then 0 else 1
    let c' : ZMod 6 → α := fun j => c (shift + j)
    have hc'_inj : Function.Injective c' := fun i j h => add_left_cancel (hc_inj h)
    have hc'_adj : ∀ i j : ZMod 6, G.Adj (c' i) (c' j) ↔ (cycleGraph 6).Adj i j := by
      intro i j; dsimp [c']; rw [hc_adj, cycleGraph_adj_add_left]
    have hrange_c' : Set.range c' = Set.range c := by
      ext v
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨shift + j, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨j - shift, by simp [c']⟩
    have ha_not' : a ∉ Set.range c' := hrange_c'.symm ▸ ha_not
    have ha_adj' : ∀ j : ZMod 6, G.Adj a (c' j) ↔ j = 0 ∨ j = 2 ∨ j = 4 := by
      intro j
      dsimp [c']
      rw [← hmem_S]
      by_cases h024 : S a = {0, 2, 4}
      · have hsh : shift = 0 := ite_eq_left h024
        rw [hsh, zero_add, h024]
        simp
      · have hsh : shift = 1 := ite_eq_right h024
        have h135 : S a = {1, 3, 5} := ha_trip.resolve_left h024
        rw [hsh, h135]
        revert j; decide
    have hdist_a_c' : ∀ j : ZMod 6, G.dist a (c' j) ≤ 2 := by
      intro j
      by_cases hj : j = 0 ∨ j = 2 ∨ j = 4
      · rw [dist_eq_one_of_adj ((ha_adj' j).mpr hj)]; omega
      · have hnext : j + 1 = 0 ∨ j + 1 = 2 ∨ j + 1 = 4 := by revert j hj; decide
        have htri := dist_triangle_of_connected hG a (c' (j + 1)) (c' j)
        rw [dist_eq_one_of_adj ((ha_adj' (j + 1)).mpr hnext),
          dist_eq_one_of_adj ((hc'_adj (j + 1) j).mpr (cycleGraph_adj_add_one (by omega) j).symm)] at htri
        omega
    obtain ⟨b, hb⟩ := exists_dist_ge_radius hG a
    rw [hrad] at hb
    have hb_not' : b ∉ Set.range c' := by
      rintro ⟨j, rfl⟩; have := hdist_a_c' j; omega
    have hb_not : b ∉ Set.range c := hrange_c' ▸ hb_not'
    have hnab : ¬ G.Adj a b := by
      intro hab; have := dist_eq_one_of_adj hab; omega
    have hne_ab : a ≠ b := by
      intro hEq; subst hEq; simp at hb
    let S' : α → Finset (ZMod 6) := fun u => Finset.univ.filter (fun j => G.Adj u (c' j))
    have hS'card_b : (S' b).card = 3 := by
      have heq : (S' b).card = (S b).card := by
        refine Finset.card_bij (fun j _ => shift + j) ?_ ?_ ?_
        · intro j hj
          simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj
        · intro j₁ _ j₂ _ h; exact add_left_cancel h
        · intro k hk
          simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact ⟨k - shift, by simpa [c'] using hk, add_sub_cancel shift k⟩
      rw [heq, hcard_eq3 b hb_not]
    have hS'b_sub : S' b ⊆ {1, 3, 5} := by
      intro j hj
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hnot024 : ¬ (j = 0 ∨ j = 2 ∨ j = 4) := by
        intro h
        have htri := dist_triangle_of_connected hG a (c' j) b
        rw [dist_eq_one_of_adj ((ha_adj' j).mpr h), dist_eq_one_of_adj hj.symm] at htri
        omega
      exact (by decide : ∀ x : ZMod 6, ¬ (x = 0 ∨ x = 2 ∨ x = 4) → x ∈ ({1, 3, 5} : Finset (ZMod 6)))
        j hnot024
    have hS'b_eq : S' b = {1, 3, 5} := by
      apply Finset.eq_of_subset_of_card_le hS'b_sub
      rw [hS'card_b]; decide
    have hb_adj' : ∀ j : ZMod 6, G.Adj b (c' j) ↔ j = 1 ∨ j = 3 ∨ j = 5 := fun j => by
      have h : j ∈ S' b ↔ G.Adj b (c' j) := by simp [S']
      rw [← h, hS'b_eq]; simp
    have hq3_cyc_inj : ∀ b₁ i₁ b₂ i₂, q3Cyc b₁ i₁ = q3Cyc b₂ i₂ → b₁ = b₂ ∧ i₁ = i₂ := by decide
    have hq3_cyc_adj : ∀ b₁ i₁ b₂ i₂,
        (cycleGraph 6).Adj (q3Cyc b₁ i₁) (q3Cyc b₂ i₂) ↔ b₁ ≠ b₂ ∧ i₁ ≠ i₂ := by
      simp only [cycleGraph_adj_iff]; decide
    have hq3_cyc_a : ∀ bl i, (q3Cyc bl i = 0 ∨ q3Cyc bl i = 2 ∨ q3Cyc bl i = 4) ↔ bl = false := by
      decide
    have hq3_cyc_b : ∀ bl i, (q3Cyc bl i = 1 ∨ q3Cyc bl i = 3 ∨ q3Cyc bl i = 5) ↔ bl = true := by
      decide
    let q3 : Bool × Fin 4 → α := fun p =>
      if h : p.2.val < 3 then c' (q3Cyc p.1 ⟨p.2.val, h⟩)
      else if p.1 then a else b
    have hq3_inj : Function.Injective q3 := by
      rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
      by_cases h1 : i₁.val < 3 <;> by_cases h2 : i₂.val < 3
      · have hq1 : q3 (b₁, i₁) = c' (q3Cyc b₁ ⟨i₁.val, h1⟩) := dite_eq_left h1
        have hq2 : q3 (b₂, i₂) = c' (q3Cyc b₂ ⟨i₂.val, h2⟩) := dite_eq_left h2
        rw [hq1, hq2] at h
        obtain ⟨hb, hi⟩ := hq3_cyc_inj b₁ ⟨i₁.val, h1⟩ b₂ ⟨i₂.val, h2⟩ (hc'_inj h)
        exact Prod.ext hb (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) hi))
      · have hq1 : q3 (b₁, i₁) = c' (q3Cyc b₁ ⟨i₁.val, h1⟩) := dite_eq_left h1
        have hq2 : q3 (b₂, i₂) = if b₂ then a else b := dite_eq_right h2
        rw [hq1, hq2] at h
        cases b₂ <;> simp at h
        · exact (hb_not' ⟨_, h⟩).elim
        · exact (ha_not' ⟨_, h⟩).elim
      · have hq1 : q3 (b₁, i₁) = if b₁ then a else b := dite_eq_right h1
        have hq2 : q3 (b₂, i₂) = c' (q3Cyc b₂ ⟨i₂.val, h2⟩) := dite_eq_left h2
        rw [hq1, hq2] at h
        cases b₁ <;> simp at h
        · exact (hb_not' ⟨_, h.symm⟩).elim
        · exact (ha_not' ⟨_, h.symm⟩).elim
      · have hq1 : q3 (b₁, i₁) = if b₁ then a else b := dite_eq_right h1
        have hq2 : q3 (b₂, i₂) = if b₂ then a else b := dite_eq_right h2
        have hi_eq : i₁ = i₂ := Fin.ext (by omega)
        rw [hq1, hq2] at h
        cases b₁ <;> cases b₂ <;> simp at h
        · exact Prod.ext rfl hi_eq
        · exact (hne_ab h.symm).elim
        · exact (hne_ab h).elim
        · exact Prod.ext rfl hi_eq
    have hq3_adj : ∀ x y : Bool × Fin 4, G.Adj (q3 x) (q3 y) ↔ (crownGraph 4).Adj x y := by
      rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      change G.Adj (q3 (b₁, i₁)) (q3 (b₂, i₂)) ↔ (b₁ ≠ b₂ ∧ i₁ ≠ i₂)
      by_cases h1 : i₁.val < 3 <;> by_cases h2 : i₂.val < 3
      · have hq1 : q3 (b₁, i₁) = c' (q3Cyc b₁ ⟨i₁.val, h1⟩) := dite_eq_left h1
        have hq2 : q3 (b₂, i₂) = c' (q3Cyc b₂ ⟨i₂.val, h2⟩) := dite_eq_left h2
        rw [hq1, hq2, hc'_adj, hq3_cyc_adj]
        have hne_i : (⟨i₁.val, h1⟩ : Fin 3) ≠ ⟨i₂.val, h2⟩ ↔ i₁ ≠ i₂ := by
          simp [Fin.ext_iff]
        rw [hne_i]
      · have hq1 : q3 (b₁, i₁) = c' (q3Cyc b₁ ⟨i₁.val, h1⟩) := dite_eq_left h1
        have hq2 : q3 (b₂, i₂) = if b₂ then a else b := dite_eq_right h2
        have hi_ne : i₁ ≠ i₂ := fun h => h2 (h ▸ h1)
        rw [hq1, hq2]
        cases b₂ <;> simp [hi_ne]
        · rw [SimpleGraph.adj_comm, hb_adj', hq3_cyc_b]
        · rw [SimpleGraph.adj_comm, ha_adj', hq3_cyc_a]
      · have hq1 : q3 (b₁, i₁) = if b₁ then a else b := dite_eq_right h1
        have hq2 : q3 (b₂, i₂) = c' (q3Cyc b₂ ⟨i₂.val, h2⟩) := dite_eq_left h2
        have hi_ne : i₁ ≠ i₂ := fun h => h1 (h.symm ▸ h2)
        rw [hq1, hq2]
        cases b₁ <;> simp [hi_ne]
        · rw [hb_adj', hq3_cyc_b]
        · rw [ha_adj', hq3_cyc_a]
      · have hq1 : q3 (b₁, i₁) = if b₁ then a else b := dite_eq_right h1
        have hq2 : q3 (b₂, i₂) = if b₂ then a else b := dite_eq_right h2
        have hi_eq : i₁ = i₂ := Fin.ext (by omega)
        rw [hq1, hq2, hi_eq]
        cases b₁ <;> cases b₂ <;> simp [hnab, SimpleGraph.adj_comm]
    have hq3_dom : ∀ v : α, v ∈ Set.range q3 ∨ ∃ x : Bool × Fin 4, G.Adj v (q3 x) := by
      have hc'_in_q3 : ∀ j : ZMod 6, c' j ∈ Set.range q3 := by
        intro j
        have h : ∃ bl : Bool, ∃ k : Fin 3, q3Cyc bl k = j := by revert j; decide
        obtain ⟨bl, k, rfl⟩ := h
        refine ⟨(bl, ⟨k.val, by omega⟩), ?_⟩
        dsimp [q3]
        rw [ite_eq_left k.isLt]
      intro v
      by_cases hv : v ∈ Set.range c'
      · obtain ⟨j, rfl⟩ := hv
        exact Or.inl (hc'_in_q3 j)
      · have hv_not : v ∉ Set.range c := hrange_c' ▸ hv
        obtain ⟨j, hvj, -, -⟩ := cycle_outside_not_sub_pair (s := 3) (by omega) hrot hv_not 0
        obtain ⟨x, hx⟩ := hc'_in_q3 (j - shift)
        refine Or.inr ⟨x, ?_⟩
        rw [hx]
        simpa [c'] using hvj
    exact ⟨q3, hq3_inj, hq3_adj, hq3_dom⟩
  · left
    push Not at halt
    apply cycle_blowup_of_three_arcs (s := 3) (by omega) hG hrad htree hc_inj hc_adj
    intro u hu
    rcases zmod6_card3_cases (S u) (hcard_eq3 u hu) with
      ⟨i, hSu⟩ | ⟨i, hSu⟩ | ⟨i, hSu⟩ | hSu | hSu
    · refine ⟨i, fun j => ?_⟩
      rw [← hmem_S, hSu]; simp
    · exact (hno_asym1 u hu i hSu).elim
    · exact (hno_asym2 u hu i hSu).elim
    · exact ((halt u hu).1 hSu).elim
    · exact ((halt u hu).2 hSu).elim

end BranchAS3

end WrittenOnTheWallII.GraphConjecture84
