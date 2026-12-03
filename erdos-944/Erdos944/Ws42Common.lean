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

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-!
# Shared bridge lemmas for Erdős Problem 944 (WS42)
-/

@[expose] public section


namespace WS42Common

open SimpleGraph

/-- Definitionally equal to `Erdos944.SimpleGraph.IsErdos944`. -/
def IsErdos944Prop {V : Type*} (G : SimpleGraph V) (k r : ℕ) : Prop :=
  G.IsCritical k ∧ ∀ (edges : Set (Sym2 V)), G.IsCriticalEdges edges → r < edges.ncard

/-- Graph isomorphisms preserve chromatic number. -/
lemma chromaticNumber_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.chromaticNumber = H.chromaticNumber := by
  have hcol : ∀ n : ℕ, G.Colorable n ↔ H.Colorable n := fun n =>
    ⟨fun ⟨c⟩ => ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ => ⟨c.comp e.toHom⟩⟩
  have hset : Set.ofPred G.Colorable = Set.ofPred H.Colorable := Set.ext hcol
  simp only [SimpleGraph.chromaticNumber, hset]

/-- Predicate stating that an unordered pair is monochromatic under `c`. -/
def IsMono {V α : Type*} (c : V → α) : Sym2 V → Prop :=
  Sym2.lift ⟨fun x y => c x = c y, fun _ _ => propext eq_comm⟩

instance instDecidableIsMono {V α : Type*} [DecidableEq α] (c : V → α) (e : Sym2 V) :
    Decidable (IsMono c e) :=
  Quot.recOnSubsingleton e fun p => inferInstanceAs (Decidable (c p.1 = c p.2))

/-- The finite set of monochromatic edges of `G` under `c`. -/
def badEdges {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → α) : Finset (Sym2 V) :=
  Finset.univ.filter fun e => e ∈ G.edgeSet ∧ IsMono c e

lemma mem_badEdges_mk {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → α) {x y : V} :
    s(x, y) ∈ badEdges G c ↔ G.Adj x y ∧ c x = c y := by
  rw [badEdges, Finset.mem_filter]
  simp [IsMono]

/-- Main reduction from punctured `(k-1)`-colorings and monochromatic edge lower bounds
to `IsErdos944Prop G k r`. -/
theorem isErdos944Prop_of_punctured_and_badEdges
    {V : Type 0} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k r : ℕ) (hk : 1 ≤ k) (_hr : 1 ≤ r)
    (hpunct : ∀ v : V, ∃ c : V → Fin (k - 1),
      ∀ x y : V, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y)
    (hbad : ∀ c : V → Fin (k - 1), r < (badEdges G c).card) :
    IsErdos944Prop G k r := by
  have hnot_del : ∀ edges : Set (Sym2 V), edges.ncard ≤ r →
      ¬ (G.deleteEdges edges).Colorable (k - 1) := by
    intro edges hed ⟨col⟩
    have hsub : (badEdges G col : Set (Sym2 V)) ⊆ edges := by
      intro e he
      rw [Finset.mem_coe, badEdges, Finset.mem_filter] at he
      rcases he with ⟨_, hadj, hmono⟩
      induction e using Sym2.ind with
      | _ x y =>
        by_contra hne
        have hadj' : (G.deleteEdges edges).Adj x y := by
          rw [SimpleGraph.deleteEdges_adj]
          exact ⟨hadj, hne⟩
        exact col.valid hadj' hmono
    have hle : (badEdges G col).card ≤ edges.ncard := by
      have hfin : edges.Finite := Set.toFinite edges
      simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub hfin
    have hlt := hbad col
    omega
  have hnot_km1 : ¬ G.Colorable (k - 1) := by
    have h0 := hnot_del ∅ (by simp)
    simpa [SimpleGraph.deleteEdges_empty] using h0
  have hneV : Nonempty V := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hnot_km1 ⟨Coloring.mk (fun v => False.elim (IsEmpty.false v))
      (fun {v} => False.elim (IsEmpty.false v))⟩
  have hcol_k : G.Colorable k := by
    obtain ⟨v0⟩ := hneV
    obtain ⟨c, hc⟩ := hpunct v0
    refine ⟨Coloring.mk (fun u => if h : u = v0 then ⟨k - 1, by omega⟩
      else ⟨(c u).1, by omega⟩) ?_⟩
    intro x y hxy
    by_cases hx : x = v0
    · subst hx
      have hy : y ≠ x := hxy.ne.symm
      simp only [↓reduceDIte, hy]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    · by_cases hy : y = v0
      · subst hy
        simp only [hx, ↓reduceDIte]
        intro heq
        have hval := congrArg Fin.val heq
        dsimp at hval
        omega
      · simp only [hx, hy, ↓reduceDIte]
        intro heq
        exact hc x y hx hy hxy (Fin.ext (by simpa using congrArg Fin.val heq))
  have hchi : G.chromaticNumber = k := by
    apply le_antisymm
    · exact G.chromaticNumber_le_iff_colorable.mpr hcol_k
    · have hlt : ∀ m : ℕ, m < G.chromaticNumber ↔ ¬ G.Colorable m := fun m => by
        rw [← G.chromaticNumber_le_iff_colorable, not_le]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simpa [ENat.add_one_le_iff] using (hlt m).mpr hnot_km1
  refine ⟨⟨hchi, ?_⟩, ?_⟩
  · intro v
    change ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber <
      (⊤ : G.Subgraph).coe.chromaticNumber
    have htop : (⊤ : G.Subgraph).coe.chromaticNumber = k :=
      (chromaticNumber_eq_of_iso (SimpleGraph.Subgraph.topIso (G := G))).trans hchi
    rw [htop]
    obtain ⟨c, hc⟩ := hpunct v
    have hcolv : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Colorable (k - 1) := by
      refine ⟨Coloring.mk (fun u => c u.1) ?_⟩
      intro x y hxy
      have hx : x.1 ≠ v := by
        intro hxv
        have hmem := x.2
        simp [SimpleGraph.Subgraph.deleteVerts, hxv] at hmem
      have hy : y.1 ≠ v := by
        intro hyv
        have hmem := y.2
        simp [SimpleGraph.Subgraph.deleteVerts, hyv] at hmem
      exact hc x.1 y.1 hx hy hxy.2.2
    have hle : ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber ≤ (k - 1 : ℕ) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcolv
    exact lt_of_le_of_lt hle (by exact_mod_cast (show k - 1 < k by omega))
  · intro edges hcrit
    by_contra hle
    push Not at hle
    have hlt : (G.deleteEdges edges).chromaticNumber < k := hchi ▸ hcrit
    have hle' : (G.deleteEdges edges).chromaticNumber ≤ (k - 1 : ℕ) := by
      cases hval : (G.deleteEdges edges).chromaticNumber with
      | top => rw [hval] at hlt; simp at hlt
      | coe m =>
        rw [hval] at hlt
        have hm : m < k := by exact_mod_cast hlt
        exact_mod_cast (show m ≤ k - 1 by omega)
    exact hnot_del edges hle (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle')

/-- Transport `IsErdos944Prop` from `Type 0` to any universe `Type u` via `ULift`. -/
theorem isErdos944Prop_ulift.{u} {V : Type 0} {G : SimpleGraph V} {k r : ℕ}
    (h : IsErdos944Prop G k r) :
    ∃ (W : Type u) (H : SimpleGraph W), IsErdos944Prop H k r := by
  let H : SimpleGraph (ULift.{u} V) := G.comap ULift.down
  let e : H ≃g G :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := Iff.rfl }
  refine ⟨ULift.{u} V, H, ?_, ?_⟩
  · refine ⟨(chromaticNumber_eq_of_iso e).trans h.1.1, ?_⟩
    intro v
    change ((⊤ : H.Subgraph).deleteVerts {v}).coe.chromaticNumber <
      (⊤ : H.Subgraph).coe.chromaticNumber
    have htopH : (⊤ : H.Subgraph).coe.chromaticNumber =
        (⊤ : G.Subgraph).coe.chromaticNumber := by
      rw [chromaticNumber_eq_of_iso (SimpleGraph.Subgraph.topIso (G := H)),
          chromaticNumber_eq_of_iso (SimpleGraph.Subgraph.topIso (G := G)),
          chromaticNumber_eq_of_iso e]
    have hdel : ((⊤ : H.Subgraph).deleteVerts {v}).coe ≃g
        ((⊤ : G.Subgraph).deleteVerts {v.down}).coe :=
      { toFun := fun x => ⟨x.1.down, by
          have hx := x.2
          simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
            Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hx ⊢
          intro hEq; exact hx (ULift.ext hEq)⟩
        invFun := fun y => ⟨ULift.up y.1, by
          have hy := y.2
          simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
            Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hy ⊢
          intro hEq; exact hy (congrArg ULift.down hEq)⟩
        left_inv := fun ⟨⟨_⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_rel_iff' := by
          intro x y
          simp [SimpleGraph.Subgraph.deleteVerts, H] }
    rw [htopH, chromaticNumber_eq_of_iso hdel]
    exact h.1.2 v.down
  · intro edges hcrit
    let f : Sym2 (ULift.{u} V) → Sym2 V := Sym2.map ULift.down
    have hf_inj : Function.Injective f := Sym2.map.injective ULift.down_injective
    let edges' : Set (Sym2 V) := f '' edges
    have hdel_iso : H.deleteEdges edges ≃g G.deleteEdges edges' :=
      { toEquiv := Equiv.ulift
        map_rel_iff' := by
          intro x y
          simp only [SimpleGraph.deleteEdges_adj, H, SimpleGraph.comap_adj, Equiv.ulift_apply]
          constructor
          · rintro ⟨hadj, hnot⟩
            refine ⟨hadj, ?_⟩
            intro hmem
            exact hnot ⟨s(x, y), hmem, rfl⟩
          · rintro ⟨hadj, hnot⟩
            refine ⟨hadj, ?_⟩
            intro hmem
            apply hnot
            rcases hmem with ⟨e0, he0, heq⟩
            have h1 : f s(x, y) = s(x.down, y.down) := rfl
            have : e0 = s(x, y) := hf_inj (heq.trans h1.symm)
            exact this ▸ he0 }
    have hcrit' : G.IsCriticalEdges edges' := by
      unfold SimpleGraph.IsCriticalEdges at hcrit ⊢
      rw [← chromaticNumber_eq_of_iso hdel_iso, ← chromaticNumber_eq_of_iso e]
      exact hcrit
    have hlt := h.2 edges' hcrit'
    have hcard : edges'.ncard = edges.ncard := Set.ncard_image_of_injective edges hf_inj
    exact hcard ▸ hlt

/-- The character deficit `D_K(s) = max(0, n - 3 * min([Ks]_n, n - [Ks]_n))`. -/
def deficit (n : ℕ) (K : ℤ) (s : ZMod n) : ℕ :=
  let x : ℕ := ((K * (s.val : ℤ)) % (n : ℤ)).toNat
  n - 3 * min x (n - x)

/-- Arithmetic data satisfying the four conditions of Theorem 2.1 for `k = 4`. -/
structure CyclicData (r : ℕ) where
  t : ℕ
  ht : r ≤ t
  n : ℕ
  hn_pos : 0 < n
  hn_mod3 : n % 3 = 1
  hq_dvd : (3 * t + 1) ∣ n
  hq_lt : 3 * t + 1 < n
  a : Fin (3 * t + 1) → (ZMod n)ˣ
  a_distinct : ∀ i j : Fin (3 * t + 1), i ≠ j →
    (a i : ZMod n) ≠ (a j : ZMod n) ∧ (a i : ZMod n) ≠ -(a j : ZMod n)
  S : Finset (ZMod n)
  S_symm : ∀ s ∈ S, -s ∈ S
  S_no_zero : (0 : ZMod n) ∉ S
  S_no_inv : ∀ s ∈ S, s + s ≠ 0
  S_has_a : ∀ i : Fin (3 * t + 1), (a i : ZMod n) ∈ S
  cond_i : ∀ i : Fin (3 * t + 1), ∀ s ∈ S,
    let u := ((((a i)⁻¹ : (ZMod n)ˣ) : ZMod n) * s).val
    u = 1 ∨ u = n - 1 ∨ (0 < u ∧ u < n ∧ u % 3 = 2)
  cond_ii : ∀ i j : Fin (3 * t + 1), i ≠ j →
    ∀ ℓ : ℕ, 4 ≤ ℓ → ℓ ≤ 3 * t + 1 → ℓ % 3 = 1 →
      (((ℓ : ZMod n) * (a i : ZMod n) * (((a j)⁻¹ : (ZMod n)ˣ) : ZMod n)).val) % 3 = 2
  cond_iii : ∀ s ∈ S, 0 < s.val → 2 * s.val < n →
    ∃ w : Fin r → Fin 3 → ZMod n,
      (∀ m k, w m k ∈ S) ∧
      (∀ m, w m 0 + w m 1 + w m 2 = s) ∧
      (∀ m k, w m k ≠ s ∧ w m k ≠ -s) ∧
      (∀ m1 m2, m1 ≠ m2 → ∀ k1 k2, w m1 k1 ≠ w m2 k2 ∧ w m1 k1 ≠ -(w m2 k2))
  cond_iv : ∀ K : ℤ,
    (∑ s ∈ S.filter (fun s => 0 < s.val ∧ 2 * s.val < n), deficit n K s) ≤ r →
      ∃ i : Fin (3 * t + 1), 0 < deficit n K (a i : ZMod n)

end WS42Common
