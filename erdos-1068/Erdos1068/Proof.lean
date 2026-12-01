/-
Copyright 2026 Mira Leung.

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

public import Erdos1068.Defs
import Mathlib

/-!
# Proof of Erdős Problem 1068 (Disproof in ZFC)
-/

section Erdos1068Helpers


open Cardinal Ordinal SimpleGraph

namespace Erdos1068Aux

private abbrev A : Type := ℕ → Bool
private abbrev L : Type := List A
private abbrev Ord1 : Type := ((ℵ_ 1 : Cardinal.{0}).ord).ToType

private lemma noMaxOrder_ord1 : NoMaxOrder Ord1 :=
  Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)

private lemma mk_A : #A = 𝔠 := by
  rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_nat,
    Cardinal.lift_id, Cardinal.lift_id, Cardinal.two_power_aleph0]

private lemma mk_L : #L = 𝔠 := by
  rw [Cardinal.mk_list_eq_max_mk_aleph0, mk_A, max_eq_left Cardinal.aleph0_lt_continuum.le]

private lemma mk_Ord1 : #Ord1 = ℵ_ 1 := by
  rw [Cardinal.mk_toType, Cardinal.card_ord]

private lemma card_Iio_ord1_le_aleph0 (α : Ord1) : #(Set.Iio α) ≤ ℵ₀ := by
  have hlt : #(Set.Iio α) < ℵ_ 1 := by
    simpa [mk_Ord1] using Cardinal.mk_Iio_lt α (by simp)
  exact Order.lt_succ_iff.mp (Cardinal.succ_aleph0.symm ▸ hlt)

private lemma iSup_lt_ord_aleph_one (f : ℕ → Ord1) :
    (⨆ n, (f n : Ordinal.{0})) < (ℵ_ 1 : Cardinal.{0}).ord := by
  apply Ordinal.lift_iSup_lt_of_lt_cof
  · rw [Ordinal.lift_id, Cardinal.isRegular_aleph_one.cof_ord, Cardinal.lift_id, Cardinal.mk_nat]
    exact Cardinal.aleph0_lt_aleph_one
  · intro n
    exact (Ordinal.ToType.toOrd (f n)).2

private noncomputable def supOrd1 (f : ℕ → Ord1) : Ord1 :=
  Ordinal.ToType.mk ⟨⨆ n, (f n : Ordinal.{0}), iSup_lt_ord_aleph_one f⟩

private lemma le_supOrd1 (f : ℕ → Ord1) (n : ℕ) : f n ≤ supOrd1 f := by
  rw [← Ordinal.ToType.mk.symm.le_iff_le]
  simp only [supOrd1, OrderIso.symm_apply_apply]
  exact Ordinal.le_iSup (fun k => (f k : Ordinal.{0})) n

private lemma supOrd1_le (f : ℕ → Ord1) {β : Ord1} (h : ∀ n, f n ≤ β) : supOrd1 f ≤ β := by
  rw [← Ordinal.ToType.mk.symm.le_iff_le]
  simp only [supOrd1, OrderIso.symm_apply_apply]
  exact Ordinal.iSup_le fun n => (Ordinal.ToType.mk.symm.le_iff_le.mpr (h n))

private lemma lt_supOrd1_iff (f : ℕ → Ord1) (β : Ord1) : β < supOrd1 f ↔ ∃ n, β < f n := by
  constructor
  · intro hlt
    by_contra h
    push Not at h
    exact not_lt_of_ge (supOrd1_le f h) hlt
  · rintro ⟨n, hn⟩
    exact hn.trans_le (le_supOrd1 f n)

/- ### Tree of countable sequences of words -/

private abbrev T : Type := Σ α : Ord1, Set.Iio α → L

private def TLe (t u : T) : Prop :=
  ∃ h : t.1 ≤ u.1, ∀ (β : Ord1) (hβ : β < t.1), t.2 ⟨β, hβ⟩ = u.2 ⟨β, hβ.trans_le h⟩

private lemma TLe_refl (t : T) : TLe t t := ⟨le_rfl, fun _ _ => rfl⟩

private lemma TLe_trans {t u w : T} (htu : TLe t u) (huw : TLe u w) : TLe t w :=
  ⟨htu.1.trans huw.1, fun β hβ => (htu.2 β hβ).trans (huw.2 β (hβ.trans_le htu.1))⟩

private lemma TLe_antisymm {t u : T} (htu : TLe t u) (hut : TLe u t) : t = u := by
  cases t with | mk α f =>
  cases u with | mk β g =>
  have hαβ : α = β := le_antisymm htu.1 hut.1
  subst hαβ
  congr 1
  funext ⟨γ, hγ⟩
  exact htu.2 γ hγ

private lemma TLe_of_le_right {t u w : T} (htu : TLe t u) (hwu : TLe w u) (htw : t.1 ≤ w.1) :
    TLe t w :=
  ⟨htw, fun β hβ => (htu.2 β hβ).trans (hwu.2 β (hβ.trans_le htw)).symm⟩

private noncomputable def rootT : T :=
  ⟨Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (Cardinal.aleph_pos 1)⟩,
    fun ⟨β, hβ⟩ => by
      exfalso
      have h' : (Ordinal.ToType.mk.symm β).1 < 0 := by
        have h1 := Ordinal.ToType.mk.symm.lt_iff_lt.mpr hβ
        rw [OrderIso.symm_apply_apply] at h1
        exact h1
      exact not_lt_of_ge (zero_le : 0 ≤ (Ordinal.ToType.mk.symm β).1) h'⟩

private noncomputable def extendT (t : T) (s : L) : T :=
  open scoped Classical in
  ⟨Order.succ t.1, fun ⟨β, _⟩ => if h : β < t.1 then t.2 ⟨β, h⟩ else s⟩

private lemma lt_extendT (t : T) (s : L) : t.1 < (extendT t s).1 := by
  have : NoMaxOrder Ord1 := noMaxOrder_ord1
  exact Order.lt_succ t.1

private lemma TLe_extendT (t : T) (s : L) : TLe t (extendT t s) := by
  refine ⟨(lt_extendT t s).le, fun β hβ => ?_⟩
  simp [extendT, hβ]

private lemma extendT_apply_self (t : T) (s : L) :
    (extendT t s).2 ⟨t.1, lt_extendT t s⟩ = s := by
  simp [extendT]

private lemma extendT_eq_of_common_upper {t u : T} {s₁ s₂ : L}
    (h₁ : TLe (extendT t s₁) u) (h₂ : TLe (extendT t s₂) u) : s₁ = s₂ := by
  have hlt := lt_extendT t s₁
  have e₁ := h₁.2 t.1 hlt
  have e₂ := h₂.2 t.1 (lt_extendT t s₂)
  rw [extendT_apply_self] at e₁ e₂
  exact e₁.trans e₂.symm

private lemma in_cone_cases {t u : T} (htu : TLe t u) :
    u = t ∨ ∃ s : L, TLe (extendT t s) u := by
  rcases eq_or_lt_of_le htu.1 with heq | hlt
  · left
    exact TLe_antisymm ⟨heq.symm.le, fun β hβ => (htu.2 β (heq ▸ hβ)).symm⟩ htu
  · right
    refine ⟨u.2 ⟨t.1, hlt⟩, Order.succ_le_of_lt hlt, fun β hβ => ?_⟩
    have : NoMaxOrder Ord1 := noMaxOrder_ord1
    have hle : β ≤ t.1 := Order.lt_succ_iff.mp hβ
    by_cases hlt' : β < t.1
    · simp only [extendT, dif_pos hlt']
      exact htu.2 β hlt'
    · have heq' : β = t.1 := le_antisymm hle (not_lt.mp hlt')
      subst heq'
      simp [extendT]

private noncomputable def unionChain (t : ℕ → T) : T :=
  ⟨supOrd1 (fun n => (t n).1), fun ⟨β, hβ⟩ =>
    let n := Classical.choose ((lt_supOrd1_iff (fun k => (t k).1) β).mp hβ)
    (t n).2 ⟨β, Classical.choose_spec ((lt_supOrd1_iff (fun k => (t k).1) β).mp hβ)⟩⟩

private lemma TLe_unionChain (t : ℕ → T) (hmono : ∀ m n, m ≤ n → TLe (t m) (t n)) (n : ℕ) :
    TLe (t n) (unionChain t) := by
  refine ⟨le_supOrd1 (fun k => (t k).1) n, fun β hβ => ?_⟩
  simp only [unionChain]
  set k := Classical.choose ((lt_supOrd1_iff (fun j => (t j).1) β).mp
    (hβ.trans_le (le_supOrd1 (fun j => (t j).1) n)))
  have hk : β < (t k).1 := Classical.choose_spec ((lt_supOrd1_iff (fun j => (t j).1) β).mp
    (hβ.trans_le (le_supOrd1 (fun j => (t j).1) n)))
  rcases le_total n k with hnk | hkn
  · exact (hmono n k hnk).2 β hβ
  · exact ((hmono k n hkn).2 β hk).symm

/- ### Vertices, cones, and cardinality bijections -/

private abbrev V : Type := T × (ℕ → A)
private def cone (t : T) : Set V := { v : V | TLe t v.1 }
private def childCone (t : T) (s : L) : Set V := cone (extendT t s)

private lemma childCone_subset_cone (t : T) (s : L) : childCone t s ⊆ cone t :=
  fun _ hv => TLe_trans (TLe_extendT t s) hv

private lemma mk_T_le : #T ≤ 𝔠 := by
  rw [Cardinal.mk_sigma]
  calc
    Cardinal.sum (fun α : Ord1 => #(Set.Iio α → L))
      ≤ Cardinal.sum (fun _ : Ord1 => 𝔠) := by
        apply Cardinal.sum_le_sum; intro α
        rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_L]
        calc 𝔠 ^ #(Set.Iio α) ≤ 𝔠 ^ ℵ₀ :=
              Cardinal.power_le_power_left Cardinal.continuum_ne_zero (card_Iio_ord1_le_aleph0 α)
          _ = 𝔠 := Cardinal.continuum_power_aleph0
    _ = #Ord1 * 𝔠 := by rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
    _ = ℵ_ 1 * 𝔠 := by rw [mk_Ord1]
    _ ≤ 𝔠 * 𝔠 := by gcongr; exact Cardinal.aleph_one_le_continuum
    _ = 𝔠 := Cardinal.continuum_mul_self

private lemma mk_V_le : #V ≤ 𝔠 := by
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  have hNA : #(ℕ → A) = 𝔠 := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_A, Cardinal.mk_nat,
      Cardinal.continuum_power_aleph0]
  rw [hNA]
  calc #T * 𝔠 ≤ 𝔠 * 𝔠 := by gcongr; exact mk_T_le
    _ = 𝔠 := Cardinal.continuum_mul_self

private lemma mk_childCone (t : T) (s : L) : #A = #(childCone t s) := by
  apply le_antisymm
  · refine Cardinal.mk_le_of_injective (f := fun a : A =>
      (⟨(extendT t s, fun _ => a), TLe_refl (extendT t s)⟩ : childCone t s)) ?_
    intro a₁ a₂ h
    exact congrArg (fun x => x.1.2 0) h
  · calc #(childCone t s) ≤ #V := Cardinal.mk_subtype_le _
      _ ≤ 𝔠 := mk_V_le
      _ = #A := mk_A.symm

private noncomputable def phi (t : T) (s : L) : A ≃ childCone t s :=
  Classical.choice (Cardinal.eq.mp (mk_childCone t s))

/- ### Prefixes and the counterexample graph `G` -/

private def prefixWord (b : ℕ → A) (n : ℕ) : L :=
  List.ofFn (fun i : Fin n => b i.1)

private lemma length_prefixWord (b : ℕ → A) (n : ℕ) : (prefixWord b n).length = n :=
  List.length_ofFn

private lemma getElem_prefixWord (b : ℕ → A) (n i : ℕ) (hi : i < (prefixWord b n).length) :
    (prefixWord b n)[i] = b i := by
  simp [prefixWord]

private lemma prefixWord_take {b : ℕ → A} {p : L} (hp : p = prefixWord b p.length)
    {n : ℕ} (hn : n ≤ p.length) : prefixWord b n = p.take n := by
  apply List.ext_getElem
  · rw [length_prefixWord, List.length_take, min_eq_left hn]
  · intro i hi₁ hi₂
    rw [List.getElem_take, getElem_prefixWord]
    have hlen : i < (prefixWord b p.length).length := by
      rw [length_prefixWord]
      exact (length_prefixWord b n ▸ hi₁).trans_le hn
    have hget : p[i]'( (length_prefixWord b n ▸ hi₁).trans_le hn ) =
        (prefixWord b p.length)[i]'hlen := by
      congr 1
    rw [hget, getElem_prefixWord]

private lemma prefix_prefixWord_of_le {b : ℕ → A} {p : L} (hp : p = prefixWord b p.length)
    {n : ℕ} (hn : p.length ≤ n) : p <+: prefixWord b n := by
  refine ⟨List.ofFn (fun i : Fin (n - p.length) => b (p.length + i.1)), ?_⟩
  apply List.ext_getElem
  · simp [length_prefixWord, Nat.add_sub_cancel' hn]
  · intro i hi₁ hi₂
    rw [getElem_prefixWord]
    by_cases h : i < p.length
    · rw [List.getElem_append_left h]
      have hlen : i < (prefixWord b p.length).length := by rwa [length_prefixWord]
      have hget : p[i]'h = (prefixWord b p.length)[i]'hlen := by congr 1
      rw [hget, getElem_prefixWord]
    · rw [List.getElem_append_right (not_lt.mp h)]
      simp [Nat.add_sub_cancel' (not_lt.mp h)]

private lemma eq_prefixWord_of_prefix {b : ℕ → A} {p : L} {n : ℕ}
    (h : p <+: prefixWord b n) : p = prefixWord b p.length := by
  rcases h with ⟨r, hr⟩
  apply List.ext_getElem
  · rw [length_prefixWord]
  · intro i hi₁ hi₂
    rw [getElem_prefixWord]
    have hi_add : i < (p ++ r).length := by simp [Nat.lt_add_right _ hi₁]
    have hget : p[i]'hi₁ = (p ++ r)[i]'hi_add := (List.getElem_append_left hi₁).symm
    rw [hget]
    have hlen : i < (prefixWord b n).length := hr ▸ hi_add
    have hget2 : (p ++ r)[i]'hi_add = (prefixWord b n)[i]'hlen := by congr 1
    rw [hget2, getElem_prefixWord]

private noncomputable def edgeTarget (t : T) (b : ℕ → A) (n : ℕ) : V :=
  (phi t (prefixWord b n) (b n)).1

private lemma edgeTarget_mem_childCone (t : T) (b : ℕ → A) (n : ℕ) :
    edgeTarget t b n ∈ childCone t (prefixWord b n) :=
  (phi t (prefixWord b n) (b n)).2

private def dirEdge (u v : V) : Prop :=
  ∃ n : ℕ, v = edgeTarget u.1 u.2 n

private lemma dirEdge_lt_ht {u v : V} (h : dirEdge u v) : u.1.1 < v.1.1 := by
  rcases h with ⟨n, rfl⟩
  have hmem : edgeTarget u.1 u.2 n ∈ childCone u.1 (prefixWord u.2 n) :=
    edgeTarget_mem_childCone u.1 u.2 n
  exact (lt_extendT u.1 (prefixWord u.2 n)).trans_le hmem.1

private lemma dirEdge_TLe {u v : V} (h : dirEdge u v) : TLe u.1 v.1 := by
  rcases h with ⟨n, rfl⟩
  exact childCone_subset_cone u.1 (prefixWord u.2 n) (edgeTarget_mem_childCone u.1 u.2 n)

private noncomputable def G : SimpleGraph V where
  Adj u v := dirEdge u v ∨ dirEdge v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by
    rcases h with h | h <;> exact lt_irrefl _ (dirEdge_lt_ht h)⟩

private lemma adj_ne_ht {u v : V} (h : G.Adj u v) : u.1.1 ≠ v.1.1 := by
  rcases h with h | h
  · exact (dirEdge_lt_ht h).ne
  · exact (dirEdge_lt_ht h).ne'

private lemma adj_comparable {u v : V} (h : G.Adj u v) : TLe u.1 v.1 ∨ TLe v.1 u.1 := by
  rcases h with h | h
  · exact Or.inl (dirEdge_TLe h)
  · exact Or.inr (dirEdge_TLe h)

private lemma adj_of_lt_ht {u v : V} (h : G.Adj u v) (hlt : u.1.1 < v.1.1) : dirEdge u v := by
  rcases h with h | h
  · exact h
  · exact False.elim (lt_asymm hlt (dirEdge_lt_ht h))

private lemma not_adj_diff_childCone {t : T} {s₁ s₂ : L} {u v : V}
    (hu : u ∈ childCone t s₁) (hv : v ∈ childCone t s₂) (hne : s₁ ≠ s₂) : ¬ G.Adj u v := by
  intro hadj
  rcases adj_comparable hadj with hle | hle
  · exact hne (extendT_eq_of_common_upper (TLe_trans hu hle) hv)
  · exact hne (extendT_eq_of_common_upper hu (TLe_trans hv hle))

private lemma dirEdge_unique_in_childCone {u v₁ v₂ : V} {s : L}
    (h₁ : dirEdge u v₁) (h₂ : dirEdge u v₂)
    (hm₁ : v₁ ∈ childCone u.1 s) (hm₂ : v₂ ∈ childCone u.1 s) : v₁ = v₂ := by
  rcases h₁ with ⟨n₁, rfl⟩
  rcases h₂ with ⟨n₂, rfl⟩
  have hs₁ : prefixWord u.2 n₁ = s :=
    extendT_eq_of_common_upper (edgeTarget_mem_childCone u.1 u.2 n₁) hm₁
  have hs₂ : prefixWord u.2 n₂ = s :=
    extendT_eq_of_common_upper (edgeTarget_mem_childCone u.1 u.2 n₂) hm₂
  have hn : n₁ = n₂ := by
    have h1 := congrArg List.length hs₁
    have h2 := congrArg List.length hs₂
    rw [length_prefixWord] at h1 h2
    exact h1.trans h2.symm
  subst hn
  rfl

/- ### Chromatic cardinal is `ℵ_ 1` -/

private lemma chromaticCardinal_le_aleph_one : G.chromaticCardinal ≤ ℵ_ 1 := by
  rw [← mk_Ord1]
  refine csInf_le (OrderBot.bddBelow _) ⟨Ord1, rfl, ⟨?_⟩⟩
  exact SimpleGraph.Coloring.mk (fun v => v.1.1) (fun hadj => adj_ne_ht hadj)

private lemma coloring_nat_of_chromaticCardinal_le_aleph0
    (h : G.chromaticCardinal ≤ ℵ₀) : Nonempty (G.Coloring ℕ) := by
  have hne :
      {κ : Cardinal.{0} | ∃ (C : Type) (_ : #C = κ), Nonempty (G.Coloring C)}.Nonempty :=
    ⟨#V, V, rfl, ⟨SimpleGraph.Coloring.mk id (fun hadj => hadj.ne)⟩⟩
  obtain ⟨C, hC, ⟨col⟩⟩ := csInf_mem hne
  have hC_le : #C ≤ ℵ₀ := hC.trans_le h
  have : Countable C := Cardinal.mk_le_aleph0_iff.mp hC_le
  obtain ⟨f, hf⟩ := exists_injective_nat C
  exact ⟨SimpleGraph.Coloring.mk (f ∘ col) (fun hadj => hf.ne (col.valid hadj))⟩

private lemma not_chromaticCardinal_le_aleph0 : ¬ G.chromaticCardinal ≤ ℵ₀ := by
  intro hle
  obtain ⟨f⟩ := coloring_nat_of_chromaticCardinal_le_aleph0 hle
  let P : T → Set ℕ := fun t => f '' cone t
  have P_mono : ∀ {t u : T}, TLe t u → P u ⊆ P t := by
    intro t u htu n ⟨v, hv, hfv⟩
    exact ⟨v, TLe_trans htu hv, hfv⟩
  let step : ℕ → T → T := fun n t =>
    open scoped Classical in
    if h : ∃ u : T, TLe t u ∧ n ∉ P u then Classical.choose h else t
  have step_le : ∀ n t, TLe t (step n t) := by
    intro n t
    simp only [step]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact TLe_refl t
  let chain : ℕ → T := Nat.rec rootT (fun n t => step n t)
  have chain_mono : ∀ m n, m ≤ n → TLe (chain m) (chain n) := by
    intro m n hmn
    induction hmn with
    | refl => exact TLe_refl _
    | step _ ih => exact TLe_trans ih (step_le _ _)
  let tStar : T := unionChain chain
  have htStar_le : ∀ n, TLe (chain n) tStar := fun n => TLe_unionChain chain chain_mono n
  have hP_stab : ∀ u : T, TLe tStar u → P u = P tStar := by
    intro u hu
    apply Set.Subset.antisymm (P_mono hu)
    intro n hn
    by_contra hn_not
    have hex : ∃ w : T, TLe (chain n) w ∧ n ∉ P w :=
      ⟨u, TLe_trans (htStar_le n) hu, hn_not⟩
    have hnot_next : n ∉ P (chain (n + 1)) := by
      change n ∉ P (step n (chain n))
      simp only [step, dif_pos hex]
      exact (Classical.choose_spec hex).2
    exact hnot_next (P_mono (htStar_le (n + 1)) hn)
  have hP_nonempty : (P tStar).Nonempty :=
    ⟨f (tStar, fun _ _ => false), (tStar, fun _ _ => false), TLe_refl tStar, rfl⟩
  obtain ⟨k0, hk0⟩ := hP_nonempty
  let k : ℕ → ℕ := open scoped Classical in fun n => if n ∈ P tStar then n else k0
  have hk_mem : ∀ n, k n ∈ P tStar := by
    intro n
    simp only [k]
    split_ifs with h
    · exact h
    · exact hk0
  have h_exists : ∀ (n : ℕ) (l : L), ∃ w : childCone tStar l, f w.1 = k n := by
    intro n l
    have hmem : k n ∈ P (extendT tStar l) := by
      rw [hP_stab (extendT tStar l) (TLe_extendT tStar l)]
      exact hk_mem n
    rcases hmem with ⟨v, hv, hfv⟩
    exact ⟨⟨v, hv⟩, hfv⟩
  let pickA : ℕ → L → A := fun n l =>
    (phi tStar l).symm (Classical.choose (h_exists n l))
  have hpickA : ∀ (n : ℕ) (l : L), f (phi tStar l (pickA n l)).1 = k n := by
    intro n l
    simp only [pickA, Equiv.apply_symm_apply]
    exact Classical.choose_spec (h_exists n l)
  let bPref : ℕ → L := Nat.rec [] (fun n l => l ++ [pickA n l])
  let b : ℕ → A := fun n => pickA n (bPref n)
  have hbPref_len : ∀ n, (bPref n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [bPref, ih]
  have hbPref_eq : ∀ n, prefixWord b n = bPref n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      apply List.ext_getElem
      · simp [length_prefixWord, bPref, hbPref_len]
      · intro i hi₁ hi₂
        rw [getElem_prefixWord]
        have hi_lt : i < n + 1 := by simpa [length_prefixWord] using hi₁
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hlt | rfl
        · have hlen : i < (bPref n).length := by rwa [hbPref_len]
          change b i = (bPref n ++ [pickA n (bPref n)])[i]
          rw [List.getElem_append_left hlen]
          have hlen' : i < (prefixWord b n).length := by rwa [length_prefixWord]
          have hget : (bPref n)[i]'hlen = (prefixWord b n)[i]'hlen' := by congr 1; exact ih.symm
          rw [hget, getElem_prefixWord]
        · change pickA i (bPref i) = (bPref i ++ [pickA i (bPref i)])[i]
          rw [List.getElem_append_right (by rw [hbPref_len])]
          simp [hbPref_len]
  let v : V := (tStar, b)
  have hv_mem : f v ∈ P tStar := ⟨v, TLe_refl tStar, rfl⟩
  let m : ℕ := f v
  let w : V := edgeTarget tStar b m
  have hadj : G.Adj v w := Or.inl ⟨m, rfl⟩
  have hfw : f w = f v := by
    change f (phi tStar (prefixWord b m) (b m)).1 = m
    rw [hbPref_eq m]
    change f (phi tStar (bPref m) (pickA m (bPref m))).1 = m
    rw [hpickA m (bPref m)]
    simp only [k, if_pos hv_mem, m]
  exact f.valid hadj hfw.symm

private lemma G_chromaticCardinal : G.chromaticCardinal = ℵ_ 1 := by
  apply le_antisymm chromaticCardinal_le_aleph_one
  rw [← Cardinal.succ_aleph0]
  exact Order.succ_le_of_lt (not_le.mp not_chromaticCardinal_le_aleph0)

/- ### Finite separators inside a cone -/

private def D (t : T) (p : L) : Set V :=
  { v : V | (v.1 = t ∧ p = prefixWord v.2 p.length) ∨
      ∃ s : L, p <+: s ∧ v ∈ childCone t s }

private noncomputable def F (t : T) (p : L) : Set V :=
  Set.range (fun j : Fin p.length => (phi t (p.take j.1) p[j]).1)

private lemma F_finite (t : T) (p : L) : (F t p).Finite :=
  Set.finite_range _

private lemma F_disjoint_Bt {t : T} {p : L} {v : V} (hv : v ∈ F t p) : v.1 ≠ t := by
  rcases hv with ⟨j, rfl⟩
  have hlt : t.1 < (phi t (p.take j.1) p[j]).1.1.1 :=
    (lt_extendT t (p.take j.1)).trans_le (phi t (p.take j.1) p[j]).2.1
  intro heq
  rw [heq] at hlt
  exact lt_irrefl _ hlt

private lemma adj_of_mem_D_not_mem_D {t : T} {p : L} {x y : V}
    (hx : x ∈ D t p) (hy_cone : y ∈ cone t) (hy_not : y ∉ D t p) (hadj : G.Adj x y) :
    y ∈ F t p := by
  rcases hx with ⟨hxt, hxp⟩ | ⟨s, hps, hxs⟩
  · have hlt : x.1.1 < y.1.1 := by
      have hle : x.1.1 ≤ y.1.1 := hxt ▸ hy_cone.1
      exact lt_of_le_of_ne hle (adj_ne_ht hadj)
    obtain ⟨n, rfl⟩ := adj_of_lt_ht hadj hlt
    by_cases hn : p.length ≤ n
    · exfalso
      apply hy_not
      right
      refine ⟨prefixWord x.2 n, prefix_prefixWord_of_le hxp hn, ?_⟩
      simpa [hxt] using edgeTarget_mem_childCone x.1 x.2 n
    · have hlt_n : n < p.length := not_le.mp hn
      refine ⟨⟨n, hlt_n⟩, ?_⟩
      have htake : prefixWord x.2 n = p.take n := prefixWord_take hxp hlt_n.le
      have hget : p[n]'hlt_n = x.2 n := by
        have hlen : n < (prefixWord x.2 p.length).length := by rwa [length_prefixWord]
        have h1 : p[n]'hlt_n = (prefixWord x.2 p.length)[n]'hlen := by congr 1
        rw [h1, getElem_prefixWord]
      change (phi t (p.take n) (p[n]'hlt_n)).1 = (phi x.1 (prefixWord x.2 n) (x.2 n)).1
      rcases x with ⟨xt, xb⟩
      dsimp only at hxt htake hget ⊢
      subst hxt
      rw [htake, hget]
  · exfalso
    rcases in_cone_cases hy_cone with hyt | ⟨s', hys'⟩
    · have hlt : y.1.1 < x.1.1 := by
        rw [hyt]
        exact (lt_extendT t s).trans_le hxs.1
      obtain ⟨n, hxn⟩ := adj_of_lt_ht hadj.symm hlt
      have hx_mem : x ∈ childCone t (prefixWord y.2 n) := by
        rw [hxn, ← hyt]
        exact edgeTarget_mem_childCone y.1 y.2 n
      have hs_eq : s = prefixWord y.2 n := extendT_eq_of_common_upper hxs hx_mem
      apply hy_not
      left
      exact ⟨hyt, eq_prefixWord_of_prefix (hs_eq ▸ hps)⟩
    · by_cases hss : s = s'
      · exact hy_not (Or.inr ⟨s, hps, hss ▸ hys'⟩)
      · exact not_adj_diff_childCone hxs hys' hss hadj

private lemma walk_stays_in_D {W : Set V} {t : T} {p : L} {u v : W}
    (w : (G.induce W).Walk u v)
    (hcone : ∀ z ∈ w.support, z.1 ∈ cone t)
    (havoid : ∀ z ∈ w.support, z.1 ∉ F t p)
    (hu : u.1 ∈ D t p) : v.1 ∈ D t p := by
  induction w with
  | nil => exact hu
  | @cons a b c hab w' ih =>
    have hb_cone : b.1 ∈ cone t := hcone b (by simp)
    have hb_avoid : b.1 ∉ F t p := havoid b (by simp)
    have hb_D : b.1 ∈ D t p := by
      by_contra hb_not
      exact hb_avoid (adj_of_mem_D_not_mem_D hu hb_cone hb_not hab)
    exact ih (fun z hz => hcone z (by simp [hz])) (fun z hz => havoid z (by simp [hz])) hb_D

/- ### Properties of `InfinitelyConnected` -/

private lemma mem_support_tail_dropLast {W : Type} {H : SimpleGraph W} {u v x : W}
    (p : H.Walk u v) (hx : x ∈ p.support) (hxu : x ≠ u) (hxv : x ≠ v) :
    x ∈ p.support.tail.dropLast := by
  cases p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact False.elim (hxu hx)
  | @cons a b c hab q =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact False.elim (hxu rfl)
    · simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
      have hne : q.support ≠ [] := SimpleGraph.Walk.support_ne_nil q
      have hlast : q.support.getLast hne = v := SimpleGraph.Walk.getLast_support q
      have hsplit : q.support = q.support.dropLast ++ [v] :=
        (List.dropLast_append_getLast hne).symm.trans (congrArg (q.support.dropLast ++ [·]) hlast)
      rw [hsplit, List.mem_append, List.mem_singleton] at hx'
      rcases hx' with h | rfl
      · exact h
      · exact False.elim (hxv rfl)

private lemma walk_eq_of_support_tail_dropLast_nil {W : Type} {H : SimpleGraph W} {u v : W}
    (huv : u ≠ v) {p q : H.Walk u v}
    (hp : p.support.tail.dropLast = []) (hq : q.support.tail.dropLast = []) : p = q := by
  cases p with
  | nil => exact False.elim (huv rfl)
  | @cons _ b₁ _ h₁ p' =>
    cases p' with
    | nil =>
      cases q with
      | nil => exact False.elim (huv rfl)
      | @cons _ b₂ _ h₂ q' =>
        cases q' with
        | nil => rfl
        | @cons _ _ _ _ q'' =>
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons,
            List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q'')] at hq
          exact False.elim (List.cons_ne_nil _ _ hq)
    | @cons _ _ _ _ p'' =>
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons,
        List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil p'')] at hp
      exact False.elim (List.cons_ne_nil _ _ hp)

private lemma infConn_infinite {W : Type} {H : SimpleGraph W}
    (hIC : InfinitelyConnected H) : Infinite W := by
  obtain ⟨u, v, huv⟩ := hIC.1
  obtain ⟨P, hP_inf, _, hP_disj⟩ := hIC.2 huv
  let E : Set (H.Walk u v) := { p ∈ P | p.support.tail.dropLast = [] }
  have hE_sub : E.Subsingleton := fun p hp q hq =>
    walk_eq_of_support_tail_dropLast_nil huv hp.2 hq.2
  have hP'_inf : (P \ E).Infinite := hP_inf.sdiff hE_sub.finite
  have hne : ∀ p : ↥(P \ E), p.1.support.tail.dropLast ≠ [] := fun p hp => p.2.2 ⟨p.2.1, hp⟩
  let f : ↥(P \ E) → W := fun p => p.1.support.tail.dropLast.head (hne p)
  have hf_inj : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    by_contra hne_pq
    have hdisj := hP_disj p.2.1 q.2.1 hne_pq
    have hmem_p : f p ∈ p.1.support.tail.dropLast := List.head_mem (hne p)
    have hmem_q : f p ∈ q.1.support.tail.dropLast := hpq ▸ List.head_mem (hne q)
    exact List.disjoint_left.mp hdisj hmem_p hmem_q
  have : Infinite ↥(P \ E) := hP'_inf.to_subtype
  exact Infinite.of_injective f hf_inj

private lemma infConn_exists_walk_disjoint {W : Type} {H : SimpleGraph W}
    (hIC : InfinitelyConnected H) {S : Set W} (hS : S.Finite)
    {u v : W} (hu : u ∉ S) (hv : v ∉ S) :
    ∃ p : H.Walk u v, ∀ x ∈ p.support, x ∉ S := by
  by_cases huv : u = v
  · subst huv
    exact ⟨SimpleGraph.Walk.nil, fun x hx => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ hu⟩
  · obtain ⟨P, hP_inf, _, hP_disj⟩ := hIC.2 huv
    let bad : Set (H.Walk u v) := { p ∈ P | ∃ x ∈ S, x ∈ p.support }
    have hbad_sub : bad ⊆ ⋃ x ∈ S, { p ∈ P | x ∈ p.support.tail.dropLast } := by
      intro p ⟨hpP, x, hxS, hxp⟩
      refine Set.mem_biUnion hxS ⟨hpP, mem_support_tail_dropLast p hxp ?_ ?_⟩
      · rintro rfl; exact hu hxS
      · rintro rfl; exact hv hxS
    have hbad_fin : bad.Finite := by
      refine (hS.biUnion fun x _ => ?_).subset hbad_sub
      apply Set.Subsingleton.finite
      intro p ⟨hpP, hxp⟩ q ⟨hqP, hxq⟩
      by_contra hpq
      exact List.disjoint_left.mp (hP_disj hpP hqP hpq) hxp hxq
    obtain ⟨p, hpP, hp_not_bad⟩ := (hP_inf.sdiff hbad_fin).nonempty
    refine ⟨p, fun x hxp hxS => hp_not_bad ⟨hpP, x, hxS, hxp⟩⟩

/- ### No induced subgraph of `G` is infinitely connected -/

private lemma walk_stays_in_cone {W : Set V} {t : T}
    (hmin : ∀ w ∈ W, t.1 ≤ w.1.1) {u v : W}
    (w : (G.induce W).Walk u v) (hu : u.1 ∈ cone t) : v.1 ∈ cone t := by
  induction w with
  | nil => exact hu
  | @cons a b c hab w' ih =>
    have hb : b.1 ∈ cone t := by
      rcases adj_comparable hab with hle | hle
      · exact TLe_trans hu hle
      · exact TLe_of_le_right hu hle (hmin b.1 b.2)
    exact ih hb

private lemma walk_stays_in_childCone {W : Set V} {t : T} {s : L} {u v : W}
    (w : (G.induce W).Walk u v)
    (hcone : ∀ z ∈ w.support, z.1 ∈ cone t)
    (havoid : ∀ z ∈ w.support, z.1.1 ≠ t)
    (hu : u.1 ∈ childCone t s) : v.1 ∈ childCone t s := by
  induction w with
  | nil => exact hu
  | @cons a b c hab w' ih =>
    have hb_cone : b.1 ∈ cone t := hcone b (by simp)
    have hb_ne : b.1.1 ≠ t := havoid b (by simp)
    have hb_child : b.1 ∈ childCone t s := by
      rcases in_cone_cases hb_cone with heq | ⟨s', hys'⟩
      · exact False.elim (hb_ne heq)
      · by_cases hss : s = s'
        · exact hss ▸ hys'
        · exact False.elim (not_adj_diff_childCone hu hys' hss hab)
    exact ih (fun z hz => hcone z (by simp [hz])) (fun z hz => havoid z (by simp [hz])) hb_child

private lemma not_infinitelyConnected_induce (W : Set V) :
    ¬ InfinitelyConnected (G.induce W) := by
  intro hIC
  have : Infinite W := infConn_infinite hIC
  have hW_ne : W.Nonempty := by
    obtain ⟨u, _, _⟩ := hIC.1
    exact ⟨u.1, u.2⟩
  let Hts : Set Ord1 := { α : Ord1 | ∃ v ∈ W, v.1.1 = α }
  have hHts_ne : Hts.Nonempty := by
    rcases hW_ne with ⟨v, hv⟩
    exact ⟨v.1.1, v, hv, rfl⟩
  let α₀ : Ord1 := WellFounded.min wellFounded_lt Hts hHts_ne
  have hα₀_mem : α₀ ∈ Hts := WellFounded.min_mem wellFounded_lt Hts hHts_ne
  have hα₀_min : ∀ w ∈ W, α₀ ≤ w.1.1 := by
    intro w hw
    exact not_lt.mp (WellFounded.not_lt_min wellFounded_lt Hts (⟨w, hw, rfl⟩ : w.1.1 ∈ Hts))
  obtain ⟨v₀, hv₀W, hv₀_ht⟩ := hα₀_mem
  let t : T := v₀.1
  have ht_min : ∀ w ∈ W, t.1 ≤ w.1.1 := fun w hw => hv₀_ht.symm ▸ hα₀_min w hw
  have hW_cone : ∀ w ∈ W, w ∈ cone t := by
    intro w hw
    obtain ⟨p, _⟩ := infConn_exists_walk_disjoint hIC Set.finite_empty
      (Set.notMem_empty ⟨v₀, hv₀W⟩) (Set.notMem_empty ⟨w, hw⟩)
    exact walk_stays_in_cone ht_min p (TLe_refl t)
  have hBt_unique : ∀ w ∈ W, w.1 = t → w = v₀ := by
    intro w hw hwt
    by_contra hne
    have hb_ne : v₀.2 ≠ w.2 := by
      intro hb_eq
      apply hne
      exact Prod.ext hwt hb_eq.symm
    have hex_j : ∃ j : ℕ, v₀.2 j ≠ w.2 j := by
      by_contra h
      push Not at h
      exact hb_ne (funext h)
    obtain ⟨j, hj⟩ := hex_j
    let p : L := prefixWord v₀.2 (j + 1)
    have hv₀_D : v₀ ∈ D t p := Or.inl ⟨rfl, by rw [length_prefixWord]⟩
    have hw_not_D : w ∉ D t p := by
      rintro (⟨_, hwp⟩ | ⟨s, _, hws⟩)
      · have hj_lt : j < p.length := by rw [length_prefixWord]; exact Nat.lt_succ_self j
        have h1 : p[j]'hj_lt = v₀.2 j := getElem_prefixWord v₀.2 (j + 1) j hj_lt
        have hlen' : j < (prefixWord w.2 p.length).length := by rwa [length_prefixWord]
        have h2 : p[j]'hj_lt = w.2 j := by
          rw [← getElem_prefixWord w.2 p.length j hlen']
          congr 1
        exact hj (h1.symm.trans h2)
      · have hlt : t.1 < w.1.1 := (lt_extendT t s).trans_le hws.1
        rw [hwt] at hlt
        exact lt_irrefl _ hlt
    let S : Set W := { z : W | z.1 ∈ F t p }
    have hS_fin : S.Finite := (F_finite t p).preimage Subtype.val_injective.injOn
    have hv₀_not_S : (⟨v₀, hv₀W⟩ : W) ∉ S := fun h => F_disjoint_Bt h rfl
    have hw_not_S : (⟨w, hw⟩ : W) ∉ S := fun h => F_disjoint_Bt h hwt
    obtain ⟨q, hq_avoid⟩ := infConn_exists_walk_disjoint hIC hS_fin hv₀_not_S hw_not_S
    exact hw_not_D (walk_stays_in_D q (fun z _ => hW_cone z.1 z.2) hq_avoid hv₀_D)
  have hother_exists : ∃ w₁ : W, w₁ ≠ ⟨v₀, hv₀W⟩ := by
    obtain ⟨w₁, hw₁⟩ := Infinite.exists_notMem_finset ({⟨v₀, hv₀W⟩} : Finset W)
    exact ⟨w₁, by simpa using hw₁⟩
  obtain ⟨w₁, hw₁_ne⟩ := hother_exists
  have hw₁_ne_t : w₁.1.1 ≠ t := fun h => hw₁_ne (Subtype.ext (hBt_unique w₁.1 w₁.2 h))
  obtain ⟨s₁, hw₁_child⟩ : ∃ s₁ : L, w₁.1 ∈ childCone t s₁ := by
    rcases in_cone_cases (hW_cone w₁.1 w₁.2) with heq | ⟨s₁, hs₁⟩
    · exact False.elim (hw₁_ne_t heq)
    · exact ⟨s₁, hs₁⟩
  have hall_child : ∀ w : W, w ≠ ⟨v₀, hv₀W⟩ → w.1 ∈ childCone t s₁ := by
    intro w hw_ne
    have hS_fin : ({⟨v₀, hv₀W⟩} : Set W).Finite := Set.finite_singleton _
    obtain ⟨q, hq_avoid⟩ := infConn_exists_walk_disjoint hIC hS_fin
      (Set.notMem_singleton_iff.mpr hw₁_ne) (Set.notMem_singleton_iff.mpr hw_ne)
    refine walk_stays_in_childCone q (fun z _ => hW_cone z.1 z.2) (fun z hz hzt => ?_) hw₁_child
    exact hq_avoid z hz (Set.mem_singleton_iff.mpr (Subtype.ext (hBt_unique z.1 z.2 hzt)))
  let Nv₀ : Set W := { z : W | (G.induce W).Adj ⟨v₀, hv₀W⟩ z }
  have hNv₀_sub : Nv₀.Subsingleton := by
    intro z₁ hz₁ z₂ hz₂
    apply Subtype.ext
    have hne₁ : z₁ ≠ ⟨v₀, hv₀W⟩ := fun h => (G.induce W).loopless.irrefl _ (h ▸ hz₁)
    have hne₂ : z₂ ≠ ⟨v₀, hv₀W⟩ := fun h => (G.induce W).loopless.irrefl _ (h ▸ hz₂)
    have hc₁ : z₁.1 ∈ childCone t s₁ := hall_child z₁ hne₁
    have hc₂ : z₂.1 ∈ childCone t s₁ := hall_child z₂ hne₂
    have hlt₁ : v₀.1.1 < z₁.1.1.1 := (lt_extendT t s₁).trans_le hc₁.1
    have hlt₂ : v₀.1.1 < z₂.1.1.1 := (lt_extendT t s₁).trans_le hc₂.1
    exact dirEdge_unique_in_childCone (adj_of_lt_ht hz₁ hlt₁) (adj_of_lt_ht hz₂ hlt₂) hc₁ hc₂
  have hNv₀_fin : Nv₀.Finite := hNv₀_sub.finite
  have hv₀_not_N : (⟨v₀, hv₀W⟩ : W) ∉ Nv₀ := fun h => (G.induce W).loopless.irrefl _ h
  have hU_fin : (Nv₀ ∪ {⟨v₀, hv₀W⟩}).Finite := hNv₀_fin.union (Set.finite_singleton _)
  obtain ⟨w₂, hw₂⟩ := (Set.infinite_univ.sdiff hU_fin).nonempty
  have hw₂_not_N : w₂ ∉ Nv₀ := fun h => hw₂.2 (Or.inl h)
  have hw₂_ne : w₂ ≠ ⟨v₀, hv₀W⟩ := fun h => hw₂.2 (Or.inr h)
  obtain ⟨r, hr_avoid⟩ := infConn_exists_walk_disjoint hIC hNv₀_fin hv₀_not_N hw₂_not_N
  cases r with
  | nil => exact hw₂_ne rfl
  | @cons _ b _ hab _ =>
    exact hr_avoid b (by simp) hab

end Erdos1068Aux

end Erdos1068Helpers

@[expose] public section

open Cardinal SimpleGraph

namespace Erdos1068

theorem erdos_1068_proof :
    ¬ ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
      ∃ s : Set V, s.Countable ∧ InfinitelyConnected (G.induce s) := by
  intro h
  obtain ⟨s, _, hIC⟩ := h Erdos1068Aux.V Erdos1068Aux.G Erdos1068Aux.G_chromaticCardinal
  exact Erdos1068Aux.not_infinitelyConnected_induce s hIC

end Erdos1068
