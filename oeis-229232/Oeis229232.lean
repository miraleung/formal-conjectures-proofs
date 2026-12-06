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

public import Mathlib

/-!
# OEIS A229232 Conjectures 4 and 5

Complete, sorry-free Lean 4 proof of Zhi-Wei Sun's finite-field circular permutation
conjectures (`OeisA229232.conjecture_4` and `OeisA229232.conjecture_5`),
formalizing the proof of Sai Smaran S B (`hexagon:2611.01223v1`, CC-BY-4.0).

*References:*
- Sai Smaran S B, *Primitive-Product Circular Permutations over Finite Fields: The Shifts Minus One and Plus One in Sun's Conjecture*, [hexagon:2611.01223v1](https://hexagonmath.org/2611.01223v1)
- Zhi-Wei Sun, [arXiv:1309.1679](https://arxiv.org/abs/1309.1679) and [OEIS A229232](https://oeis.org/A229232)
-/

section OeisA229232Helpers
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
namespace WS36A
section GraphTheory
def IsABPath {V : Type*} (G : SimpleGraph V) (A B : Finset V) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain G.Adj ∧
    (∃ a ∈ A, p.head? = some a) ∧ (∃ b ∈ B, p.getLast? = some b)
def IsABSep {V : Type*} (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  ∀ p, IsABPath G A B p → ∃ v ∈ p, v ∈ S
private lemma isABPath_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    {A B : Finset V} {p : List V} (hp : IsABPath G₁ A B p) : IsABPath G₂ A B p :=
  ⟨hp.1, hp.2.1, hp.2.2.1.imp (fun _ _ hadj => h hadj), hp.2.2.2.1, hp.2.2.2.2⟩
private lemma isChain_suffix {α : Type*} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, (l₁ ++ l₂).IsChain R → l₂.IsChain R
  | [], _, h => h
  | [_], [], _ => List.IsChain.nil
  | [_], _ :: _, h => (List.isChain_cons_cons.mp h).2
  | _ :: b :: t, _, h =>
    isChain_suffix (l₁ := b :: t) ((List.isChain_cons_cons.mp h).2)
private lemma isChain_prefix {α : Type*} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, (l₁ ++ l₂).IsChain R → l₁.IsChain R
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.IsChain.singleton _
  | _ :: b :: t, _, h => by
    obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp h
    exact List.isChain_cons_cons.mpr ⟨hab, isChain_prefix (l₁ := b :: t) hbt⟩
private lemma isChain_append_of_adj {α : Type*} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, l₁ ≠ [] → l₂ ≠ [] → l₁.IsChain R → l₂.IsChain R →
      (∀ x y, l₁.getLast? = some x → l₂.head? = some y → R x y) → (l₁ ++ l₂).IsChain R
  | [x], b :: t, _, _, _, h₂, hadj =>
    List.isChain_cons_cons.mpr ⟨hadj x b rfl rfl, h₂⟩
  | _ :: b :: t, l₂, _, h₂ne, h₁, h₂, hadj => by
    obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp h₁
    refine List.isChain_cons_cons.mpr
      ⟨hab, isChain_append_of_adj (List.cons_ne_nil b t) h₂ne hbt h₂ ?_⟩
    intro x y hx hy; exact hadj x y (by simpa using hx) hy
private lemma exists_simple_walk_aux {V : Type*} (G : SimpleGraph V) :
    ∀ (n : ℕ) (w : List V), w.length ≤ n → w ≠ [] → w.IsChain G.Adj →
      ∃ p : List V, p ≠ [] ∧ p.Nodup ∧ p.IsChain G.Adj ∧
        p.head? = w.head? ∧ p.getLast? = w.getLast? ∧ ∀ v ∈ p, v ∈ w
  | 0, w, hlen, hne, _ =>
    absurd (Nat.eq_zero_of_le_zero hlen) (List.length_pos_of_ne_nil hne).ne'
  | n + 1, w, hlen, hne, hc => by
    cases w with
    | nil => contradiction
    | cons a t =>
      by_cases hmem : a ∈ t
      · obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hmem
        have hlen' : (a :: m₂).length ≤ n := by
          simp only [List.length_cons, List.length_append] at hlen ⊢; omega
        have hc' : (a :: m₂).IsChain G.Adj := by
          have ht : (m₁ ++ a :: m₂).IsChain G.Adj := by
            cases m₁ with
            | nil => exact (List.isChain_cons_cons.mp hc).2
            | cons x xs => exact (List.isChain_cons_cons.mp hc).2
          exact isChain_suffix (l₁ := m₁) ht
        obtain ⟨p, hpne, hpnodup, hpc, hphead, hplast, hpsub⟩ :=
          exists_simple_walk_aux G n (a :: m₂) hlen' (List.cons_ne_nil _ _) hc'
        refine ⟨p, hpne, hpnodup, hpc, hphead, ?_, fun v hv => ?_⟩
        · rw [hplast]
          simp [List.getLast?_cons]
        · have hv' := hpsub v hv
          simp only [List.mem_cons, List.mem_append] at hv' ⊢
          rcases hv' with rfl | hv'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr hv'))
      · cases t with
        | nil =>
          exact ⟨[a], List.cons_ne_nil _ _, List.nodup_singleton a,
            List.isChain_singleton a, rfl, rfl, fun _ h => h⟩
        | cons b t' =>
          obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hc
          have hlen' : (b :: t').length ≤ n := by simp only [List.length_cons] at hlen ⊢; omega
          obtain ⟨p, hpne, hpnodup, hpc, hphead, hplast, hpsub⟩ :=
            exists_simple_walk_aux G n (b :: t') hlen' (List.cons_ne_nil _ _) hbt
          have hap : a ∉ p := fun ha => hmem (hpsub a ha)
          refine ⟨a :: p, List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hap, hpnodup⟩, ?_,
            rfl, ?_, fun v hv => ?_⟩
          · cases p with
            | nil => contradiction
            | cons c p' =>
              simp only [List.head?_cons, Option.some.injEq] at hphead; subst hphead
              exact List.isChain_cons_cons.mpr ⟨hab, hpc⟩
          · rw [List.getLast?_cons, hplast]
            cases p with
            | nil => contradiction
            | cons _ _ => simp [List.getLast?_cons]
          · rcases List.mem_cons.mp hv with rfl | hv
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem a (hpsub v hv)
private lemma exists_isABPath_of_walk {V : Type*} {G : SimpleGraph V} {A B S : Finset V}
    {w : List V} (hne : w ≠ []) (hc : w.IsChain G.Adj)
    (ha : ∃ a ∈ A, w.head? = some a) (hb : ∃ b ∈ B, w.getLast? = some b)
    (hS : ∀ v ∈ w, v ∉ S) : ∃ p, IsABPath G A B p ∧ ∀ v ∈ p, v ∉ S := by
  obtain ⟨p, hpne, hpnodup, hpc, hphead, hplast, hpsub⟩ :=
    exists_simple_walk_aux G w.length w le_rfl hne hc
  exact ⟨p, ⟨hpne, hpnodup, hpc, hphead ▸ ha, hplast ▸ hb⟩, fun v hv => hS v (hpsub v hv)⟩
private def truncateToFirst {V : Type*} [DecidableEq V] (p : List V) (S : Finset V) : List V :=
  match p with
  | [] => []
  | x :: xs => if x ∈ S then [x] else x :: truncateToFirst xs S
private lemma truncateToFirst_spec {V : Type*} [DecidableEq V] (p : List V) (S : Finset V)
    (hmem : ∃ s ∈ p, s ∈ S) :
    truncateToFirst p S ≠ [] ∧
    (∃ l, p = truncateToFirst p S ++ l) ∧
    (truncateToFirst p S).head? = p.head? ∧
    (∃ w ∈ S, (truncateToFirst p S).getLast? = some w) ∧
    (∀ v ∈ truncateToFirst p S, v ∈ S → (truncateToFirst p S).getLast? = some v) := by
  induction p with
  | nil =>
    obtain ⟨s, hs, _⟩ := hmem
    simp at hs
  | cons x xs ih =>
    simp only [truncateToFirst]
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte]
      refine ⟨List.cons_ne_nil _ _, ⟨xs, rfl⟩, rfl, ⟨x, hx, rfl⟩, fun v hv _ => ?_⟩
      simp only [List.mem_singleton] at hv; subst hv; rfl
    · simp only [hx, ↓reduceIte]
      have hmem' : ∃ s ∈ xs, s ∈ S := by
        obtain ⟨s, hs, hsS⟩ := hmem
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact absurd hsS hx
        · exact ⟨s, hs', hsS⟩
      obtain ⟨hne, ⟨l, hl⟩, hhead, ⟨w, hwS, hlast⟩, huniq⟩ := ih hmem'
      refine ⟨List.cons_ne_nil _ _, ⟨l, ?_⟩, rfl, ⟨w, hwS, ?_⟩, fun v hv hvS => ?_⟩
      · conv_lhs => rw [hl]
        rfl
      · rw [List.getLast?_cons, hlast]
        simp
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd hvS hx
        · rw [List.getLast?_cons, huniq v hv' hvS]
          simp
private lemma isABPath_truncateToFirst {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B S : Finset V} {p : List V} (hp : IsABPath G A B p) (hmem : ∃ s ∈ p, s ∈ S) :
    IsABPath G A S (truncateToFirst p S) := by
  obtain ⟨hne, ⟨l, hl⟩, hhead, hlast, _⟩ := truncateToFirst_spec p S hmem
  refine ⟨hne, ?_, ?_, hhead ▸ hp.2.2.2.1, hlast⟩
  · have hnd := hp.2.1
    rw [hl] at hnd; exact hnd.of_append_left
  · have hc := hp.2.2.1
    rw [hl] at hc; exact isChain_prefix hc
private def truncateFromLast {V : Type*} [DecidableEq V] (q : List V) (S : Finset V) : List V :=
  (truncateToFirst q.reverse S).reverse
private lemma truncateFromLast_spec {V : Type*} [DecidableEq V] (q : List V) (S : Finset V)
    (hmem : ∃ s ∈ q, s ∈ S) :
    truncateFromLast q S ≠ [] ∧
    (∃ l, q = l ++ truncateFromLast q S) ∧
    (truncateFromLast q S).getLast? = q.getLast? ∧
    (∃ w ∈ S, (truncateFromLast q S).head? = some w) ∧
    (∀ v ∈ truncateFromLast q S, v ∈ S → (truncateFromLast q S).head? = some v) := by
  have hmem' : ∃ s ∈ q.reverse, s ∈ S := by
    obtain ⟨s, hs, hsS⟩ := hmem; exact ⟨s, List.mem_reverse.mpr hs, hsS⟩
  obtain ⟨hne, ⟨l, hl⟩, hhead, ⟨w, hwS, hlast⟩, huniq⟩ := truncateToFirst_spec q.reverse S hmem'
  refine ⟨by simp [truncateFromLast, hne], ⟨l.reverse, ?_⟩, ?_, ⟨w, hwS, ?_⟩, fun v hv hvS => ?_⟩
  · have := congrArg List.reverse hl
    simpa [truncateFromLast] using this
  · simp [truncateFromLast, List.getLast?_reverse, hhead]
  · simp [truncateFromLast, List.head?_reverse, hlast]
  · rw [truncateFromLast, List.mem_reverse] at hv
    simp [truncateFromLast, List.head?_reverse, huniq v hv hvS]
private lemma isABPath_truncateFromLast {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B S : Finset V} {q : List V} (hq : IsABPath G A B q) (hmem : ∃ s ∈ q, s ∈ S) :
    IsABPath G S B (truncateFromLast q S) := by
  obtain ⟨hne, ⟨l, hl⟩, hlast, hhead, _⟩ := truncateFromLast_spec q S hmem
  refine ⟨hne, ?_, ?_, hhead, hlast ▸ hq.2.2.2.2⟩
  · have hnd := hq.2.1
    rw [hl] at hnd; exact hnd.of_append_right
  · have hc := hq.2.2.1
    rw [hl] at hc; exact isChain_suffix hc
private lemma isChain_append_singleton_merge {α : Type*} {R : α → α → Prop} {w : α} :
    ∀ {l₁ m₂ : List α}, (l₁ ++ [w]).IsChain R → (w :: m₂).IsChain R → (l₁ ++ w :: m₂).IsChain R
  | [], _, _, h₂ => h₂
  | [_], _, h₁, h₂ => List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp h₁).1, h₂⟩
  | _ :: b :: t, _, h₁, h₂ =>
    List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp h₁).1,
      isChain_append_singleton_merge (l₁ := b :: t) (List.isChain_cons_cons.mp h₁).2 h₂⟩
private lemma isChain_deleteEdges_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : List V} (hp : p.IsChain G.Adj) (hnd : p.Nodup) :
    p.IsChain (G.deleteEdges {s(u, v)}).Adj ↔ ¬ (u ∈ p ∧ v ∈ p ∧
      (∃ l₁ l₂, p = l₁ ++ [u, v] ++ l₂ ∨ p = l₁ ++ [v, u] ++ l₂)) := by
  constructor
  · intro hc ⟨_, _, l₁, l₂, h⟩
    rcases h with rfl | rfl
    · rw [List.append_assoc] at hc
      have h1 := isChain_suffix (l₁ := l₁) hc; have hadj := (List.isChain_cons_cons.mp h1).1
      exact hadj.2 (by simp [hadj.1.ne])
    · rw [List.append_assoc] at hc
      have h1 := isChain_suffix (l₁ := l₁) hc; have hadj := (List.isChain_cons_cons.mp h1).1
      exact hadj.2 (by simp [Sym2.eq_swap, hadj.1.ne])
  · intro hnot
    induction p with
    | nil => exact List.IsChain.nil
    | cons a t ih =>
      cases t with
      | nil => exact List.isChain_singleton a
      | cons b t' =>
        obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hp
        refine List.isChain_cons_cons.mpr ⟨⟨hab, ?_⟩, ih hbt hnd.of_cons ?_⟩
        · intro heq
          apply hnot
          have heq' : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by simpa [Sym2.eq_iff] using heq.1
          rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
              [], t', Or.inl rfl⟩
          · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self,
              [], t', Or.inr rfl⟩
        · intro ⟨hu, hv, l₁, l₂, hl⟩
          apply hnot
          refine ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv,
            a :: l₁, l₂, ?_⟩
          rcases hl with hl | hl <;> simp [hl]
private lemma isABPath_append_tail {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B S₁ S₂ : Finset V} {p q : List V} {w : V}
    (hp : IsABPath G A S₁ p) (hq : IsABPath G S₂ B q)
    (hpend : p.getLast? = some w) (hqhead : q.head? = some w)
    (hdisj : ∀ x ∈ p, x ∈ q → x = w) :
    IsABPath G A B (p ++ q.tail) ∧ (p ++ q.tail).toFinset = p.toFinset ∪ q.toFinset := by
  have hqt : q = w :: q.tail := by
    cases q with
    | nil => exact absurd rfl hq.1
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hqhead; subst hqhead; rfl
  have hnd : (p ++ q.tail).Nodup := by
    refine List.nodup_append.mpr ⟨hp.2.1, hq.2.1.tail, fun x hxp y hxq hxy => ?_⟩; subst hxy
    have hxq' : x ∈ q := hqt ▸ List.mem_cons_of_mem w hxq; have hxw := hdisj x hxp hxq'
    subst hxw; have hndq := hq.2.1; rw [hqt, List.nodup_cons] at hndq; exact hndq.1 hxq
  have hc : (p ++ q.tail).IsChain G.Adj := by
    cases hqt_eq : q.tail with
    | nil => simpa [hqt_eq] using hp.2.2.1
    | cons y ys =>
      refine isChain_append_of_adj hp.1 (List.cons_ne_nil y ys) hp.2.2.1 ?_ ?_
      · have := hq.2.2.1
        rw [hqt, hqt_eq] at this; exact (List.isChain_cons_cons.mp this).2
      · intro a b ha hb
        rw [hpend, Option.some.injEq] at ha; simp only [List.head?_cons, Option.some.injEq] at hb
        subst ha hb; have := hq.2.2.1
        rw [hqt, hqt_eq] at this; exact (List.isChain_cons_cons.mp this).1
  have hhead : ∃ a ∈ A, (p ++ q.tail).head? = some a := by
    rw [List.head?_append_of_ne_nil _ hp.1]; exact hp.2.2.2.1
  have hlast : ∃ b ∈ B, (p ++ q.tail).getLast? = some b := by
    cases hqt_eq : q.tail with
    | nil =>
      simp only [List.append_nil, hpend]; obtain ⟨b, hbB, hblast⟩ := hq.2.2.2.2
      rw [hqt, hqt_eq] at hblast; simp only [List.getLast?_singleton, Option.some.injEq] at hblast
      subst hblast; exact ⟨w, hbB, rfl⟩
    | cons y ys =>
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y ys)]
      obtain ⟨b, hbB, hblast⟩ := hq.2.2.2.2
      rw [hqt, hqt_eq] at hblast; exact ⟨b, hbB, by simpa [List.getLast?_cons] using hblast⟩
  refine ⟨⟨List.append_ne_nil_of_left_ne_nil hp.1 _, hnd, hc, hhead, hlast⟩, ?_⟩; ext x
  simp only [List.mem_toFinset, List.mem_append, Finset.mem_union]; constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (hqt ▸ List.mem_cons_of_mem w h)
  · rintro (h | h)
    · exact Or.inl h
    · rw [hqt, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl (List.mem_of_getLast? hpend)
      · exact Or.inr h
private lemma isABPath_append_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B S₁ S₂ : Finset V} {p q : List V} {u v : V}
    (hp : IsABPath G A S₁ p) (hq : IsABPath G S₂ B q)
    (hpend : p.getLast? = some u) (hqhead : q.head? = some v) (hadj : G.Adj u v)
    (hdisj : Disjoint p.toFinset q.toFinset) :
    IsABPath G A B (p ++ q) ∧ (p ++ q).toFinset = p.toFinset ∪ q.toFinset := by
  have hnd : (p ++ q).Nodup :=
    List.nodup_append.mpr ⟨hp.2.1, hq.2.1, fun x hxp y hxq hxy =>
      Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hxp)
        (List.mem_toFinset.mpr (hxy ▸ hxq))⟩
  have hc : (p ++ q).IsChain G.Adj := by
    refine isChain_append_of_adj hp.1 hq.1 hp.2.2.1 hq.2.2.1 ?_; intro x y hx hy
    rw [hpend, Option.some.injEq] at hx; rw [hqhead, Option.some.injEq] at hy
    subst hx hy; exact hadj
  have hhead : ∃ a ∈ A, (p ++ q).head? = some a := by
    rw [List.head?_append_of_ne_nil _ hp.1]; exact hp.2.2.2.1
  have hlast : ∃ b ∈ B, (p ++ q).getLast? = some b := by
    rw [List.getLast?_append_of_ne_nil _ hq.1]; exact hq.2.2.2.2
  refine ⟨⟨List.append_ne_nil_of_left_ne_nil hp.1 _, hnd, hc, hhead, hlast⟩, ?_⟩; ext x
  simp [List.mem_toFinset, Finset.mem_union]
private lemma menger_aux {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj], G.edgeFinset.card ≤ m →
    ∀ (A B : Finset V) (k : ℕ),
      (∀ S : Finset V, IsABSep G A B S → k ≤ S.card) →
      ∃ P : Fin k → List V,
        (∀ i, IsABPath G A B (P i)) ∧
        (∀ i j, i ≠ j → Disjoint (P i).toFinset (P j).toFinset) := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G _ hm A B k hsep
    by_cases hempty : G.edgeFinset = ∅
    · have hsepAB : IsABSep G A B (A ∩ B) := by
        intro p hp
        cases p with
        | nil => exact absurd rfl hp.1
        | cons a t =>
          cases t with
          | nil =>
            obtain ⟨a', ha', hha⟩ := hp.2.2.2.1; obtain ⟨b', hb', hhb⟩ := hp.2.2.2.2
            simp only [List.head?_cons, Option.some.injEq] at hha
            simp only [List.getLast?_singleton, Option.some.injEq] at hhb; subst hha hhb
            exact ⟨a, List.mem_cons_self, Finset.mem_inter.mpr ⟨ha', hb'⟩⟩
          | cons b t' =>
            have hadj := (List.isChain_cons_cons.mp hp.2.2.1).1
            have he : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj; rw [hempty] at he
            simp at he
      have hcard : k ≤ (A ∩ B).card := hsep (A ∩ B) hsepAB
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
      let e : Fin k ≃ ↥T := (T.equivFinOfCardEq hTcard).symm
      refine ⟨fun i => [(e i).1], fun i => ?_, fun i j hij => ?_⟩
      · have hmem := hTsub (e i).2
        rw [Finset.mem_inter] at hmem
        exact ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _,
          ⟨(e i).1, hmem.1, rfl⟩, ⟨(e i).1, hmem.2, rfl⟩⟩
      · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.disjoint_singleton]
        intro heq; exact hij (e.injective (Subtype.ext heq))
    · have hne : G.edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨e, he⟩ := hne
      induction e using Sym2.ind with
      | _ u v =>
        have huv_adj : G.Adj u v := G.mem_edgeFinset.mp he; have huv_ne : u ≠ v := huv_adj.ne
        let G' := G.deleteEdges {s(u, v)}
        have hG'_le : G' ≤ G := fun _ _ h => h.1
        have hG'_ssub : G'.edgeFinset ⊂ G.edgeFinset := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨s(u, v), he, ?_⟩
            simp [G', SimpleGraph.mem_edgeFinset]
          · intro x hx
            rw [SimpleGraph.mem_edgeFinset] at hx ⊢; exact SimpleGraph.edgeSet_mono hG'_le hx
        have hG'_card : G'.edgeFinset.card < m := lt_of_lt_of_le (Finset.card_lt_card hG'_ssub) hm
        by_cases hsep' : ∀ S : Finset V, IsABSep G' A B S → k ≤ S.card
        · obtain ⟨P, hP, hPdisj⟩ := ih G'.edgeFinset.card hG'_card G' le_rfl A B k hsep'
          exact ⟨P, fun i => isABPath_mono hG'_le (hP i), hPdisj⟩
        · push Not at hsep'
          obtain ⟨S', hS'sep, hS'lt⟩ := hsep'
          have hsep_insert : ∀ w, (w = u ∨ w = v) → IsABSep G A B (insert w S') := by
            intro w hw p hp
            by_cases hc' : p.IsChain G'.Adj
            · obtain ⟨x, hxp, hxS'⟩ := hS'sep p ⟨hp.1, hp.2.1, hc', hp.2.2.2.1, hp.2.2.2.2⟩
              exact ⟨x, hxp, Finset.mem_insert_of_mem hxS'⟩
            · have hnot := (isChain_deleteEdges_iff hp.2.2.1 hp.2.1).not.mp hc'
              push Not at hnot
              obtain ⟨hu_p, hv_p, _⟩ := hnot
              rcases hw with rfl | rfl
              · exact ⟨w, hu_p, Finset.mem_insert_self _ _⟩
              · exact ⟨w, hv_p, Finset.mem_insert_self _ _⟩
          have hku : k ≤ (insert u S').card := hsep (insert u S') (hsep_insert u (Or.inl rfl))
          have hkv : k ≤ (insert v S').card := hsep (insert v S') (hsep_insert v (Or.inr rfl))
          have hu_not : u ∉ S' := by
            intro hu; rw [Finset.insert_eq_of_mem hu] at hku; omega
          have hv_not : v ∉ S' := by
            intro hv; rw [Finset.insert_eq_of_mem hv] at hkv; omega
          have hS'card : S'.card + 1 = k := by
            have := Finset.card_insert_of_notMem hu_not; omega
          let Sstar := insert u (insert v S')
          have hSstar_card : Sstar.card = k + 1 := by
            have hu_not2 : u ∉ insert v S' := by simp [hu_not, huv_ne]
            rw [Finset.card_insert_of_notMem hu_not2, Finset.card_insert_of_notMem hv_not]; omega
          have hsep_left : ∀ T : Finset V, IsABSep G' A Sstar T → k ≤ T.card := by
            intro T hT; apply hsep T; intro p hp
            have hmem : ∃ s ∈ p, s ∈ Sstar := by
              obtain ⟨s, hsp, hs⟩ := hsep_insert u (Or.inl rfl) p hp; refine ⟨s, hsp, ?_⟩
              rcases Finset.mem_insert.mp hs with rfl | hs'
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs')
            let p₁ := truncateToFirst p Sstar
            have hp₁ := isABPath_truncateToFirst hp hmem
            have hp₁_chain : p₁.IsChain G'.Adj := by
              rw [isChain_deleteEdges_iff hp₁.2.2.1 hp₁.2.1]; rintro ⟨hu₁, hv₁, _⟩
              have hspec := (truncateToFirst_spec p Sstar hmem).2.2.2.2
              have hu_eq := hspec u hu₁ (by simp [Sstar])
              have hv_eq := hspec v hv₁ (by simp [Sstar])
              rw [hu_eq, Option.some.injEq] at hv_eq; exact huv_ne hv_eq
            obtain ⟨t, ht₁, htT⟩ := hT p₁ ⟨hp₁.1, hp₁.2.1, hp₁_chain, hp₁.2.2.2.1, hp₁.2.2.2.2⟩
            obtain ⟨l, hl⟩ := (truncateToFirst_spec p Sstar hmem).2.1
            exact ⟨t, hl ▸ List.mem_append_left l ht₁, htT⟩
          have hsep_right : ∀ T : Finset V, IsABSep G' Sstar B T → k ≤ T.card := by
            intro T hT; apply hsep T; intro p hp
            have hmem : ∃ s ∈ p, s ∈ Sstar := by
              obtain ⟨s, hsp, hs⟩ := hsep_insert u (Or.inl rfl) p hp; refine ⟨s, hsp, ?_⟩
              rcases Finset.mem_insert.mp hs with rfl | hs'
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs')
            let p₂ := truncateFromLast p Sstar
            have hp₂ := isABPath_truncateFromLast hp hmem
            have hp₂_chain : p₂.IsChain G'.Adj := by
              rw [isChain_deleteEdges_iff hp₂.2.2.1 hp₂.2.1]; rintro ⟨hu₂, hv₂, _⟩
              have hspec := (truncateFromLast_spec p Sstar hmem).2.2.2.2
              have hu_eq := hspec u hu₂ (by simp [Sstar])
              have hv_eq := hspec v hv₂ (by simp [Sstar])
              rw [hu_eq, Option.some.injEq] at hv_eq; exact huv_ne hv_eq
            obtain ⟨t, ht₂, htT⟩ := hT p₂ ⟨hp₂.1, hp₂.2.1, hp₂_chain, hp₂.2.2.2.1, hp₂.2.2.2.2⟩
            obtain ⟨l, hl⟩ := (truncateFromLast_spec p Sstar hmem).2.1
            exact ⟨t, hl ▸ List.mem_append_right l ht₂, htT⟩
          obtain ⟨P₀, hP₀, hP₀disj⟩ := ih G'.edgeFinset.card hG'_card G' le_rfl A Sstar k hsep_left
          obtain ⟨Q₀, hQ₀, hQ₀disj⟩ := ih G'.edgeFinset.card hG'_card G' le_rfl Sstar B k hsep_right
          let P₁ : Fin k → List V := fun i => truncateToFirst (P₀ i) Sstar
          let Q₁ : Fin k → List V := fun j => truncateFromLast (Q₀ j) Sstar
          have hP₀_mem : ∀ i, ∃ s ∈ P₀ i, s ∈ Sstar := by
            intro i; obtain ⟨b, hb, hlast⟩ := (hP₀ i).2.2.2.2
            exact ⟨b, List.mem_of_getLast? hlast, hb⟩
          have hQ₀_mem : ∀ j, ∃ s ∈ Q₀ j, s ∈ Sstar := by
            intro j; obtain ⟨a, ha, hhead⟩ := (hQ₀ j).2.2.2.1
            exact ⟨a, List.mem_of_head? hhead, ha⟩
          have hP₁ : ∀ i, IsABPath G' A Sstar (P₁ i) := fun i =>
            isABPath_truncateToFirst (hP₀ i) (hP₀_mem i)
          have hQ₁ : ∀ j, IsABPath G' Sstar B (Q₁ j) := fun j =>
            isABPath_truncateFromLast (hQ₀ j) (hQ₀_mem j)
          have hP₁disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (P₁ i₁).toFinset (P₁ i₂).toFinset := by
            intro i₁ i₂ hi; refine (hP₀disj i₁ i₂ hi).mono ?_ ?_ <;>
            · intro x hx
              rw [List.mem_toFinset] at hx ⊢
              obtain ⟨l, hl⟩ := (truncateToFirst_spec (P₀ _) Sstar (hP₀_mem _)).2.1
              exact hl ▸ List.mem_append_left l hx
          have hQ₁disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (Q₁ j₁).toFinset (Q₁ j₂).toFinset := by
            intro j₁ j₂ hj; refine (hQ₀disj j₁ j₂ hj).mono ?_ ?_ <;>
            · intro x hx
              rw [List.mem_toFinset] at hx ⊢
              obtain ⟨l, hl⟩ := (truncateFromLast_spec (Q₀ _) Sstar (hQ₀_mem _)).2.1
              exact hl ▸ List.mem_append_right l hx
          have hinter : ∀ i j w, w ∈ P₁ i → w ∈ Q₁ j → w ∈ S' := by
            intro i j w hwP hwQ
            by_contra hwS'
            obtain ⟨l₁, l₂, hlP⟩ := List.append_of_mem hwP
            obtain ⟨m₁, m₂, hmQ⟩ := List.append_of_mem hwQ
            let walk := l₁ ++ w :: m₂
            have hwalk_ne : walk ≠ [] :=
              List.append_ne_nil_of_right_ne_nil l₁ (List.cons_ne_nil _ _)
            have hcP : (l₁ ++ [w]).IsChain G'.Adj := by
              have := (hP₁ i).2.2.1; rw [hlP] at this
              exact isChain_prefix (l₂ := l₂) (by simpa [List.append_assoc] using this)
            have hcQ : (w :: m₂).IsChain G'.Adj := by
              have := (hQ₁ j).2.2.1; rw [hmQ] at this; exact isChain_suffix this
            have hwalk_c : walk.IsChain G'.Adj := isChain_append_singleton_merge hcP hcQ
            have hwalk_head : ∃ a ∈ A, walk.head? = some a := by
              cases l₁ with
              | nil =>
                obtain ⟨a, haA, hahead⟩ := (hP₁ i).2.2.2.1
                rw [hlP] at hahead; exact ⟨a, haA, hahead⟩
              | cons a l₁' =>
                obtain ⟨a', haA, hahead⟩ := (hP₁ i).2.2.2.1
                rw [hlP] at hahead; exact ⟨a', haA, hahead⟩
            have hwalk_last : ∃ b ∈ B, walk.getLast? = some b := by
              obtain ⟨b, hbB, hblast⟩ := (hQ₁ j).2.2.2.2; rw [hmQ] at hblast
              have hlast_eq : (w :: m₂).getLast? = (m₁ ++ w :: m₂).getLast? := by
                rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
              rw [← hlast_eq] at hblast
              exact ⟨b, hbB, by
                cases l₁ with
                | nil => exact hblast
                | cons _ _ =>
                  dsimp only [walk]
                  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w m₂), hblast]⟩
            have hwalk_S' : ∀ x ∈ walk, x ∉ S' := by
              intro x hx hxS'; rw [List.mem_append] at hx
              rcases hx with hxl | hxm
              · have hxP : x ∈ P₁ i := hlP ▸ List.mem_append_left _ hxl
                have hxlast := (truncateToFirst_spec (P₀ i) Sstar (hP₀_mem i)).2.2.2.2
                  x hxP (by simp [Sstar, hxS'])
                have hndP := (hP₁ i).2.1; rw [hlP] at hndP
                have hxw : x ≠ w := by
                  rintro rfl; exact (List.nodup_append.mp hndP).2.2 x hxl x List.mem_cons_self rfl
                have hget : (l₁ ++ w :: l₂).getLast? = some x := hlP ▸ hxlast
                rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hget
                cases l₂ with
                | nil =>
                  simp only [List.getLast?_singleton, Option.some.injEq] at hget
                  exact hxw hget.symm
                | cons z zs =>
                  have hx_in : x ∈ w :: z :: zs := List.mem_of_getLast? hget
                  rcases List.mem_cons.mp hx_in with rfl | hx_in'
                  · exact hxw rfl
                  · exact (List.nodup_append.mp hndP).2.2 x hxl x
                      (List.mem_cons_of_mem _ hx_in') rfl
              · rcases List.mem_cons.mp hxm with rfl | hxm'
                · exact hwS' hxS'
                · have hxQ : x ∈ Q₁ j := hmQ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hxm')
                  have hxhead := (truncateFromLast_spec (Q₀ j) Sstar (hQ₀_mem j)).2.2.2.2
                    x hxQ (by simp [Sstar, hxS'])
                  have hndQ := (hQ₁ j).2.1; rw [hmQ] at hndQ
                  have hget : (m₁ ++ w :: m₂).head? = some x := hmQ ▸ hxhead
                  cases m₁ with
                  | nil =>
                    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hget
                    subst hget; exact (List.nodup_cons.mp hndQ).1 hxm'
                  | cons y ys =>
                    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hget
                    subst hget
                    exact (List.nodup_append.mp hndQ).2.2 _ List.mem_cons_self _
                      (List.mem_cons_of_mem _ hxm') rfl
            obtain ⟨p_bad, hp_bad, hp_avoid⟩ :=
              exists_isABPath_of_walk hwalk_ne hwalk_c hwalk_head hwalk_last hwalk_S'
            obtain ⟨x, hx1, hx2⟩ := hS'sep p_bad hp_bad; exact hp_avoid x hx1 hx2
          let endP : Fin k → V := fun i =>
            Classical.choose (truncateToFirst_spec (P₀ i) Sstar (hP₀_mem i)).2.2.2.1
          let startQ : Fin k → V := fun j =>
            Classical.choose (truncateFromLast_spec (Q₀ j) Sstar (hQ₀_mem j)).2.2.2.1
          have hendP : ∀ i, endP i ∈ Sstar ∧ (P₁ i).getLast? = some (endP i) := fun i =>
            Classical.choose_spec (truncateToFirst_spec (P₀ i) Sstar (hP₀_mem i)).2.2.2.1
          have hstartQ : ∀ j, startQ j ∈ Sstar ∧ (Q₁ j).head? = some (startQ j) := fun j =>
            Classical.choose_spec (truncateFromLast_spec (Q₀ j) Sstar (hQ₀_mem j)).2.2.2.1
          have hendP_inj : Function.Injective endP := by
            intro i₁ i₂ heq
            by_contra hne
            have hmem₁ : endP i₁ ∈ P₁ i₁ := List.mem_of_getLast? (hendP i₁).2
            have hmem₂ : endP i₂ ∈ P₁ i₂ := List.mem_of_getLast? (hendP i₂).2; rw [← heq] at hmem₂
            exact Finset.disjoint_left.mp (hP₁disj i₁ i₂ hne)
              (List.mem_toFinset.mpr hmem₁) (List.mem_toFinset.mpr hmem₂)
          have hstartQ_inj : Function.Injective startQ := by
            intro j₁ j₂ heq
            by_contra hne
            have hmem₁ : startQ j₁ ∈ Q₁ j₁ := List.mem_of_head? (hstartQ j₁).2
            have hmem₂ : startQ j₂ ∈ Q₁ j₂ := List.mem_of_head? (hstartQ j₂).2
            rw [← heq] at hmem₂
            exact Finset.disjoint_left.mp (hQ₁disj j₁ j₂ hne)
              (List.mem_toFinset.mpr hmem₁) (List.mem_toFinset.mpr hmem₂)
          let EP := Finset.univ.image endP
          let EQ := Finset.univ.image startQ
          have hEP_card : EP.card = k := by
            rw [Finset.card_image_of_injective _ hendP_inj, Finset.card_fin]
          have hEQ_card : EQ.card = k := by
            rw [Finset.card_image_of_injective _ hstartQ_inj, Finset.card_fin]
          have hEP_sub : EP ⊆ Sstar := by
            intro x hx; rw [Finset.mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx; exact (hendP i).1
          have hEQ_sub : EQ ⊆ Sstar := by
            intro x hx; rw [Finset.mem_image] at hx; obtain ⟨j, _, rfl⟩ := hx; exact (hstartQ j).1
          have hinter_sub : EP ∩ EQ ⊆ S' := by
            intro x hx; rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hx
            obtain ⟨⟨i, _, rfl⟩, ⟨j, _, hj⟩⟩ := hx
            exact hinter i j (endP i) (List.mem_of_getLast? (hendP i).2)
              (hj ▸ List.mem_of_head? (hstartQ j).2)
          have hcard_eq : (EP ∪ EQ).card = Sstar.card ∧ (EP ∩ EQ).card = S'.card := by
            have h1 : (EP ∪ EQ).card ≤ Sstar.card := Finset.card_le_card (Finset.union_subset
                hEP_sub hEQ_sub)
            have h2 : (EP ∩ EQ).card ≤ S'.card := Finset.card_le_card hinter_sub
            have h3 := Finset.card_union_add_card_inter EP EQ; omega
          have hS'_sub_inter : S' ⊆ EP ∩ EQ :=
            Finset.eq_of_subset_of_card_le hinter_sub (by omega) |>.symm.subset
          have hunion_eq : EP ∪ EQ = Sstar :=
            Finset.eq_of_subset_of_card_le (Finset.union_subset hEP_sub hEQ_sub) (by omega)
          have hmatch : ∀ i : Fin k,
              (∃ j : Fin k, startQ j = endP i) ∨
              (∃ j : Fin k, G.Adj (endP i) (startQ j) ∧ startQ j ∉ EP) := by
            intro i
            by_cases hi : endP i ∈ S'
            · have hi_inter := hS'_sub_inter hi
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hi_inter).2
              exact Or.inl ⟨j, hj⟩
            · have hi_uv : endP i = u ∨ endP i = v := by
                have := (hendP i).1
                simpa [Sstar, hi] using this
              let other := if endP i = u then v else u
              have hother_mem : other ∈ Sstar := by
                rcases hi_uv with h | h <;> simp [other, h, Sstar]
              have hother_not_EP : other ∉ EP := by
                intro hmem
                have hS'_sub_EP : S' ⊆ EP := hS'_sub_inter.trans Finset.inter_subset_left
                have hdiff : insert (endP i) (insert other S') ⊆ EP := by
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
                  · rcases Finset.mem_insert.mp hx' with rfl | hx''
                    · exact hmem
                    · exact hS'_sub_EP hx''
                have hother_ne_end : other ≠ endP i := by
                  rcases hi_uv with h | h <;> simp [other, h, huv_ne, huv_ne.symm]
                have hother_not_S' : other ∉ S' := by
                  rcases hi_uv with h | h <;> simp [other, h, hu_not, hv_not, huv_ne.symm]
                have hcard_ins : (insert (endP i) (insert other S')).card = k + 1 := by
                  rw [Finset.card_insert_of_notMem (by simp [hother_ne_end.symm, hi]),
                    Finset.card_insert_of_notMem hother_not_S', hS'card]
                have := Finset.card_le_card hdiff; omega
              have hother_EQ : other ∈ EQ := by
                rw [← hunion_eq, Finset.mem_union] at hother_mem
                exact hother_mem.resolve_left hother_not_EP
              rw [Finset.mem_image] at hother_EQ; obtain ⟨j, _, hj⟩ := hother_EQ
              refine Or.inr ⟨j, ?_, hj ▸ hother_not_EP⟩
              rcases hi_uv with h | h
              · simpa [other, h, hj] using huv_adj
              · simpa [other, h, hj, huv_ne.symm] using huv_adj.symm
          let matchIdx : Fin k → Fin k := fun i =>
            if h : ∃ j : Fin k, startQ j = endP i then Classical.choose h
            else Classical.choose (hmatch i |>.resolve_left h)
          let R : Fin k → List V := fun i =>
            if _ : ∃ j : Fin k, startQ j = endP i then P₁ i ++ (Q₁ (matchIdx i)).tail
            else P₁ i ++ Q₁ (matchIdx i)
          have hmatch_inj : Function.Injective matchIdx := by
            intro i₁ i₂ heq
            by_contra hne
            have h1 : startQ (matchIdx i₁) = endP i₁ ∨
                (G.Adj (endP i₁) (startQ (matchIdx i₁)) ∧ startQ (matchIdx i₁) ∉ EP) := by
              by_cases h : ∃ j : Fin k, startQ j = endP i₁
              · simp only [matchIdx, dite_eq_left h]
                exact Or.inl (Classical.choose_spec h)
              · simp only [matchIdx, dite_eq_right h]
                exact Or.inr (Classical.choose_spec (hmatch i₁ |>.resolve_left h))
            have h2 : startQ (matchIdx i₂) = endP i₂ ∨
                (G.Adj (endP i₂) (startQ (matchIdx i₂)) ∧ startQ (matchIdx i₂) ∉ EP) := by
              by_cases h : ∃ j : Fin k, startQ j = endP i₂
              · simp only [matchIdx, dite_eq_left h]
                exact Or.inl (Classical.choose_spec h)
              · simp only [matchIdx, dite_eq_right h]
                exact Or.inr (Classical.choose_spec (hmatch i₂ |>.resolve_left h))
            have hnot_ep_uv : ∀ i, startQ (matchIdx i) ∉ EP → endP i = u ∨ endP i = v := by
              intro i hnot_ep
              have hnotS' : endP i ∉ S' := by
                intro hs
                obtain ⟨j, hj⟩ := (hS'_sub_inter hs |> Finset.mem_inter.mp).2 |> Finset.mem_image.mp
                have hex : ∃ j, startQ j = endP i := ⟨j, hj.2⟩
                have hsq : startQ (matchIdx i) = endP i := by
                  simp only [matchIdx, dite_eq_left hex]; exact Classical.choose_spec hex
                exact hnot_ep (hsq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
              simpa [Sstar, hnotS'] using (hendP i).1
            rw [← heq] at h2
            rcases h1 with h1 | ⟨hadj1, hnot1⟩ <;> rcases h2 with h2 | ⟨hadj2, hnot2⟩
            · exact hne (hendP_inj (h1.symm.trans h2))
            · exact hnot2 (h1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i₁))
            · exact hnot1 (h2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i₂))
            · have hstart_uv : startQ (matchIdx i₁) = u ∨ startQ (matchIdx i₁) = v := by
                have := (hstartQ (matchIdx i₁)).1
                have hnotS' : startQ (matchIdx i₁) ∉ S' := fun hs =>
                  hnot1 (hS'_sub_inter.trans Finset.inter_subset_left hs)
                simpa [Sstar, hnotS'] using this
              have hend1_uv : endP i₁ = u ∨ endP i₁ = v := hnot_ep_uv i₁ hnot1
              have hend2_uv : endP i₂ = u ∨ endP i₂ = v := hnot_ep_uv i₂ (heq ▸ hnot2)
              rcases hstart_uv with hs | hs
              · have h1eq : endP i₁ = v := by
                  rcases hend1_uv with h | h
                  · exact absurd (hs ▸ h ▸ hadj1) (G.loopless.irrefl _)
                  · exact h
                have h2eq : endP i₂ = v := by
                  rcases hend2_uv with h | h
                  · exact absurd (hs ▸ h ▸ hadj2) (G.loopless.irrefl _)
                  · exact h
                exact hne (hendP_inj (h1eq.trans h2eq.symm))
              · have h1eq : endP i₁ = u := by
                  rcases hend1_uv with h | h
                  · exact h
                  · exact absurd (hs ▸ h ▸ hadj1) (G.loopless.irrefl _)
                have h2eq : endP i₂ = u := by
                  rcases hend2_uv with h | h
                  · exact h
                  · exact absurd (hs ▸ h ▸ hadj2) (G.loopless.irrefl _)
                exact hne (hendP_inj (h1eq.trans h2eq.symm))
          have hR_spec : ∀ i, IsABPath G A B (R i) ∧
              (R i).toFinset = (P₁ i).toFinset ∪ (Q₁ (matchIdx i)).toFinset := by
            intro i
            by_cases h : ∃ j : Fin k, startQ j = endP i
            · simp only [R, dite_eq_left h]
              have hspec : startQ (matchIdx i) = endP i := by
                simp only [matchIdx, dite_eq_left h]; exact Classical.choose_spec h
              refine isABPath_append_tail (isABPath_mono hG'_le (hP₁ i))
                (isABPath_mono hG'_le (hQ₁ (matchIdx i))) (hendP i).2
                (hspec ▸ (hstartQ (matchIdx i)).2) ?_
              intro x hxP hxQ; have hxS' := hinter i (matchIdx i) x hxP hxQ
              have hxlast := (truncateToFirst_spec (P₀ i) Sstar (hP₀_mem i)).2.2.2.2
                x hxP (by simp [Sstar, hxS'])
              rw [(hendP i).2, Option.some.injEq] at hxlast; exact hxlast.symm
            · simp only [R, dite_eq_right h]
              have hspec : G.Adj (endP i) (startQ (matchIdx i)) ∧ startQ (matchIdx i) ∉ EP := by
                simp only [matchIdx, dite_eq_right h]
                exact Classical.choose_spec (hmatch i |>.resolve_left h)
              refine isABPath_append_edge (isABPath_mono hG'_le (hP₁ i))
                (isABPath_mono hG'_le (hQ₁ (matchIdx i))) (hendP i).2
                (hstartQ (matchIdx i)).2 hspec.1 ?_
              rw [Finset.disjoint_left]; intro x hxP hxQ
              rw [List.mem_toFinset] at hxP hxQ; have hxS' := hinter i (matchIdx i) x hxP hxQ
              have hxhead := (truncateFromLast_spec (Q₀ (matchIdx i)) Sstar
                (hQ₀_mem (matchIdx i))).2.2.2.2 x hxQ (by simp [Sstar, hxS'])
              rw [(hstartQ (matchIdx i)).2, Option.some.injEq] at hxhead
              have hxlast := (truncateToFirst_spec (P₀ i) Sstar (hP₀_mem i)).2.2.2.2
                x hxP (by simp [Sstar, hxS'])
              rw [(hendP i).2, Option.some.injEq] at hxlast
              exact h (⟨matchIdx i, hxhead.trans hxlast.symm⟩)
          refine ⟨R, fun i => (hR_spec i).1, fun i₁ i₂ hne => ?_⟩
          rw [(hR_spec i₁).2, (hR_spec i₂).2]
          refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ?_,
            Finset.disjoint_union_right.mpr ?_⟩
          · refine ⟨hP₁disj i₁ i₂ hne, ?_⟩
            rw [Finset.disjoint_left]; intro x hxP hxQ
            rw [List.mem_toFinset] at hxP hxQ; have hxS' := hinter i₁ (matchIdx i₂) x hxP hxQ
            have hxlast := (truncateToFirst_spec (P₀ i₁) Sstar (hP₀_mem i₁)).2.2.2.2
              x hxP (by simp [Sstar, hxS'])
            have hxhead := (truncateFromLast_spec (Q₀ (matchIdx i₂)) Sstar
              (hQ₀_mem (matchIdx i₂))).2.2.2.2 x hxQ (by simp [Sstar, hxS'])
            rw [(hendP i₁).2, Option.some.injEq] at hxlast
            rw [(hstartQ (matchIdx i₂)).2, Option.some.injEq] at hxhead
            have h1 : startQ (matchIdx i₂) = endP i₁ := hxhead.trans hxlast.symm
            have hi₁_mem : ∃ j, startQ j = endP i₁ := ⟨matchIdx i₂, h1⟩
            have h1' : startQ (matchIdx i₁) = endP i₁ := by
              simp only [matchIdx, dite_eq_left hi₁_mem]; exact Classical.choose_spec hi₁_mem
            exact hne (hmatch_inj (hstartQ_inj (h1'.trans h1.symm)))
          · refine ⟨?_, hQ₁disj (matchIdx i₁) (matchIdx i₂) (fun heq => hne (hmatch_inj heq))⟩
            rw [Finset.disjoint_left]; intro x hxQ hxP
            rw [List.mem_toFinset] at hxP hxQ; have hxS' := hinter i₂ (matchIdx i₁) x hxP hxQ
            have hxlast := (truncateToFirst_spec (P₀ i₂) Sstar (hP₀_mem i₂)).2.2.2.2
              x hxP (by simp [Sstar, hxS'])
            have hxhead := (truncateFromLast_spec (Q₀ (matchIdx i₁)) Sstar
              (hQ₀_mem (matchIdx i₁))).2.2.2.2 x hxQ (by simp [Sstar, hxS'])
            rw [(hendP i₂).2, Option.some.injEq] at hxlast
            rw [(hstartQ (matchIdx i₁)).2, Option.some.injEq] at hxhead
            have h2 : startQ (matchIdx i₁) = endP i₂ := hxhead.trans hxlast.symm
            have hi₂_mem : ∃ j, startQ j = endP i₂ := ⟨matchIdx i₁, h2⟩
            have h2' : startQ (matchIdx i₂) = endP i₂ := by
              simp only [matchIdx, dite_eq_left hi₂_mem]; exact Classical.choose_spec hi₂_mem
            exact hne (hmatch_inj (hstartQ_inj (h2.trans h2'.symm)))
/-- Göring's Vertex-Menger's Theorem: if every `A`–`B` vertex separator in `G` has size at
least `k`, then there exist `k` pairwise vertex-disjoint `A`–`B` paths in `G`. -/
theorem menger {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) (k : ℕ)
    (hsep : ∀ S : Finset V, IsABSep G A B S → k ≤ S.card) :
    ∃ P : Fin k → List V,
      (∀ i, IsABPath G A B (P i)) ∧
      (∀ i j, i ≠ j → Disjoint (P i).toFinset (P j).toFinset) := by
  classical
  exact menger_aux G.edgeFinset.card G le_rfl A B k hsep
def IsCycleMap {V : Type*} (G : SimpleGraph V) (L : ℕ) (c : Fin L → V) : Prop :=
  Function.Injective c ∧
    ∀ i : Fin L, G.Adj (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (Fin.pos i)⟩)
private lemma isCycleMap_of_list {V : Type*} {G : SimpleGraph V} {p : List V}
    (hnd : p.Nodup) (hc : p.IsChain G.Adj) (hne : p ≠ [])
    (hwrap : ∀ x y, p.getLast? = some x → p.head? = some y → G.Adj x y) :
    IsCycleMap G p.length (fun i => p[i.val]) := by
  refine ⟨fun i j heq => Fin.ext (hnd.getElem_inj_iff.mp heq), fun i => ?_⟩
  by_cases hlast : i.val + 1 < p.length
  · have hmod : (i.val + 1) % p.length = i.val + 1 := Nat.mod_eq_of_lt hlast
    simp only [hmod]; exact List.isChain_iff_getElem.mp hc i.val hlast
  · have hi : i.val + 1 = p.length := by omega
    have hmod : (i.val + 1) % p.length = 0 := by rw [hi, Nat.mod_self]
    simp only [hmod]; apply hwrap
    · rw [List.getLast?_eq_getElem?]
      simp [show i.val = p.length - 1 by omega]
    · rw [List.head?_eq_getElem?]
      simp [List.length_pos_of_ne_nil hne]
private lemma exists_cycle_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (h2conn : ∀ S A B : Finset V, Disjoint S A → Disjoint S B → Disjoint A B →
      S ∪ A ∪ B = Finset.univ → A.Nonempty → B.Nonempty →
      (∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y) → 2 ≤ S.card) :
    ∃ (L : ℕ) (c : Fin L → V), 3 ≤ L ∧ IsCycleMap G L c := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hcomplete : ∀ x y : V, x ≠ y → G.Adj x y
  · let e := (Fintype.equivFin V).symm
    refine ⟨Fintype.card V, e, hV, e.injective, fun i => hcomplete _ _ (e.injective.ne ?_)⟩
    intro heq; have h1 := Fin.ext_iff.mp heq
    simp only at h1
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.isLt) with h | h
    · rw [← Nat.succ_eq_add_one, h, Nat.mod_self] at h1
      omega
    · rw [Nat.mod_eq_of_lt h] at h1
      omega
  · have hdeg : ∀ v : V, 2 ≤ (G.neighborFinset v).card := by
      intro v
      by_contra hlt
      have hcard : (G.neighborFinset v).card ≤ 1 := by omega
      let S := G.neighborFinset v
      let A : Finset V := {v}
      let B : Finset V := Finset.univ \ insert v S
      have hdisjSA : Disjoint S A := by
        rw [Finset.disjoint_singleton_right]; simp [S, G.notMem_neighborFinset_self]
      have hdisjSB : Disjoint S B :=
        Finset.disjoint_left.mpr (by intro x hx hB; simp [B] at hB; exact hB.2 hx)
      have hdisjAB : Disjoint A B := by rw [Finset.disjoint_singleton_left]; simp [B]
      have hunion : S ∪ A ∪ B = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_insert, true_and, S, A, B]
        tauto
      have hBne : B.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hB
        have hsub : Finset.univ ⊆ insert v S := by
          intro x _
          by_contra hx
          have : x ∈ B := by simp [B, hx]
          rw [hB] at this
          simp at this
        have h1 := Finset.card_le_card hsub; have h2 := Finset.card_insert_le v S
        rw [Finset.card_univ] at h1; dsimp only [S] at h1 h2; omega
      have hno : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y := by
        intro x hx y hy hadj; rw [Finset.mem_singleton] at hx; subst hx
        simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or] at hy
        exact hy.2 ((G.mem_neighborFinset x _).mpr hadj)
      have h2 := h2conn S A B hdisjSA hdisjSB hdisjAB hunion ⟨v, Finset.mem_singleton_self v⟩ hBne
          hno
      dsimp only [S] at h2; omega
    let lenSet : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
      (fun n => ∃ p : List V, p.length = n ∧ p ≠ [] ∧ p.Nodup ∧ p.IsChain G.Adj)
    have hlen_ne : lenSet.Nonempty := by
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        [Classical.arbitrary V], rfl, List.cons_ne_nil _ _, List.nodup_singleton _,
        List.isChain_singleton _⟩⟩
    let maxLen := lenSet.max' hlen_ne
    have hmax_mem := Finset.max'_mem lenSet hlen_ne; rw [Finset.mem_filter] at hmax_mem
    obtain ⟨p, hplen, hpne, hpnd, hpc⟩ := hmax_mem.2
    cases p with
    | nil => contradiction
    | cons u t =>
      have hu_nbrs : ∀ w ∈ G.neighborFinset u, w ∈ u :: t := by
        intro w hw
        by_contra hw_not
        have hadj : G.Adj w u := ((G.mem_neighborFinset u _).mp hw).symm
        have hlen_lt : (w :: u :: t).length ≤ Fintype.card V :=
          (List.nodup_cons.mpr ⟨hw_not, hpnd⟩).length_le_card
        have hmem_len : (w :: u :: t).length ∈ lenSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), w :: u :: t, rfl,
            List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hw_not, hpnd⟩,
            List.isChain_cons_cons.mpr ⟨hadj, hpc⟩⟩
        have hle := Finset.le_max' lenSet _ hmem_len; simp only [List.length_cons] at hle hplen
        change _ ≤ maxLen at hle; rw [hplen] at hle; omega
      have hu_nbrs_t : ∀ w ∈ G.neighborFinset u, w ∈ t := by
        intro w hw
        rcases List.mem_cons.mp (hu_nbrs w hw) with rfl | ht
        · exact absurd hw (G.notMem_neighborFinset_self w)
        · exact ht
      have hcard_t : 2 ≤ t.length := by
        have hsub : G.neighborFinset u ⊆ t.toFinset :=
          fun w hw => List.mem_toFinset.mpr (hu_nbrs_t w hw)
        have h1 := Finset.card_le_card hsub; have h2 := List.toFinset_card_le t
        have h3 := hdeg u; omega
      cases t with
      | nil => simp at hcard_t
      | cons b t' =>
        have hne_b : ∃ w ∈ G.neighborFinset u, w ≠ b := by
          by_contra hnone
          push Not at hnone
          have hsub : G.neighborFinset u ⊆ {b} :=
            fun w hw => Finset.mem_singleton.mpr (hnone w hw)
          have h1 := Finset.card_le_card hsub; simp only [Finset.card_singleton] at h1
          have h2 := hdeg u; omega
        obtain ⟨w, hw_nbr, hw_ne_b⟩ := hne_b
        have hw_t' : w ∈ t' := by
          rcases List.mem_cons.mp (hu_nbrs_t w hw_nbr) with rfl | h
          · exact absurd rfl hw_ne_b
          · exact h
        let cyc := u :: b :: truncateToFirst t' {w}
        have hspec := truncateToFirst_spec t' {w} ⟨w, hw_t', Finset.mem_singleton_self w⟩
        have hcyc_ne : cyc ≠ [] := List.cons_ne_nil _ _
        have hcyc_nd : cyc.Nodup := by
          obtain ⟨l, hl⟩ := hspec.2.1; have hnd' := hpnd
          rw [hl] at hnd'; change (cyc ++ l).Nodup at hnd'; exact hnd'.of_append_left
        have hcyc_c : cyc.IsChain G.Adj := by
          obtain ⟨l, hl⟩ := hspec.2.1; have hc' := hpc
          rw [hl] at hc'; change (cyc ++ l).IsChain G.Adj at hc'; exact isChain_prefix hc'
        have hcyc_len : 3 ≤ cyc.length := by
          simp only [cyc, List.length_cons]; have := List.length_pos_of_ne_nil hspec.1; omega
        refine ⟨cyc.length, fun i => cyc[i.val], hcyc_len,
          isCycleMap_of_list hcyc_nd hcyc_c hcyc_ne ?_⟩
        intro x y hx hy; obtain ⟨w', hw'mem, hw'last⟩ := hspec.2.2.2.1
        rw [Finset.mem_singleton] at hw'mem; have hw_eq : w' = w := hw'mem; subst hw_eq
        have hlast_cyc : cyc.getLast? = some w' := by
          simp only [cyc, List.getLast?_cons]; rw [hw'last]; rfl
        rw [hlast_cyc, Option.some.injEq] at hx
        simp only [cyc, List.head?_cons, Option.some.injEq] at hy; subst hx hy
        exact ((G.mem_neighborFinset u _).mp hw_nbr).symm
private def forwardArc {V : Type*} {L : ℕ} (c : Fin L → V) (start : Fin L) (len : ℕ) :
    List V :=
  (List.range len).map (fun k => c ⟨(start.val + k) % L, Nat.mod_lt _ (Fin.pos start)⟩)
private lemma forwardArc_length {V : Type*} {L : ℕ} (c : Fin L → V) (start : Fin L) (len : ℕ) :
    (forwardArc c start len).length = len := by
  simp [forwardArc]
private lemma forwardArc_nodup {V : Type*} {L : ℕ} {c : Fin L → V} (hc : Function.Injective c)
    (start : Fin L) {len : ℕ} (hlen : len ≤ L) : (forwardArc c start len).Nodup := by
  rw [forwardArc, List.nodup_map_iff_inj_on (List.nodup_range)]; intro k₁ hk₁ k₂ hk₂ heq
  rw [List.mem_range] at hk₁ hk₂; have h1 := Fin.ext_iff.mp (hc heq)
  simp only at h1
  have hmod : ∀ k < L, ((start.val + k) % L + L - start.val) % L = k := by
    intro k hk
    rcases lt_or_ge (start.val + k) L with h | h
    · rw [Nat.mod_eq_of_lt h, show start.val + k + L - start.val = k + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have hlt : start.val + k - L < L := by omega
      rw [show start.val + k = (start.val + k - L) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt]
      have hsub : start.val + k - L + L - start.val = k := by omega
      rw [hsub, Nat.mod_eq_of_lt hk]
  have hk₁L : k₁ < L := lt_of_lt_of_le hk₁ hlen; have hk₂L : k₂ < L := lt_of_lt_of_le hk₂ hlen
  have := congrArg (fun x => (x + L - start.val) % L) h1
  simpa [hmod k₁ hk₁L, hmod k₂ hk₂L] using this
private lemma forwardArc_isChain {V : Type*} {G : SimpleGraph V} {L : ℕ} {c : Fin L → V}
    (hc : IsCycleMap G L c) (start : Fin L) (len : ℕ) :
    (forwardArc c start len).IsChain G.Adj := by
  rw [List.isChain_iff_getElem]; intro i hi
  rw [forwardArc_length] at hi; simp only [forwardArc, List.getElem_map, List.getElem_range]
  have hmod : ((start.val + i) % L + 1) % L = (start.val + (i + 1)) % L := by simp [Nat.add_assoc]
  have hadj := hc.2 ⟨(start.val + i) % L, Nat.mod_lt _ (Fin.pos start)⟩
  simpa [hmod] using hadj
private lemma forwardArc_head? {V : Type*} {L : ℕ} (c : Fin L → V) (start : Fin L) {len : ℕ}
    (hlen : 0 < len) : (forwardArc c start len).head? = some (c start) := by
  cases len with
  | zero => omega
  | succ n =>
    simp [forwardArc, List.range_succ_eq_map, Nat.mod_eq_of_lt start.isLt]
private lemma forwardArc_getLast? {V : Type*} {L : ℕ} (c : Fin L → V) (start : Fin L) {len : ℕ}
    (hlen : 0 < len) :
    (forwardArc c start len).getLast? =
      some (c ⟨(start.val + (len - 1)) % L, Nat.mod_lt _ (Fin.pos start)⟩) := by
  rw [List.getLast?_eq_getElem?]; simp [hlen, forwardArc]
private lemma forwardArc_mem_image {V : Type*} [DecidableEq V] {L : ℕ} (c : Fin L → V)
    (start : Fin L) (len : ℕ) {x : V} (hx : x ∈ forwardArc c start len) :
    x ∈ Finset.univ.image c := by
  simp only [forwardArc, List.mem_map, List.mem_range] at hx; obtain ⟨k, _, rfl⟩ := hx
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
private lemma isChain_reverse_simpleGraph {V : Type*} {G : SimpleGraph V} {p : List V}
    (hp : p.IsChain G.Adj) : p.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]; exact hp.imp (fun _ _ h => h.symm)
private lemma list_eq_dropLast_append_of_getLast? {α : Type*} {l : List α} {x : α}
    (h : l.getLast? = some x) : l = l.dropLast ++ [x] := by
  have hne : l ≠ [] := fun h0 => by simp [h0] at h
  have h1 := List.dropLast_append_getLast hne
  have h2 : l.getLast hne = x := by
    rw [← Option.some.injEq, ← List.getLast?_eq_some_getLast hne, h]
  rw [h2] at h1; exact h1.symm
private lemma isChain_map_of_imp {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → β} (hf : ∀ a b, R a b → S (f a) (f b)) {l : List α} (hl : l.IsChain R) :
    (l.map f).IsChain S := by
  rw [List.isChain_iff_getElem] at hl ⊢; intro i hi
  simp only [List.length_map] at hi; simp only [List.getElem_map]; exact hf _ _ (hl i hi)
/-- Chvátal–Erdős Vertex-Cut Criterion: if `|V| ≥ 3` and every vertex cut `(S, A, B)` and
independent set `I` satisfies `|I| ≤ |S|`, then `G` has a Hamiltonian cycle. -/
theorem chvatal_erdos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hcut : ∀ S A B : Finset V, Disjoint S A → Disjoint S B → Disjoint A B →
      S ∪ A ∪ B = Finset.univ → A.Nonempty → B.Nonempty →
      (∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y) →
      ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) → I.card ≤ S.card) :
    ∃ c : Fin (Fintype.card V) ≃ V,
      ∀ i : Fin (Fintype.card V),
        G.Adj (c i) (c ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩) := by
  classical
  have h2conn : ∀ S A B : Finset V, Disjoint S A → Disjoint S B → Disjoint A B →
      S ∪ A ∪ B = Finset.univ → A.Nonempty → B.Nonempty →
      (∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y) → 2 ≤ S.card := by
    intro S A B hSA hSB hAB hunion hAne hBne hno
    by_cases hcomplete : ∀ x y : V, x ≠ y → G.Adj x y
    · obtain ⟨a, ha⟩ := hAne
      obtain ⟨b, hb⟩ := hBne; have hab : a ≠ b := fun h => Finset.disjoint_left.mp hAB ha (h ▸ hb)
      exact absurd (hcomplete a b hab) (hno a ha b hb)
    · push Not at hcomplete
      obtain ⟨x, y, hxy, hnadj⟩ := hcomplete
      have hI : ∀ a ∈ ({x, y} : Finset V), ∀ b ∈ ({x, y} : Finset V), ¬G.Adj a b := by
        intro a ha b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact G.loopless.irrefl _
        · exact hnadj
        · exact fun h => hnadj h.symm
        · exact G.loopless.irrefl _
      have hle := hcut S A B hSA hSB hAB hunion hAne hBne hno {x, y} hI
      rwa [Finset.card_pair hxy] at hle
  let cycLenSet : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun L => ∃ c : Fin L → V, 3 ≤ L ∧ IsCycleMap G L c)
  have hcyc_ne : cycLenSet.Nonempty := by
    obtain ⟨L, c, hL3, hc⟩ := exists_cycle_ge_three G hV h2conn
    have hLle : L ≤ Fintype.card V := by simpa using Fintype.card_le_of_injective c hc.1
    exact ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), c, hL3, hc⟩⟩
  have hL_ex : ∃ L : ℕ, L ∈ cycLenSet ∧ ∀ L' ∈ cycLenSet, L' ≤ L :=
    ⟨cycLenSet.max' hcyc_ne, Finset.max'_mem cycLenSet hcyc_ne,
      fun L' hL' => Finset.le_max' cycLenSet L' hL'⟩
  obtain ⟨L, hLmem, hLmax_mem⟩ := hL_ex; rw [Finset.mem_filter] at hLmem
  obtain ⟨c, hL3, hc⟩ := hLmem.2; have hLpos : 0 < L := Nat.lt_of_lt_of_le (by omega) hL3
  have hLmax : ∀ L' (c' : Fin L' → V), 3 ≤ L' → IsCycleMap G L' c' → L' ≤ L := by
    intro L' c' hL'3 hc'
    have hL'le : L' ≤ Fintype.card V := by simpa using Fintype.card_le_of_injective c' hc'.1
    exact hLmax_mem L'
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), c', hL'3, hc'⟩)
  have hL_le : L ≤ Fintype.card V := Nat.le_of_lt_succ (Finset.mem_range.mp hLmem.1)
  by_cases hLfull : L = Fintype.card V
  · let c' : Fin (Fintype.card V) → V := fun i => c (Fin.cast hLfull.symm i)
    have hc'_inj : Function.Injective c' := hc.1.comp (Fin.cast_injective _)
    refine ⟨Equiv.ofBijective c' ((Fintype.bijective_iff_injective_and_card c').mpr
      ⟨hc'_inj, by simp⟩), fun i => ?_⟩
    have hstep := hc.2 (Fin.cast hLfull.symm i)
    have hcast : (⟨((Fin.cast hLfull.symm i).val + 1) % L,
        Nat.mod_lt _ hLpos⟩ : Fin L) =
        Fin.cast hLfull.symm ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩ := by
      ext; simp [hLfull]
    rwa [hcast] at hstep
  · have hL_lt : L < Fintype.card V := lt_of_le_of_ne hL_le hLfull
    let Cset := Finset.univ.image c
    have hCset_card : Cset.card = L := by
      rw [Finset.card_image_of_injective _ hc.1, Finset.card_fin]
    have hv_ex : ∃ v : V, v ∉ Cset := by
      by_contra hnone
      push Not at hnone
      have : Finset.univ ⊆ Cset := fun x _ => hnone x; have := Finset.card_le_card this
      rw [Finset.card_univ, hCset_card] at this; omega
    obtain ⟨v, hv⟩ := hv_ex
    let V' := {x : V // x ≠ v}
    let G' : SimpleGraph V' := G.induce {x : V | x ≠ v}
    let A₀ : Finset V' := Finset.univ.filter (fun x => G.Adj v x.1)
    let B₀ : Finset V' := Finset.univ.filter (fun x => x.1 ∈ Cset)
    let sepCards : Finset ℕ := (Finset.range (Fintype.card V' + 1)).filter
      (fun m => ∃ S : Finset V', IsABSep G' A₀ B₀ S ∧ S.card = m)
    have hsep_ne : sepCards.Nonempty := by
      refine ⟨B₀.card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_univ _)), B₀, fun p hp => ?_, rfl⟩⟩
      obtain ⟨b, hb, hlast⟩ := hp.2.2.2.2; exact ⟨b, List.mem_of_getLast? hlast, hb⟩
    let m := sepCards.min' hsep_ne
    have hmin_mem := Finset.min'_mem sepCards hsep_ne; rw [Finset.mem_filter] at hmin_mem
    obtain ⟨Smin, hSmin_sep, hSmin_card⟩ := hmin_mem.2
    have hsep_ge : ∀ T : Finset V', IsABSep G' A₀ B₀ T → m ≤ T.card := by
      intro T hT
      exact Finset.min'_le sepCards T.card
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.card_le_univ _)), T, hT, rfl⟩)
    obtain ⟨P₀, hP₀, hP₀disj⟩ := menger G' A₀ B₀ m hsep_ge
    let P₁ : Fin m → List V' := fun i => truncateToFirst (P₀ i) B₀
    have hP₀_mem : ∀ i, ∃ s ∈ P₀ i, s ∈ B₀ := by
      intro i; obtain ⟨b, hb, hlast⟩ := (hP₀ i).2.2.2.2; exact ⟨b, List.mem_of_getLast? hlast, hb⟩
    have hP₁ : ∀ i, IsABPath G' A₀ B₀ (P₁ i) := fun i =>
      isABPath_truncateToFirst (hP₀ i) (hP₀_mem i)
    have hP₁disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (P₁ i₁).toFinset (P₁ i₂).toFinset := by
      intro i₁ i₂ hi; refine (hP₀disj i₁ i₂ hi).mono ?_ ?_ <;>
      · intro x hx
        rw [List.mem_toFinset] at hx ⊢
        obtain ⟨l, hl⟩ := (truncateToFirst_spec (P₀ _) B₀ (hP₀_mem _)).2.1
        exact hl ▸ List.mem_append_left l hx
    have hP₁_uniqB : ∀ i (x : V'), x ∈ P₁ i → x ∈ B₀ → (P₁ i).getLast? = some x := fun i =>
      (truncateToFirst_spec (P₀ i) B₀ (hP₀_mem i)).2.2.2.2
    let endV' : Fin m → V' := fun i =>
      Classical.choose (truncateToFirst_spec (P₀ i) B₀ (hP₀_mem i)).2.2.2.1
    have hendV' : ∀ i, endV' i ∈ B₀ ∧ (P₁ i).getLast? = some (endV' i) := fun i =>
      Classical.choose_spec (truncateToFirst_spec (P₀ i) B₀ (hP₀_mem i)).2.2.2.1
    have hendV'_inj : Function.Injective endV' := by
      intro i₁ i₂ heq
      by_contra hne
      have h1 : endV' i₁ ∈ P₁ i₁ := List.mem_of_getLast? (hendV' i₁).2
      have h2 : endV' i₂ ∈ P₁ i₂ := List.mem_of_getLast? (hendV' i₂).2; rw [← heq] at h2
      exact Finset.disjoint_left.mp (hP₁disj i₁ i₂ hne)
        (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr h2)
    let idx : Fin m → Fin L := fun i =>
      Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp (hendV' i).1).2)
    have hidx : ∀ i, c (idx i) = (endV' i).1 := fun i =>
      (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp (hendV' i).1).2)).2
    have hidx_inj : Function.Injective idx := by
      intro i₁ i₂ heq; apply hendV'_inj; ext; rw [← hidx i₁, ← hidx i₂, heq]
    let succFin : Fin L → Fin L := fun j => ⟨(j.val + 1) % L, Nat.mod_lt _ (Fin.pos j)⟩
    have hsucc_inj : Function.Injective succFin := by
      intro j₁ j₂ heq; have h1 := Fin.ext_iff.mp heq; simp only [succFin] at h1; ext
      have := Nat.add_mod_right (j₁.val + 1) (L - 1)
      have hmod_inv : ∀ j : Fin L, ((j.val + 1) % L + (L - 1)) % L = j.val := by
        intro j
        rw [Nat.mod_add_mod, show j.val + 1 + (L - 1) = j.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      have := congrArg (fun x => (x + (L - 1)) % L) h1
      simpa [hmod_inv j₁, hmod_inv j₂] using this
    let xPlus : Fin m → V := fun i => c (succFin (idx i))
    have hxPlus_inj : Function.Injective xPlus :=
      hc.1.comp (hsucc_inj.comp hidx_inj)
    let I : Finset V := insert v (Finset.univ.image xPlus)
    have hv_not_img : v ∉ Finset.univ.image xPlus := by
      intro hmem; rw [Finset.mem_image] at hmem
      obtain ⟨i, _, hi⟩ := hmem; exact hv (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hI_card : I.card = m + 1 := by
      rw [Finset.card_insert_of_notMem hv_not_img, Finset.card_image_of_injective _ hxPlus_inj,
        Finset.card_fin]
    have hno_v_xPlus : ∀ i : Fin m, ¬G.Adj v (xPlus i) := by
      intro i hadj
      let arc := (forwardArc c (succFin (idx i)) L).reverse
      have harc_len : arc.length = L := by simp [arc, forwardArc_length]
      have harc_nd : arc.Nodup := List.nodup_reverse.mpr (forwardArc_nodup hc.1 _ le_rfl)
      have harc_c : arc.IsChain G.Adj := isChain_reverse_simpleGraph (forwardArc_isChain hc _ L)
      have harc_head : arc.head? = some (c (idx i)) := by
        have hfg := forwardArc_getLast? c (succFin (idx i)) hLpos; rw [List.head?_reverse, hfg]
        congr 2; ext; simp only [succFin]
        rw [Nat.mod_add_mod, show (idx i).val + 1 + (L - 1) = (idx i).val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (idx i).isLt]
      have harc_last : arc.getLast? = some (xPlus i) := by
        have hfh := forwardArc_head? c (succFin (idx i)) hLpos; rw [List.getLast?_reverse, hfh]
      let pVi : List V := (P₁ i).map Subtype.val
      have hpVi_ne : pVi ≠ [] := fun h => (hP₁ i).1 (List.eq_nil_of_map_eq_nil h)
      have hpVi_last : pVi.getLast? = some (c (idx i)) := by
        simp only [pVi, List.getLast?_map, (hendV' i).2, Option.map_some, hidx i]
      let pPref := pVi.dropLast
      have hpVi_eq : pVi = pPref ++ [c (idx i)] :=
        list_eq_dropLast_append_of_getLast? hpVi_last
      let newCyc := [v] ++ pPref ++ arc
      have hnew_len : L + 1 ≤ newCyc.length := by
        simp only [newCyc, List.length_append, List.length_singleton, harc_len]; omega
      have harc_ne : arc ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hnew_ne : newCyc ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hnew_nd : newCyc.Nodup := by
        have hpVi_nd : pVi.Nodup := (hP₁ i).2.1.map Subtype.val_injective
        have hpPref_nd : pPref.Nodup := by rw [hpVi_eq] at hpVi_nd; exact hpVi_nd.of_append_left
        have hv_not_pPref : v ∉ pPref := by
          intro hmem; have : v ∈ pVi := hpVi_eq ▸ List.mem_append_left _ hmem
          simp only [pVi, List.mem_map] at this; obtain ⟨y, _, hy⟩ := this; exact y.2 hy
        have hpPref_not_C : ∀ z ∈ pPref, z ∉ Cset := by
          intro z hz hzC; have hz_pV : z ∈ pVi := hpVi_eq ▸ List.mem_append_left _ hz
          simp only [pVi, List.mem_map] at hz_pV; obtain ⟨y, hyP, rfl⟩ := hz_pV
          have hyB : y ∈ B₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzC⟩
          have hylast := hP₁_uniqB i y hyP hyB
          rw [(hendV' i).2, Option.some.injEq] at hylast; subst hylast
          have : (endV' i).1 ∈ pPref := hz; rw [← hidx i] at this; rw [hpVi_eq] at hpVi_nd
          exact (List.nodup_append.mp hpVi_nd).2.2 _ this _ List.mem_cons_self rfl
        have harc_mem_C : ∀ z ∈ arc, z ∈ Cset := fun z hz =>
          forwardArc_mem_image c _ L (List.mem_reverse.mp hz)
        have hnew_assoc : newCyc = v :: (pPref ++ arc) := by simp [newCyc]
        rw [hnew_assoc]
        refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hpPref_nd, harc_nd, ?_⟩⟩
        · simp only [List.mem_append]
          rintro (h | h)
          · exact hv_not_pPref h
          · exact hv (harc_mem_C v h)
        · rintro z hz1 z' hz2 rfl
          exact hpPref_not_C z hz1 (harc_mem_C z hz2)
      have hnew_c : newCyc.IsChain G.Adj := by
        have hpVi_c : pVi.IsChain G.Adj :=
          isChain_map_of_imp (f := Subtype.val) (fun _ _ h => h) (hP₁ i).2.2.1
        have hpPref_c : pPref.IsChain G.Adj := by
          rw [hpVi_eq] at hpVi_c; exact isChain_prefix hpVi_c
        cases hpPref_eq : pPref with
        | nil =>
          simp only [newCyc, hpPref_eq, List.append_nil]
          refine isChain_append_of_adj (List.cons_ne_nil _ _) harc_ne
            (List.isChain_singleton v) harc_c ?_
          intro a b ha hb; simp only [List.getLast?_singleton, Option.some.injEq] at ha
          rw [harc_head, Option.some.injEq] at hb; subst ha hb
          have hpVi1 : pVi = [c (idx i)] := by simpa [hpPref_eq] using hpVi_eq
          obtain ⟨a₀, ha₀A, ha₀head⟩ := (hP₁ i).2.2.2.1
          have hpVi_head : pVi.head? = some a₀.1 := by rw [List.head?_map, ha₀head]; rfl
          rw [hpVi1, List.head?_singleton, Option.some.injEq] at hpVi_head; rw [hpVi_head]
          exact (Finset.mem_filter.mp ha₀A).2
        | cons a t =>
          have h1 : ([v] ++ (a :: t)).IsChain G.Adj := by
            refine List.isChain_cons_cons.mpr ⟨?_, hpPref_eq ▸ hpPref_c⟩
            obtain ⟨a₀, ha₀A, ha₀head⟩ := (hP₁ i).2.2.2.1
            have hpVi_head : pVi.head? = some a₀.1 := by rw [List.head?_map, ha₀head]; rfl
            rw [hpVi_eq, hpPref_eq, List.cons_append, List.head?_cons, Option.some.injEq]
              at hpVi_head
            rw [hpVi_head]; exact (Finset.mem_filter.mp ha₀A).2
          have hpPref_ne : [v] ++ pPref ≠ [] := List.cons_ne_nil _ _
          refine isChain_append_of_adj hpPref_ne harc_ne (hpPref_eq ▸ h1) harc_c ?_
          intro x y hx hy; rw [harc_head, Option.some.injEq] at hy; subst hy
          have hlast_eq : (a :: t).getLast? = some x := by
            rw [hpPref_eq, List.singleton_append, List.getLast?_cons] at hx
            simpa [List.getLast?_cons] using hx
          have hc_last : ((a :: t) ++ [c (idx i)]).IsChain G.Adj :=
            hpPref_eq ▸ (hpVi_eq ▸ hpVi_c)
          have hl_pre := list_eq_dropLast_append_of_getLast? hlast_eq
          have hsplit : (a :: t) ++ [c (idx i)] = (a :: t).dropLast ++ [x, c (idx i)] := by
            conv_lhs => rw [hl_pre]
            simp [List.append_assoc]
          rw [hsplit] at hc_last
          exact (List.isChain_cons_cons.mp (isChain_suffix (l₁ := (a :: t).dropLast) hc_last)).1
      have hle := hLmax newCyc.length (fun k => newCyc[k.val]) (by omega)
        (isCycleMap_of_list hnew_nd hnew_c hnew_ne (by
          intro x y hx hy
          have hlast : newCyc.getLast? = some (xPlus i) := by
            dsimp only [newCyc]; rw [List.getLast?_append_of_ne_nil _ harc_ne, harc_last]
          have hhead : newCyc.head? = some v := by simp [newCyc]
          rw [hlast, Option.some.injEq] at hx; rw [hhead, Option.some.injEq] at hy
          subst hx hy; exact hadj.symm))
      omega
    have hno_xPlus : ∀ i j : Fin m, i ≠ j → ¬G.Adj (xPlus i) (xPlus j) := by
      intro i j hij hadj; have hidx_ne : idx i ≠ idx j := fun h => hij (hidx_inj h)
      let s₁ := succFin (idx i)
      let s₂ := succFin (idx j)
      let d₁ := ((idx j).val + L - s₁.val) % L + 1
      have hd₁_pos : 0 < d₁ := by omega
      have hd₁_lt : d₁ < L := by
        have hmod_lt := Nat.mod_lt ((idx j).val + L - s₁.val) (by omega : 0 < L)
        by_contra hge
        have heq_mod : ((idx j).val + L - s₁.val) % L = L - 1 := by omega
        have hs₁_lt : s₁.val < L := s₁.isLt
        have hsub : (idx j).val + L - s₁.val = (idx j).val + (L - s₁.val) := by omega
        have h1 := congrArg (fun x => (x + s₁.val) % L) heq_mod
        rw [Nat.mod_add_mod, show (idx j).val + L - s₁.val + s₁.val = (idx j).val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (idx j).isLt] at h1
        have h2 : (L - 1 + s₁.val) % L = (idx i).val := by
          simp only [s₁, succFin]
          rw [Nat.add_mod_mod, show L - 1 + ((idx i).val + 1) = (idx i).val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (idx i).isLt]
        rw [h2] at h1; exact hidx_ne (Fin.ext h1.symm)
      let d₂ := L - d₁
      have hd₂_pos : 0 < d₂ := by omega
      have hd_sum : d₁ + d₂ = L := by omega
      let arc1 := forwardArc c s₁ d₁
      let arc2 := (forwardArc c s₂ d₂).reverse
      have harc1_len : arc1.length = d₁ := forwardArc_length c s₁ d₁
      have harc2_len : arc2.length = d₂ := by simp [arc2, forwardArc_length]
      have harc1_head : arc1.head? = some (xPlus i) := forwardArc_head? c s₁ hd₁_pos
      have harc1_last : arc1.getLast? = some (c (idx j)) := by
        rw [forwardArc_getLast? c s₁ hd₁_pos]; congr 2; ext; simp only [d₁]
        rw [Nat.add_sub_cancel, Nat.add_mod_mod,
          show s₁.val + ((idx j).val + L - s₁.val) = (idx j).val + L by
            have := s₁.isLt; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (idx j).isLt]
      have harc2_head : arc2.head? = some (c (idx i)) := by
        have hfg := forwardArc_getLast? c s₂ hd₂_pos; rw [List.head?_reverse, hfg]; congr 2; ext
        have hs₂_val : s₂.val = ((idx j).val + 1) % L := rfl
        have hd₁_mod : (s₁.val + d₁) % L = s₂.val := by
          simp only [d₁, s₂, succFin]
          have hsub : (s₁.val + ((idx j).val + L - s₁.val) % L) % L = (idx j).val := by
            rw [Nat.add_mod_mod, show s₁.val + ((idx j).val + L - s₁.val) = (idx j).val + L by
              have := s₁.isLt; omega, Nat.add_mod_right, Nat.mod_eq_of_lt (idx j).isLt]
          rw [show s₁.val + (((idx j).val + L - s₁.val) % L + 1) =
            (s₁.val + ((idx j).val + L - s₁.val) % L) + 1 by omega,
            Nat.add_mod _ 1 L, hsub]
          simp [Nat.add_mod]
        have hs₁_prev : (s₁.val + (L - 1)) % L = (idx i).val := by
          simp only [s₁, succFin]
          rw [Nat.mod_add_mod, show (idx i).val + 1 + (L - 1) = (idx i).val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (idx i).isLt]
        have hsum_eq : (s₂.val + (d₂ - 1)) % L = (s₁.val + (L - 1)) % L := by
          rw [← hd₁_mod, Nat.mod_add_mod,
            show s₁.val + d₁ + (d₂ - 1) = s₁.val + (L - 1) by omega]
        exact hsum_eq.trans hs₁_prev
      have harc2_last : arc2.getLast? = some (xPlus j) := by
        have hfh := forwardArc_head? c s₂ hd₂_pos; rw [List.getLast?_reverse, hfh]
      have harc_disj : Disjoint arc1.toFinset arc2.toFinset := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [List.mem_toFinset, arc1, arc2, List.mem_reverse, forwardArc,
          List.mem_map, List.mem_range] at hz1 hz2
        obtain ⟨k₁, hk₁, hk₁_eq⟩ := hz1; obtain ⟨k₂, hk₂, hk₂_eq⟩ := hz2
        have hidx_eq : (s₁.val + k₁) % L = (s₂.val + k₂) % L :=
          Fin.ext_iff.mp (hc.1 (hk₁_eq.trans hk₂_eq.symm))
        have hs₂_eq : (s₁.val + d₁) % L = s₂.val := by
          simp only [d₁, s₂, succFin]
          have hsub : (s₁.val + ((idx j).val + L - s₁.val) % L) % L = (idx j).val := by
            rw [Nat.add_mod_mod, show s₁.val + ((idx j).val + L - s₁.val) = (idx j).val + L by
              have := s₁.isLt; omega, Nat.add_mod_right, Nat.mod_eq_of_lt (idx j).isLt]
          rw [show s₁.val + (((idx j).val + L - s₁.val) % L + 1) =
            (s₁.val + ((idx j).val + L - s₁.val) % L) + 1 by omega,
            Nat.add_mod _ 1 L, hsub]
          simp [Nat.add_mod]
        rw [← hs₂_eq] at hidx_eq
        conv_rhs at hidx_eq => rw [Nat.mod_add_mod, Nat.add_assoc]
        have hmod_inj : ∀ a b, a < L → b < L → (s₁.val + a) % L = (s₁.val + b) % L → a = b := by
          intro a b ha hb heq; have h1 := congrArg (fun x => (x + L - s₁.val) % L) heq
          have hsub : ∀ t < L, ((s₁.val + t) % L + L - s₁.val) % L = t := by
            intro t ht
            rcases lt_or_ge (s₁.val + t) L with h | h
            · rw [Nat.mod_eq_of_lt h, show s₁.val + t + L - s₁.val = t + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt ht]
            · have hlt : s₁.val + t - L < L := by have := s₁.isLt; omega
              rw [show s₁.val + t = (s₁.val + t - L) + L by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hlt, show s₁.val + t - L + L - s₁.val = t by omega,
                Nat.mod_eq_of_lt ht]
          simpa [hsub a ha, hsub b hb] using h1
        have := hmod_inj k₁ (d₁ + k₂) (by omega) (by omega) hidx_eq; omega
      let pVi := (P₁ i).map Subtype.val
      let pVj := (P₁ j).map Subtype.val
      let pPref := pVi.dropLast
      let pSuf := pVj.reverse.tail
      have hpVi_last : pVi.getLast? = some (c (idx i)) := by
        simp only [pVi, List.getLast?_map, (hendV' i).2, Option.map_some, hidx i]
      have hpVj_last : pVj.getLast? = some (c (idx j)) := by
        simp only [pVj, List.getLast?_map, (hendV' j).2, Option.map_some, hidx j]
      have hpVi_eq : pVi = pPref ++ [c (idx i)] :=
        list_eq_dropLast_append_of_getLast? hpVi_last
      have hpVj_rev_eq : pVj.reverse = c (idx j) :: pSuf := by
        have hhead_rev : pVj.reverse.head? = some (c (idx j)) := by
          rw [List.head?_reverse, hpVj_last]
        cases hq : pVj.reverse with
        | nil => simp [hq] at hhead_rev
        | cons x xs =>
          rw [hq, List.head?_cons, Option.some.injEq] at hhead_rev; subst hhead_rev
          dsimp [pSuf]; rw [hq]; rfl
      let newCyc := arc1 ++ pSuf ++ [v] ++ pPref ++ arc2
      have hnew_len : L + 1 ≤ newCyc.length := by
        simp only [newCyc, List.length_append, List.length_singleton, harc1_len, harc2_len]; omega
      have hpPref_not_C : ∀ z ∈ pPref, z ∉ Cset := by
        intro z hz hzC; have hz_pV : z ∈ pVi := hpVi_eq ▸ List.mem_append_left _ hz
        simp only [pVi, List.mem_map] at hz_pV; obtain ⟨y, hyP, rfl⟩ := hz_pV
        have hylast := hP₁_uniqB i y hyP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzC⟩)
        rw [(hendV' i).2, Option.some.injEq] at hylast; subst hylast
        have : (endV' i).1 ∈ pPref := hz; rw [← hidx i] at this
        have hpVi_nd : pVi.Nodup := (hP₁ i).2.1.map Subtype.val_injective; rw [hpVi_eq] at hpVi_nd
        exact (List.nodup_append.mp hpVi_nd).2.2 _ this _ List.mem_cons_self rfl
      have hpSuf_not_C : ∀ z ∈ pSuf, z ∉ Cset := by
        intro z hz hzC
        have hz_pV : z ∈ pVj := List.mem_reverse.mp (hpVj_rev_eq ▸ List.mem_cons_of_mem _ hz)
        simp only [pVj, List.mem_map] at hz_pV; obtain ⟨y, hyP, rfl⟩ := hz_pV
        have hylast := hP₁_uniqB j y hyP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzC⟩)
        rw [(hendV' j).2, Option.some.injEq] at hylast; subst hylast
        have hpVj_nd : pVj.reverse.Nodup :=
          List.nodup_reverse.mpr ((hP₁ j).2.1.map Subtype.val_injective)
        rw [hpVj_rev_eq, List.nodup_cons] at hpVj_nd; exact hpVj_nd.1 (hidx j ▸ hz)
      have hpPref_not_v : v ∉ pPref := by
        intro hmem; have : v ∈ pVi := hpVi_eq ▸ List.mem_append_left _ hmem
        simp only [pVi, List.mem_map] at this; obtain ⟨y, _, hy⟩ := this; exact y.2 hy
      have hpSuf_not_v : v ∉ pSuf := by
        intro hmem
        have : v ∈ pVj := List.mem_reverse.mp (hpVj_rev_eq ▸ List.mem_cons_of_mem _ hmem)
        simp only [pVj, List.mem_map] at this; obtain ⟨y, _, hy⟩ := this; exact y.2 hy
      have hpSuf_Pref_disj : ∀ z ∈ pSuf, z ∉ pPref := by
        intro z hzs hzp
        have hz1 : z ∈ pVj := List.mem_reverse.mp (hpVj_rev_eq ▸ List.mem_cons_of_mem _ hzs)
        have hz2 : z ∈ pVi := hpVi_eq ▸ List.mem_append_left _ hzp
        simp only [pVi, List.mem_map] at hz2; simp only [pVj, List.mem_map] at hz1
        obtain ⟨y₂, hy₂, rfl⟩ := hz2; obtain ⟨y₁, hy₁, hy_eq⟩ := hz1
        have : y₁ = y₂ := Subtype.ext hy_eq; subst this
        exact Finset.disjoint_left.mp (hP₁disj i j hij)
          (List.mem_toFinset.mpr hy₂) (List.mem_toFinset.mpr hy₁)
      have harc1_ne : arc1 ≠ [] := List.ne_nil_of_length_pos (by omega)
      have harc2_ne : arc2 ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hnew_ne : newCyc ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hnew_nd : newCyc.Nodup := by
        have harc1_nd : arc1.Nodup := forwardArc_nodup hc.1 s₁ (by omega)
        have harc2_nd : arc2.Nodup :=
          List.nodup_reverse.mpr (forwardArc_nodup hc.1 s₂ (by omega))
        have hpPref_nd : pPref.Nodup := by
          have hpVi_nd : pVi.Nodup := (hP₁ i).2.1.map Subtype.val_injective
          rw [hpVi_eq] at hpVi_nd; exact hpVi_nd.of_append_left
        have hpSuf_nd : pSuf.Nodup := by
          have hpVj_nd : pVj.reverse.Nodup :=
            List.nodup_reverse.mpr ((hP₁ j).2.1.map Subtype.val_injective)
          rw [hpVj_rev_eq] at hpVj_nd; exact hpVj_nd.of_cons
        have hnew_assoc : newCyc = arc1 ++ (pSuf ++ (v :: (pPref ++ arc2))) := by
          simp [newCyc, List.append_assoc]
        rw [hnew_assoc]
        refine List.nodup_append.mpr ⟨harc1_nd, List.nodup_append.mpr ⟨hpSuf_nd,
          List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hpPref_nd, harc2_nd, ?_⟩⟩, ?_⟩, ?_⟩
        · simp only [List.mem_append]
          rintro (h | h)
          · exact hpPref_not_v h
          · exact hv (forwardArc_mem_image c _ _ (List.mem_reverse.mp h))
        · rintro z hz1 z' hz2 rfl
          exact hpPref_not_C z hz1 (forwardArc_mem_image c _ _ (List.mem_reverse.mp hz2))
        · rintro z hzs z' hzr rfl
          simp only [List.mem_cons, List.mem_append] at hzr
          rcases hzr with rfl | hzp | hza
          · exact hpSuf_not_v hzs
          · exact hpSuf_Pref_disj z hzs hzp
          · exact hpSuf_not_C z hzs (forwardArc_mem_image c _ _ (List.mem_reverse.mp hza))
        · rintro z hz1 z' hz2 rfl
          have hz1C : z ∈ Cset := forwardArc_mem_image c _ _ hz1
          simp only [List.mem_append, List.mem_cons] at hz2
          rcases hz2 with hzs | rfl | hzp | hza
          · exact hpSuf_not_C z hzs hz1C
          · exact hv hz1C
          · exact hpPref_not_C z hzp hz1C
          · exact Finset.disjoint_left.mp harc_disj
              (List.mem_toFinset.mpr hz1) (List.mem_toFinset.mpr hza)
      have hnew_c : newCyc.IsChain G.Adj := by
        have harc1_c : arc1.IsChain G.Adj := forwardArc_isChain hc s₁ d₁
        have harc2_c : arc2.IsChain G.Adj := isChain_reverse_simpleGraph (forwardArc_isChain hc s₂
            d₂)
        have hpVi_c : pVi.IsChain G.Adj :=
          isChain_map_of_imp (f := Subtype.val) (fun _ _ h => h) (hP₁ i).2.2.1
        have hpVj_c : pVj.reverse.IsChain G.Adj :=
          isChain_reverse_simpleGraph
            (isChain_map_of_imp (f := Subtype.val) (fun _ _ h => h) (hP₁ j).2.2.1)
        have hpSuf_c : pSuf.IsChain G.Adj := by
          rw [hpVj_rev_eq] at hpVj_c; exact isChain_suffix (l₁ := [c (idx j)]) hpVj_c
        have hpPref_c : pPref.IsChain G.Adj := by
          rw [hpVi_eq] at hpVi_c; exact isChain_prefix hpVi_c
        have hpart1 : (arc1 ++ pSuf).IsChain G.Adj := by
          cases hpSuf_eq : pSuf with
          | nil => simpa using harc1_c
          | cons y ys =>
            refine isChain_append_of_adj harc1_ne (List.cons_ne_nil y ys)
              harc1_c (hpSuf_eq ▸ hpSuf_c) ?_
            intro a b ha hb; rw [harc1_last, Option.some.injEq] at ha
            simp only [List.head?_cons, Option.some.injEq] at hb; subst ha hb
            rw [hpVj_rev_eq, hpSuf_eq] at hpVj_c; exact (List.isChain_cons_cons.mp hpVj_c).1
        have hpart2 : ([v] ++ pPref ++ arc2).IsChain G.Adj := by
          cases hpPref_eq : pPref with
          | nil =>
            simp only [List.append_nil]
            refine isChain_append_of_adj (List.cons_ne_nil _ _) harc2_ne
              (List.isChain_singleton v) harc2_c ?_
            intro a b ha hb; simp only [List.getLast?_singleton, Option.some.injEq] at ha
            rw [harc2_head, Option.some.injEq] at hb; subst ha hb
            have hpVi1 : pVi = [c (idx i)] := by simpa [hpPref_eq] using hpVi_eq
            obtain ⟨a₀, ha₀A, ha₀head⟩ := (hP₁ i).2.2.2.1
            have hpVi_head : pVi.head? = some a₀.1 := by rw [List.head?_map, ha₀head]; rfl
            rw [hpVi1, List.head?_singleton, Option.some.injEq] at hpVi_head; rw [hpVi_head]
            exact (Finset.mem_filter.mp ha₀A).2
          | cons a t =>
            have h1 : ([v] ++ (a :: t)).IsChain G.Adj := by
              refine List.isChain_cons_cons.mpr ⟨?_, hpPref_eq ▸ hpPref_c⟩
              obtain ⟨a₀, ha₀A, ha₀head⟩ := (hP₁ i).2.2.2.1
              have hpVi_head : pVi.head? = some a₀.1 := by rw [List.head?_map, ha₀head]; rfl
              rw [hpVi_eq, hpPref_eq, List.cons_append, List.head?_cons, Option.some.injEq]
                at hpVi_head
              rw [hpVi_head]; exact (Finset.mem_filter.mp ha₀A).2
            refine isChain_append_of_adj (List.cons_ne_nil v (a :: t)) harc2_ne h1 harc2_c ?_
            intro x y hx hy; rw [harc2_head, Option.some.injEq] at hy; subst hy
            have hlast_eq : (a :: t).getLast? = some x := by
              simpa [List.singleton_append, List.getLast?_cons] using hx
            have hc_last : ((a :: t) ++ [c (idx i)]).IsChain G.Adj :=
              hpPref_eq ▸ (hpVi_eq ▸ hpVi_c)
            have hl_pre := list_eq_dropLast_append_of_getLast? hlast_eq
            have hsplit : (a :: t) ++ [c (idx i)] = (a :: t).dropLast ++ [x, c (idx i)] := by
              conv_lhs => rw [hl_pre]
              simp [List.append_assoc]
            rw [hsplit] at hc_last
            exact (List.isChain_cons_cons.mp (isChain_suffix (l₁ := (a :: t).dropLast) hc_last)).1
        have hpart1_ne : arc1 ++ pSuf ≠ [] := List.append_ne_nil_of_left_ne_nil harc1_ne _
        have hpart2_ne : [v] ++ pPref ++ arc2 ≠ [] := List.append_ne_nil_of_right_ne_nil _ harc2_ne
        have hnew_eq : newCyc = (arc1 ++ pSuf) ++ ([v] ++ pPref ++ arc2) := by
          simp [newCyc, List.append_assoc]
        rw [hnew_eq]; refine isChain_append_of_adj hpart1_ne hpart2_ne hpart1 hpart2 ?_
        intro a b ha hb
        have hb_v : b = v := by
          rw [List.singleton_append, List.cons_append, List.head?_cons, Option.some.injEq] at hb
          exact hb.symm
        subst hb_v
        cases hpSuf_eq : pSuf with
        | nil =>
          simp only [hpSuf_eq, List.append_nil, harc1_last, Option.some.injEq] at ha; subst ha
          have hpVj1 : pVj.reverse = [c (idx j)] := by simpa [hpSuf_eq] using hpVj_rev_eq
          have hpVj1' : pVj = [c (idx j)] := by simpa using congrArg List.reverse hpVj1
          obtain ⟨a₀, ha₀A, ha₀head⟩ := (hP₁ j).2.2.2.1
          have hpVj_head : pVj.head? = some a₀.1 := by rw [List.head?_map, ha₀head]; rfl
          rw [hpVj1', List.head?_singleton, Option.some.injEq] at hpVj_head; rw [hpVj_head]
          exact ((Finset.mem_filter.mp ha₀A).2).symm
        | cons z zs =>
          rw [hpSuf_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z zs)] at ha
          have hlast_suf : (z :: zs).getLast? = some a := ha
          have hrev_last : pVj.reverse.getLast? = some a := by
            rw [hpVj_rev_eq, hpSuf_eq, List.getLast?_cons]
            simpa [List.getLast?_cons] using hlast_suf
          rw [List.getLast?_reverse] at hrev_last; obtain ⟨a₀, ha₀A, ha₀head⟩ := (hP₁ j).2.2.2.1
          have hpVj_head : pVj.head? = some a₀.1 := by rw [List.head?_map, ha₀head]; rfl
          rw [hrev_last, Option.some.injEq] at hpVj_head; rw [hpVj_head]
          exact ((Finset.mem_filter.mp ha₀A).2).symm
      have hle := hLmax newCyc.length (fun k => newCyc[k.val]) (by omega)
        (isCycleMap_of_list hnew_nd hnew_c hnew_ne (by
          intro x y hx hy
          have hlast : newCyc.getLast? = some (xPlus j) := by
            dsimp only [newCyc]; rw [List.getLast?_append_of_ne_nil _ harc2_ne, harc2_last]
          have hhead : newCyc.head? = some (xPlus i) := by
            dsimp only [newCyc]
            rw [List.append_assoc, List.append_assoc, List.append_assoc,
              List.head?_append_of_ne_nil _ harc1_ne, harc1_head]
          rw [hlast, Option.some.injEq] at hx; rw [hhead, Option.some.injEq] at hy
          subst hx hy; exact hadj.symm))
      omega
    have hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y := by
      intro x hx y hy
      simp only [I, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
      rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩
      · exact G.loopless.irrefl _
      · exact hno_v_xPlus j
      · exact fun h => hno_v_xPlus i h.symm
      · by_cases hij : i = j
        · subst hij; exact G.loopless.irrefl _
        · exact hno_xPlus i j hij
    have hm_lt_L : m < L := by
      by_contra hge
      have himg_sub : Finset.univ.image xPlus ⊆ Cset := by
        intro z hz; rw [Finset.mem_image] at hz
        obtain ⟨i, _, rfl⟩ := hz; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have himg_card : (Finset.univ.image xPlus).card = m := by
        rw [Finset.card_image_of_injective _ hxPlus_inj, Finset.card_fin]
      have himg_eq : Finset.univ.image xPlus = Cset :=
        Finset.eq_of_subset_of_card_le himg_sub (by omega)
      have hc0 : c ⟨0, by omega⟩ ∈ I := Finset.mem_insert_of_mem
        (himg_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hc1 : c ⟨1, by omega⟩ ∈ I := Finset.mem_insert_of_mem
        (himg_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hadj01 := hc.2 ⟨0, by omega⟩
      simp only [Nat.mod_eq_of_lt (by omega : 1 < L)] at hadj01; exact hI_indep _ hc0 _ hc1 hadj01
    let S : Finset V := Smin.image Subtype.val
    have hS_card : S.card = m := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hSmin_card]
    have hv_not_S : v ∉ S := by
      intro hmem; rw [Finset.mem_image] at hmem; obtain ⟨y, _, hy⟩ := hmem; exact y.2 hy
    let A : Finset V := Finset.univ.filter (fun w =>
      ∃ p : List V, p ≠ [] ∧ p.IsChain G.Adj ∧ p.head? = some v ∧ p.getLast? = some w ∧
        ∀ z ∈ p, z ∉ S)
    let B : Finset V := Finset.univ \ (S ∪ A)
    have hdisjSA : Disjoint S A := by
      rw [Finset.disjoint_left]; intro x hxS hxA
      rw [Finset.mem_filter] at hxA; obtain ⟨p, _, _, _, hplast, hpS⟩ := hxA.2
      exact hpS x (List.mem_of_getLast? hplast) hxS
    have hdisjSB : Disjoint S B :=
      Finset.disjoint_left.mpr (fun x hxS hxB => (Finset.mem_sdiff.mp hxB).2 (Finset.mem_union_left
          _ hxS))
    have hdisjAB : Disjoint A B :=
      Finset.disjoint_left.mpr (fun x hxA hxB => (Finset.mem_sdiff.mp hxB).2
          (Finset.mem_union_right _ hxA))
    have hunion : S ∪ A ∪ B = Finset.univ := by
      ext x
      by_cases hxS : x ∈ S <;> by_cases hxA : x ∈ A <;> simp [B, hxS, hxA]
    have hAne : A.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      [v], List.cons_ne_nil _ _, List.isChain_singleton v, rfl, rfl,
      fun z hz => (List.mem_singleton.mp hz) ▸ hv_not_S⟩⟩
    have hnoAB : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y := by
      intro x hxA y hyB hadj; rw [Finset.mem_filter] at hxA
      obtain ⟨p, hpne, hpc, hphead, hplast, hpS⟩ := hxA.2
      simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hyB
      have hyA : y ∈ A := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, p ++ [y],
          List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil _ _),
          isChain_append_of_adj hpne (List.cons_ne_nil _ _) hpc (List.isChain_singleton y)
            (fun a b ha hb => by
              rw [hplast, Option.some.injEq] at ha
              simp only [List.head?_singleton, Option.some.injEq] at hb; subst ha hb; exact hadj),
          by rw [List.head?_append_of_ne_nil _ hpne, hphead],
          by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl,
          fun z hz => ?_⟩
        rw [List.mem_append] at hz
        rcases hz with hz | hz
        · exact hpS z hz
        · rw [List.mem_singleton] at hz
          subst hz; exact hyB.1
      exact hyB.2 hyA
    have hCset_not_A : ∀ b ∈ Cset, b ∉ S → b ∉ A := by
      intro b hbC hbS hbA; rw [Finset.mem_filter] at hbA
      obtain ⟨w, hwne, hwc, hwhead, hwlast, hwS⟩ := hbA.2
      obtain ⟨p, hpne, hpnd, hpc, hphead, hplast, hp_sub⟩ :=
        exists_simple_walk_aux G w.length w le_rfl hwne hwc
      rw [hwhead] at hphead; rw [hwlast] at hplast
      cases p with
      | nil => contradiction
      | cons v₀ t =>
        simp only [List.head?_cons, Option.some.injEq] at hphead; subst hphead
        have hv_not_t : v₀ ∉ t := (List.nodup_cons.mp hpnd).1
        cases t with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hplast; subst hplast
          exact hv hbC
        | cons u₀ t' =>
          have hadj_vu : G.Adj v₀ u₀ := (List.isChain_cons_cons.mp hpc).1
          let q : List V' := (u₀ :: t').pmap Subtype.mk (fun z hz => by
            intro hzv; subst hzv; exact hv_not_t hz)
          have hq_ne : q ≠ [] := by simp [q]
          have hq_nd : q.Nodup :=
            List.Nodup.pmap (fun _ _ _ _ h => Subtype.ext_iff.mp h) hpnd.of_cons
          have hq_c : q.IsChain G'.Adj := by
            have hc_t := (List.isChain_cons_cons.mp hpc).2
            rw [List.isChain_iff_getElem] at hc_t ⊢; intro k hk
            simp only [q, List.length_pmap] at hk; simp only [q, List.getElem_pmap]
            exact hc_t k hk
          have hq_head : ∃ a ∈ A₀, q.head? = some a := by
            refine ⟨⟨u₀, fun h => hv_not_t (h ▸ List.mem_cons_self)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_vu⟩, by simp [q]⟩
          have hq_last : ∃ b' ∈ B₀, q.getLast? = some b' := by
            have hlast_t : (u₀ :: t').getLast? = some b := by
              rw [List.getLast?_cons] at hplast
              simpa [List.getLast?_cons] using hplast
            refine ⟨⟨b, fun h => hv (h ▸ hbC)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbC⟩, ?_⟩
            cases hql : q.getLast? with
            | none => exact absurd (List.getLast?_eq_none_iff.mp hql) hq_ne
            | some x =>
              have hmap_last : (q.map Subtype.val).getLast? = some x.1 := by
                rw [List.getLast?_map, hql]; rfl
              have hmap_eq : q.map Subtype.val = u₀ :: t' := by simp [q, List.map_pmap]
              rw [hmap_eq, hlast_t, Option.some.injEq] at hmap_last; congr 1
              exact Subtype.ext hmap_last.symm
          have hq_S : ∀ z ∈ q, z ∉ Smin := by
            intro z hz hzS; simp only [q, List.mem_pmap] at hz
            obtain ⟨y, hy, rfl⟩ := hz; have hyw : y ∈ w := hp_sub y (List.mem_cons_of_mem _ hy)
            exact hwS y hyw (Finset.mem_image_of_mem _ hzS)
          obtain ⟨q', hq'path, hq'S⟩ :=
            exists_isABPath_of_walk hq_ne hq_c hq_head hq_last hq_S
          obtain ⟨z, hz1, hz2⟩ := hSmin_sep q' hq'path; exact hq'S z hz1 hz2
    have hBne : B.Nonempty := by
      have hne_CS : (Cset \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro h
        have hsub : Cset ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp h
        have := Finset.card_le_card hsub; omega
      obtain ⟨b, hb⟩ := hne_CS; rw [Finset.mem_sdiff] at hb
      exact ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        Finset.mem_union.not.mpr (not_or.mpr ⟨hb.2, hCset_not_A b hb.1 hb.2⟩)⟩⟩
    have hle := hcut S A B hdisjSA hdisjSB hdisjAB hunion hAne hBne hnoAB I hI_indep; omega
end GraphTheory
section CharacterAndSieves
open scoped BigOperators
/-- The primitive-product graph `G(F, a0)` on `Fˣ`: distinct `x, y ∈ Fˣ` are adjacent iff
`x * y + a0` is a primitive element of `F` (order `|F| - 1`). -/
def primProdGraph (F : Type*) [Field F] [Fintype F] (a0 : F) : SimpleGraph Fˣ where
  Adj x y := x ≠ y ∧ IsPrimitiveRoot ((x : F) * (y : F) + a0) (Fintype.card F - 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [mul_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma primProdGraph_adj_iff {F : Type*} [Field F] [Fintype F] (a0 : F) (x y : Fˣ) :
    (primProdGraph F a0).Adj x y ↔
      x ≠ y ∧ IsPrimitiveRoot ((x : F) * (y : F) + a0) (Fintype.card F - 1) :=
  Iff.rfl
private lemma mulChar_unit_norm_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) (x : Fˣ) : ‖χ (x : F)‖ = 1 := by
  have hpow : χ (x : F) ^ Fintype.card Fˣ = 1 := by
    rw [← χ.pow_apply' Fintype.card_ne_zero, χ.pow_card_eq_one, MulChar.one_apply x.isUnit]
  exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero
lemma twisted_sum_eq_jacobi {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a0 : Fˣ) (ψ χ : MulChar F ℂ) :
    ∑ u : Fˣ, ψ ((a0 : F) + (u : F)) * χ (u : F) =
      ψ (a0 : F) * χ (-(a0 : F)) * jacobiSum ψ χ := by
  have hsum_F : ∑ u : Fˣ, ψ ((a0 : F) + (u : F)) * χ (u : F) =
      ∑ u : F, ψ ((a0 : F) + u) * χ u := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)),
      χ.map_zero, mul_zero, zero_add]
    refine Finset.sum_bij (fun u _ => (u : F)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
    · intro u₁ _ u₂ _ h; exact Units.ext h
    · intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      exact ⟨Units.mk0 u hu0, Finset.mem_univ _, rfl⟩
  rw [hsum_F]
  let e : F ≃ F :=
    { toFun := fun t => (-(a0 : F)) * (1 - t)
      invFun := fun u => 1 + (a0 : F)⁻¹ * u
      left_inv := fun t => by field_simp [a0.ne_zero]; ring
      right_inv := fun u => by field_simp [a0.ne_zero]; ring }
  rw [← e.sum_comp]; simp only [e, Equiv.coe_fn_mk, jacobiSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : (a0 : F) + (-(a0 : F)) * (1 - t) = (a0 : F) * t := by ring
  rw [h1, map_mul, map_mul]; ring
theorem norm_twisted_sum_eq_jacobi {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a0 : Fˣ) (ψ χ : MulChar F ℂ) :
    ‖∑ u : Fˣ, ψ ((a0 : F) + (u : F)) * χ (u : F)‖ = ‖jacobiSum ψ χ‖ := by
  rw [twisted_sum_eq_jacobi, norm_mul, norm_mul,
    mulChar_unit_norm_one ψ a0,
    show -(a0 : F) = ((-a0 : Fˣ) : F) from rfl,
    mulChar_unit_norm_one χ (-a0), one_mul, one_mul]
theorem norm_jacobiSum_le_sqrt {F : Type*} [Field F] [Fintype F]
    {ψ χ : MulChar F ℂ} (hχ : χ ≠ 1) :
    (ψ = 1 → ‖jacobiSum ψ χ‖ = 1) ∧ ‖jacobiSum ψ χ‖ ≤ Real.sqrt (Fintype.card F) := by
  classical
  have h1q : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.one_lt_card.le)
  refine ⟨fun hψ => ?_, ?_⟩
  · subst hψ
    rw [jacobiSum_one_nontrivial hχ, norm_neg, norm_one]
  · by_cases hψ : ψ = 1
    · rw [hψ, jacobiSum_one_nontrivial hχ, norm_neg, norm_one]
      exact h1q
    · by_cases hψχ : ψ * χ = 1
      · have hinv : ψ = χ⁻¹ := eq_inv_of_mul_eq_one_left hψχ
        rw [hinv, jacobiSum_comm, jacobiSum_nontrivial_inv hχ, norm_neg,
          show (-1 : F) = ((-1 : Fˣ) : F) from rfl, mulChar_unit_norm_one χ (-1)]
        exact h1q
      · have hchar : ringChar ℂ ≠ ringChar F := by
          rw [ringChar.eq_zero]
          have hne : ringChar F ≠ 0 := by
            intro h0; have hcp : CharP F 0 := h0 ▸ ringChar.charP F
            have : CharZero F := CharP.charP_to_charZero F
            exact absurd (inferInstance : Infinite F) (not_infinite_iff_finite.mpr inferInstance)
          exact hne.symm
        have hmul := jacobiSum_mul_jacobiSum_inv hchar hψ hχ hψχ
        have hconj : jacobiSum ψ⁻¹ χ⁻¹ = starRingEnd ℂ (jacobiSum ψ χ) := by
          simp only [jacobiSum, map_sum, map_mul, ← RCLike.star_def, MulChar.star_apply']
        rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hmul
        have hsq : ‖jacobiSum ψ χ‖ ^ 2 = (Fintype.card F : ℝ) := by exact_mod_cast hmul
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
private lemma complexHasEnoughRootsOfUnity (n : ℕ) [NeZero n] :
    HasEnoughRootsOfUnity ℂ n where
  prim := ⟨_, Complex.isPrimitiveRoot_exp n NeZero.out⟩
  cyc := rootsOfUnity.isCyclic ℂ n
private lemma mulChar_card_eq_units {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype (MulChar F ℂ)] :
    Fintype.card (MulChar F ℂ) = Fintype.card Fˣ := by
  have : NeZero (Monoid.exponent Fˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Fˣ) :=
    complexHasEnoughRootsOfUnity (Monoid.exponent Fˣ)
  rw [← Nat.card_eq_fintype_card (α := MulChar F ℂ), ← Nat.card_eq_fintype_card (α := Fˣ)]
  exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity F ℂ
private lemma mulChar_orthog_units {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype (MulChar F ℂ)] (u v : Fˣ) :
    ∑ χ : MulChar F ℂ, χ (u : F) * star (χ (v : F)) =
      if u = v then (Fintype.card Fˣ : ℂ) else 0 := by
  have hterm : ∀ χ : MulChar F ℂ, χ (u : F) * star (χ (v : F)) = χ ((u * v⁻¹ : Fˣ) : F) := by
    intro χ
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_eq_inv',
      Units.val_mul, Units.val_inv_eq_inv_val, map_mul]
  simp_rw [hterm]
  split_ifs with huv
  · subst huv
    simp only [mul_inv_cancel, Units.val_one, MulChar.map_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, mulChar_card_eq_units]
  · have hne : ((u * v⁻¹ : Fˣ) : F) ≠ 1 :=
      fun h => huv (mul_inv_eq_one.mp (Units.ext h))
    have : NeZero (Monoid.exponent Fˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
    have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Fˣ) :=
      complexHasEnoughRootsOfUnity (Monoid.exponent Fˣ)
    obtain ⟨χ₀, hχ₀⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity F ℂ hne
    refine eq_zero_of_mul_eq_self_left hχ₀ ?_; rw [Finset.mul_sum]; simp_rw [← MulChar.mul_apply]
    exact Fintype.sum_equiv (Equiv.mulLeft χ₀) _ _ fun _ => rfl
private lemma mulChar_parseval {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype (MulChar F ℂ)] (X : Finset Fˣ) :
    ∑ χ : MulChar F ℂ, ‖∑ x ∈ X, χ (x : F)‖ ^ 2 =
      (Fintype.card Fˣ : ℝ) * (X.card : ℝ) := by
  classical
  have hC : ∑ χ : MulChar F ℂ, (∑ x ∈ X, χ (x : F)) * star (∑ y ∈ X, χ (y : F)) =
      (Fintype.card Fˣ : ℂ) * (X.card : ℂ) := by
    calc ∑ χ : MulChar F ℂ, (∑ x ∈ X, χ (x : F)) * star (∑ y ∈ X, χ (y : F))
        = ∑ χ : MulChar F ℂ, ∑ x ∈ X, ∑ y ∈ X, χ (x : F) * star (χ (y : F)) := by
          refine Finset.sum_congr rfl fun χ _ => ?_; rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ = ∑ x ∈ X, ∑ y ∈ X, ∑ χ : MulChar F ℂ, χ (x : F) * star (χ (y : F)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x ∈ X, ∑ y ∈ X, (if x = y then (Fintype.card Fˣ : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            mulChar_orthog_units x y
      _ = ∑ x ∈ X, (Fintype.card Fˣ : ℂ) := by
          refine Finset.sum_congr rfl fun x hx => ?_; simp_rw [@eq_comm _ x]
          rw [Finset.sum_ite_eq', ite_eq_left hx]
      _ = (Fintype.card Fˣ : ℂ) * (X.card : ℂ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hre := congrArg Complex.re hC
  have hlhs : (∑ χ : MulChar F ℂ, (∑ x ∈ X, χ (x : F)) * star (∑ y ∈ X, χ (y : F))).re =
      ∑ χ : MulChar F ℂ, ‖∑ x ∈ X, χ (x : F)‖ ^ 2 := by
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun χ _ => ?_
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hlhs] at hre
  simpa using hre
theorem expander_mixing {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : Fˣ → ℝ) (Λ : ℝ)
    (hΛ : ∀ χ : MulChar F ℂ, χ ≠ 1 → ‖∑ u : Fˣ, (f u : ℂ) * χ (u : F)‖ ≤ Λ)
    (X Y : Finset Fˣ) :
    let n : ℝ := Fintype.card Fˣ
    let μ : ℝ := (∑ u : Fˣ, f u) / n
    |∑ x ∈ X, ∑ y ∈ Y, f (x * y) - μ * (X.card : ℝ) * (Y.card : ℝ)| ≤
      Λ * Real.sqrt ((X.card : ℝ) * (1 - (X.card : ℝ) / n)) *
        Real.sqrt ((Y.card : ℝ) * (1 - (Y.card : ℝ) / n)) := by
  classical
  let : Fintype (MulChar F ℂ) := Fintype.ofFinite (MulChar F ℂ)
  intro n μ
  have hn_pos : (0 : ℝ) < n := by dsimp only [n]; exact_mod_cast Fintype.card_pos (α := Fˣ)
  have hn_ne : (n : ℂ) ≠ 0 := by dsimp only [n]; exact_mod_cast Fintype.card_ne_zero (α := Fˣ)
  let fhat : MulChar F ℂ → ℂ := fun χ => ∑ u : Fˣ, (f u : ℂ) * χ (u : F)
  have hf_recon : ∀ u : Fˣ, (f u : ℂ) =
      (1 / (n : ℂ)) * ∑ χ : MulChar F ℂ, fhat χ * star (χ (u : F)) := by
    intro u
    symm
    calc (1 / (n : ℂ)) * ∑ χ : MulChar F ℂ, fhat χ * star (χ (u : F))
        = (1 / (n : ℂ)) * ∑ χ : MulChar F ℂ, ∑ v : Fˣ,
            (f v : ℂ) * (χ (v : F) * star (χ (u : F))) := by
          congr 1; refine Finset.sum_congr rfl fun χ _ => ?_; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ = (1 / (n : ℂ)) * ∑ v : Fˣ, (f v : ℂ) *
            ∑ χ : MulChar F ℂ, χ (v : F) * star (χ (u : F)) := by
          congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
      _ = (1 / (n : ℂ)) * ∑ v : Fˣ, (f v : ℂ) *
            (if v = u then (Fintype.card Fˣ : ℂ) else 0) := by
          congr 1; refine Finset.sum_congr rfl fun v _ => by rw [mulChar_orthog_units v u]
      _ = (1 / (n : ℂ)) * ((f u : ℂ) * (n : ℂ)) := by simp [n]
      _ = (f u : ℂ) := by field_simp [hn_ne]
  have hf_xy : ∀ x y : Fˣ, (f (x * y) : ℂ) =
      (1 / (n : ℂ)) * ∑ χ : MulChar F ℂ, fhat χ * star (χ (x : F)) * star (χ (y : F)) := by
    intro x y; rw [hf_recon (x * y)]; congr 1
    refine Finset.sum_congr rfl fun χ _ => ?_; rw [Units.val_mul, map_mul, star_mul']; ring
  have hdiff : ((∑ x ∈ X, ∑ y ∈ Y, f (x * y) - μ * (X.card : ℝ) * (Y.card : ℝ) : ℝ) : ℂ) =
      (1 / (n : ℂ)) * ∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ),
        fhat χ * (∑ x ∈ X, star (χ (x : F))) * (∑ y ∈ Y, star (χ (y : F))) := by
    have hsum_xy : ((∑ x ∈ X, ∑ y ∈ Y, f (x * y) : ℝ) : ℂ) =
        (1 / (n : ℂ)) * ∑ χ : MulChar F ℂ,
          fhat χ * (∑ x ∈ X, star (χ (x : F))) * (∑ y ∈ Y, star (χ (y : F))) := by
      push_cast; simp_rw [hf_xy, ← Finset.mul_sum]; congr 1
      calc ∑ x ∈ X, ∑ y ∈ Y, ∑ χ : MulChar F ℂ, fhat χ * star (χ (x : F)) * star (χ (y : F))
          = ∑ x ∈ X, ∑ χ : MulChar F ℂ, ∑ y ∈ Y, fhat χ * star (χ (x : F)) * star (χ (y : F)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ χ : MulChar F ℂ, ∑ x ∈ X, ∑ y ∈ Y, fhat χ * star (χ (x : F)) * star (χ (y : F)) :=
            Finset.sum_comm
        _ = ∑ χ : MulChar F ℂ, fhat χ * (∑ x ∈ X, star (χ (x : F))) *
              (∑ y ∈ Y, star (χ (y : F))) := by
            refine Finset.sum_congr rfl fun χ _ => ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    have h1_term : (1 / (n : ℂ)) *
        (fhat 1 * (∑ x ∈ X, star ((1 : MulChar F ℂ) (x : F))) *
          (∑ y ∈ Y, star ((1 : MulChar F ℂ) (y : F)))) =
        ((μ * (X.card : ℝ) * (Y.card : ℝ) : ℝ) : ℂ) := by
      have hf1 : fhat 1 = ∑ u : Fˣ, (f u : ℂ) := by simp [fhat]
      have hx1 : (∑ x ∈ X, star ((1 : MulChar F ℂ) (x : F))) = (X.card : ℂ) := by simp
      have hy1 : (∑ y ∈ Y, star ((1 : MulChar F ℂ) (y : F))) = (Y.card : ℂ) := by simp
      rw [hf1, hx1, hy1]; simp only [μ, n]; push_cast; ring
    push_cast at hsum_xy h1_term ⊢
    rw [hsum_xy, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : MulChar F ℂ)),
      mul_add, h1_term]
    ring
  have hnorm : |∑ x ∈ X, ∑ y ∈ Y, f (x * y) - μ * (X.card : ℝ) * (Y.card : ℝ)| =
      (1 / n) * ‖∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ),
        fhat χ * (∑ x ∈ X, star (χ (x : F))) * (∑ y ∈ Y, star (χ (y : F)))‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul, Complex.norm_div,
      norm_one, Complex.norm_real, Real.norm_of_nonneg hn_pos.le, one_div]
  rw [hnorm]
  have htri : ‖∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ),
      fhat χ * (∑ x ∈ X, star (χ (x : F))) * (∑ y ∈ Y, star (χ (y : F)))‖ ≤
      ∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ),
        Λ * (‖∑ x ∈ X, χ (x : F)‖ * ‖∑ y ∈ Y, χ (y : F)‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ hχ => ?_)
    have hχne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    rw [norm_mul, norm_mul, ← star_sum, norm_star, ← star_sum, norm_star, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hΛ χ hχne) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [← Finset.mul_sum] at htri
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase (1 : MulChar F ℂ))
    (fun χ => ‖∑ x ∈ X, χ (x : F)‖) (fun χ => ‖∑ y ∈ Y, χ (y : F)‖)
  have hparseval_X : ∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ), ‖∑ x ∈ X, χ (x : F)‖ ^ 2 =
      n * ((X.card : ℝ) * (1 - (X.card : ℝ) / n)) := by
    have h1 := mulChar_parseval X
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : MulChar F ℂ))] at h1
    have htriv : ‖∑ x ∈ X, (1 : MulChar F ℂ) (x : F)‖ ^ 2 = (X.card : ℝ) ^ 2 := by
      simp only [MulChar.one_apply_coe, Finset.sum_const, nsmul_eq_mul, mul_one, norm_natCast]
    rw [htriv] at h1
    have hsub : ∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ), ‖∑ x ∈ X, χ (x : F)‖ ^ 2 =
        n * (X.card : ℝ) - (X.card : ℝ) ^ 2 := by linarith
    calc ∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ), ‖∑ x ∈ X, χ (x : F)‖ ^ 2
        = n * (X.card : ℝ) - (X.card : ℝ) ^ 2 := hsub
      _ = n * ((X.card : ℝ) * (1 - (X.card : ℝ) / n)) := by
        calc n * (X.card : ℝ) - (X.card : ℝ) ^ 2
            = n * (X.card : ℝ) - (n * ((X.card : ℝ) / n)) * (X.card : ℝ) := by
              rw [mul_div_cancel₀ _ hn_pos.ne', sq]
          _ = n * (X.card : ℝ) - (X.card : ℝ) / n * (X.card : ℝ) * n := by ring
          _ = n * ((X.card : ℝ) * (1 - (X.card : ℝ) / n)) := by ring
  have hparseval_Y : ∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ), ‖∑ y ∈ Y, χ (y : F)‖ ^ 2 =
      n * ((Y.card : ℝ) * (1 - (Y.card : ℝ) / n)) := by
    have h1 := mulChar_parseval Y
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : MulChar F ℂ))] at h1
    have htriv : ‖∑ y ∈ Y, (1 : MulChar F ℂ) (y : F)‖ ^ 2 = (Y.card : ℝ) ^ 2 := by
      simp only [MulChar.one_apply_coe, Finset.sum_const, nsmul_eq_mul, mul_one, norm_natCast]
    rw [htriv] at h1
    have hsub : ∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ), ‖∑ y ∈ Y, χ (y : F)‖ ^ 2 =
        n * (Y.card : ℝ) - (Y.card : ℝ) ^ 2 := by linarith
    calc ∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ), ‖∑ y ∈ Y, χ (y : F)‖ ^ 2
        = n * (Y.card : ℝ) - (Y.card : ℝ) ^ 2 := hsub
      _ = n * ((Y.card : ℝ) * (1 - (Y.card : ℝ) / n)) := by
        calc n * (Y.card : ℝ) - (Y.card : ℝ) ^ 2
            = n * (Y.card : ℝ) - (n * ((Y.card : ℝ) / n)) * (Y.card : ℝ) := by
              rw [mul_div_cancel₀ _ hn_pos.ne', sq]
          _ = n * ((Y.card : ℝ) * (1 - (Y.card : ℝ) / n)) := by ring
  rw [hparseval_X, hparseval_Y] at hcs
  have hsqrt_cs : ∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ),
      ‖∑ x ∈ X, χ (x : F)‖ * ‖∑ y ∈ Y, χ (y : F)‖ ≤
      n * (Real.sqrt ((X.card : ℝ) * (1 - (X.card : ℝ) / n)) *
        Real.sqrt ((Y.card : ℝ) * (1 - (Y.card : ℝ) / n))) := by
    have hnn_sum : 0 ≤ ∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ),
        ‖∑ x ∈ X, χ (x : F)‖ * ‖∑ y ∈ Y, χ (y : F)‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hXnn : 0 ≤ (X.card : ℝ) * (1 - (X.card : ℝ) / n) := by
      have : (X.card : ℝ) ≤ n := by
        dsimp only [n]
        exact_mod_cast (Finset.card_le_univ X)
      have : (X.card : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr this
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr this)
    have hYnn : 0 ≤ (Y.card : ℝ) * (1 - (Y.card : ℝ) / n) := by
      have : (Y.card : ℝ) ≤ n := by
        dsimp only [n]
        exact_mod_cast (Finset.card_le_univ Y)
      have : (Y.card : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr this
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr this)
    rw [← Real.sqrt_sq hnn_sum]; refine (Real.sqrt_le_sqrt hcs).trans_eq ?_
    rw [show (n * ((X.card : ℝ) * (1 - (X.card : ℝ) / n))) *
          (n * ((Y.card : ℝ) * (1 - (Y.card : ℝ) / n))) =
        n ^ 2 * (((X.card : ℝ) * (1 - (X.card : ℝ) / n)) *
          ((Y.card : ℝ) * (1 - (Y.card : ℝ) / n))) by ring]
    rw [Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn_pos.le,
      Real.sqrt_mul hXnn]
  have hΛ_nonneg : 0 ≤ Λ ∨
      Real.sqrt ((X.card : ℝ) * (1 - (X.card : ℝ) / n)) *
        Real.sqrt ((Y.card : ℝ) * (1 - (Y.card : ℝ) / n)) = 0 := by
    by_cases hcard1 : Fintype.card Fˣ ≤ 1
    · right
      have hXc : X.card ≤ 1 := (Finset.card_le_univ X).trans hcard1
      have hn1 : n = 1 := by
        have : Fintype.card Fˣ = 1 := le_antisymm hcard1 Fintype.card_pos; simp [n, this]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hXc with h0 | h1
      · rw [h0]; simp
      · rw [h1, hn1]; simp
    · left
      have hgt1 : 1 < Fintype.card (MulChar F ℂ) := by
        rw [mulChar_card_eq_units]; exact not_le.mp hcard1
      obtain ⟨χ, hχ⟩ := Fintype.exists_ne_of_one_lt_card hgt1 (1 : MulChar F ℂ)
      exact (norm_nonneg _).trans (hΛ χ hχ)
  rcases hΛ_nonneg with hΛ0 | hzero
  · have := (mul_le_mul_of_nonneg_left hsqrt_cs hΛ0).trans' htri
    calc (1 / n) * ‖∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ),
          fhat χ * (∑ x ∈ X, star (χ (x : F))) * (∑ y ∈ Y, star (χ (y : F)))‖
        ≤ (1 / n) * (Λ * (n * (Real.sqrt ((X.card : ℝ) * (1 - (X.card : ℝ) / n)) *
            Real.sqrt ((Y.card : ℝ) * (1 - (Y.card : ℝ) / n))))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = Λ * Real.sqrt ((X.card : ℝ) * (1 - (X.card : ℝ) / n)) *
            Real.sqrt ((Y.card : ℝ) * (1 - (Y.card : ℝ) / n)) := by
          calc (1 / n) * (Λ * (n * (Real.sqrt ((X.card : ℝ) * (1 - (X.card : ℝ) / n)) *
                Real.sqrt ((Y.card : ℝ) * (1 - (Y.card : ℝ) / n)))))
              = ((1 / n) * n) * Λ * (Real.sqrt ((X.card : ℝ) * (1 - (X.card : ℝ) / n)) *
                Real.sqrt ((Y.card : ℝ) * (1 - (Y.card : ℝ) / n))) := by ring
            _ = Λ * Real.sqrt ((X.card : ℝ) * (1 - (X.card : ℝ) / n)) *
                Real.sqrt ((Y.card : ℝ) * (1 - (Y.card : ℝ) / n)) := by
              rw [one_div_mul_cancel hn_pos.ne', one_mul, mul_assoc]
  · have hS0 : ∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ),
        ‖∑ x ∈ X, χ (x : F)‖ * ‖∑ y ∈ Y, χ (y : F)‖ = 0 := by
      have hnn : 0 ≤ ∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ),
          ‖∑ x ∈ X, χ (x : F)‖ * ‖∑ y ∈ Y, χ (y : F)‖ :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hle : ∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ),
          ‖∑ x ∈ X, χ (x : F)‖ * ‖∑ y ∈ Y, χ (y : F)‖ ≤ 0 := by
        rw [hzero, mul_zero] at hsqrt_cs; exact hsqrt_cs
      exact le_antisymm hle hnn
    have hnorm0 : ‖∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ),
        fhat χ * (∑ x ∈ X, star (χ (x : F))) * (∑ y ∈ Y, star (χ (y : F)))‖ ≤ 0 := by
      rw [hS0, mul_zero] at htri; exact htri
    have hle0 : (1 / n) * ‖∑ χ ∈ Finset.univ.erase (1 : MulChar F ℂ),
        fhat χ * (∑ x ∈ X, star (χ (x : F))) * (∑ y ∈ Y, star (χ (y : F)))‖ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hnorm0
    rw [mul_assoc, hzero, mul_zero]; exact hle0
noncomputable def indP (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) (x : F) : ℝ :=
  if x = 0 then 0 else if ∃ y : Fˣ, (y : F) ^ p = x then 0 else 1
noncomputable def indE (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (E : Finset ℕ) (x : F) : ℝ :=
  if x = 0 then 0 else ∏ p ∈ E, indP F p x
noncomputable def theta (E : Finset ℕ) : ℝ :=
  ∏ p ∈ E, (1 - 1 / (p : ℝ))
noncomputable def sieveDelta (S : Finset ℕ) : ℝ :=
  1 - ∑ p ∈ S, (1 / (p : ℝ))
noncomputable def ctSieve (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (E S : Finset ℕ) (x : F) : ℝ :=
  if S = ∅ then indE F E x
  else (∑ p ∈ S, indE F (insert p E) x) - ((S.card : ℝ) - 1) * indE F E x
noncomputable def K_CHT (E S : Finset ℕ) : ℝ :=
  if S = ∅ then (2 : ℝ) ^ E.card - 1
  else (2 : ℝ) ^ E.card * (((S.card : ℝ) - 1) / sieveDelta S + 2) - 1
noncomputable def L_CHT (F : Type*) [Fintype F] (E S : Finset ℕ) : ℝ :=
  K_CHT E S * Real.sqrt (Fintype.card F) + 1
noncomputable def L_E (F : Type*) [Fintype F] (E : Finset ℕ) : ℝ :=
  ((2 : ℝ) ^ E.card - 1) * Real.sqrt (Fintype.card F) + 1
private lemma sum_add_zero_units {F M : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommMonoid M] (f : F → M) :
    ∑ x : F, f x = f 0 + ∑ u : Fˣ, f (u : F) := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : F))]; congr 1
  symm
  refine Finset.sum_bij (fun u _ => (u : F)) ?_ ?_ ?_ ?_
  · intro u _; simp [u.ne_zero]
  · intro u v _ _ huv; exact Units.ext huv
  · intro x hx; exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl
private lemma norm_twisted_sum_one_eq_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a0 : Fˣ) {χ : MulChar F ℂ} (hχ : χ ≠ 1) :
    ‖∑ u : Fˣ, (1 : MulChar F ℂ) ((u : F) + a0) * χ (u : F)‖ = 1 := by
  have hsum0 : ∑ u : Fˣ, χ (u : F) = 0 := by
    have h := χ.sum_eq_zero_of_ne_one hχ
    rw [sum_add_zero_units, χ.map_zero, zero_add] at h; exact h
  have hsub : ∑ u : Fˣ, (1 : MulChar F ℂ) ((u : F) + a0) * χ (u : F) = -χ ((-a0 : Fˣ) : F) := by
    have hsplit : ∀ u : Fˣ, (1 : MulChar F ℂ) ((u : F) + a0) * χ (u : F) =
        χ (u : F) - (if u = -a0 then χ (u : F) else 0) := by
      intro u
      by_cases hu : (u : F) + (a0 : F) = 0
      · have heq : u = -a0 := Units.ext (eq_neg_of_add_eq_zero_left hu)
        rw [hu, MulChar.map_zero, zero_mul, ite_eq_left heq, sub_self]
      · have hne : u ≠ -a0 := fun h => hu (by simp [h])
        simp [MulChar.one_apply (Ne.isUnit hu), hne]
    simp_rw [hsplit, Finset.sum_sub_distrib, hsum0, zero_sub, Finset.sum_ite_eq',
      Finset.mem_univ, ite_eq_left]
  rw [hsub, norm_neg]; exact mulChar_unit_norm_one χ (-a0)
private lemma mulChar_orderOf_eval_gen {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {χ₁ : MulChar F ℂ} (hχ₁ : orderOf χ₁ = Fintype.card Fˣ)
    {g : Fˣ} (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) :
    orderOf (χ₁ (g : F)) = Fintype.card Fˣ := by
  refine orderOf_eq_of_pow_and_pow_div_prime Fintype.card_pos ?_ ?_
  · rw [← MulChar.pow_apply' χ₁ Fintype.card_ne_zero, ← hχ₁, pow_orderOf_eq_one,
      MulChar.one_apply g.isUnit]
  · intro p hp hpdvd hpow
    have hd_ne : Fintype.card Fˣ / p ≠ 0 :=
      Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd Fintype.card_pos hpdvd⟩
    have hχpow : χ₁ ^ (Fintype.card Fˣ / p) = 1 := by
      refine MulChar.ext fun u => ?_; obtain ⟨k, hk⟩ := hg u
      have hxu : (u : F) = ((g ^ k : Fˣ) : F) := congrArg Units.val hk.symm
      have hmz : χ₁ ((g : F) ^ k) = (χ₁ (g : F)) ^ k :=
        map_zpow₀ χ₁.toMonoidWithZeroHom (g : F) k
      rw [hxu, MulChar.pow_apply' χ₁ hd_ne, MulChar.one_apply (g ^ k).isUnit,
        Units.val_zpow_eq_zpow_val, hmz, ← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul,
        zpow_natCast, hpow, one_zpow]
    have hdvd : orderOf χ₁ ∣ Fintype.card Fˣ / p := orderOf_dvd_of_pow_eq_one hχpow
    rw [hχ₁] at hdvd
    exact Nat.not_le_of_lt (Nat.div_lt_self Fintype.card_pos hp.one_lt)
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hpdvd) hp.pos) hdvd)
private lemma indP_eq_char_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype (MulChar F ℂ)] {p : ℕ} (hp : p ∈ (Fintype.card Fˣ).primeFactors) :
    let Hp : Finset (MulChar F ℂ) := Finset.univ.filter (fun ψ => ψ ^ p = 1)
    Hp.card = p ∧
    (∀ ψ ∈ Hp.erase 1, orderOf ψ = p) ∧
    (∀ x : F, (indP F p x : ℂ) =
      (1 - 1 / (p : ℂ)) * (1 : MulChar F ℂ) x -
        (1 / (p : ℂ)) * ∑ ψ ∈ Hp.erase 1, ψ x) := by
  intro Hp; have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ Fintype.card Fˣ := Nat.dvd_of_mem_primeFactors hp
  have hp_pos : 0 < p := hp_prime.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  obtain ⟨χ₁, hχ₁⟩ := MulChar.exists_mulChar_orderOf_eq_card_units F
    (Complex.isPrimitiveRoot_exp _ Fintype.card_ne_zero)
  let n := Fintype.card Fˣ
  let m := n / p
  have hm_mul : m * p = n := Nat.div_mul_cancel hp_dvd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hp_dvd) hp_pos
  have hcyc_χ₁ : ∀ ψ : MulChar F ℂ, ∃ k < n, χ₁ ^ k = ψ := by
    have hcard : Nat.card (Subgroup.zpowers χ₁) = Nat.card (MulChar F ℂ) := by
      rw [Nat.card_zpowers, hχ₁, Nat.card_eq_fintype_card, mulChar_card_eq_units]
    have htop : Subgroup.zpowers χ₁ = ⊤ :=
      Subgroup.eq_top_of_card_eq _ hcard
    intro ψ; have hmem : ψ ∈ Subgroup.zpowers χ₁ := htop ▸ Subgroup.mem_top ψ
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hord : (0 : ℤ) < (n : ℤ) := by exact_mod_cast Fintype.card_pos (α := Fˣ)
    refine ⟨(z % (n : ℤ)).toNat, ?_, ?_⟩
    · have hlt := Int.emod_lt_of_pos z hord
      have hnn := Int.emod_nonneg z hord.ne'; omega
    · rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z hord.ne')]
      have hmod : χ₁ ^ (z % (n : ℤ)) = χ₁ ^ z := by
        dsimp only [n]; rw [← zpow_mod_orderOf χ₁ z, hχ₁]
      rw [hmod, hz]
  let f : Fin p → MulChar F ℂ := fun j => χ₁ ^ (j.val * m)
  have hf_inj : Function.Injective f := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (le_of_not_ge hle)).symm
    have h1 : χ₁ ^ ((j.val - i.val) * m) = 1 := by
      have hadd : i.val * m + (j.val - i.val) * m = j.val * m := by
        rw [← add_mul, Nat.add_sub_cancel' hle]
      have : f i * χ₁ ^ ((j.val - i.val) * m) = f j := by dsimp [f]; rw [← pow_add, hadd]
      rw [hij] at this; exact mul_left_cancel (a := f j) (by simpa using this)
    have hdvd : n ∣ (j.val - i.val) * m := by
      dsimp only [n]; rw [← hχ₁]; exact orderOf_dvd_of_pow_eq_one h1
    rw [← hm_mul, mul_comm m p] at hdvd
    have hdvd_p : p ∣ j.val - i.val := (Nat.mul_dvd_mul_iff_right hm_pos).mp hdvd
    have hlt : j.val - i.val < p := by omega
    have hzero : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_p hlt
    exact Fin.ext (by omega)
  have hHp_eq : Hp = Finset.univ.image f := by
    ext ψ
    simp only [Hp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; constructor
    · intro hψ
      obtain ⟨k, hkn, rfl⟩ := hcyc_χ₁ ψ
      have hdvd : n ∣ k * p := by
        dsimp only [n]; rw [← hχ₁]; refine orderOf_dvd_of_pow_eq_one ?_
        rw [← pow_mul] at hψ; exact hψ
      rw [← hm_mul] at hdvd; have hmk : m ∣ k := (Nat.mul_dvd_mul_iff_right hp_pos).mp hdvd
      obtain ⟨j, rfl⟩ := hmk
      have hj : j < p := by
        by_contra hge
        have : n ≤ m * j := by rw [← hm_mul]; exact Nat.mul_le_mul_left m (le_of_not_gt hge)
        omega
      exact ⟨⟨j, hj⟩, by dsimp [f]; rw [mul_comm]⟩
    · rintro ⟨j, rfl⟩
      dsimp [f]; rw [← pow_mul, mul_assoc, hm_mul]; dsimp only [n]
      rw [mul_comm (j : ℕ), pow_mul, ← hχ₁, pow_orderOf_eq_one, one_pow]
  have hcard_Hp : Hp.card = p := by
    rw [hHp_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hord_Hp : ∀ ψ ∈ Hp.erase 1, orderOf ψ = p := by
    intro ψ hψ; have hne : ψ ≠ 1 := (Finset.mem_erase.mp hψ).1
    have hpow : ψ ^ p = 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hψ).2).2
    have : Fact p.Prime := ⟨hp_prime⟩; exact orderOf_eq_prime hpow hne
  refine ⟨hcard_Hp, hord_Hp, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [indP, MulChar.map_zero]
  · let u : Fˣ := Units.mk0 x hx
    have hux : (u : F) = x := rfl; rw [← hux, MulChar.one_apply u.isUnit]
    have h1_mem : (1 : MulChar F ℂ) ∈ Hp := by simp [Hp]
    have hsum_split : ∑ ψ ∈ Hp, ψ (u : F) = 1 + ∑ ψ ∈ Hp.erase 1, ψ (u : F) := by
      rw [← Finset.add_sum_erase Hp (fun ψ : MulChar F ℂ => ψ (u : F)) h1_mem,
        MulChar.one_apply u.isUnit]
    by_cases hpow_u : ∃ y : Fˣ, (y : F) ^ p = (u : F)
    · have hind : indP F p (u : F) = 0 := by
        simp [indP, u.ne_zero, hpow_u]
      have hsum_p : ∑ ψ ∈ Hp, ψ (u : F) = (p : ℂ) := by
        obtain ⟨y, hy⟩ := hpow_u
        have hterm : ∀ ψ ∈ Hp, ψ (u : F) = 1 := by
          intro ψ hψ; have hψp : ψ ^ p = 1 := (Finset.mem_filter.mp hψ).2
          rw [← hy, map_pow, ← MulChar.pow_apply' ψ hp_prime.ne_zero, hψp,
            MulChar.one_apply y.isUnit]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_Hp, nsmul_eq_mul, mul_one]
      rw [hsum_p] at hsum_split
      have herase : ∑ ψ ∈ Hp.erase 1, ψ (u : F) = (p : ℂ) - 1 := by linear_combination -hsum_split
      rw [hind, herase]; push_cast; field_simp [hp_ne]; ring
    · have hind : indP F p (u : F) = 1 := by
        simp [indP, u.ne_zero, hpow_u]
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hgu : u ∈ Subgroup.zpowers g := hg u; obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hgu
      have hndvd : ¬ (p ∣ k.natAbs) := by
        intro hdvd; have hkdvd : (p : ℤ) ∣ k := Int.natCast_dvd.mpr hdvd; obtain ⟨r, rfl⟩ := hkdvd
        apply hpow_u; refine ⟨g ^ r, ?_⟩; rw [Units.val_zpow_eq_zpow_val]
        calc ((g : F) ^ r) ^ p = (g : F) ^ (r * (p : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
          _ = (g : F) ^ ((p : ℤ) * r) := by rw [mul_comm]
          _ = ((g ^ ((p : ℤ) * r) : Fˣ) : F) := by rw [Units.val_zpow_eq_zpow_val]
          _ = (u : F) := by rw [hk]
      let ψ₀ : MulChar F ℂ := f ⟨1, hp_prime.one_lt⟩
      have hψ₀_mem : ψ₀ ∈ Hp := by
        rw [hHp_eq]; exact Finset.mem_image_of_mem f (Finset.mem_univ _)
      have hψ₀_ne : ψ₀ (u : F) ≠ 1 := by
        intro heq; have hord_g := mulChar_orderOf_eval_gen hχ₁ (fun y => hg y)
        have hpow_g : (χ₁ (g : F)) ^ ((m : ℤ) * k) = 1 := by
          have h1 : ψ₀ (u : F) = (χ₁ (g : F)) ^ ((m : ℤ) * k) := by
            dsimp [ψ₀, f]
            have hmz : χ₁ ((g : F) ^ k) = (χ₁ (g : F)) ^ k :=
              map_zpow₀ χ₁.toMonoidWithZeroHom (g : F) k
            rw [one_mul, ← hk, Units.val_zpow_eq_zpow_val, MulChar.pow_apply' χ₁ hm_pos.ne',
              hmz, ← zpow_natCast, ← zpow_mul, mul_comm k (m : ℤ)]
          rw [← h1, heq]
        have hpow_abs : (χ₁ (g : F)) ^ (m * k.natAbs) = 1 := by
          rcases Int.natAbs_eq k with hpos | hneg
          · rw [hpos] at hpow_g; exact_mod_cast hpow_g
          · rw [hneg, mul_neg] at hpow_g
            rw [zpow_neg, inv_eq_one] at hpow_g
            exact_mod_cast hpow_g
        have hdvd : n ∣ m * k.natAbs := by
          dsimp only [n]; rw [← hord_g]; exact orderOf_dvd_of_pow_eq_one hpow_abs
        rw [← hm_mul] at hdvd; exact hndvd ((Nat.mul_dvd_mul_iff_left hm_pos).mp hdvd)
      have hmul_eq : ψ₀ (u : F) * ∑ ψ ∈ Hp, ψ (u : F) = ∑ ψ ∈ Hp, ψ (u : F) := by
        rw [Finset.mul_sum]; refine Finset.sum_bij (fun ψ _ => ψ₀ * ψ) ?_ ?_ ?_ ?_
        · intro ψ hψ
          simp only [Hp, Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
          have h0 : ψ₀ ^ p = 1 := (Finset.mem_filter.mp hψ₀_mem).2; rw [mul_pow, h0, hψ, mul_one]
        · intro a _ b _ hab; exact mul_left_cancel hab
        · intro ψ hψ
          refine ⟨ψ₀⁻¹ * ψ, ?_, mul_inv_cancel_left ψ₀ ψ⟩
          simp only [Hp, Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
          have h0 : ψ₀ ^ p = 1 := (Finset.mem_filter.mp hψ₀_mem).2
          rw [mul_pow, inv_pow, h0, inv_one, one_mul, hψ]
        · intro ψ _; rw [MulChar.mul_apply]
      have hsum0 : ∑ ψ ∈ Hp, ψ (u : F) = 0 := eq_zero_of_mul_eq_self_left hψ₀_ne hmul_eq
      rw [hsum0] at hsum_split
      have herase : ∑ ψ ∈ Hp.erase 1, ψ (u : F) = -1 := by linear_combination -hsum_split
      rw [hind, herase]; push_cast; field_simp [hp_ne]; ring
private lemma indE_fourier_aux {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a0 : Fˣ) (E : Finset ℕ) (hE : E ⊆ (Fintype.card Fˣ).primeFactors) :
    ∀ (η χ : MulChar F ℂ), χ ≠ 1 → Nat.Coprime (orderOf η) (∏ p ∈ E, p) →
      ‖∑ u : Fˣ, η ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)‖ ≤
        if η = 1 then theta E * (((2 : ℝ) ^ E.card - 1) * Real.sqrt (Fintype.card F) + 1)
        else theta E * (2 : ℝ) ^ E.card * Real.sqrt (Fintype.card F) := by
  classical
  let : Fintype (MulChar F ℂ) := Fintype.ofFinite (MulChar F ℂ)
  induction E using Finset.induction_on with
  | empty =>
    intro η χ hχ _
    have hind : ∀ x : F, (indE F ∅ x : ℂ) = (1 : MulChar F ℂ) x := by
      intro x
      by_cases hx : x = 0
      · simp [indE, hx, MulChar.map_zero]
      · simp [indE, hx, MulChar.one_apply (Ne.isUnit hx)]
    have hsum_eq : ∑ u : Fˣ, η ((u : F) + a0) * (indE F ∅ ((u : F) + a0) : ℂ) * χ (u : F) =
        ∑ u : Fˣ, η ((u : F) + a0) * χ (u : F) := by
      refine Finset.sum_congr rfl fun u _ => ?_; rw [hind, ← MulChar.mul_apply, mul_one]
    rw [hsum_eq]
    simp only [theta, Finset.prod_empty, Finset.card_empty, pow_zero, sub_self, zero_mul,
      zero_add, mul_one, one_mul]
    split_ifs with hη
    · subst hη; exact (norm_twisted_sum_one_eq_one a0 hχ).le
    · simp_rw [add_comm _ (a0 : F)]
      rw [norm_twisted_sum_eq_jacobi a0]; exact (norm_jacobiSum_le_sqrt hχ).2
  | @insert p E hpE ih =>
    intro η χ hχ hcop
    have hp_mem : p ∈ (Fintype.card Fˣ).primeFactors :=
      hE (Finset.mem_insert_self p E)
    have hE' : E ⊆ (Fintype.card Fˣ).primeFactors :=
      Finset.Subset.trans (Finset.subset_insert p E) hE
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
    rw [Finset.prod_insert hpE] at hcop
    have hcop_p : Nat.Coprime (orderOf η) p := hcop.of_dvd_right (dvd_mul_right _ _)
    have hcop_E : Nat.Coprime (orderOf η) (∏ r ∈ E, r) :=
      hcop.of_dvd_right (dvd_mul_left _ _)
    obtain ⟨hcard_Hp, hord_Hp, hindP⟩ := indP_eq_char_sum hp_mem
    set Hp : Finset (MulChar F ℂ) := Finset.univ.filter (fun ψ => ψ ^ p = 1)
    have h1_mem : (1 : MulChar F ℂ) ∈ Hp := by simp [Hp]
    have hcard_erase : (Hp.erase 1).card = p - 1 := by
      rw [Finset.card_erase_of_mem h1_mem, hcard_Hp]
    have hind_ins : ∀ x : F,
        (indE F (insert p E) x : ℂ) =
          ((1 - 1 / (p : ℂ)) * (1 : MulChar F ℂ) x -
            (1 / (p : ℂ)) * ∑ ψ ∈ Hp.erase 1, ψ x) * (indE F E x : ℂ) := by
      intro x
      by_cases hx : x = 0
      · simp [indE, hx]
      · simp only [indE, hx, ↓reduceIte, Finset.prod_insert hpE, Complex.ofReal_mul]
        rw [hindP x]
    have hdecomp :
        ∑ u : Fˣ, η ((u : F) + a0) * (indE F (insert p E) ((u : F) + a0) : ℂ) * χ (u : F) =
          (1 - 1 / (p : ℂ)) *
            ∑ u : Fˣ, η ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F) -
          (1 / (p : ℂ)) * ∑ ψ ∈ Hp.erase 1,
            ∑ u : Fˣ, (η * ψ) ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F) := by
      simp_rw [hind_ins]
      have hterm : ∀ u : Fˣ, η ((u : F) + a0) * (((1 - 1 / (p : ℂ)) *
            (1 : MulChar F ℂ) ((u : F) + a0) - 1 / (p : ℂ) * ∑ ψ ∈ Hp.erase 1, ψ ((u : F) + a0)) *
            (indE F E ((u : F) + a0) : ℂ)) * χ (u : F) =
          (1 - 1 / (p : ℂ)) * (η ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)) -
          (1 / (p : ℂ)) * ∑ ψ ∈ Hp.erase 1,
            ((η * ψ) ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)) := by
        intro u
        have h1_mul : η ((u : F) + a0) * (1 : MulChar F ℂ) ((u : F) + a0) =
            η ((u : F) + a0) := by
          rw [← MulChar.mul_apply, mul_one]
        calc η ((u : F) + a0) * (((1 - 1 / (p : ℂ)) *
              (1 : MulChar F ℂ) ((u : F) + a0) - 1 / (p : ℂ) * ∑ ψ ∈ Hp.erase 1, ψ ((u : F) + a0)) *
              (indE F E ((u : F) + a0) : ℂ)) * χ (u : F)
            = (1 - 1 / (p : ℂ)) * ((η ((u : F) + a0) * (1 : MulChar F ℂ) ((u : F) + a0)) *
                (indE F E ((u : F) + a0) : ℂ) * χ (u : F)) -
              (1 / (p : ℂ)) * ∑ ψ ∈ Hp.erase 1,
                ((η ((u : F) + a0) * ψ ((u : F) + a0)) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F))
                    := by
              simp only [sub_mul, mul_sub, Finset.mul_sum, Finset.sum_mul]; ring_nf
          _ = (1 - 1 / (p : ℂ)) * (η ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)) -
              (1 / (p : ℂ)) * ∑ ψ ∈ Hp.erase 1,
                ((η * ψ) ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)) := by
              simp_rw [h1_mul, MulChar.mul_apply]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; congr 1
      congr 1; exact Finset.sum_comm
    rw [hdecomp]
    have hnorm_tri : ‖(1 - 1 / (p : ℂ)) *
          ∑ u : Fˣ, η ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F) -
        (1 / (p : ℂ)) * ∑ ψ ∈ Hp.erase 1,
          ∑ u : Fˣ, (η * ψ) ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)‖ ≤
        (1 - 1 / (p : ℝ)) *
          ‖∑ u : Fˣ, η ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)‖ +
        (1 / (p : ℝ)) * ∑ ψ ∈ Hp.erase 1,
          ‖∑ u : Fˣ, (η * ψ) ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)‖ := by
      have h1p : ‖(1 - 1 / (p : ℂ))‖ = 1 - 1 / (p : ℝ) := by
        have hre : (1 - 1 / (p : ℂ)) = ((1 - 1 / (p : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [hre, Complex.norm_real, Real.norm_of_nonneg]
        have : (1 : ℝ) / p ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hp_prime.one_lt.le)
        linarith
      have h1p' : ‖(1 / (p : ℂ))‖ = 1 / (p : ℝ) := by
        have hre : (1 / (p : ℂ)) = ((1 / (p : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [hre, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul, h1p, h1p']
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity))
    have hψ_bound : ∀ ψ ∈ Hp.erase 1,
        ‖∑ u : Fˣ, (η * ψ) ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)‖ ≤
          theta E * (2 : ℝ) ^ E.card * Real.sqrt (Fintype.card F) := by
      intro ψ hψ; have hordψ : orderOf ψ = p := hord_Hp ψ hψ
      have hcop_pE : Nat.Coprime p (∏ r ∈ E, r) := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (hE' hr)
        exact hp_prime.coprime_iff_not_dvd.mpr fun h =>
          hpE ((hr_prime.dvd_iff_eq hp_prime.ne_one).mp h ▸ hr)
      have hcop_ηψ : Nat.Coprime (orderOf (η * ψ)) (∏ r ∈ E, r) := by
        have hpow_ηψ : (η * ψ) ^ (orderOf η * orderOf ψ) = 1 := by
          rw [mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul,
            mul_comm (orderOf η), pow_mul, pow_orderOf_eq_one, one_pow]
        exact (hcop_E.mul_left (hordψ ▸ hcop_pE)).of_dvd_left (orderOf_dvd_of_pow_eq_one hpow_ηψ)
      have hne1 : η * ψ ≠ 1 := by
        intro heq; have hinv : ψ = η⁻¹ := eq_inv_of_mul_eq_one_right heq
        have hord_eq : orderOf η = p := by rw [← hordψ, hinv, orderOf_inv]
        rw [hord_eq, Nat.coprime_self] at hcop_p; exact hp_prime.ne_one hcop_p
      have hih := ih hE' (η * ψ) χ hχ hcop_ηψ
      simpa [hne1] using hih
    have hsum_ψ : ∑ ψ ∈ Hp.erase 1,
        ‖∑ u : Fˣ, (η * ψ) ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)‖ ≤
        ((p : ℝ) - 1) * (theta E * (2 : ℝ) ^ E.card * Real.sqrt (Fintype.card F)) := by
      calc ∑ ψ ∈ Hp.erase 1,
            ‖∑ u : Fˣ, (η * ψ) ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)‖
          ≤ ∑ _ψ ∈ Hp.erase 1, theta E * (2 : ℝ) ^ E.card * Real.sqrt (Fintype.card F) :=
            Finset.sum_le_sum hψ_bound
        _ = ((p : ℝ) - 1) * (theta E * (2 : ℝ) ^ E.card * Real.sqrt (Fintype.card F)) := by
            rw [Finset.sum_const, hcard_erase, nsmul_eq_mul,
              Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one]
    have h1p_nonneg : 0 ≤ 1 - 1 / (p : ℝ) := by
      have : (1 : ℝ) / p ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hp_prime.one_lt.le)
      linarith
    have htheta_ins : theta (insert p E) = (1 - 1 / (p : ℝ)) * theta E := by
      rw [theta, Finset.prod_insert hpE]; rfl
    have hih_η := ih hE' η χ hχ hcop_E
    split_ifs at hih_η ⊢ with hη
    · have h1 := mul_le_mul_of_nonneg_left hih_η h1p_nonneg
      have h2 := mul_le_mul_of_nonneg_left hsum_ψ (by positivity : (0 : ℝ) ≤ 1 / p)
      refine hnorm_tri.trans ((add_le_add h1 h2).trans_eq ?_)
      rw [htheta_ins, Finset.card_insert_of_notMem hpE, pow_succ]
      have hp_ne' : (p : ℝ) ≠ 0 := hp_pos.ne'; field_simp [hp_ne']; ring
    · have h1 := mul_le_mul_of_nonneg_left hih_η h1p_nonneg
      have h2 := mul_le_mul_of_nonneg_left hsum_ψ (by positivity : (0 : ℝ) ≤ 1 / p)
      refine hnorm_tri.trans ((add_le_add h1 h2).trans_eq ?_)
      rw [htheta_ins, Finset.card_insert_of_notMem hpE, pow_succ]
      have hp_ne' : (p : ℝ) ≠ 0 := hp_pos.ne'; field_simp [hp_ne']; ring
private lemma indE_sum_all_aux {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (E : Finset ℕ) (hE : E ⊆ (Fintype.card Fˣ).primeFactors) :
    ∀ η : MulChar F ℂ, Nat.Coprime (orderOf η) (∏ p ∈ E, p) →
      (∑ x : F, η x * (indE F E x : ℂ)) =
        if η = 1 then (theta E * (Fintype.card Fˣ : ℝ) : ℂ) else 0 := by
  classical
  let : Fintype (MulChar F ℂ) := Fintype.ofFinite (MulChar F ℂ)
  induction E using Finset.induction_on with
  | empty =>
    intro η _
    have hind : ∀ x : F, (indE F ∅ x : ℂ) = (1 : MulChar F ℂ) x := by
      intro x
      by_cases hx : x = 0
      · simp [indE, hx, MulChar.map_zero]
      · simp [indE, hx, MulChar.one_apply (Ne.isUnit hx)]
    simp_rw [hind, ← MulChar.mul_apply, mul_one]
    split_ifs with hη
    · subst hη
      rw [sum_add_zero_units]; simp [theta, MulChar.map_zero]
    · exact η.sum_eq_zero_of_ne_one hη
  | @insert p E hpE ih =>
    intro η hcop
    have hp_mem : p ∈ (Fintype.card Fˣ).primeFactors := hE (Finset.mem_insert_self p E)
    have hE' : E ⊆ (Fintype.card Fˣ).primeFactors :=
      Finset.Subset.trans (Finset.subset_insert p E) hE
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    rw [Finset.prod_insert hpE] at hcop
    have hcop_p : Nat.Coprime (orderOf η) p := hcop.of_dvd_right (dvd_mul_right _ _)
    have hcop_E : Nat.Coprime (orderOf η) (∏ r ∈ E, r) :=
      hcop.of_dvd_right (dvd_mul_left _ _)
    obtain ⟨_, hord_Hp, hindP⟩ := indP_eq_char_sum hp_mem
    set Hp : Finset (MulChar F ℂ) := Finset.univ.filter (fun ψ => ψ ^ p = 1)
    have hind_ins : ∀ x : F,
        (indE F (insert p E) x : ℂ) =
          ((1 - 1 / (p : ℂ)) * (1 : MulChar F ℂ) x -
            (1 / (p : ℂ)) * ∑ ψ ∈ Hp.erase 1, ψ x) * (indE F E x : ℂ) := by
      intro x
      by_cases hx : x = 0
      · simp [indE, hx]
      · simp only [indE, hx, ↓reduceIte, Finset.prod_insert hpE, Complex.ofReal_mul]
        rw [hindP x]
    have hdecomp : ∑ x : F, η x * (indE F (insert p E) x : ℂ) =
        (1 - 1 / (p : ℂ)) * ∑ x : F, η x * (indE F E x : ℂ) -
        (1 / (p : ℂ)) * ∑ ψ ∈ Hp.erase 1, ∑ x : F, (η * ψ) x * (indE F E x : ℂ) := by
      have hterm : ∀ x : F, η x * (indE F (insert p E) x : ℂ) =
          (1 - 1 / (p : ℂ)) * (η x * (indE F E x : ℂ)) -
          (1 / (p : ℂ)) * ∑ ψ ∈ Hp.erase 1, ((η * ψ) x * (indE F E x : ℂ)) := by
        intro x; rw [hind_ins x]
        have h1_mul : η x * (1 : MulChar F ℂ) x = η x := by rw [← MulChar.mul_apply, mul_one]
        calc η x * (((1 - 1 / (p : ℂ)) * (1 : MulChar F ℂ) x -
              1 / (p : ℂ) * ∑ ψ ∈ Hp.erase 1, ψ x) * (indE F E x : ℂ))
            = (1 - 1 / (p : ℂ)) * ((η x * (1 : MulChar F ℂ) x) * (indE F E x : ℂ)) -
              (1 / (p : ℂ)) * ∑ ψ ∈ Hp.erase 1, ((η x * ψ x) * (indE F E x : ℂ)) := by
              simp only [sub_mul, mul_sub, Finset.mul_sum, Finset.sum_mul]; ring_nf
          _ = (1 - 1 / (p : ℂ)) * (η x * (indE F E x : ℂ)) -
              (1 / (p : ℂ)) * ∑ ψ ∈ Hp.erase 1, ((η * ψ) x * (indE F E x : ℂ)) := by
              simp_rw [h1_mul, MulChar.mul_apply]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; congr 1
      congr 1; exact Finset.sum_comm
    have hψ0 : ∀ ψ ∈ Hp.erase 1, ∑ x : F, (η * ψ) x * (indE F E x : ℂ) = 0 := by
      intro ψ hψ; have hordψ : orderOf ψ = p := hord_Hp ψ hψ
      have hcop_pE : Nat.Coprime p (∏ r ∈ E, r) := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (hE' hr)
        exact hp_prime.coprime_iff_not_dvd.mpr fun h =>
          hpE ((hr_prime.dvd_iff_eq hp_prime.ne_one).mp h ▸ hr)
      have hcop_ηψ : Nat.Coprime (orderOf (η * ψ)) (∏ r ∈ E, r) := by
        have hpow_ηψ : (η * ψ) ^ (orderOf η * orderOf ψ) = 1 := by
          rw [mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul,
            mul_comm (orderOf η), pow_mul, pow_orderOf_eq_one, one_pow]
        exact (hcop_E.mul_left (hordψ ▸ hcop_pE)).of_dvd_left (orderOf_dvd_of_pow_eq_one hpow_ηψ)
      have hne1 : η * ψ ≠ 1 := by
        intro heq
        have hord_eq : orderOf η = p := by rw [← hordψ, eq_inv_of_mul_eq_one_right heq, orderOf_inv]
        rw [hord_eq, Nat.coprime_self] at hcop_p; exact hp_prime.ne_one hcop_p
      have hih := ih hE' (η * ψ) hcop_ηψ
      simpa [hne1] using hih
    rw [hdecomp, Finset.sum_eq_zero hψ0, mul_zero, sub_zero, ih hE' η hcop_E]
    split_ifs with hη
    · simp only [theta, Finset.prod_insert hpE]; push_cast; ring
    · simp only [mul_zero]
private lemma indE_nonneg {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (E : Finset ℕ) (x : F) : 0 ≤ indE F E x := by
  by_cases hx : x = 0
  · simp [indE, hx]
  · simp only [indE, hx, ↓reduceIte]
    refine Finset.prod_nonneg fun p _ => ?_; dsimp [indP]
    split_ifs <;> norm_num
private lemma indE_le_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (E : Finset ℕ) (x : F) : indE F E x ≤ 1 := by
  by_cases hx : x = 0
  · simp [indE, hx]
  · simp only [indE, hx, ↓reduceIte]
    refine Finset.prod_le_one₀ (fun p _ => ?_) (fun p _ => ?_)
    · dsimp [indP]; split_ifs <;> norm_num
    · dsimp [indP]; split_ifs <;> norm_num
private lemma indE_primeFactors_eq_one_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (x : F) :
    indE F (Fintype.card Fˣ).primeFactors x = 1 ↔ IsPrimitiveRoot x (Fintype.card F - 1) := by
  have hcard : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F; rw [← hcard]
  by_cases hx : x = 0
  · subst hx
    simp only [indE, ↓reduceIte, zero_ne_one, false_iff]; intro h
    have h0 : (0 : F) ^ Fintype.card Fˣ = 1 := h.pow_eq_one
    rw [zero_pow Fintype.card_ne_zero] at h0; exact zero_ne_one h0
  · let u : Fˣ := Units.mk0 x hx
    have hux : (u : F) = x := rfl
    have hind_01 : ∀ p, indP F p x = 0 ∨ indP F p x = 1 := by
      intro p; dsimp [indP]; split_ifs <;> tauto
    have hprod_eq : indE F (Fintype.card Fˣ).primeFactors x = 1 ↔
        ∀ p ∈ (Fintype.card Fˣ).primeFactors, indP F p x = 1 := by
      simp only [indE, hx, ↓reduceIte]; constructor
      · intro h p hp
        by_contra hne
        have h0 : indP F p x = 0 := (hind_01 p).resolve_right hne
        rw [Finset.prod_eq_zero hp h0] at h; exact zero_ne_one h
      · intro h; exact Finset.prod_eq_one h
    rw [hprod_eq]
    have hprim_u : IsPrimitiveRoot x (Fintype.card Fˣ) ↔ orderOf u = Fintype.card Fˣ := by
      constructor
      · intro h
        have hd1 : orderOf u ∣ Fintype.card Fˣ := by
          refine orderOf_dvd_of_pow_eq_one (Units.ext ?_); simp [u]
        have hd2 : Fintype.card Fˣ ∣ orderOf u := by
          refine h.dvd_of_pow_eq_one _ ?_
          have hpow := congrArg (Units.val : Fˣ → F) (pow_orderOf_eq_one u)
          rw [Units.val_pow_eq_pow_val] at hpow; exact hpow
        exact Nat.dvd_antisymm hd1 hd2
      · intro h
        refine ⟨?_, fun l hl => ?_⟩
        · have hpow := congrArg (Units.val : Fˣ → F) (pow_orderOf_eq_one u)
          rwa [Units.val_pow_eq_pow_val, h] at hpow
        · rw [← h]
          exact orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [u] using hl))
    rw [hprim_u]; constructor
    · intro h
      by_contra hne
      have hdvd : orderOf u ∣ Fintype.card Fˣ := orderOf_dvd_card
      have hlt : orderOf u < Fintype.card Fˣ := lt_of_le_of_ne (Nat.le_of_dvd Fintype.card_pos
          hdvd) hne
      have hq_gt : 1 < Fintype.card Fˣ / orderOf u := by
        obtain ⟨q, hq⟩ := hdvd; rw [hq, Nat.mul_div_cancel_left _ (orderOf_pos u)]
        nlinarith [hq]
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hq_gt.ne'
      have hp_mem : p ∈ (Fintype.card Fˣ).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd.trans (Nat.div_dvd_of_dvd hdvd),
          Fintype.card_ne_zero⟩
      have h1 : indP F p x = 1 := h p hp_mem
      have hpow_u : u ^ (Fintype.card Fˣ / p) = 1 := by
        have hord_dvd : orderOf u ∣ Fintype.card Fˣ / p := by
          obtain ⟨q, hq⟩ := hp_dvd
          have : Fintype.card Fˣ = orderOf u * (p * q) := by rw [← hq, Nat.mul_div_cancel' hdvd]
          rw [this, mul_left_comm, Nat.mul_div_cancel_left _ hp_prime.pos]
          exact dvd_mul_right _ _
        exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
      have hgk : g ^ (k * ((Fintype.card Fˣ / p : ℕ) : ℤ)) = 1 := by
        rw [zpow_mul, zpow_natCast, hk, hpow_u]
      have hord_g : orderOf g = Fintype.card Fˣ := by
        rw [← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ => hg x,
          Subgroup.card_top, Nat.card_eq_fintype_card]
      have hdvd_g : (Fintype.card Fˣ : ℤ) ∣ k * ((Fintype.card Fˣ / p : ℕ) : ℤ) := by
        conv_lhs => rw [← hord_g]
        exact_mod_cast (orderOf_dvd_iff_zpow_eq_one.mpr hgk)
      have hm_mul : (Fintype.card Fˣ / p) * p = Fintype.card Fˣ :=
        Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp_mem)
      have hm_pos : (0 : ℤ) < (Fintype.card Fˣ / p : ℕ) := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd Fintype.card_pos
          (Nat.dvd_of_mem_primeFactors hp_mem)) hp_prime.pos
      have hpk : (p : ℤ) ∣ k := by
        have hdvd_m : ((Fintype.card Fˣ / p : ℕ) : ℤ) * (p : ℤ) ∣
            ((Fintype.card Fˣ / p : ℕ) : ℤ) * k := by
          rw [← Nat.cast_mul, hm_mul, mul_comm _ k]; exact hdvd_g
        exact (mul_dvd_mul_iff_left hm_pos.ne').mp hdvd_m
      obtain ⟨r, rfl⟩ := hpk
      have hex : ∃ y : Fˣ, (y : F) ^ p = x := by
        refine ⟨g ^ r, ?_⟩
        rw [← hux, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, hk]
      simp [indP, hx, hex] at h1
    · intro h p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      have hno : ¬ ∃ y : Fˣ, (y : F) ^ p = x := by
        rintro ⟨y, hy⟩; have hyu : y ^ p = u := Units.ext (by simpa [u] using hy)
        have h1 : u ^ (Fintype.card Fˣ / p) = 1 := by
          rw [← hyu, ← pow_mul, Nat.mul_div_cancel' hp_dvd, pow_card_eq_one]
        have hdvd := orderOf_dvd_of_pow_eq_one h1; rw [h] at hdvd
        exact not_le_of_gt (Nat.div_lt_self Fintype.card_pos hp_prime.one_lt)
          (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hp_dvd) hp_prime.pos) hdvd)
      simp [indP, hx, hno]
private lemma indE_primeFactors_le_indE {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {E : Finset ℕ} (hE : E ⊆ (Fintype.card Fˣ).primeFactors) (x : F) :
    indE F (Fintype.card Fˣ).primeFactors x ≤ indE F E x := by
  by_cases hx : x = 0
  · simp [indE, hx]
  · have h01 : ∀ p, indP F p x = 0 ∨ indP F p x = 1 := by
      intro p; dsimp [indP]; split_ifs <;> tauto
    by_cases hprim : indE F (Fintype.card Fˣ).primeFactors x = 1
    · have h1 : ∀ p ∈ (Fintype.card Fˣ).primeFactors, indP F p x = 1 := by
        intro p hp
        by_contra hne
        have h0 := (h01 p).resolve_right hne
        have heq0 : indE F (Fintype.card Fˣ).primeFactors x = 0 := by
          simp only [indE, hx, ↓reduceIte]; exact Finset.prod_eq_zero hp h0
        linarith
      have heq1 : indE F E x = 1 := by
        simp only [indE, hx, ↓reduceIte]; exact Finset.prod_eq_one fun p hp => h1 p (hE hp)
      rw [hprim, heq1]
    · have heq0 : indE F (Fintype.card Fˣ).primeFactors x = 0 := by
        simp only [indE, hx, ↓reduceIte]
        by_contra hne
        have h1 : ∀ p ∈ (Fintype.card Fˣ).primeFactors, indP F p x = 1 := by
          intro p hp
          by_contra hne'
          exact hne (Finset.prod_eq_zero hp ((h01 p).resolve_right hne'))
        exact hprim (by simp only [indE, hx, ↓reduceIte]; exact Finset.prod_eq_one h1)
      rw [heq0]; exact indE_nonneg E x
theorem indE_fourier_bounds {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a0 : Fˣ) (E : Finset ℕ) (hE : E ⊆ (Fintype.card Fˣ).primeFactors) :
    (∑ u : Fˣ, indE F E ((u : F) + a0) ≤ theta E * (Fintype.card Fˣ : ℝ)) ∧
    (∀ χ : MulChar F ℂ, χ ≠ 1 →
      ‖∑ u : Fˣ, (indE F E ((u : F) + a0) : ℂ) * χ (u : F)‖ ≤ theta E * L_E F E) := by
  constructor
  · have hsum := indE_sum_all_aux E hE 1 (by simp)
    simp only [↓reduceIte] at hsum
    have hsplit : ∑ x : F, indE F E x =
        indE F E (a0 : F) + ∑ u : Fˣ, indE F E ((u : F) + a0) := by
      have heq_all : ∑ x : F, indE F E x = ∑ u : F, indE F E (u + (a0 : F)) :=
        (Fintype.sum_equiv (Equiv.addRight (a0 : F))
          (fun u => indE F E (u + (a0 : F))) (fun x => indE F E x) fun _ => rfl).symm
      rw [heq_all, sum_add_zero_units, zero_add]
    have hC_re := congrArg Complex.re hsum
    have hLHS_re : (∑ x : F, (1 : MulChar F ℂ) x * (indE F E x : ℂ)).re =
        ∑ x : F, indE F E x := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = 0
      · simp [indE, hx]
      · simp [MulChar.one_apply (Ne.isUnit hx)]
    have hRHS_re : (theta E * (Fintype.card Fˣ : ℝ) : ℂ).re =
        theta E * (Fintype.card Fˣ : ℝ) := by norm_cast
    rw [hLHS_re, hRHS_re, hsplit] at hC_re; linarith [indE_nonneg E (a0 : F)]
  · intro χ hχ
    have h := indE_fourier_aux a0 E hE 1 χ hχ (by simp); simp only [↓reduceIte] at h
    have h1_ind : ∀ u : Fˣ, (1 : MulChar F ℂ) ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) =
        (indE F E ((u : F) + a0) : ℂ) := by
      intro u
      by_cases hu : (u : F) + (a0 : F) = 0
      · simp [indE, hu]
      · rw [MulChar.one_apply (Ne.isUnit hu), one_mul]
    simp_rw [h1_ind] at h; exact h
theorem ctSieve_fourier_bounds {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a0 : Fˣ) (ha0 : ¬ IsPrimitiveRoot (a0 : F) (Fintype.card F - 1))
    (E S : Finset ℕ) (hdisj : Disjoint E S)
    (hun : E ∪ S = (Fintype.card Fˣ).primeFactors) (hΔ : 0 < sieveDelta S) :
    (∀ x : F, ctSieve F E S x ≤ indE F (Fintype.card Fˣ).primeFactors x) ∧
    (theta E * sieveDelta S * (Fintype.card Fˣ : ℝ) ≤ ∑ u : Fˣ, ctSieve F E S ((u : F) + a0)) ∧
    (∀ χ : MulChar F ℂ, χ ≠ 1 →
      ‖∑ u : Fˣ, (ctSieve F E S ((u : F) + a0) : ℂ) * χ (u : F)‖ ≤
        theta E * sieveDelta S * L_CHT F E S) := by
  classical
  let : Fintype (MulChar F ℂ) := Fintype.ofFinite (MulChar F ℂ)
  have hE : E ⊆ (Fintype.card Fˣ).primeFactors := by rw [← hun]; exact Finset.subset_union_left
  have hS : S ⊆ (Fintype.card Fˣ).primeFactors := by rw [← hun]; exact Finset.subset_union_right
  have hpoint : ∀ x : F, ctSieve F E S x ≤ indE F (Fintype.card Fˣ).primeFactors x := by
    intro x; dsimp [ctSieve]
    split_ifs with hS_empty
    · rw [hS_empty, Finset.union_empty] at hun
      rw [hun]
    · by_cases hx : x = 0
      · simp [indE, hx]
      · have h01 : ∀ p, indP F p x = 0 ∨ indP F p x = 1 := by
          intro p; dsimp [indP]; split_ifs <;> tauto
        have hE01 : indE F E x = 0 ∨ indE F E x = 1 := by
          by_cases h1 : ∀ p ∈ E, indP F p x = 1
          · right; simp only [indE, hx, ↓reduceIte]; exact Finset.prod_eq_one h1
          · left; push Not at h1; obtain ⟨p, hp, hne⟩ := h1
            simp only [indE, hx, ↓reduceIte]
            exact Finset.prod_eq_zero hp ((h01 p).resolve_right hne)
        rcases hE01 with hE0 | hE1
        · have hins0 : ∀ p ∈ S, indE F (insert p E) x = 0 := by
            intro p hp; have hpE : p ∉ E := Finset.disjoint_right.mp hdisj hp
            simp only [indE, hx, ↓reduceIte, Finset.prod_insert hpE]
            have hEprod0 : ∏ r ∈ E, indP F r x = 0 := by simpa [indE, hx] using hE0
            rw [hEprod0, mul_zero]
          rw [Finset.sum_eq_zero hins0, hE0, mul_zero, sub_zero]; exact indE_nonneg _ x
        · by_cases hS1 : ∀ p ∈ S, indP F p x = 1
          · have hins1 : ∀ p ∈ S, indE F (insert p E) x = 1 := by
              intro p hp; have hpE : p ∉ E := Finset.disjoint_right.mp hdisj hp
              simp only [indE, hx, ↓reduceIte, Finset.prod_insert hpE]
              have hEprod1 : ∏ r ∈ E, indP F r x = 1 := by simpa [indE, hx] using hE1
              rw [hS1 p hp, hEprod1, mul_one]
            have hP1 : indE F (Fintype.card Fˣ).primeFactors x = 1 := by
              rw [← hun]; simp only [indE, hx, ↓reduceIte]
              refine Finset.prod_eq_one fun p hp => ?_
              rcases Finset.mem_union.mp hp with hpE | hpS
              · by_contra hne
                have hEprod0 : ∏ r ∈ E, indP F r x = 0 :=
                  Finset.prod_eq_zero hpE ((h01 p).resolve_right hne)
                have : indE F E x = 0 := by simpa [indE, hx] using hEprod0
                linarith
              · exact hS1 p hpS
            rw [Finset.sum_congr rfl hins1, Finset.sum_const, nsmul_eq_mul, mul_one, hE1, mul_one,
              hP1]
            ring_nf; exact le_rfl
          · push Not at hS1
            obtain ⟨p₀, hp₀, hp₀_ne⟩ := hS1
            have hp₀_0 : indP F p₀ x = 0 := (h01 p₀).resolve_right hp₀_ne
            have hins_0 : indE F (insert p₀ E) x = 0 := by
              have hp₀E : p₀ ∉ E := Finset.disjoint_right.mp hdisj hp₀
              simp only [indE, hx, ↓reduceIte, Finset.prod_insert hp₀E, hp₀_0, zero_mul]
            have hsum_le : ∑ p ∈ S, indE F (insert p E) x ≤ (S.card : ℝ) - 1 := by
              rw [← Finset.add_sum_erase S _ hp₀, hins_0, zero_add]
              calc ∑ p ∈ S.erase p₀, indE F (insert p E) x
                  ≤ ∑ _p ∈ S.erase p₀, (1 : ℝ) := Finset.sum_le_sum fun p _ => indE_le_one _ x
                _ = (S.card : ℝ) - 1 := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem hp₀, nsmul_eq_mul, mul_one,
                    Nat.cast_sub (Finset.Nonempty.card_pos ⟨p₀, hp₀⟩), Nat.cast_one]
            rw [hE1, mul_one]; have hnn := indE_nonneg (Fintype.card Fˣ).primeFactors x; linarith
  refine ⟨hpoint, ?_, ?_⟩
  · have ha0_0 : indE F (Fintype.card Fˣ).primeFactors (a0 : F) = 0 := by
      have h01 : indE F (Fintype.card Fˣ).primeFactors (a0 : F) = 0 ∨
          indE F (Fintype.card Fˣ).primeFactors (a0 : F) = 1 := by
        simp only [indE, a0.ne_zero, ↓reduceIte]
        by_cases h : ∀ p ∈ (Fintype.card Fˣ).primeFactors, indP F p (a0 : F) = 1
        · right; exact Finset.prod_eq_one h
        · left; push Not at h; obtain ⟨p, hp, hne⟩ := h
          have hp01 : indP F p (a0 : F) = 0 ∨ indP F p (a0 : F) = 1 := by
            dsimp [indP]; split_ifs <;> tauto
          exact Finset.prod_eq_zero hp (hp01.resolve_right hne)
      exact h01.resolve_right fun h => ha0 ((indE_primeFactors_eq_one_iff (a0 : F)).mp h)
    have hct_a0 : ctSieve F E S (a0 : F) ≤ 0 := (hpoint (a0 : F)).trans_eq ha0_0
    have hct_sum_all : ∑ x : F, ctSieve F E S x = theta E * sieveDelta S * (Fintype.card Fˣ : ℝ) :=
        by
      have hE_all : ∑ x : F, indE F E x = theta E * (Fintype.card Fˣ : ℝ) := by
        have h := congrArg Complex.re (indE_sum_all_aux E hE 1 (by simp))
        simp only [↓reduceIte] at h
        norm_cast at h
        rw [← h, Complex.re_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x = 0
        · simp [indE, hx]
        · simp [MulChar.one_apply (Ne.isUnit hx)]
      dsimp [ctSieve]
      split_ifs with hS_empty
      · simp [hS_empty, sieveDelta, hE_all]
      · have hins_all : ∀ p ∈ S, ∑ x : F, indE F (insert p E) x =
            theta (insert p E) * (Fintype.card Fˣ : ℝ) := by
          intro p hp
          have hE' : insert p E ⊆ (Fintype.card Fˣ).primeFactors :=
            Finset.insert_subset (hS hp) hE
          have h := congrArg Complex.re (indE_sum_all_aux (insert p E) hE' 1 (by simp))
          simp only [↓reduceIte] at h
          norm_cast at h
          rw [← h, Complex.re_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x = 0
          · simp [indE, hx]
          · simp [MulChar.one_apply (Ne.isUnit hx)]
        rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.mul_sum, hE_all]
        have hsum_ins : ∑ p ∈ S, ∑ x : F, indE F (insert p E) x =
            ∑ p ∈ S, (1 - 1 / (p : ℝ)) * theta E * (Fintype.card Fˣ : ℝ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [hins_all p hp, theta, Finset.prod_insert (Finset.disjoint_right.mp hdisj hp)]; rfl
        rw [hsum_ins, ← Finset.sum_mul, ← Finset.sum_mul]; dsimp [sieveDelta]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
    have hsplit : ∑ x : F, ctSieve F E S x =
        ctSieve F E S (a0 : F) + ∑ u : Fˣ, ctSieve F E S ((u : F) + a0) := by
      have heq_all : ∑ x : F, ctSieve F E S x = ∑ u : F, ctSieve F E S (u + (a0 : F)) :=
        (Fintype.sum_equiv (Equiv.addRight (a0 : F))
          (fun u => ctSieve F E S (u + (a0 : F))) (fun x => ctSieve F E S x) fun _ => rfl).symm
      rw [heq_all, sum_add_zero_units, zero_add]
    linarith
  · intro χ hχ
    by_cases hS_empty : S = ∅
    · subst hS_empty
      have hct : ∀ x, ctSieve F E ∅ x = indE F E x := fun x => by simp [ctSieve]
      simp_rw [hct]
      have h := (indE_fourier_bounds a0 E hE).2 χ hχ
      refine h.trans_eq ?_; simp [sieveDelta, L_CHT, K_CHT, L_E]
    · have hdecomp : ∀ x : F, (ctSieve F E S x : ℂ) =
          (sieveDelta S : ℂ) * (indE F E x : ℂ) -
          ∑ p ∈ S, (1 / (p : ℂ)) *
            ∑ ψ ∈ (Finset.univ.filter (fun ψ : MulChar F ℂ => ψ ^ p = 1)).erase 1,
              ψ x * (indE F E x : ℂ) := by
        intro x; dsimp [ctSieve]; rw [ite_eq_right hS_empty]
        by_cases hx : x = 0
        · simp [indE, hx]
        · have hins_eq : ∀ p ∈ S, (indE F (insert p E) x : ℂ) =
              ((1 - 1 / (p : ℂ)) * (1 : MulChar F ℂ) x -
                (1 / (p : ℂ)) *
                  ∑ ψ ∈ (Finset.univ.filter (fun ψ : MulChar F ℂ => ψ ^ p = 1)).erase 1, ψ x) *
              (indE F E x : ℂ) := by
            intro p hp; have hp_mem := hS hp; obtain ⟨_, _, hindP⟩ := indP_eq_char_sum hp_mem
            simp only [indE, hx, ↓reduceIte, Finset.prod_insert (Finset.disjoint_right.mp hdisj hp),
              Complex.ofReal_mul]
            rw [hindP x]
          have h1x : (1 : MulChar F ℂ) x = 1 := MulChar.one_apply (Ne.isUnit hx)
          calc ((∑ p ∈ S, indE F (insert p E) x - ((S.card : ℝ) - 1) * indE F E x : ℝ) : ℂ)
              = (∑ p ∈ S, (indE F (insert p E) x : ℂ)) -
                  (((S.card : ℂ) - 1) * (indE F E x : ℂ)) := by push_cast; rfl
            _ = (∑ p ∈ S, ((1 - 1 / (p : ℂ)) * 1 - (1 / (p : ℂ)) *
                  ∑ ψ ∈ (Finset.univ.filter (fun ψ : MulChar F ℂ => ψ ^ p = 1)).erase 1, ψ x) *
                  (indE F E x : ℂ)) - ((S.card : ℂ) - 1) * (indE F E x : ℂ) := by
                congr 1; refine Finset.sum_congr rfl fun p hp => ?_; rw [hins_eq p hp, h1x]
            _ = (sieveDelta S : ℂ) * (indE F E x : ℂ) -
                ∑ p ∈ S, (1 / (p : ℂ)) *
                  ∑ ψ ∈ (Finset.univ.filter (fun ψ : MulChar F ℂ => ψ ^ p = 1)).erase 1,
                    ψ x * (indE F E x : ℂ) := by
                simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
                dsimp [sieveDelta]; push_cast
                have hsum_1 : ∑ _p ∈ S, (1 : ℂ) = (S.card : ℂ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                rw [hsum_1]
                have hprod_sum : (∑ p ∈ S, (1 / (p : ℂ)) *
                    ∑ ψ ∈ (Finset.univ.filter (fun ψ : MulChar F ℂ => ψ ^ p = 1)).erase 1,
                      ψ x) * (indE F E x : ℂ) =
                    ∑ p ∈ S, (1 / (p : ℂ)) * ((∑ ψ ∈ (Finset.univ.filter
                      (fun ψ : MulChar F ℂ => ψ ^ p = 1)).erase 1, ψ x) * (indE F E x : ℂ)) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_; rw [mul_assoc]
                rw [hprod_sum]; ring
      have hsum_eq : ∑ u : Fˣ, (ctSieve F E S ((u : F) + a0) : ℂ) * χ (u : F) =
          (sieveDelta S : ℂ) * ∑ u : Fˣ, (indE F E ((u : F) + a0) : ℂ) * χ (u : F) -
          ∑ p ∈ S, (1 / (p : ℂ)) *
            ∑ ψ ∈ (Finset.univ.filter (fun ψ : MulChar F ℂ => ψ ^ p = 1)).erase 1,
              ∑ u : Fˣ, ψ ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F) := by
        have hterm : ∀ u : Fˣ, (ctSieve F E S ((u : F) + a0) : ℂ) * χ (u : F) =
            (sieveDelta S : ℂ) * ((indE F E ((u : F) + a0) : ℂ) * χ (u : F)) -
            ∑ p ∈ S, (1 / (p : ℂ)) *
              ∑ ψ ∈ (Finset.univ.filter (fun ψ : MulChar F ℂ => ψ ^ p = 1)).erase 1,
                (ψ ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)) := by
          intro u; rw [hdecomp ((u : F) + a0), sub_mul, mul_assoc]
          congr 1; simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_; simp_rw [Finset.mul_sum, Finset.sum_mul]
          congr 1; ext ψ; ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_; rw [← Finset.mul_sum]
        congr 1; exact Finset.sum_comm
      rw [hsum_eq]
      have hΔ_norm : ‖(sieveDelta S : ℂ)‖ = sieveDelta S := by
        rw [Complex.norm_real, Real.norm_of_nonneg hΔ.le]
      have htri : ‖(sieveDelta S : ℂ) * ∑ u : Fˣ, (indE F E ((u : F) + a0) : ℂ) * χ (u : F) -
          ∑ p ∈ S, (1 / (p : ℂ)) *
            ∑ ψ ∈ (Finset.univ.filter (fun ψ : MulChar F ℂ => ψ ^ p = 1)).erase 1,
              ∑ u : Fˣ, ψ ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)‖ ≤
          sieveDelta S * ‖∑ u : Fˣ, (indE F E ((u : F) + a0) : ℂ) * χ (u : F)‖ +
          ∑ p ∈ S, (1 / (p : ℝ)) *
            ∑ ψ ∈ (Finset.univ.filter (fun ψ : MulChar F ℂ => ψ ^ p = 1)).erase 1,
              ‖∑ u : Fˣ, ψ ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)‖ := by
        refine (norm_sub_le _ _).trans ?_; refine add_le_add (by rw [norm_mul, hΔ_norm]) ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      have hE_bound := (indE_fourier_bounds a0 E hE).2 χ hχ
      have hp_bound : ∀ p ∈ S, (1 / (p : ℝ)) *
          ∑ ψ ∈ (Finset.univ.filter (fun ψ : MulChar F ℂ => ψ ^ p = 1)).erase 1,
            ‖∑ u : Fˣ, ψ ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)‖ ≤
          (1 - 1 / (p : ℝ)) * (theta E * (2 : ℝ) ^ E.card * Real.sqrt (Fintype.card F)) := by
        intro p hp; have hp_mem := hS hp; have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
        obtain ⟨hcard_Hp, hord_Hp, _⟩ := indP_eq_char_sum hp_mem
        set Hp : Finset (MulChar F ℂ) := Finset.univ.filter (fun ψ => ψ ^ p = 1)
        have h1_mem : (1 : MulChar F ℂ) ∈ Hp := by simp [Hp]
        have hcard_erase : (Hp.erase 1).card = p - 1 := by
          rw [Finset.card_erase_of_mem h1_mem, hcard_Hp]
        have hterm : ∀ ψ ∈ Hp.erase 1,
            ‖∑ u : Fˣ, ψ ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)‖ ≤
              theta E * (2 : ℝ) ^ E.card * Real.sqrt (Fintype.card F) := by
          intro ψ hψ; have hordψ := hord_Hp ψ hψ; have hne1 : ψ ≠ 1 := (Finset.mem_erase.mp hψ).1
          have hcop : Nat.Coprime (orderOf ψ) (∏ r ∈ E, r) := by
            rw [hordψ]; refine Nat.Coprime.prod_right fun r hr => ?_
            have hr_prime := Nat.prime_of_mem_primeFactors (hE hr)
            exact hp_prime.coprime_iff_not_dvd.mpr fun h =>
              (Finset.disjoint_right.mp hdisj hp) ((hr_prime.dvd_iff_eq hp_prime.ne_one).mp h ▸ hr)
          have haux := indE_fourier_aux a0 E hE ψ χ hχ hcop
          simpa [hne1] using haux
        calc (1 / (p : ℝ)) * ∑ ψ ∈ Hp.erase 1,
              ‖∑ u : Fˣ, ψ ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)‖
            ≤ (1 / (p : ℝ)) * ∑ _ψ ∈ Hp.erase 1,
                theta E * (2 : ℝ) ^ E.card * Real.sqrt (Fintype.card F) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
          _ = (1 / (p : ℝ)) * (((p : ℝ) - 1) *
                (theta E * (2 : ℝ) ^ E.card * Real.sqrt (Fintype.card F))) := by
              rw [Finset.sum_const, hcard_erase, nsmul_eq_mul,
                Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one]
          _ = (1 - 1 / (p : ℝ)) * (theta E * (2 : ℝ) ^ E.card * Real.sqrt (Fintype.card F)) := by
              have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
              field_simp [hp_ne]
      have hS_sum : ∑ p ∈ S, (1 / (p : ℝ)) *
          ∑ ψ ∈ (Finset.univ.filter (fun ψ : MulChar F ℂ => ψ ^ p = 1)).erase 1,
            ‖∑ u : Fˣ, ψ ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)‖ ≤
          ((S.card : ℝ) - 1 + sieveDelta S) *
            (theta E * (2 : ℝ) ^ E.card * Real.sqrt (Fintype.card F)) := by
        calc ∑ p ∈ S, (1 / (p : ℝ)) *
              ∑ ψ ∈ (Finset.univ.filter (fun ψ : MulChar F ℂ => ψ ^ p = 1)).erase 1,
                ‖∑ u : Fˣ, ψ ((u : F) + a0) * (indE F E ((u : F) + a0) : ℂ) * χ (u : F)‖
            ≤ ∑ p ∈ S, (1 - 1 / (p : ℝ)) *
                (theta E * (2 : ℝ) ^ E.card * Real.sqrt (Fintype.card F)) :=
              Finset.sum_le_sum hp_bound
          _ = ((S.card : ℝ) - 1 + sieveDelta S) *
                (theta E * (2 : ℝ) ^ E.card * Real.sqrt (Fintype.card F)) := by
              rw [← Finset.sum_mul]; congr 1
              simp only [sieveDelta, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
                  mul_one]
              ring
      refine htri.trans ((add_le_add (mul_le_mul_of_nonneg_left hE_bound hΔ.le) hS_sum).trans_eq ?_)
      simp only [L_CHT, K_CHT, L_E, ite_eq_right hS_empty]; have hΔ_ne : sieveDelta S ≠ 0 := hΔ.ne'
      field_simp [hΔ_ne]; ring
theorem degree_ge_totient_sub_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a0 : Fˣ) (ha0 : ¬ IsPrimitiveRoot (a0 : F) (Fintype.card F - 1)) (x : Fˣ)
    [DecidableRel (primProdGraph F a0).Adj] :
    Nat.totient (Fintype.card F - 1) - 1 ≤ ((primProdGraph F a0).neighborFinset x).card := by
  let n := Fintype.card F - 1
  have hn_pos : 0 < n := by dsimp only [n]; rw [← Fintype.card_units F]; exact Fintype.card_pos
  have hprim_ex : ∃ g : Fˣ, IsPrimitiveRoot (g : F) n := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ); refine ⟨g, ?_⟩
    have hord : orderOf g = n := by
      dsimp only [n]
      rw [← Fintype.card_units F, ← Nat.card_zpowers,
        show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ => hg x,
        Subgroup.card_top, Nat.card_eq_fintype_card]
    refine ⟨?_, fun l hl => ?_⟩
    · have hpow := congrArg (Units.val : Fˣ → F) (pow_orderOf_eq_one g)
      rwa [Units.val_pow_eq_pow_val, hord] at hpow
    · rw [← hord]
      exact orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using hl))
  obtain ⟨g, hg⟩ := hprim_ex
  have hcard_prim : (primitiveRoots n F).card = Nat.totient n := hg.card_primitiveRoots
  have hsub : (primitiveRoots n F).filter (fun z => z ≠ (x : F) * (x : F) + (a0 : F)) ⊆
      ((primProdGraph F a0).neighborFinset x).image (fun y : Fˣ => (x : F) * (y : F) + (a0 : F)) :=
          by
    intro z hz; rw [Finset.mem_filter] at hz
    rcases hz with ⟨hz_prim, hz_ne⟩
    have hprim_z : IsPrimitiveRoot z n := (mem_primitiveRoots hn_pos).mp hz_prim
    have hz_ne_a0 : z - (a0 : F) ≠ 0 := by
      intro heq; have hza : z = (a0 : F) := sub_eq_zero.mp heq; exact ha0 (hza ▸ hprim_z)
    have hy_ne0 : (z - (a0 : F)) / (x : F) ≠ 0 := div_ne_zero hz_ne_a0 x.ne_zero
    let y : Fˣ := Units.mk0 ((z - (a0 : F)) / (x : F)) hy_ne0
    have hy_eq : (x : F) * (y : F) + (a0 : F) = z := by
      dsimp [y]; rw [mul_div_cancel₀ _ x.ne_zero, sub_add_cancel]
    have hxy_ne : x ≠ y := by
      intro heq; rw [← heq] at hy_eq; exact hz_ne hy_eq.symm
    rw [Finset.mem_image]; refine ⟨y, ?_, hy_eq⟩
    rw [SimpleGraph.mem_neighborFinset, primProdGraph_adj_iff]; exact ⟨hxy_ne, hy_eq ▸ hprim_z⟩
  have hcard_le1 : ((primitiveRoots n F).filter
      (fun z => z ≠ (x : F) * (x : F) + (a0 : F))).card ≤
      ((primProdGraph F a0).neighborFinset x).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcard_le2 : Nat.totient n - 1 ≤
      ((primitiveRoots n F).filter (fun z => z ≠ (x : F) * (x : F) + (a0 : F))).card := by
    rw [← hcard_prim]
    have := Finset.card_filter_add_card_filter_not (s := primitiveRoots n F)
      (fun z => z ≠ (x : F) * (x : F) + (a0 : F))
    have h1 : ((primitiveRoots n F).filter
        (fun z => ¬ z ≠ (x : F) * (x : F) + (a0 : F))).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v hv => ?_
      simp only [Finset.mem_filter, not_not] at hu hv; exact hu.2.trans hv.2.symm
    omega
  exact hcard_le2.trans hcard_le1
theorem MasterAnalyticCriterion {F : Type*} [Field F] [Fintype F]
    (hq : 7 < Fintype.card F) (a0 : Fˣ)
    (ha0 : ¬ IsPrimitiveRoot (a0 : F) (Fintype.card F - 1))
    (hno : ¬ ∃ (α k a b : ℕ),
      (1 ≤ a ∧ a ≤ b ∧ a + b + k = Fintype.card F - 1 ∧
        k < α ∧ α ≤ Fintype.card F - 1 ∧ Nat.totient (Fintype.card F - 1) ≤ a + k) ∧
      (∀ E S : Finset ℕ, Disjoint E S → E ∪ S = (Fintype.card F - 1).primeFactors →
        0 < sieveDelta S →
        (α : ℝ) * (((Fintype.card F - 1 : ℕ) : ℝ) + L_CHT F E S) ≤
          ((Fintype.card F - 1 : ℕ) : ℝ) * (L_CHT F E S + 1 / (theta E * sieveDelta S)) ∧
        ((Fintype.card F - 1 : ℕ) : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) ≤
          (L_CHT F E S) ^ 2 * ((a : ℝ) + (k : ℝ)) * ((b : ℝ) + (k : ℝ))) ∧
      (∀ E : Finset ℕ, E ⊆ (Fintype.card F - 1).primeFactors →
        ((Nat.totient (Fintype.card F - 1) : ℝ) - 1) * ((Fintype.card F - 1 : ℕ) : ℝ) ≤
          theta E * (((Fintype.card F - 1 : ℕ) : ℝ) - (α : ℝ)) *
            (((Fintype.card F - 1 : ℕ) : ℝ) + L_E F E) ∧
        (a : ℝ) * ((Nat.totient (Fintype.card F - 1) : ℝ) - 1) *
            ((Fintype.card F - 1 : ℕ) : ℝ) ≤
          theta E * (a : ℝ) * ((a : ℝ) + (k : ℝ)) * ((Fintype.card F - 1 : ℕ) : ℝ) +
          theta E * L_E F E * Real.sqrt ((a : ℝ) * (b : ℝ) *
            ((a : ℝ) + (k : ℝ)) * ((b : ℝ) + (k : ℝ))))) :
    ∃ c : Fin (Fintype.card F - 1) ≃ Fˣ,
      ∀ i : Fin (Fintype.card F - 1),
        IsPrimitiveRoot ((c i : F) *
          (c ⟨(i.val + 1) % (Fintype.card F - 1),
            Nat.mod_lt _ (Nat.sub_pos_of_lt (by omega))⟩ : F) + a0)
          (Fintype.card F - 1) := by
  classical
  by_contra hnot_ham
  have hcard_units : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have h3 : 3 ≤ Fintype.card Fˣ := by omega
  have hno_ham_G : ¬ ∃ c : Fin (Fintype.card Fˣ) ≃ Fˣ,
      ∀ i : Fin (Fintype.card Fˣ),
        (primProdGraph F a0).Adj (c i)
          (c ⟨(i.val + 1) % Fintype.card Fˣ, Nat.mod_lt _ Fintype.card_pos⟩) := by
    rintro ⟨c, hc⟩; apply hnot_ham
    let e : Fin (Fintype.card F - 1) ≃ Fin (Fintype.card Fˣ) :=
      (Fin.castOrderIso hcard_units.symm).toEquiv
    refine ⟨e.trans c, fun i => ?_⟩; have hadj := hc (e i); rw [primProdGraph_adj_iff] at hadj
    have hidx : ⟨((e i).val + 1) % Fintype.card Fˣ, Nat.mod_lt _ Fintype.card_pos⟩ =
        e ⟨(i.val + 1) % (Fintype.card F - 1), Nat.mod_lt _ (by omega)⟩ := by
      ext; simp [e, hcard_units]
    rw [hidx] at hadj; exact hadj.2
  have hce_fail : ∃ S A B I : Finset Fˣ,
      Disjoint S A ∧ Disjoint S B ∧ Disjoint A B ∧ S ∪ A ∪ B = Finset.univ ∧
      A.Nonempty ∧ B.Nonempty ∧ (∀ x ∈ A, ∀ y ∈ B, ¬ (primProdGraph F a0).Adj x y) ∧
      (∀ x ∈ I, ∀ y ∈ I, ¬ (primProdGraph F a0).Adj x y) ∧ S.card < I.card := by
    by_contra hce
    push Not at hce
    exact hno_ham_G (chvatal_erdos (primProdGraph F a0) h3
      (fun S A B hSA hSB hAB hcov hAne hBne hnoAB I hI => hce S A B I hSA hSB hAB hcov hAne hBne
          hnoAB hI))
  obtain ⟨S0, A0, B0, I, hSA0, hSB0, hAB0, hcov0, hAne0, hBne0, hnoAB0, hIind, hSI⟩ := hce_fail
  have hcut : ∃ Scut A B : Finset Fˣ,
      Disjoint Scut A ∧ Disjoint Scut B ∧ Disjoint A B ∧ Scut ∪ A ∪ B = Finset.univ ∧
      A.Nonempty ∧ B.Nonempty ∧ (∀ x ∈ A, ∀ y ∈ B, ¬ (primProdGraph F a0).Adj x y) ∧
      A.card ≤ B.card ∧ Scut.card < I.card := by
    by_cases hAB : A0.card ≤ B0.card
    · exact ⟨S0, A0, B0, hSA0, hSB0, hAB0, hcov0, hAne0, hBne0, hnoAB0, hAB, hSI⟩
    · refine ⟨S0, B0, A0, hSB0, hSA0, hAB0.symm, ?_, hBne0, hAne0, ?_, le_of_not_ge hAB, hSI⟩
      · rw [← hcov0]; ext x; simp only [Finset.mem_union]; tauto
      · intro x hx y hy hadj; exact hnoAB0 y hy x hx hadj.symm
  obtain ⟨Scut, A, B, hSA, hSB, hAB, hcov, hAne, hBne, hnoAB, hAleB, hScut_I⟩ := hcut
  let n := Fintype.card Fˣ
  let α := I.card
  let k := Scut.card
  let a := A.card
  let b := B.card
  have hsum_card : a + b + k = n := by
    have hdisj1 : Disjoint Scut A := hSA
    have hdisj2 : Disjoint (Scut ∪ A) B := Finset.disjoint_union_left.mpr ⟨hSB, hAB⟩
    have htot := Finset.card_union_of_disjoint hdisj2
    rw [Finset.card_union_of_disjoint hdisj1, hcov, Finset.card_univ] at htot
    dsimp only [a, b, k, n] at *
    omega
  have ha_pos : 1 ≤ a := hAne.card_pos; have hα_le : α ≤ n := Finset.card_le_univ I
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.zero_le _) hScut_I
  have htot_le : Nat.totient n ≤ a + k := by
    obtain ⟨x0, hx0⟩ := hAne; have hdeg := degree_ge_totient_sub_one a0 ha0 x0
    rw [← hcard_units] at hdeg
    have hnbr_sub : (primProdGraph F a0).neighborFinset x0 ⊆ (A.erase x0) ∪ Scut := by
      intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy
      have hy_ne : y ≠ x0 := hy.ne.symm; have hy_notB : y ∉ B := fun hyB => hnoAB x0 hx0 y hyB hy
      have hy_univ : y ∈ Scut ∪ A ∪ B := hcov ▸ Finset.mem_univ y
      simp only [Finset.mem_union, Finset.mem_erase] at hy_univ ⊢
      rcases hy_univ with (hyS | hyA) | hyB
      · exact Or.inr hyS
      · exact Or.inl ⟨hy_ne, hyA⟩
      · exact absurd hyB hy_notB
    have hcard_nbr : ((primProdGraph F a0).neighborFinset x0).card ≤ a - 1 + k := by
      refine (Finset.card_le_card hnbr_sub).trans ?_; refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_erase_of_mem hx0]
    have htot_pos : 1 ≤ n.totient := Nat.totient_pos.mpr Fintype.card_pos
    dsimp only [n, a, k] at *
    omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos (α := Fˣ)
  apply hno; refine ⟨α, k, a, b, ?_, ?_, ?_⟩
  · simpa only [← hcard_units] using ⟨ha_pos, hAleB, hsum_card, hScut_I, hα_le, htot_le⟩
  · simp only [← hcard_units]
    intro E S hdisj hun hΔ
    obtain ⟨hpoint, hsum_lb, hfourier⟩ := ctSieve_fourier_bounds a0 ha0 E S hdisj hun hΔ
    let f : Fˣ → ℝ := fun u => ctSieve F E S ((u : F) + a0)
    let δ := theta E * sieveDelta S
    have htheta_pos : 0 < theta E := by
      refine Finset.prod_pos fun p hp => ?_
      have hpE : p ∈ n.primeFactors := hun ▸ Finset.mem_union_left S hp
      have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpE).one_lt
      have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp_gt1; linarith
    have hδ_pos : 0 < δ := mul_pos htheta_pos hΔ
    let μ : ℝ := (∑ u : Fˣ, f u) / (n : ℝ)
    have hμ_ge : δ ≤ μ := by
      dsimp [μ]; rw [le_div_iff₀ hn_pos]; exact hsum_lb
    have hf_le_ind : ∀ x y : Fˣ, f (x * y) ≤ indE F n.primeFactors ((x : F) * (y : F) + a0) := by
      intro x y
      simpa [f, Units.val_mul] using hpoint ((x : F) * (y : F) + a0)
    have hf_le_one : ∀ u : Fˣ, f u ≤ 1 := fun u =>
      (hpoint _).trans (indE_le_one _ _)
    have hf_nonpos_of_not_adj : ∀ x y : Fˣ, x ≠ y → ¬ (primProdGraph F a0).Adj x y →
        f (x * y) ≤ 0 := by
      intro x y hne hadj
      have hnot_prim : ¬ IsPrimitiveRoot ((x : F) * (y : F) + a0) (Fintype.card F - 1) :=
        fun hp => hadj ((primProdGraph_adj_iff (a0 : F) x y).mpr ⟨hne, hp⟩)
      have h01 : indE F n.primeFactors ((x : F) * (y : F) + a0) = 0 ∨
          indE F n.primeFactors ((x : F) * (y : F) + a0) = 1 := by
        by_cases hz : (x : F) * (y : F) + a0 = 0
        · left; simp [indE, hz]
        · simp only [indE, hz, ↓reduceIte]
          by_cases h : ∀ p ∈ n.primeFactors, indP F p ((x : F) * (y : F) + a0) = 1
          · right; exact Finset.prod_eq_one h
          · left; push Not at h; obtain ⟨p, hp, hne'⟩ := h
            have hp01 : indP F p ((x : F) * (y : F) + a0) = 0 ∨
                indP F p ((x : F) * (y : F) + a0) = 1 := by dsimp [indP]; split_ifs <;> tauto
            exact Finset.prod_eq_zero hp (hp01.resolve_right hne')
      have hind0 : indE F n.primeFactors ((x : F) * (y : F) + a0) = 0 :=
        h01.resolve_right fun h1 => hnot_prim ((indE_primeFactors_eq_one_iff _).mp h1)
      exact (hf_le_ind x y).trans_eq hind0
    constructor
    · have hem := expander_mixing f (δ * L_CHT F E S) hfourier I I
      dsimp only at hem
      have hdiff_le : μ * (α : ℝ) * (α : ℝ) - ∑ x ∈ I, ∑ y ∈ I, f (x * y) ≤
          (δ * L_CHT F E S) * Real.sqrt ((α : ℝ) * (1 - (α : ℝ) / n)) *
            Real.sqrt ((α : ℝ) * (1 - (α : ℝ) / n)) := (abs_sub_le_iff.mp hem).2
      have hvar_nn : 0 ≤ (α : ℝ) * (1 - (α : ℝ) / n) := by
        have : (α : ℝ) ≤ n := by exact_mod_cast hα_le
        have : (α : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr this
        exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr this)
      rw [mul_assoc (δ * L_CHT F E S), ← Real.sqrt_mul hvar_nn, Real.sqrt_mul_self hvar_nn]
        at hdiff_le
      have hsum_I_le : ∑ x ∈ I, ∑ y ∈ I, f (x * y) ≤ (α : ℝ) := by
        calc ∑ x ∈ I, ∑ y ∈ I, f (x * y)
            ≤ ∑ x ∈ I, ∑ y ∈ I, (if x = y then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
              split_ifs with hxy
              · exact hf_le_one (x * y)
              · exact hf_nonpos_of_not_adj x y hxy (hIind x hx y hy)
          _ = (α : ℝ) := by
              have hdiag : ∀ x ∈ I, ∑ y ∈ I, (if x = y then (1 : ℝ) else 0) = 1 := by
                intro x hx; rw [Finset.sum_ite_eq, ite_eq_left hx]
              rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hμ_lb : δ * (α : ℝ) * (α : ℝ) ≤ μ * (α : ℝ) * (α : ℝ) := by
        calc δ * (α : ℝ) * (α : ℝ) = δ * ((α : ℝ) * (α : ℝ)) := by ring
          _ ≤ μ * ((α : ℝ) * (α : ℝ)) := mul_le_mul_of_nonneg_right hμ_ge (by positivity)
          _ = μ * (α : ℝ) * (α : ℝ) := by ring
      have hcomb : δ * (α : ℝ) ^ 2 - δ * L_CHT F E S * ((α : ℝ) * (1 - (α : ℝ) / n)) ≤ (α : ℝ) := by
        linarith
      have hα_posR : (0 : ℝ) < α := by exact_mod_cast hα_pos
      have hdiv : (α : ℝ) - L_CHT F E S * (1 - (α : ℝ) / n) ≤ 1 / δ := by
        have h1 : δ * (α : ℝ) * ((α : ℝ) - L_CHT F E S * (1 - (α : ℝ) / n)) ≤
            δ * (α : ℝ) * (1 / δ) := by
          calc δ * (α : ℝ) * ((α : ℝ) - L_CHT F E S * (1 - (α : ℝ) / n))
              = δ * (α : ℝ) ^ 2 - δ * L_CHT F E S * ((α : ℝ) * (1 - (α : ℝ) / n)) := by ring
            _ ≤ (α : ℝ) := hcomb
            _ = δ * (α : ℝ) * (1 / δ) := by field_simp [hδ_pos.ne']
        exact le_of_mul_le_mul_left h1 (mul_pos hδ_pos hα_posR)
      calc (α : ℝ) * ((n : ℝ) + L_CHT F E S)
          = (n : ℝ) * ((α : ℝ) + L_CHT F E S * ((α : ℝ) / n)) := by field_simp [hn_pos.ne']
        _ = (n : ℝ) * (L_CHT F E S + ((α : ℝ) - L_CHT F E S * (1 - (α : ℝ) / n))) := by ring
        _ ≤ (n : ℝ) * (L_CHT F E S + 1 / δ) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv) hn_pos.le
    · have hem := expander_mixing f (δ * L_CHT F E S) hfourier A B
      dsimp only at hem
      have hdiff_le : μ * (a : ℝ) * (b : ℝ) - ∑ x ∈ A, ∑ y ∈ B, f (x * y) ≤
          (δ * L_CHT F E S) * Real.sqrt ((a : ℝ) * (1 - (a : ℝ) / n)) *
            Real.sqrt ((b : ℝ) * (1 - (b : ℝ) / n)) := (abs_sub_le_iff.mp hem).2
      have hsum_AB_le : ∑ x ∈ A, ∑ y ∈ B, f (x * y) ≤ 0 := by
        refine Finset.sum_nonpos fun x hx => Finset.sum_nonpos fun y hy => ?_
        have hne : x ≠ y := fun h => (Finset.disjoint_left.mp hAB hx) (h ▸ hy)
        exact hf_nonpos_of_not_adj x y hne (hnoAB x hx y hy)
      have hμ_lb : δ * (a : ℝ) * (b : ℝ) ≤ μ * (a : ℝ) * (b : ℝ) := by
        calc δ * (a : ℝ) * (b : ℝ) = δ * ((a : ℝ) * (b : ℝ)) := by ring
          _ ≤ μ * ((a : ℝ) * (b : ℝ)) := mul_le_mul_of_nonneg_right hμ_ge (by positivity)
          _ = μ * (a : ℝ) * (b : ℝ) := by ring
      have hprod_le : (a : ℝ) * (b : ℝ) ≤
          L_CHT F E S * (Real.sqrt ((a : ℝ) * (1 - (a : ℝ) / n)) *
            Real.sqrt ((b : ℝ) * (1 - (b : ℝ) / n))) := by
        have h1 : δ * ((a : ℝ) * (b : ℝ)) ≤
            δ * (L_CHT F E S * (Real.sqrt ((a : ℝ) * (1 - (a : ℝ) / n)) *
              Real.sqrt ((b : ℝ) * (1 - (b : ℝ) / n)))) := by linarith
        exact le_of_mul_le_mul_left h1 hδ_pos
      have hsq := mul_self_le_mul_self (by positivity) hprod_le
      have ha_sub : (1 : ℝ) - (a : ℝ) / n = ((b : ℝ) + (k : ℝ)) / n := by
        have hsumR : (a : ℝ) + (b : ℝ) + (k : ℝ) = n := by exact_mod_cast hsum_card
        field_simp [hn_pos.ne']; linarith
      have hb_sub : (1 : ℝ) - (b : ℝ) / n = ((a : ℝ) + (k : ℝ)) / n := by
        have hsumR : (a : ℝ) + (b : ℝ) + (k : ℝ) = n := by exact_mod_cast hsum_card
        field_simp [hn_pos.ne']; linarith
      have ha_nn : 0 ≤ (a : ℝ) * (((b : ℝ) + (k : ℝ)) / n) := by positivity
      have hb_nn : 0 ≤ (b : ℝ) * (((a : ℝ) + (k : ℝ)) / n) := by positivity
      rw [ha_sub, hb_sub] at hsq
      have hrhs : (L_CHT F E S * (Real.sqrt ((a : ℝ) * (((b : ℝ) + (k : ℝ)) / n)) *
            Real.sqrt ((b : ℝ) * (((a : ℝ) + (k : ℝ)) / n)))) *
          (L_CHT F E S * (Real.sqrt ((a : ℝ) * (((b : ℝ) + (k : ℝ)) / n)) *
            Real.sqrt ((b : ℝ) * (((a : ℝ) + (k : ℝ)) / n)))) =
          (L_CHT F E S) ^ 2 * ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (k : ℝ)) * ((b : ℝ) + (k : ℝ))) /
            (n : ℝ) ^ 2 := by
        calc _ = (L_CHT F E S) ^ 2 *
              ((Real.sqrt ((a : ℝ) * (((b : ℝ) + (k : ℝ)) / n))) ^ 2 *
               (Real.sqrt ((b : ℝ) * (((a : ℝ) + (k : ℝ)) / n))) ^ 2) := by ring
          _ = (L_CHT F E S) ^ 2 *
              (((a : ℝ) * (((b : ℝ) + (k : ℝ)) / n)) * ((b : ℝ) * (((a : ℝ) + (k : ℝ)) / n))) := by
              rw [Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
          _ = _ := by ring
      rw [hrhs] at hsq; have hmul_n2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg (n : ℝ))
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hn_pos).ne'] at hmul_n2
      have hab_pos : (0 : ℝ) < (a : ℝ) * (b : ℝ) := by
        have hb_pos : 1 ≤ b := hAleB.trans' ha_pos; positivity
      have hfinal : (a : ℝ) * (b : ℝ) * ((n : ℝ) ^ 2 * (a : ℝ) * (b : ℝ)) ≤
          (a : ℝ) * (b : ℝ) * ((L_CHT F E S) ^ 2 * ((a : ℝ) + (k : ℝ)) * ((b : ℝ) + (k : ℝ))) := by
        linarith
      exact le_of_mul_le_mul_left hfinal hab_pos
  · simp only [← hcard_units]
    intro E hE; obtain ⟨hsum_ub, hfourier⟩ := indE_fourier_bounds a0 E hE
    let g : Fˣ → ℝ := fun u => indE F E ((u : F) + a0)
    let μg : ℝ := (∑ u : Fˣ, g u) / (n : ℝ)
    have hμg_le : μg ≤ theta E := by
      dsimp [μg]; rw [div_le_iff₀ hn_pos]; exact hsum_ub
    have hind_le_g : ∀ x y : Fˣ, (primProdGraph F a0).Adj x y → g (x * y) = 1 := by
      intro x y hadj; rw [primProdGraph_adj_iff] at hadj
      have h1 := (indE_primeFactors_eq_one_iff ((x : F) * (y : F) + a0)).mpr hadj.2
      have hle := indE_primeFactors_le_indE hE ((x : F) * (y : F) + a0)
      have hle1 := indE_le_one E ((x : F) * (y : F) + a0)
      change indE F E ((x * y : Fˣ) + (a0 : F)) = 1; rw [Units.val_mul]; linarith
    constructor
    · have hem := expander_mixing g (theta E * L_E F E) hfourier I (Finset.univ \ I)
      dsimp only at hem
      have hdiff_le : ∑ x ∈ I, ∑ y ∈ Finset.univ \ I, g (x * y) -
          μg * (α : ℝ) * ((Finset.univ \ I).card : ℝ) ≤
          (theta E * L_E F E) * Real.sqrt ((α : ℝ) * (1 - (α : ℝ) / n)) *
            Real.sqrt (((Finset.univ \ I).card : ℝ) *
              (1 - ((Finset.univ \ I).card : ℝ) / n)) := (abs_sub_le_iff.mp hem).1
      have hcomp_card : ((Finset.univ \ I).card : ℝ) = (n : ℝ) - (α : ℝ) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Nat.cast_sub
            hα_le]
      have hsum_I_lb : (α : ℝ) * ((Nat.totient n : ℝ) - 1) ≤
          ∑ x ∈ I, ∑ y ∈ Finset.univ \ I, g (x * y) := by
        have hdeg_x : ∀ x ∈ I, (Nat.totient n : ℝ) - 1 ≤
            ∑ y ∈ Finset.univ \ I, g (x * y) := by
          intro x hx
          have hsub : (primProdGraph F a0).neighborFinset x ⊆ Finset.univ \ I := by
            intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy; rw [Finset.mem_sdiff]
            exact ⟨Finset.mem_univ _, fun hyI => hIind x hx y hyI hy⟩
          have hsum_nbr : ((primProdGraph F a0).neighborFinset x).card ≤
              ∑ y ∈ Finset.univ \ I, g (x * y) := by
            calc (((primProdGraph F a0).neighborFinset x).card : ℝ)
                = ∑ _y ∈ (primProdGraph F a0).neighborFinset x, (1 : ℝ) := by simp
              _ = ∑ y ∈ (primProdGraph F a0).neighborFinset x, g (x * y) := by
                  refine Finset.sum_congr rfl fun y hy => ?_
                  exact (hind_le_g x y ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)).symm
              _ ≤ ∑ y ∈ Finset.univ \ I, g (x * y) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => indE_nonneg _ _
          have hd := degree_ge_totient_sub_one a0 ha0 x; rw [← hcard_units] at hd
          have hdR : (Nat.totient n : ℝ) - 1 ≤
              ((primProdGraph F a0).neighborFinset x).card := by
            have htot_pos : 1 ≤ Nat.totient n := Nat.totient_pos.mpr Fintype.card_pos
            have hcast : (Nat.totient n - 1 : ℝ) ≤ ((primProdGraph F a0).neighborFinset x).card :=
                by
              exact_mod_cast hd
            linarith [show (Nat.totient n - 1 : ℕ) = (Nat.totient n : ℝ) - 1 from by
              rw [Nat.cast_sub htot_pos, Nat.cast_one]]
          exact hdR.trans hsum_nbr
        calc (α : ℝ) * ((Nat.totient n : ℝ) - 1)
            = ∑ _x ∈ I, ((Nat.totient n : ℝ) - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ I, ∑ y ∈ Finset.univ \ I, g (x * y) := Finset.sum_le_sum hdeg_x
      rw [hcomp_card] at hdiff_le
      have hμ_ub : μg * (α : ℝ) * ((n : ℝ) - (α : ℝ)) ≤
          theta E * (α : ℝ) * ((n : ℝ) - (α : ℝ)) := by
        have hnn : 0 ≤ (α : ℝ) * ((n : ℝ) - (α : ℝ)) := by
          have : (α : ℝ) ≤ n := by exact_mod_cast hα_le
          exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr this)
        calc μg * (α : ℝ) * ((n : ℝ) - (α : ℝ)) = μg * ((α : ℝ) * ((n : ℝ) - (α : ℝ))) := by ring
          _ ≤ theta E * ((α : ℝ) * ((n : ℝ) - (α : ℝ))) := mul_le_mul_of_nonneg_right hμg_le hnn
          _ = theta E * (α : ℝ) * ((n : ℝ) - (α : ℝ)) := by ring
      have hsqrt_eq : Real.sqrt ((α : ℝ) * (1 - (α : ℝ) / n)) *
            Real.sqrt (((n : ℝ) - (α : ℝ)) * (1 - ((n : ℝ) - (α : ℝ)) / n)) =
          (α : ℝ) * ((n : ℝ) - (α : ℝ)) / n := by
        have h1 : (1 : ℝ) - (α : ℝ) / n = ((n : ℝ) - (α : ℝ)) / n := by field_simp [hn_pos.ne']
        have h2 : (1 : ℝ) - ((n : ℝ) - (α : ℝ)) / n = (α : ℝ) / n := by
          field_simp [hn_pos.ne']; ring
        have hα_sub : 0 ≤ (n : ℝ) - (α : ℝ) :=
          sub_nonneg.mpr (by exact_mod_cast hα_le)
        have hnn1 : 0 ≤ (α : ℝ) * (((n : ℝ) - (α : ℝ)) / n) :=
          mul_nonneg (Nat.cast_nonneg _) (div_nonneg hα_sub hn_pos.le)
        have hnn_res : 0 ≤ (α : ℝ) * ((n : ℝ) - (α : ℝ)) / n :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) hα_sub) hn_pos.le
        rw [h1, h2, ← Real.sqrt_mul hnn1]
        have hid : (α : ℝ) * (((n : ℝ) - (α : ℝ)) / n) *
            (((n : ℝ) - (α : ℝ)) * ((α : ℝ) / n)) = ((α : ℝ) * ((n : ℝ) - (α : ℝ)) / n) ^ 2 := by
          ring
        rw [hid, Real.sqrt_sq hnn_res]
      rw [mul_assoc (theta E * L_E F E), hsqrt_eq] at hdiff_le
      have hα_posR : (0 : ℝ) < α := by exact_mod_cast hα_pos
      have hcomb : (α : ℝ) * ((Nat.totient n : ℝ) - 1) ≤
          theta E * (α : ℝ) * ((n : ℝ) - (α : ℝ)) +
          theta E * L_E F E * ((α : ℝ) * ((n : ℝ) - (α : ℝ)) / n) := by linarith
      have hmul_n : (α : ℝ) * (((Nat.totient n : ℝ) - 1) * (n : ℝ)) ≤
          (α : ℝ) * (theta E * ((n : ℝ) - (α : ℝ)) * ((n : ℝ) + L_E F E)) := by
        have h1 := mul_le_mul_of_nonneg_right hcomb hn_pos.le
        calc (α : ℝ) * (((Nat.totient n : ℝ) - 1) * (n : ℝ))
            = (α : ℝ) * ((Nat.totient n : ℝ) - 1) * (n : ℝ) := by ring
          _ ≤ (theta E * (α : ℝ) * ((n : ℝ) - (α : ℝ)) +
                theta E * L_E F E * ((α : ℝ) * ((n : ℝ) - (α : ℝ)) / n)) * (n : ℝ) := h1
          _ = (α : ℝ) * (theta E * ((n : ℝ) - (α : ℝ)) * ((n : ℝ) + L_E F E)) := by
              rw [add_mul, mul_assoc (theta E * L_E F E), div_mul_cancel₀ _ hn_pos.ne']; ring
      exact le_of_mul_le_mul_left hmul_n hα_posR
    · have hem := expander_mixing g (theta E * L_E F E) hfourier A (A ∪ Scut)
      dsimp only at hem
      have hdiff_le : ∑ x ∈ A, ∑ y ∈ A ∪ Scut, g (x * y) -
          μg * (a : ℝ) * ((A ∪ Scut).card : ℝ) ≤
          (theta E * L_E F E) * Real.sqrt ((a : ℝ) * (1 - (a : ℝ) / n)) *
            Real.sqrt (((A ∪ Scut).card : ℝ) *
              (1 - ((A ∪ Scut).card : ℝ) / n)) := (abs_sub_le_iff.mp hem).1
      have hAS_card : ((A ∪ Scut).card : ℝ) = (a : ℝ) + (k : ℝ) := by
        rw [Finset.card_union_of_disjoint hSA.symm, Nat.cast_add]
      have hsum_A_lb : (a : ℝ) * ((Nat.totient n : ℝ) - 1) ≤
          ∑ x ∈ A, ∑ y ∈ A ∪ Scut, g (x * y) := by
        have hdeg_x : ∀ x ∈ A, (Nat.totient n : ℝ) - 1 ≤
            ∑ y ∈ A ∪ Scut, g (x * y) := by
          intro x hx
          have hsub : (primProdGraph F a0).neighborFinset x ⊆ A ∪ Scut := by
            intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy
            have hy_notB : y ∉ B := fun hyB => hnoAB x hx y hyB hy
            have hy_univ : y ∈ Scut ∪ A ∪ B := hcov ▸ Finset.mem_univ y
            simp only [Finset.mem_union] at hy_univ ⊢; tauto
          have hsum_nbr : ((primProdGraph F a0).neighborFinset x).card ≤
              ∑ y ∈ A ∪ Scut, g (x * y) := by
            calc (((primProdGraph F a0).neighborFinset x).card : ℝ)
                = ∑ _y ∈ (primProdGraph F a0).neighborFinset x, (1 : ℝ) := by simp
              _ = ∑ y ∈ (primProdGraph F a0).neighborFinset x, g (x * y) := by
                  refine Finset.sum_congr rfl fun y hy => ?_
                  exact (hind_le_g x y ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)).symm
              _ ≤ ∑ y ∈ A ∪ Scut, g (x * y) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => indE_nonneg _ _
          have hd := degree_ge_totient_sub_one a0 ha0 x; rw [← hcard_units] at hd
          have hdR : (Nat.totient n : ℝ) - 1 ≤
              ((primProdGraph F a0).neighborFinset x).card := by
            have htot_pos : 1 ≤ Nat.totient n := Nat.totient_pos.mpr Fintype.card_pos
            have hcast : (Nat.totient n - 1 : ℝ) ≤ ((primProdGraph F a0).neighborFinset x).card :=
                by
              exact_mod_cast hd
            linarith [show (Nat.totient n - 1 : ℕ) = (Nat.totient n : ℝ) - 1 from by
              rw [Nat.cast_sub htot_pos, Nat.cast_one]]
          exact hdR.trans hsum_nbr
        calc (a : ℝ) * ((Nat.totient n : ℝ) - 1)
            = ∑ _x ∈ A, ((Nat.totient n : ℝ) - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ A, ∑ y ∈ A ∪ Scut, g (x * y) := Finset.sum_le_sum hdeg_x
      rw [hAS_card] at hdiff_le
      have hμ_ub : μg * (a : ℝ) * ((a : ℝ) + (k : ℝ)) ≤
          theta E * (a : ℝ) * ((a : ℝ) + (k : ℝ)) := by
        have hnn : 0 ≤ (a : ℝ) * ((a : ℝ) + (k : ℝ)) :=
          mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        calc μg * (a : ℝ) * ((a : ℝ) + (k : ℝ)) = μg * ((a : ℝ) * ((a : ℝ) + (k : ℝ))) := by ring
          _ ≤ theta E * ((a : ℝ) * ((a : ℝ) + (k : ℝ))) := mul_le_mul_of_nonneg_right hμg_le hnn
          _ = theta E * (a : ℝ) * ((a : ℝ) + (k : ℝ)) := by ring
      have hsumR : (a : ℝ) + (b : ℝ) + (k : ℝ) = n := by exact_mod_cast hsum_card
      have h1a : (1 : ℝ) - (a : ℝ) / n = ((b : ℝ) + (k : ℝ)) / n := by
        field_simp [hn_pos.ne']; linarith
      have h1ak : (1 : ℝ) - ((a : ℝ) + (k : ℝ)) / n = (b : ℝ) / n := by
        field_simp [hn_pos.ne']; linarith
      have hsqrt_id : Real.sqrt ((a : ℝ) * (1 - (a : ℝ) / n)) *
            Real.sqrt (((a : ℝ) + (k : ℝ)) * (1 - ((a : ℝ) + (k : ℝ)) / n)) =
          Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (k : ℝ)) * ((b : ℝ) + (k : ℝ))) / n := by
        have hnn_sq1 : 0 ≤ (a : ℝ) * (((b : ℝ) + (k : ℝ)) / n) :=
          mul_nonneg (Nat.cast_nonneg _)
            (div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hn_pos.le)
        have hnn_num : 0 ≤ (a : ℝ) * (b : ℝ) * ((a : ℝ) + (k : ℝ)) * ((b : ℝ) + (k : ℝ)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
            (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        rw [h1a, h1ak, ← Real.sqrt_mul hnn_sq1]
        rw [show (a : ℝ) * (((b : ℝ) + (k : ℝ)) / n) * (((a : ℝ) + (k : ℝ)) * ((b : ℝ) / n)) =
            ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (k : ℝ)) * ((b : ℝ) + (k : ℝ))) / (n : ℝ) ^ 2 by ring,
          Real.sqrt_div hnn_num, Real.sqrt_sq hn_pos.le]
      rw [mul_assoc (theta E * L_E F E), hsqrt_id] at hdiff_le
      have hcomb : (a : ℝ) * ((Nat.totient n : ℝ) - 1) ≤
          theta E * (a : ℝ) * ((a : ℝ) + (k : ℝ)) +
          theta E * L_E F E * (Real.sqrt ((a : ℝ) * (b : ℝ) *
            ((a : ℝ) + (k : ℝ)) * ((b : ℝ) + (k : ℝ))) / n) := by linarith
      have hmul_n := mul_le_mul_of_nonneg_right hcomb hn_pos.le
      calc (a : ℝ) * ((Nat.totient n : ℝ) - 1) * (n : ℝ)
          ≤ (theta E * (a : ℝ) * ((a : ℝ) + (k : ℝ)) +
              theta E * L_E F E * (Real.sqrt ((a : ℝ) * (b : ℝ) *
                ((a : ℝ) + (k : ℝ)) * ((b : ℝ) + (k : ℝ))) / n)) * (n : ℝ) := hmul_n
        _ = theta E * (a : ℝ) * ((a : ℝ) + (k : ℝ)) * (n : ℝ) +
            theta E * L_E F E * Real.sqrt ((a : ℝ) * (b : ℝ) *
              ((a : ℝ) + (k : ℝ)) * ((b : ℝ) + (k : ℝ))) := by
            rw [add_mul, mul_assoc (theta E * L_E F E), div_mul_cancel₀ _ hn_pos.ne']
abbrev exists_circ_perm_of_analytic := @MasterAnalyticCriterion
theorem ce_of_const_bounds {α k a b n : ℕ} {δ K nlo θlo Khi δlo sqhi u0 c0 α0 : ℝ}
    (h6 : 1 ≤ a ∧ a ≤ b ∧ a + b + k = n ∧ k < α ∧ α ≤ n ∧ Nat.totient n ≤ a + k)
    (h7 : (α : ℝ) * ((n : ℝ) + (K * Real.sqrt ((n : ℝ) + 1) + 1)) ≤
      (n : ℝ) * ((K * Real.sqrt ((n : ℝ) + 1) + 1) + 1 / δ))
    (h8 : (n : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) ≤
      (K * Real.sqrt ((n : ℝ) + 1) + 1) ^ 2 * ((a : ℝ) + (k : ℝ)) * ((b : ℝ) + (k : ℝ)))
    (hδ_pos : 0 < δ) (hK_nn : 0 ≤ K)
    (hnlo_pos : 0 < nlo) (hθlo_pos : 0 < θlo) (hδlo_pos : 0 < δlo) (hsqhi_nn : 0 ≤ sqhi)
    (hn_ge : nlo ≤ n) (hθlo_le : θlo ≤ 1 / 2) (hφ : θlo * n ≤ Nat.totient n)
    (hK_le : K ≤ Khi) (hδ_ge : δlo ≤ δ) (hsq : nlo + 1 ≤ sqhi ^ 2)
    (hu0 : (Khi * sqhi + 1) / nlo ≤ u0) (hu0_lt : u0 < 1)
    (hc0 : 1 / (δlo * nlo) ≤ c0) (hc0_lt : c0 < 1)
    (hα0 : (u0 + c0) / (1 + u0) ≤ α0) (hα0_lt : α0 < θlo)
    (hineq : α0 * u0 ^ 2 < (θlo - α0) * (1 - θlo) * (1 - u0 ^ 2)) : False := by
  rcases h6 with ⟨ha_pos, hab, hsum, hkα, hαn, htot_le⟩
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hnlo_pos hn_ge
  let L : ℝ := K * Real.sqrt ((n : ℝ) + 1) + 1
  let u : ℝ := L / n
  let c : ℝ := 1 / (δ * n)
  have hsqrt_le : Real.sqrt ((n : ℝ) + 1) / n ≤ sqhi / nlo := by
    have h1 : (Real.sqrt ((n : ℝ) + 1) / n) ^ 2 ≤ (sqhi / nlo) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
      rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (sq_pos_of_pos hnlo_pos)]
      have hdiff : ((n : ℝ) + 1) * nlo ^ 2 ≤ (nlo + 1) * (n : ℝ) ^ 2 := by
        have h0 : 0 ≤ ((n : ℝ) - nlo) * ((n : ℝ) * nlo + n + nlo) :=
          mul_nonneg (sub_nonneg.mpr hn_ge) (by positivity)
        linarith
      exact hdiff.trans (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
    exact le_of_sq_le_sq h1 (div_nonneg hsqhi_nn hnlo_pos.le)
  have hu_le : u ≤ u0 := by
    have hKsq : K * (Real.sqrt ((n : ℝ) + 1) / n) ≤ Khi * (sqhi / nlo) :=
      mul_le_mul hK_le hsqrt_le (by positivity) (hK_nn.trans hK_le)
    have hn_inv : (1 : ℝ) / n ≤ 1 / nlo :=
      one_div_le_one_div_of_le hnlo_pos hn_ge
    calc u = K * (Real.sqrt ((n : ℝ) + 1) / n) + 1 / n := by dsimp [u, L]; ring
      _ ≤ Khi * (sqhi / nlo) + 1 / nlo := add_le_add hKsq hn_inv
      _ = (Khi * sqhi + 1) / nlo := by ring
      _ ≤ u0 := hu0
  have hc_le : c ≤ c0 := by
    have hdn : δlo * nlo ≤ δ * n :=
      mul_le_mul hδ_ge hn_ge hnlo_pos.le hδ_pos.le
    calc c = 1 / (δ * n) := rfl
      _ ≤ 1 / (δlo * nlo) := one_div_le_one_div_of_le (mul_pos hδlo_pos hnlo_pos) hdn
      _ ≤ c0 := hc0
  have hu_nn : 0 ≤ u := div_nonneg (by positivity) hn_pos.le
  have hc_nn : 0 ≤ c := by positivity
  have hu0_nn : 0 ≤ u0 := hu_nn.trans hu_le
  have huc_le : (u + c) / (1 + u) ≤ (u0 + c0) / (1 + u0) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h1 : 0 ≤ (u0 - u) * (1 - c0) := mul_nonneg (sub_nonneg.mpr hu_le) (sub_nonneg.mpr
        hc0_lt.le)
    have h2 : 0 ≤ (c0 - c) * (1 + u0) := mul_nonneg (sub_nonneg.mpr hc_le) (by linarith)
    calc (u + c) * (1 + u0) = (u0 + c0) * (1 + u) - ((u0 - u) * (1 - c0) + (c0 - c) * (1 + u0)) :=
          by
          ring
      _ ≤ (u0 + c0) * (1 + u) := sub_le_self _ (add_nonneg h1 h2)
  have hα_div : (α : ℝ) / n ≤ (u + c) / (1 + u) := by
    rw [le_div_iff₀ (by linarith), div_mul_eq_mul_div, div_le_iff₀ hn_pos]
    calc (α : ℝ) * (1 + u) = ((α : ℝ) * ((n : ℝ) + L)) / n := by dsimp [u]; field_simp [hn_pos.ne']
      _ ≤ ((n : ℝ) * (L + 1 / δ)) / n := div_le_div_of_nonneg_right h7 hn_pos.le
      _ = (u + c) * n := by dsimp [u, c]; field_simp [hn_pos.ne', hδ_pos.ne']
  have hα_le_α0 : (α : ℝ) ≤ α0 * n := by
    have : (α : ℝ) / n ≤ α0 := hα_div.trans (huc_le.trans hα0); exact (div_le_iff₀ hn_pos).mp this
  have hk_lt_α0 : (k : ℝ) < α0 * n :=
    lt_of_lt_of_le (by exact_mod_cast hkα) hα_le_α0
  have hL_le : L ≤ u0 * n := by
    have : L / n ≤ u0 := hu_le; exact (div_le_iff₀ hn_pos).mp this
  have hsumR : (a : ℝ) + (b : ℝ) + (k : ℝ) = n := by exact_mod_cast hsum
  have htotR : (Nat.totient n : ℝ) ≤ (a : ℝ) + (k : ℝ) := by exact_mod_cast htot_le
  have hφ_ub : (Nat.totient n : ℝ) ≤ (1 + α0) / 2 * n := by
    have h2 : 2 * (Nat.totient n : ℝ) ≤ (n : ℝ) + (k : ℝ) := by
      have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      linarith
    linarith
  have hab_lb1 : ((Nat.totient n : ℝ) - k) * ((n : ℝ) - Nat.totient n) ≤ (a : ℝ) * (b : ℝ) := by
    have h1 : (a : ℝ) * (b : ℝ) - ((Nat.totient n : ℝ) - k) * ((n : ℝ) - Nat.totient n) =
        ((a : ℝ) + k - Nat.totient n) * ((b : ℝ) + k - Nat.totient n) := by
      rw [← hsumR]; ring
    have h2 : 0 ≤ (a : ℝ) + k - Nat.totient n := by linarith
    have h3 : 0 ≤ (b : ℝ) + k - Nat.totient n := by
      have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      linarith
    linarith [mul_nonneg h2 h3]
  have hab_lb2 : (θlo - α0) * (1 - θlo) * (n : ℝ) ^ 2 ≤
      ((Nat.totient n : ℝ) - α0 * n) * ((n : ℝ) - Nat.totient n) := by
    have h1 : ((Nat.totient n : ℝ) - α0 * n) * ((n : ℝ) - Nat.totient n) -
        (θlo - α0) * (1 - θlo) * (n : ℝ) ^ 2 =
        ((Nat.totient n : ℝ) - θlo * n) * ((1 + α0) * n - Nat.totient n - θlo * n) := by ring
    have h2 : 0 ≤ (Nat.totient n : ℝ) - θlo * n := sub_nonneg.mpr hφ
    have hα0_nn : 0 ≤ α0 := le_trans (div_nonneg (add_nonneg hu_nn hc_nn) (by linarith))
      (huc_le.trans hα0)
    have h3_mid : 0 ≤ (1 / 2 + α0 / 2 - θlo) * n := mul_nonneg (by linarith) hn_pos.le
    have h3 : 0 ≤ (1 + α0) * n - Nat.totient n - θlo * n := by linarith
    linarith [mul_nonneg h2 h3]
  have hab_lb : (θlo - α0) * (1 - θlo) * (n : ℝ) ^ 2 ≤ (a : ℝ) * (b : ℝ) := by
    have hn_φ : 0 ≤ (n : ℝ) - Nat.totient n := by
      have : Nat.totient n ≤ n := Nat.totient_le n; exact sub_nonneg.mpr (by exact_mod_cast this)
    have hstep : ((Nat.totient n : ℝ) - α0 * n) * ((n : ℝ) - Nat.totient n) ≤
        ((Nat.totient n : ℝ) - k) * ((n : ℝ) - Nat.totient n) :=
      mul_le_mul_of_nonneg_right (by linarith) hn_φ
    exact hab_lb2.trans (hstep.trans hab_lb1)
  have h13 : (a : ℝ) * (b : ℝ) * ((n : ℝ) ^ 2 - L ^ 2) ≤ (k : ℝ) * n * L ^ 2 := by
    have hid : ((a : ℝ) + k) * ((b : ℝ) + k) = (a : ℝ) * b + k * n := by rw [← hsumR]; ring
    have h8' : (n : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) ≤ L ^ 2 * ((a : ℝ) * b + k * n) := by
      calc (n : ℝ) ^ 2 * (a : ℝ) * (b : ℝ)
          ≤ L ^ 2 * ((a : ℝ) + k) * ((b : ℝ) + k) := h8
        _ = L ^ 2 * (((a : ℝ) + k) * ((b : ℝ) + k)) := by ring
        _ = L ^ 2 * ((a : ℝ) * b + k * n) := by rw [hid]
    linarith
  have hL2_le : L ^ 2 ≤ u0 ^ 2 * (n : ℝ) ^ 2 := by
    have hL_nn : 0 ≤ L := by positivity
    calc L ^ 2 ≤ (u0 * n) ^ 2 := pow_le_pow_left₀ hL_nn hL_le 2
      _ = u0 ^ 2 * (n : ℝ) ^ 2 := by ring
  have hnL_lb : (1 - u0 ^ 2) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 - L ^ 2 := by linarith
  have h1u2_nn : 0 ≤ (1 - u0 ^ 2) * (n : ℝ) ^ 2 := by
    have : u0 ^ 2 ≤ 1 := by
      calc u0 ^ 2 = u0 * u0 := sq u0
        _ ≤ 1 * 1 := mul_le_mul hu0_lt.le hu0_lt.le hu0_nn zero_le_one
        _ = 1 := one_mul 1
    exact mul_nonneg (sub_nonneg.mpr this) (sq_nonneg _)
  have hθ_sub_nn : 0 ≤ (θlo - α0) * (1 - θlo) * (n : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hα0_lt.le) (by linarith)) (sq_nonneg _)
  have hlhs : (θlo - α0) * (1 - θlo) * (1 - u0 ^ 2) * (n : ℝ) ^ 4 ≤
      (a : ℝ) * (b : ℝ) * ((n : ℝ) ^ 2 - L ^ 2) := by
    calc (θlo - α0) * (1 - θlo) * (1 - u0 ^ 2) * (n : ℝ) ^ 4
        = ((θlo - α0) * (1 - θlo) * (n : ℝ) ^ 2) * ((1 - u0 ^ 2) * (n : ℝ) ^ 2) := by ring
      _ ≤ ((a : ℝ) * (b : ℝ)) * ((n : ℝ) ^ 2 - L ^ 2) :=
          mul_le_mul hab_lb hnL_lb h1u2_nn (hθ_sub_nn.trans hab_lb)
  have hrhs : (k : ℝ) * n * L ^ 2 ≤ α0 * u0 ^ 2 * (n : ℝ) ^ 4 := by
    have hkn_nn : 0 ≤ (k : ℝ) * n := by positivity
    have hL2_nn : 0 ≤ L ^ 2 := sq_nonneg _
    calc (k : ℝ) * n * L ^ 2 ≤ (α0 * n) * n * (u0 ^ 2 * (n : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hk_lt_α0.le hn_pos.le) hL2_le hL2_nn
            (by
              have hα0_nn : 0 ≤ α0 :=
                le_trans (div_nonneg (add_nonneg hu_nn hc_nn) (by linarith)) (huc_le.trans hα0)
              exact mul_nonneg (mul_nonneg hα0_nn hn_pos.le) hn_pos.le)
      _ = α0 * u0 ^ 2 * (n : ℝ) ^ 4 := by ring
  have hcontra : (θlo - α0) * (1 - θlo) * (1 - u0 ^ 2) * (n : ℝ) ^ 4 ≤
      α0 * u0 ^ 2 * (n : ℝ) ^ 4 := hlhs.trans (h13.trans hrhs)
  have hn4_pos : 0 < (n : ℝ) ^ 4 := pow_pos hn_pos 4
  have hle : (θlo - α0) * (1 - θlo) * (1 - u0 ^ 2) ≤ α0 * u0 ^ 2 :=
    le_of_mul_le_mul_right hcontra hn4_pos
  linarith
/-- Proposition 4.2: No tuple `(α, k, a, b)` can satisfy `(6)` and `(7)-(8)` for `E = P(n), S = ∅`
when `ω(n) ≥ 8`. -/
theorem omega_ge_eight_contradiction {n α k a b : ℕ}
    (hω : 8 ≤ n.primeFactors.card)
    (h6 : 1 ≤ a ∧ a ≤ b ∧ a + b + k = n ∧ k < α ∧ α ≤ n ∧ Nat.totient n ≤ a + k)
    (h7 : (α : ℝ) * ((n : ℝ) + (((2 : ℝ) ^ n.primeFactors.card - 1) * Real.sqrt ((n : ℝ) + 1) + 1))
        ≤
      (n : ℝ) * ((((2 : ℝ) ^ n.primeFactors.card - 1) * Real.sqrt ((n : ℝ) + 1) + 1) +
        1 / theta n.primeFactors))
    (h8 : (n : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) ≤
      (((2 : ℝ) ^ n.primeFactors.card - 1) * Real.sqrt ((n : ℝ) + 1) + 1) ^ 2 *
        ((a : ℝ) + (k : ℝ)) * ((b : ℝ) + (k : ℝ))) : False := by
  let P8 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19}
  have hP8_card : P8.card = 8 := by decide
  have hP8_prod : ∏ p ∈ P8, p = 9699690 := by decide
  have hP8_le19 : ∀ p ∈ P8, p ≤ 19 := by decide
  have hP8_ge2 : ∀ p ∈ P8, 2 ≤ p := by decide
  have hP8_theta_prod : ∏ p ∈ P8, (((p : ℝ) - 1) ^ 2 / (4 * (p : ℝ))) = 1399680 / 323323 := by
    dsimp [P8]; norm_num
  let A0 : Finset ℕ := n.primeFactors ∩ P8
  let B0 : Finset ℕ := n.primeFactors \ P8
  let C0 : Finset ℕ := P8 \ n.primeFactors
  have hCB_card : C0.card ≤ B0.card := by
    have h1 : (P8 ∩ n.primeFactors).card + C0.card = P8.card :=
      Finset.card_inter_add_card_sdiff P8 n.primeFactors
    rw [Finset.inter_comm] at h1; change A0.card + C0.card = P8.card at h1
    have h2 : A0.card + B0.card = n.primeFactors.card :=
      Finset.card_inter_add_card_sdiff n.primeFactors P8
    omega
  have hB0_ge23 : ∀ p ∈ B0, 23 ≤ p := by
    intro p hp; rw [Finset.mem_sdiff] at hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    by_contra hlt
    have hle : p ≤ 22 := Nat.le_of_not_lt hlt
    have hp_mem : p ∈ P8 := by
      interval_cases p <;> first | exact absurd hp_prime (by decide) | decide
    exact hp.2 hp_mem
  have hC0_le19 : ∀ p ∈ C0, p ≤ 19 := fun p hp => hP8_le19 p (Finset.sdiff_subset hp)
  have hC0_ge2 : ∀ p ∈ C0, 2 ≤ p := fun p hp => hP8_ge2 p (Finset.sdiff_subset hp)
  have hprod_CB : ∏ p ∈ C0, p ≤ ∏ p ∈ B0, p := by
    calc ∏ p ∈ C0, p ≤ ∏ _p ∈ C0, 19 := Finset.prod_le_prod fun p hp => hC0_le19 p hp
      _ = 19 ^ C0.card := Finset.prod_const _
      _ ≤ 23 ^ C0.card := Nat.pow_le_pow_left (by omega) _
      _ ≤ 23 ^ B0.card := Nat.pow_le_pow_right (by omega) hCB_card
      _ = ∏ _p ∈ B0, 23 := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ B0, p := Finset.prod_le_prod fun p hp => hB0_ge23 p hp
  have hn_pos_nat : 0 < n := by omega
  have hprod_pf_dvd : ∏ p ∈ n.primeFactors, p ∣ n := Nat.prod_primeFactors_dvd n
  have hprod_pf_le : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd hn_pos_nat hprod_pf_dvd
  have hprod_pf_ge : 9699690 ≤ ∏ p ∈ n.primeFactors, p := by
    have hP8_eq : A0 ∪ C0 = P8 := by
      ext p; simp only [A0, C0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hp : p ∈ n.primeFactors <;> simp [hp]
    have hPf_eq : A0 ∪ B0 = n.primeFactors := by
      ext p; simp only [A0, B0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hp : p ∈ P8 <;> simp [hp]
    have hdisj1 : Disjoint A0 C0 :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hdisj2 : Disjoint A0 B0 :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    rw [← hPf_eq, Finset.prod_union hdisj2]; rw [← hP8_prod, ← hP8_eq, Finset.prod_union hdisj1]
    exact Nat.mul_le_mul_left _ hprod_CB
  have hn_ge_P8 : 9699690 ≤ n := hprod_pf_ge.trans hprod_pf_le
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
  have hq_le : (n : ℝ) + 1 ≤ (9699691 / 9699690 : ℝ) * n := by
    have : (9699690 : ℝ) ≤ n := by exact_mod_cast hn_ge_P8
    linarith
  have hii : (4 : ℝ) ^ n.primeFactors.card * 9699690 ≤ 65536 * (n : ℝ) := by
    have hP8_eq : A0 ∪ C0 = P8 := by
      ext p; simp only [A0, C0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hp : p ∈ n.primeFactors <;> simp [hp]
    have hPf_eq : A0 ∪ B0 = n.primeFactors := by
      ext p; simp only [A0, B0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hp : p ∈ P8 <;> simp [hp]
    have hdisj1 : Disjoint A0 C0 :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hdisj2 : Disjoint A0 B0 :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hA0C0 : A0.card + C0.card = 8 := by
      rw [← Finset.card_union_of_disjoint hdisj1, hP8_eq, hP8_card]
    have hA0B0 : A0.card + B0.card = n.primeFactors.card := by
      rw [← Finset.card_union_of_disjoint hdisj2, hPf_eq]
    have h96 : (9699690 : ℝ) = (∏ p ∈ A0, (p : ℝ)) * (∏ p ∈ C0, (p : ℝ)) := by
      have : (9699690 : ℝ) = ((∏ p ∈ P8, p : ℕ) : ℝ) := by rw [hP8_prod]; norm_num
      rw [this, ← hP8_eq, Finset.prod_union hdisj1, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
    have hn_pf : (∏ p ∈ A0, (p : ℝ)) * (∏ p ∈ B0, (p : ℝ)) ≤ n := by
      have : (∏ p ∈ A0, (p : ℝ)) * (∏ p ∈ B0, (p : ℝ)) =
          ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
        rw [← hPf_eq, Finset.prod_union hdisj2, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
      rw [this]
      exact_mod_cast hprod_pf_le
    calc (4 : ℝ) ^ n.primeFactors.card * 9699690
        = (4 : ℝ) ^ A0.card * (4 : ℝ) ^ B0.card * ((∏ p ∈ A0, (p : ℝ)) * ∏ p ∈ C0, (p : ℝ)) := by
          rw [← hA0B0, pow_add, h96]
      _ = (4 : ℝ) ^ A0.card * (∏ p ∈ A0, (p : ℝ)) * ((4 : ℝ) ^ B0.card * ∏ p ∈ C0, (p : ℝ)) := by
          ring
      _ = (4 : ℝ) ^ (A0.card + C0.card) * (∏ p ∈ A0, (p : ℝ)) *
          ((4 : ℝ) ^ (B0.card - C0.card) * ∏ p ∈ C0, (p : ℝ)) := by
          have h4pow : (4 : ℝ) ^ B0.card = (4 : ℝ) ^ C0.card * (4 : ℝ) ^ (B0.card - C0.card) := by
            rw [← pow_add, Nat.add_sub_cancel' hCB_card]
          rw [h4pow]; ring
      _ ≤ (4 : ℝ) ^ 8 * (∏ p ∈ A0, (p : ℝ)) * (∏ p ∈ B0, (p : ℝ)) := by
          rw [hA0C0]
          have h1 : ∏ p ∈ C0, (p : ℝ) ≤ 19 ^ C0.card := by
            calc ∏ p ∈ C0, (p : ℝ) ≤ ∏ _p ∈ C0, (19 : ℝ) :=
                  Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
                    fun p hp => by exact_mod_cast hC0_le19 p hp
              _ = 19 ^ C0.card := Finset.prod_const _
          have h2 : (4 : ℝ) ^ (B0.card - C0.card) * ∏ p ∈ C0, (p : ℝ) ≤ ∏ p ∈ B0, (p : ℝ) := by
            calc (4 : ℝ) ^ (B0.card - C0.card) * ∏ p ∈ C0, (p : ℝ)
                ≤ (23 : ℝ) ^ (B0.card - C0.card) * 19 ^ C0.card :=
                  mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _) h1
                    (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
              _ ≤ (23 : ℝ) ^ (B0.card - C0.card) * 23 ^ C0.card :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
                    (by positivity)
              _ = (23 : ℝ) ^ B0.card := by rw [← pow_add, Nat.sub_add_cancel hCB_card]
              _ = ∏ _p ∈ B0, (23 : ℝ) := (Finset.prod_const _).symm
              _ ≤ ∏ p ∈ B0, (p : ℝ) :=
                  Finset.prod_le_prod₀ (fun _ _ => by norm_num)
                    fun p hp => by exact_mod_cast hB0_ge23 p hp
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 65536 * (n : ℝ) := by
          rw [mul_assoc]
          have : (4 : ℝ) ^ 8 = 65536 := by norm_num
          rw [this]; exact mul_le_mul_of_nonneg_left hn_pf (by norm_num)
  have hθ_sq_ge : (43 / 10 : ℝ) * (4 : ℝ) ^ n.primeFactors.card <
      theta n.primeFactors ^ 2 * (n : ℝ) := by
    have hC0_bd : ∀ p ∈ C0, (((p : ℝ) - 1) ^ 2 / (4 * (p : ℝ))) ≤ 9 / 2 := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hC0_ge2 p hp
      have hp19 : (p : ℝ) ≤ 19 := by exact_mod_cast hC0_le19 p hp
      have hp_pos : (0 : ℝ) < p := by linarith
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have h1 : 0 ≤ ((p : ℝ) - 2) * (19 - p) := mul_nonneg (by linarith) (by linarith); linarith
    have hB0_bd : ∀ p ∈ B0, 9 / 2 ≤ (((p : ℝ) - 1) ^ 2 / (4 * (p : ℝ))) := by
      intro p hp
      have hp23 : (23 : ℝ) ≤ p := by exact_mod_cast hB0_ge23 p hp
      have hp_pos : (0 : ℝ) < p := by linarith
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      have h1 : 0 ≤ ((p : ℝ) - 23) * ((p : ℝ) + 3) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hprod_rat : ∏ p ∈ C0, (((p : ℝ) - 1) ^ 2 / (4 * (p : ℝ))) ≤
        ∏ p ∈ B0, (((p : ℝ) - 1) ^ 2 / (4 * (p : ℝ))) := by
      have h1 : ∏ p ∈ C0, (((p : ℝ) - 1) ^ 2 / (4 * (p : ℝ))) ≤ (9 / 2 : ℝ) ^ C0.card := by
        calc ∏ p ∈ C0, (((p : ℝ) - 1) ^ 2 / (4 * (p : ℝ)))
            ≤ ∏ _p ∈ C0, (9 / 2 : ℝ) :=
              Finset.prod_le_prod₀ (fun p hp => by positivity) hC0_bd
          _ = (9 / 2 : ℝ) ^ C0.card := Finset.prod_const _
      have h2 : (9 / 2 : ℝ) ^ B0.card ≤ ∏ p ∈ B0, (((p : ℝ) - 1) ^ 2 / (4 * (p : ℝ))) := by
        calc (9 / 2 : ℝ) ^ B0.card = ∏ _p ∈ B0, (9 / 2 : ℝ) := (Finset.prod_const _).symm
          _ ≤ ∏ p ∈ B0, (((p : ℝ) - 1) ^ 2 / (4 * (p : ℝ))) :=
              Finset.prod_le_prod₀ (fun _ _ => by norm_num) hB0_bd
      exact h1.trans ((pow_le_pow_right₀ (by norm_num) hCB_card).trans h2)
    have hP8_eq : A0 ∪ C0 = P8 := by
      ext p; simp only [A0, C0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hp : p ∈ n.primeFactors <;> simp [hp]
    have hPf_eq : A0 ∪ B0 = n.primeFactors := by
      ext p; simp only [A0, B0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hp : p ∈ P8 <;> simp [hp]
    have hdisj1 : Disjoint A0 C0 :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hdisj2 : Disjoint A0 B0 :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hprod_pf_rat : (1399680 / 323323 : ℝ) ≤
        ∏ p ∈ n.primeFactors, (((p : ℝ) - 1) ^ 2 / (4 * (p : ℝ))) := by
      rw [← hPf_eq, Finset.prod_union hdisj2]
      rw [← hP8_theta_prod, ← hP8_eq, Finset.prod_union hdisj1]
      exact mul_le_mul_of_nonneg_left hprod_rat (Finset.prod_nonneg fun p hp => by positivity)
    have hθ_eq : theta n.primeFactors ^ 2 * ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) =
        (4 : ℝ) ^ n.primeFactors.card *
          ∏ p ∈ n.primeFactors, (((p : ℝ) - 1) ^ 2 / (4 * (p : ℝ))) := by
      dsimp [theta]; rw [← Finset.prod_pow, Nat.cast_prod, ← Finset.prod_mul_distrib]
      have h4 : (4 : ℝ) ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, (4 : ℝ) :=
        (Finset.prod_const _).symm
      rw [h4, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun p hp => ?_
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      field_simp [hp_pos.ne']
    have hθ_ge1 : (1399680 / 323323 : ℝ) * (4 : ℝ) ^ n.primeFactors.card ≤
        theta n.primeFactors ^ 2 * (n : ℝ) := by
      have hθ_nn : 0 ≤ theta n.primeFactors ^ 2 := sq_nonneg _
      have hle_n : ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ≤ n := by exact_mod_cast hprod_pf_le
      calc (1399680 / 323323 : ℝ) * (4 : ℝ) ^ n.primeFactors.card
          ≤ (∏ p ∈ n.primeFactors, (((p : ℝ) - 1) ^ 2 / (4 * (p : ℝ)))) *
              (4 : ℝ) ^ n.primeFactors.card :=
            mul_le_mul_of_nonneg_right hprod_pf_rat (by positivity)
        _ = theta n.primeFactors ^ 2 * ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
            rw [hθ_eq, mul_comm]
        _ ≤ theta n.primeFactors ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hle_n hθ_nn
    have h4pow_pos : (0 : ℝ) < (4 : ℝ) ^ n.primeFactors.card := by positivity
    have hfrac : (43 / 10 : ℝ) < 1399680 / 323323 := by norm_num
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hfrac h4pow_pos) hθ_ge1
  let L : ℝ := ((2 : ℝ) ^ n.primeFactors.card - 1) * Real.sqrt ((n : ℝ) + 1) + 1
  have hsqrt_ge1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith)
  have hL_le_2 : L ≤ (2 : ℝ) ^ n.primeFactors.card * Real.sqrt ((n : ℝ) + 1) := by
    dsimp [L]; linarith
  have hL_nn : 0 ≤ L := by
    dsimp [L]
    have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n.primeFactors.card :=
      one_le_pow₀ (by norm_num)
    positivity
  have hL2_le_4 : L ^ 2 ≤ (4 : ℝ) ^ n.primeFactors.card * ((n : ℝ) + 1) := by
    have h1 := mul_self_le_mul_self hL_nn hL_le_2
    have h2 : ((2 : ℝ) ^ n.primeFactors.card * Real.sqrt ((n : ℝ) + 1)) *
        ((2 : ℝ) ^ n.primeFactors.card * Real.sqrt ((n : ℝ) + 1)) =
        (4 : ℝ) ^ n.primeFactors.card * ((n : ℝ) + 1) := by
      have h4 : ((2 : ℝ) ^ n.primeFactors.card) ^ 2 = (4 : ℝ) ^ n.primeFactors.card := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc _ = ((2 : ℝ) ^ n.primeFactors.card) ^ 2 * (Real.sqrt ((n : ℝ) + 1)) ^ 2 := by ring
        _ = (4 : ℝ) ^ n.primeFactors.card * ((n : ℝ) + 1) := by
          rw [h4, Real.sq_sqrt (by positivity)]
    linarith
  have hθ_pos : 0 < theta n.primeFactors := by
    refine Finset.prod_pos fun p hp => ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1; linarith
  have hφ_eq : (Nat.totient n : ℝ) = theta n.primeFactors * (n : ℝ) := by
    have htot := Nat.totient_eq_mul_prod_factors n
    have hcast := congrArg (Rat.cast (K := ℝ)) htot
    push_cast at hcast; rw [hcast, mul_comm]; dsimp [theta]; congr 1
    refine Finset.prod_congr rfl fun p _ => ?_; rw [one_div]
  have hL_le_φ : L ≤ (49 / 100 : ℝ) * (Nat.totient n : ℝ) := by
    have hL2 : L ^ 2 < ((49 / 100 : ℝ) * (theta n.primeFactors * n)) ^ 2 := by
      have h4_lt : (4 : ℝ) ^ n.primeFactors.card < (10 / 43 : ℝ) * (theta n.primeFactors ^ 2 * n)
          := by
        linarith
      have h1 : (4 : ℝ) ^ n.primeFactors.card * ((n : ℝ) + 1) <
          ((10 / 43 : ℝ) * (theta n.primeFactors ^ 2 * n)) * ((9699691 / 9699690 : ℝ) * n) := by
        calc (4 : ℝ) ^ n.primeFactors.card * ((n : ℝ) + 1)
            ≤ (4 : ℝ) ^ n.primeFactors.card * ((9699691 / 9699690 : ℝ) * n) :=
              mul_le_mul_of_nonneg_left hq_le (by positivity)
          _ < ((10 / 43 : ℝ) * (theta n.primeFactors ^ 2 * n)) * ((9699691 / 9699690 : ℝ) * n) :=
              mul_lt_mul_of_pos_right h4_lt (by positivity)
      have h2 : ((10 / 43 : ℝ) * (theta n.primeFactors ^ 2 * n)) * ((9699691 / 9699690 : ℝ) * n) <
          ((49 / 100 : ℝ) * (theta n.primeFactors * n)) ^ 2 := by
        have hpos : 0 < (theta n.primeFactors * n) ^ 2 := by positivity
        have hc : (10 / 43 : ℝ) * (9699691 / 9699690 : ℝ) < (49 / 100 : ℝ) ^ 2 := by norm_num
        calc ((10 / 43 : ℝ) * (theta n.primeFactors ^ 2 * n)) * ((9699691 / 9699690 : ℝ) * n)
            = ((10 / 43 : ℝ) * (9699691 / 9699690 : ℝ)) * (theta n.primeFactors * n) ^ 2 := by ring
          _ < (49 / 100 : ℝ) ^ 2 * (theta n.primeFactors * n) ^ 2 :=
            mul_lt_mul_of_pos_right hc hpos
          _ = ((49 / 100 : ℝ) * (theta n.primeFactors * n)) ^ 2 := by ring
      exact hL2_le_4.trans_lt (h1.trans h2)
    rw [hφ_eq]; exact (le_of_sq_le_sq hL2.le (by positivity))
  have hL_le_n : L ≤ (1 / 10 : ℝ) * (n : ℝ) := by
    have hL2 : L ^ 2 < ((1 / 10 : ℝ) * n) ^ 2 := by
      have h4_le : (4 : ℝ) ^ n.primeFactors.card ≤ (65536 / 9699690 : ℝ) * n := by linarith
      have h1 : (4 : ℝ) ^ n.primeFactors.card * ((n : ℝ) + 1) ≤
          ((65536 / 9699690 : ℝ) * n) * ((9699691 / 9699690 : ℝ) * n) :=
        mul_le_mul h4_le hq_le (by positivity) (by positivity)
      have h2 : ((65536 / 9699690 : ℝ) * n) * ((9699691 / 9699690 : ℝ) * n) <
          ((1 / 10 : ℝ) * n) ^ 2 := by
        have hpos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
        have hc : (65536 / 9699690 : ℝ) * (9699691 / 9699690 : ℝ) < (1 / 10 : ℝ) ^ 2 := by norm_num
        calc ((65536 / 9699690 : ℝ) * n) * ((9699691 / 9699690 : ℝ) * n)
            = ((65536 / 9699690 : ℝ) * (9699691 / 9699690 : ℝ)) * (n : ℝ) ^ 2 := by ring
          _ < (1 / 10 : ℝ) ^ 2 * (n : ℝ) ^ 2 := mul_lt_mul_of_pos_right hc hpos
          _ = ((1 / 10 : ℝ) * n) ^ 2 := by ring
      exact (hL2_le_4.trans h1).trans_lt h2
    exact le_of_sq_le_sq hL2.le (by positivity)
  have hinvθ_le : 1 / theta n.primeFactors ≤ (1 / 100 : ℝ) * (Nat.totient n : ℝ) := by
    have h4pow_ge : (65536 : ℝ) ≤ (4 : ℝ) ^ n.primeFactors.card := by
      have : (4 : ℝ) ^ 8 ≤ (4 : ℝ) ^ n.primeFactors.card :=
        pow_le_pow_right₀ (by norm_num) hω
      norm_num at this ⊢; exact this
    have hθ2n_gt : (100 : ℝ) < theta n.primeFactors ^ 2 * n := by
      have : (43 / 10 : ℝ) * 65536 < theta n.primeFactors ^ 2 * n :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left h4pow_ge (by norm_num)) hθ_sq_ge
      linarith
    rw [hφ_eq, div_le_iff₀ hθ_pos]
    calc (1 : ℝ) ≤ (1 / 100 : ℝ) * (theta n.primeFactors ^ 2 * n) := by linarith
      _ = (1 / 100 : ℝ) * (theta n.primeFactors * n) * theta n.primeFactors := by ring
  have hα_le_half : (α : ℝ) ≤ (1 / 2 : ℝ) * (Nat.totient n : ℝ) := by
    have hL_sum : L + 1 / theta n.primeFactors ≤ (1 / 2 : ℝ) * (Nat.totient n : ℝ) := by linarith
    have hα_lt_sum : (α : ℝ) * ((n : ℝ) + L) ≤ (n : ℝ) * (L + 1 / theta n.primeFactors) := h7
    have h1 : (α : ℝ) * (n : ℝ) ≤ (α : ℝ) * ((n : ℝ) + L) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h2 : (α : ℝ) * (n : ℝ) ≤ (n : ℝ) * ((1 / 2 : ℝ) * (Nat.totient n : ℝ)) :=
      h1.trans (hα_lt_sum.trans (mul_le_mul_of_nonneg_left hL_sum hn_pos.le))
    rw [mul_comm (n : ℝ)] at h2; exact le_of_mul_le_mul_right h2 hn_pos
  have hk_lt_half : (k : ℝ) < (1 / 2 : ℝ) * (Nat.totient n : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast h6.2.2.2.1) hα_le_half
  have hsumR : (a : ℝ) + (b : ℝ) + (k : ℝ) = n := by exact_mod_cast h6.2.2.1
  have htotR : (Nat.totient n : ℝ) ≤ (a : ℝ) + (k : ℝ) := by exact_mod_cast h6.2.2.2.2.2
  have hn_sub_φ : (1 / 4 : ℝ) * (n : ℝ) ≤ (n : ℝ) - (Nat.totient n : ℝ) := by
    have h2φ : 2 * (Nat.totient n : ℝ) ≤ (n : ℝ) + (k : ℝ) := by
      have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h6.2.1
      linarith
    have hφ_le_n : (Nat.totient n : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
    linarith
  have hab_lb1 : ((Nat.totient n : ℝ) - k) * ((n : ℝ) - Nat.totient n) ≤ (a : ℝ) * (b : ℝ) := by
    have h1 : (a : ℝ) * (b : ℝ) - ((Nat.totient n : ℝ) - k) * ((n : ℝ) - Nat.totient n) =
        ((a : ℝ) + k - Nat.totient n) * ((b : ℝ) + k - Nat.totient n) := by
      rw [← hsumR]; ring
    have h2 : 0 ≤ (a : ℝ) + k - Nat.totient n := by linarith
    have h3 : 0 ≤ (b : ℝ) + k - Nat.totient n := by
      have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h6.2.1
      linarith
    linarith [mul_nonneg h2 h3]
  have hab_lb : (1 / 8 : ℝ) * (Nat.totient n : ℝ) * (n : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
    have hφ_k : (1 / 2 : ℝ) * (Nat.totient n : ℝ) ≤ (Nat.totient n : ℝ) - k := by linarith
    have hprod : ((1 / 2 : ℝ) * (Nat.totient n : ℝ)) * ((1 / 4 : ℝ) * (n : ℝ)) ≤
        ((Nat.totient n : ℝ) - k) * ((n : ℝ) - Nat.totient n) :=
      mul_le_mul hφ_k hn_sub_φ (by positivity) (by linarith)
    linarith [hprod.trans hab_lb1]
  have hL2_ub : L ^ 2 ≤ (1 / 100 : ℝ) * (n : ℝ) ^ 2 := by
    calc L ^ 2 ≤ ((1 / 10 : ℝ) * n) ^ 2 := pow_le_pow_left₀ hL_nn hL_le_n 2
      _ = (1 / 100 : ℝ) * (n : ℝ) ^ 2 := by ring
  have hnL_lb : (99 / 100 : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 - L ^ 2 := by linarith
  have h13 : (a : ℝ) * (b : ℝ) * ((n : ℝ) ^ 2 - L ^ 2) ≤ (k : ℝ) * (n : ℝ) * L ^ 2 := by
    have hid : ((a : ℝ) + k) * ((b : ℝ) + k) = (a : ℝ) * b + k * n := by rw [← hsumR]; ring
    have h8' : (n : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) ≤ L ^ 2 * ((a : ℝ) * b + k * n) := by
      calc (n : ℝ) ^ 2 * (a : ℝ) * (b : ℝ)
          ≤ L ^ 2 * ((a : ℝ) + k) * ((b : ℝ) + k) := h8
        _ = L ^ 2 * (((a : ℝ) + k) * ((b : ℝ) + k)) := by ring
        _ = L ^ 2 * ((a : ℝ) * b + k * n) := by rw [hid]
    linarith
  have hlhs : (99 / 800 : ℝ) * (Nat.totient n : ℝ) * (n : ℝ) ^ 3 ≤
      (a : ℝ) * (b : ℝ) * ((n : ℝ) ^ 2 - L ^ 2) := by
    calc (99 / 800 : ℝ) * (Nat.totient n : ℝ) * (n : ℝ) ^ 3
        = ((1 / 8 : ℝ) * (Nat.totient n : ℝ) * (n : ℝ)) * ((99 / 100 : ℝ) * (n : ℝ) ^ 2) := by ring
      _ ≤ ((a : ℝ) * (b : ℝ)) * ((n : ℝ) ^ 2 - L ^ 2) :=
          mul_le_mul hab_lb hnL_lb (by positivity) (by positivity)
  have hrhs : (k : ℝ) * (n : ℝ) * L ^ 2 ≤ (1 / 200 : ℝ) * (Nat.totient n : ℝ) * (n : ℝ) ^ 3 := by
    calc (k : ℝ) * (n : ℝ) * L ^ 2
        ≤ ((1 / 2 : ℝ) * (Nat.totient n : ℝ)) * (n : ℝ) * ((1 / 100 : ℝ) * (n : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hk_lt_half.le hn_pos.le) hL2_ub (sq_nonneg _)
            (by positivity)
      _ = (1 / 200 : ℝ) * (Nat.totient n : ℝ) * (n : ℝ) ^ 3 := by ring
  have hφ_pos : (0 : ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.mpr hn_pos_nat
  have hcontra : (99 / 800 : ℝ) * (Nat.totient n : ℝ) * (n : ℝ) ^ 3 ≤
      (1 / 200 : ℝ) * (Nat.totient n : ℝ) * (n : ℝ) ^ 3 := hlhs.trans (h13.trans hrhs)
  have hpos_m : (0 : ℝ) < (Nat.totient n : ℝ) * (n : ℝ) ^ 3 := by positivity
  have hle : (99 / 800 : ℝ) ≤ 1 / 200 := by
    rw [mul_assoc, mul_assoc (1 / 200 : ℝ)] at hcontra
    exact le_of_mul_le_mul_right hcontra hpos_m
  norm_num at hle
private lemma prime_gt_2_ge_3 {p : ℕ} (_hp : p.Prime) (h : 2 < p) : 3 ≤ p := by omega
private lemma prime_gt_3_ge_5 {p : ℕ} (hp : p.Prime) (h : 3 < p) : 5 ≤ p := by
  by_contra hlt; have : p = 4 := by omega
  subst this; exact absurd hp (by decide)
private lemma prime_gt_5_ge_7 {p : ℕ} (hp : p.Prime) (h : 5 < p) : 7 ≤ p := by
  by_contra hlt; have : p = 6 := by omega
  subst this; exact absurd hp (by decide)
private lemma prime_gt_7_ge_11 {p : ℕ} (hp : p.Prime) (h : 7 < p) : 11 ≤ p := by
  by_contra hlt; have : p ≤ 10 := by omega
  interval_cases p <;> simp_all <;> exact absurd hp (by decide)
private lemma prime_gt_11_ge_13 {p : ℕ} (hp : p.Prime) (h : 11 < p) : 13 ≤ p := by
  by_contra hlt; have : p = 12 := by omega
  subst this; exact absurd hp (by decide)
private lemma prime_gt_13_ge_17 {p : ℕ} (hp : p.Prime) (h : 13 < p) : 17 ≤ p := by
  by_contra hlt; have : p ≤ 16 := by omega
  interval_cases p <;> simp_all <;> exact absurd hp (by decide)
private lemma one_sub_inv_le_of_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (1 - 1 / (a : ℝ)) ≤ (1 - 1 / (b : ℝ)) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hinv : 1 / (b : ℝ) ≤ 1 / (a : ℝ) := one_div_le_one_div_of_le haR habR; linarith
private lemma totient_eq_theta_mul {n : ℕ} :
    (Nat.totient n : ℝ) = theta n.primeFactors * (n : ℝ) := by
  have htot : (Nat.totient n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors n
  have hcast := congrArg (Rat.cast (K := ℝ)) htot
  push_cast at hcast; rw [hcast, mul_comm]; dsimp [theta]; simp_rw [one_div]
set_option maxHeartbeats 400000 in
theorem analytic_ge_8100 {F : Type*} [Field F] [Fintype F]
    (hq : 8100 ≤ Fintype.card F) (a0 : Fˣ)
    (ha0 : ¬ IsPrimitiveRoot (a0 : F) (Fintype.card F - 1)) :
    ∃ c : Fin (Fintype.card F - 1) ≃ Fˣ,
      ∀ i : Fin (Fintype.card F - 1),
        IsPrimitiveRoot ((c i : F) *
          (c ⟨(i.val + 1) % (Fintype.card F - 1),
            Nat.mod_lt _ (Nat.sub_pos_of_lt (by omega))⟩ : F) + a0)
          (Fintype.card F - 1) := by
  classical
  refine MasterAnalyticCriterion (by omega) a0 ha0 ?_; rintro ⟨α, k, a, b, h6, h78, -⟩
  set n := Fintype.card F - 1
  have hn_8099 : 8099 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hq_eq : (Fintype.card F : ℝ) = (n : ℝ) + 1 := by
    have : Fintype.card F = n + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  by_cases hω8 : 8 ≤ n.primeFactors.card
  · have hunsieved := h78 n.primeFactors ∅ (Finset.disjoint_empty_right _)
      (Finset.union_empty _) (by simp [sieveDelta])
    dsimp [L_CHT, K_CHT] at hunsieved
    simp only [sieveDelta, Finset.sum_empty, sub_zero, mul_one, hq_eq] at hunsieved
    exact omega_ge_eight_contradiction hω8 h6 hunsieved.1 hunsieved.2
  · have hω_lt : n.primeFactors.card ≤ 7 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hω8)
    have hpf_ne : n.primeFactors.Nonempty := by
      have : 1 < n := by omega
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd this.ne'
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hn_pos.ne'⟩⟩
    have hω_pos : 1 ≤ n.primeFactors.card := hpf_ne.card_pos
    let ps := n.primeFactors.sort (· ≤ ·)
    have hps_len : ps.length = n.primeFactors.card := Finset.length_sort _
    have hps_nodup : ps.Nodup := Finset.sort_nodup _ _
    have hps_sorted_le : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hps_sorted : ps.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem] at hps_sorted_le ⊢; intro i j hi hj hij
      exact lt_of_le_of_ne (hps_sorted_le i j hi hj hij)
        (fun heq => hij.ne (hps_nodup.getElem_inj_iff.mp heq))
    have hps_mem : ∀ p ∈ ps, p ∈ n.primeFactors := fun p hp => (Finset.mem_sort _).mp hp
    have hps_prime : ∀ p ∈ ps, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hps_mem p hp)
    have hps_set : ps.toFinset = n.primeFactors := by ext p; simp [ps]
    have hθ_prod : theta n.primeFactors = (ps.map (fun p : ℕ => 1 - 1 / (p : ℝ))).prod := by
      dsimp [theta]; rw [← hps_set]
      exact List.prod_toFinset (fun p : ℕ => 1 - 1 / (p : ℝ)) hps_nodup
    have hn_prod : ∏ p ∈ n.primeFactors, p ≤ n := Nat.prod_primeFactors_dvd n |> Nat.le_of_dvd
        hn_pos
    have hps_prod : ps.prod ≤ n := by
      have heq : ps.prod = ∏ p ∈ n.primeFactors, p := by
        rw [← hps_set]; have := List.prod_toFinset id hps_nodup
        simpa [List.map_id] using this.symm
      rw [heq]; exact hn_prod
    have hp0_ge : ∀ (h0 : 0 < ps.length), 2 ≤ ps[0] := fun h0 =>
      (hps_prime ps[0] (List.getElem_mem h0)).two_le
    have hp1_ge : ∀ (h1 : 1 < ps.length), 3 ≤ ps[1] := fun h1 =>
      prime_gt_2_ge_3 (hps_prime _ (List.getElem_mem h1))
        (lt_of_le_of_lt (hp0_ge (by omega))
          ((List.pairwise_iff_getElem.mp hps_sorted) 0 1 (by omega) h1 (by omega)))
    have hp2_ge : ∀ (h2 : 2 < ps.length), 5 ≤ ps[2] := fun h2 =>
      prime_gt_3_ge_5 (hps_prime _ (List.getElem_mem h2))
        (lt_of_le_of_lt (hp1_ge (by omega))
          ((List.pairwise_iff_getElem.mp hps_sorted) 1 2 (by omega) h2 (by omega)))
    have hp3_ge : ∀ (h3 : 3 < ps.length), 7 ≤ ps[3] := fun h3 =>
      prime_gt_5_ge_7 (hps_prime _ (List.getElem_mem h3))
        (lt_of_le_of_lt (hp2_ge (by omega))
          ((List.pairwise_iff_getElem.mp hps_sorted) 2 3 (by omega) h3 (by omega)))
    have hp4_ge : ∀ (h4 : 4 < ps.length), 11 ≤ ps[4] := fun h4 =>
      prime_gt_7_ge_11 (hps_prime _ (List.getElem_mem h4))
        (lt_of_le_of_lt (hp3_ge (by omega))
          ((List.pairwise_iff_getElem.mp hps_sorted) 3 4 (by omega) h4 (by omega)))
    have hp5_ge : ∀ (h5 : 5 < ps.length), 13 ≤ ps[5] := fun h5 =>
      prime_gt_11_ge_13 (hps_prime _ (List.getElem_mem h5))
        (lt_of_le_of_lt (hp4_ge (by omega))
          ((List.pairwise_iff_getElem.mp hps_sorted) 4 5 (by omega) h5 (by omega)))
    have hp6_ge : ∀ (h6 : 6 < ps.length), 17 ≤ ps[6] := fun h6 =>
      prime_gt_13_ge_17 (hps_prime _ (List.getElem_mem h6))
        (lt_of_le_of_lt (hp5_ge (by omega))
          ((List.pairwise_iff_getElem.mp hps_sorted) 5 6 (by omega) h6 (by omega)))
    have hθ_pos : 0 < theta n.primeFactors := by
      refine Finset.prod_pos fun p hp => ?_
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1; linarith
    have hunsieved := h78 n.primeFactors ∅ (Finset.disjoint_empty_right _)
      (Finset.union_empty _) (by simp [sieveDelta])
    dsimp [L_CHT, K_CHT] at hunsieved
    simp only [sieveDelta, Finset.sum_empty, sub_zero, mul_one, hq_eq] at hunsieved
    have hφ_eq : (Nat.totient n : ℝ) = theta n.primeFactors * (n : ℝ) := totient_eq_theta_mul
    have hr_cases : n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 ∨ n.primeFactors.card = 3 ∨
        n.primeFactors.card = 4 ∨ n.primeFactors.card = 5 ∨ n.primeFactors.card = 6 ∨
        n.primeFactors.card = 7 := by omega
    rcases hr_cases with hr | hr | hr | hr | hr | hr | hr
    · -- r = 1
      have hlen1 : ps.length = 1 := hps_len.trans hr
      rcases List.length_eq_one_iff.mp hlen1 with ⟨p0, hps_eq⟩
      have hp0 : 2 ≤ p0 := by
        have h := hp0_ge (by omega); simp [hps_eq] at h; exact h
      have hθ_ge : (1 / 2 : ℝ) ≤ theta n.primeFactors := by
        rw [hθ_prod, hps_eq]; simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
        linarith [one_sub_inv_le_of_le (by norm_num) hp0]
      have hφ_ge : (1 / 2 : ℝ) * n ≤ Nat.totient n := by
        rw [hφ_eq]; exact mul_le_mul_of_nonneg_right hθ_ge (Nat.cast_nonneg _)
      exact ce_of_const_bounds (nlo := 8099) (θlo := 1/2) (Khi := 1) (δlo := 1/2)
        (sqhi := 90) (u0 := 1/50) (c0 := 1/1000) (α0 := 1/40)
        h6 hunsieved.1 hunsieved.2 hθ_pos (by rw [hr]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by exact_mod_cast hn_8099) (by norm_num) hφ_ge (by rw [hr]; norm_num) hθ_ge
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · -- r = 2
      have hlen2 : ps.length = 2 := hps_len.trans hr
      rcases List.length_eq_two.mp hlen2 with ⟨p0, p1, hps_eq⟩
      have hp0 : 2 ≤ p0 := by
        have h := hp0_ge (by omega); simp [hps_eq] at h; exact h
      have hp1 : 3 ≤ p1 := by
        have h := hp1_ge (by omega)
        simp only [hps_eq, List.getElem_cons_succ, List.getElem_cons_zero] at h; exact h
      have hθ_ge : (1 / 3 : ℝ) ≤ theta n.primeFactors := by
        rw [hθ_prod, hps_eq]; simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
        have h1 : (1 - 1 / (2 : ℝ)) ≤ 1 - 1 / (p0 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp0
        have h2 : (1 - 1 / (3 : ℝ)) ≤ 1 - 1 / (p1 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp1
        have hprod := mul_le_mul h1 h2 (by norm_num) (by linarith); linarith
      have hφ_ge : (1 / 3 : ℝ) * n ≤ Nat.totient n := by
        rw [hφ_eq]; exact mul_le_mul_of_nonneg_right hθ_ge (Nat.cast_nonneg _)
      exact ce_of_const_bounds (nlo := 8099) (θlo := 1/3) (Khi := 3) (δlo := 1/3)
        (sqhi := 90) (u0 := 1/20) (c0 := 1/1000) (α0 := 1/20)
        h6 hunsieved.1 hunsieved.2 hθ_pos (by rw [hr]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by exact_mod_cast hn_8099) (by norm_num) hφ_ge (by rw [hr]; norm_num) hθ_ge
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · -- r = 3
      have hlen3 : ps.length = 3 := hps_len.trans hr
      rcases List.length_eq_three.mp hlen3 with ⟨p0, p1, p2, hps_eq⟩
      have hp0 : 2 ≤ p0 := by
        have h := hp0_ge (by omega); simp [hps_eq] at h; exact h
      have hp1 : 3 ≤ p1 := by
        have h := hp1_ge (by omega)
        simp only [hps_eq, List.getElem_cons_succ, List.getElem_cons_zero] at h; exact h
      have hp2 : 5 ≤ p2 := by
        have h := hp2_ge (by omega)
        simp only [hps_eq, List.getElem_cons_succ, List.getElem_cons_zero] at h; exact h
      have hθ_ge : (4 / 15 : ℝ) ≤ theta n.primeFactors := by
        rw [hθ_prod, hps_eq]; simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
        have h1 : (1 - 1 / (2 : ℝ)) ≤ 1 - 1 / (p0 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp0
        have h2 : (1 - 1 / (3 : ℝ)) ≤ 1 - 1 / (p1 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp1
        have h3 : (1 - 1 / (5 : ℝ)) ≤ 1 - 1 / (p2 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp2
        have h12 := mul_le_mul h1 h2 (by norm_num) (by linarith)
        have h123 := mul_le_mul h12 h3 (by norm_num) (by positivity); linarith
      have hφ_ge : (4 / 15 : ℝ) * n ≤ Nat.totient n := by
        rw [hφ_eq]; exact mul_le_mul_of_nonneg_right hθ_ge (Nat.cast_nonneg _)
      exact ce_of_const_bounds (nlo := 8099) (θlo := 4/15) (Khi := 7) (δlo := 4/15)
        (sqhi := 90) (u0 := 1/10) (c0 := 1/1000) (α0 := 1/10)
        h6 hunsieved.1 hunsieved.2 hθ_pos (by rw [hr]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by exact_mod_cast hn_8099) (by norm_num) hφ_ge (by rw [hr]; norm_num) hθ_ge
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · -- r = 4
      have hlen4 : ps.length = 4 := hps_len.trans hr
      rcases List.length_eq_four.mp hlen4 with ⟨p0, p1, p2, p3, hps_eq⟩
      have hp0 : 2 ≤ p0 := by
        have h := hp0_ge (by omega); simp [hps_eq] at h; exact h
      have hp1 : 3 ≤ p1 := by
        have h := hp1_ge (by omega)
        simp only [hps_eq, List.getElem_cons_succ, List.getElem_cons_zero] at h; exact h
      have hp2 : 5 ≤ p2 := by
        have h := hp2_ge (by omega)
        simp only [hps_eq, List.getElem_cons_succ, List.getElem_cons_zero] at h; exact h
      have hp3 : 7 ≤ p3 := by
        have h := hp3_ge (by omega)
        simp only [hps_eq, List.getElem_cons_succ, List.getElem_cons_zero] at h; exact h
      have hnd4 : ([p0, p1, p2, p3] : List ℕ).Nodup := hps_eq ▸ hps_nodup
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
        List.nodup_nil, and_true] at hnd4
      rcases hnd4 with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩
      let E : Finset ℕ := {p0, p1}
      let S : Finset ℕ := {p2, p3}
      have hdisj : Disjoint E S := by
        simp only [E, S, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
          Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨⟨h02, h03⟩, ⟨h12, h13⟩⟩
      have hun : E ∪ S = n.primeFactors := by
        rw [← hps_set, hps_eq]; dsimp [E, S]
        simp only [List.toFinset_cons, List.toFinset_nil,
          Finset.insert_union, Finset.singleton_union]
        rfl
      have hΔ_ge : (23 / 35 : ℝ) ≤ sieveDelta S := by
        dsimp [sieveDelta, S]; rw [Finset.sum_pair h23.1]
        have h1 : 1 / (p2 : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast
            hp2)
        have h2 : 1 / (p3 : ℝ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast
            hp3)
        linarith
      have hΔ_pos : 0 < sieveDelta S := lt_of_lt_of_le (by norm_num) hΔ_ge
      have hsieved := h78 E S hdisj hun hΔ_pos; dsimp [L_CHT] at hsieved; rw [hq_eq] at hsieved
      have hθE_ge : (1 / 3 : ℝ) ≤ theta E := by
        dsimp [theta, E]; rw [Finset.prod_pair h01]
        have h1 : (1 - 1 / (2 : ℝ)) ≤ 1 - 1 / (p0 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp0
        have h2 : (1 - 1 / (3 : ℝ)) ≤ 1 - 1 / (p1 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp1
        have := mul_le_mul h1 h2 (by norm_num) (by linarith); linarith
      have hθ_ge : (8 / 35 : ℝ) ≤ theta n.primeFactors := by
        rw [hθ_prod, hps_eq]; simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
        have h1 : (1 - 1 / (2 : ℝ)) ≤ 1 - 1 / (p0 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp0
        have h2 : (1 - 1 / (3 : ℝ)) ≤ 1 - 1 / (p1 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp1
        have h3 : (1 - 1 / (5 : ℝ)) ≤ 1 - 1 / (p2 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp2
        have h4 : (1 - 1 / (7 : ℝ)) ≤ 1 - 1 / (p3 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp3
        have h12 := mul_le_mul h1 h2 (by norm_num) (by linarith)
        have h34 := mul_le_mul h3 h4 (by norm_num) (by linarith)
        have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity); linarith
      have hφ_ge : (8 / 35 : ℝ) * n ≤ Nat.totient n := by
        rw [hφ_eq]; exact mul_le_mul_of_nonneg_right hθ_ge (Nat.cast_nonneg _)
      have hδ_ge : (23 / 105 : ℝ) ≤ theta E * sieveDelta S := by
        have := mul_le_mul hθE_ge hΔ_ge (by norm_num) (by linarith); linarith
      have hS_ne : S ≠ ∅ := by simp [S]
      have hE_card : E.card = 2 := Finset.card_pair h01
      have hS_card : S.card = 2 := Finset.card_pair h23.1
      have hK_le : K_CHT E S ≤ 301 / 23 := by
        dsimp [K_CHT]; rw [ite_eq_right hS_ne, hE_card, hS_card]
        have hdiv : (1 : ℝ) / sieveDelta S ≤ 1 / (23 / 35) :=
          one_div_le_one_div_of_le (by norm_num) hΔ_ge
        linarith
      have hK_nn : 0 ≤ K_CHT E S := by
        dsimp [K_CHT]; rw [ite_eq_right hS_ne, hE_card, hS_card]
        have : (0 : ℝ) ≤ 1 / sieveDelta S := div_nonneg (by norm_num) hΔ_pos.le; linarith
      exact ce_of_const_bounds (nlo := 8099) (θlo := 8/35) (Khi := 301/23) (δlo := 23/105)
        (sqhi := 90) (u0 := 15/100) (c0 := 1/1500) (α0 := 14/100)
        h6 hsieved.1 hsieved.2 (by positivity) hK_nn
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by exact_mod_cast hn_8099) (by norm_num) hφ_ge hK_le hδ_ge
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · -- r = 5
      have hlen5 : ps.length = 5 := hps_len.trans hr
      have ⟨p0, p1, p2, p3, p4, hps_eq⟩ :
          ∃ p0 p1 p2 p3 p4, ps = [p0, p1, p2, p3, p4] := by
        match ps, hlen5 with
        | [p0, p1, p2, p3, p4], _ => exact ⟨p0, p1, p2, p3, p4, rfl⟩
      have hp0 : 2 ≤ p0 := by
        have h := hp0_ge (by omega); simp [hps_eq] at h; exact h
      have hp1 : 3 ≤ p1 := by
        have h := hp1_ge (by omega)
        simp only [hps_eq, List.getElem_cons_succ, List.getElem_cons_zero] at h; exact h
      have hp2 : 5 ≤ p2 := by
        have h := hp2_ge (by omega)
        simp only [hps_eq, List.getElem_cons_succ, List.getElem_cons_zero] at h; exact h
      have hp3 : 7 ≤ p3 := by
        have h := hp3_ge (by omega)
        simp only [hps_eq, List.getElem_cons_succ, List.getElem_cons_zero] at h; exact h
      have hp4 : 11 ≤ p4 := by
        have h := hp4_ge (by omega)
        simp only [hps_eq, List.getElem_cons_succ, List.getElem_cons_zero] at h; exact h
      have hnd5 : ([p0, p1, p2, p3, p4] : List ℕ).Nodup := hps_eq ▸ hps_nodup
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
        List.nodup_nil, and_true] at hnd5
      rcases hnd5 with ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
      let E : Finset ℕ := {p0, p1}
      let S : Finset ℕ := {p2, p3, p4}
      have hdisj : Disjoint E S := by
        simp only [E, S, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
          Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨⟨h02, h03, h04⟩, ⟨h12, h13, h14⟩⟩
      have hun : E ∪ S = n.primeFactors := by
        rw [← hps_set, hps_eq]; dsimp [E, S]
        simp only [List.toFinset_cons, List.toFinset_nil,
          Finset.insert_union, Finset.singleton_union]
        rfl
      have hS_sum : ∑ p ∈ S, (1 / (p : ℝ)) = 1 / (p2 : ℝ) + 1 / (p3 : ℝ) + 1 / (p4 : ℝ) := by
        dsimp [S]; rw [Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34.1]; ring
      have hΔ_ge : (218 / 385 : ℝ) ≤ sieveDelta S := by
        dsimp [sieveDelta]; rw [hS_sum]
        have h1 : 1 / (p2 : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast
            hp2)
        have h2 : 1 / (p3 : ℝ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast
            hp3)
        have h3 : 1 / (p4 : ℝ) ≤ 1 / 11 := one_div_le_one_div_of_le (by norm_num) (by
            exact_mod_cast hp4)
        linarith
      have hΔ_pos : 0 < sieveDelta S := lt_of_lt_of_le (by norm_num) hΔ_ge
      have hsieved := h78 E S hdisj hun hΔ_pos; dsimp [L_CHT] at hsieved; rw [hq_eq] at hsieved
      have hθE_ge : (1 / 3 : ℝ) ≤ theta E := by
        dsimp [theta, E]; rw [Finset.prod_pair h01]
        have h1 : (1 - 1 / (2 : ℝ)) ≤ 1 - 1 / (p0 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp0
        have h2 : (1 - 1 / (3 : ℝ)) ≤ 1 - 1 / (p1 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp1
        have := mul_le_mul h1 h2 (by norm_num) (by linarith); linarith
      have hθ_ge : (16 / 77 : ℝ) ≤ theta n.primeFactors := by
        rw [hθ_prod, hps_eq]; simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
        have h1 : (1 - 1 / (2 : ℝ)) ≤ 1 - 1 / (p0 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp0
        have h2 : (1 - 1 / (3 : ℝ)) ≤ 1 - 1 / (p1 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp1
        have h3 : (1 - 1 / (5 : ℝ)) ≤ 1 - 1 / (p2 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp2
        have h4 : (1 - 1 / (7 : ℝ)) ≤ 1 - 1 / (p3 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp3
        have h5 : (1 - 1 / (11 : ℝ)) ≤ 1 - 1 / (p4 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp4
        have h12 := mul_le_mul h1 h2 (by norm_num) (by linarith)
        have h34 := mul_le_mul h3 h4 (by norm_num) (by linarith)
        have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
        have h12345 := mul_le_mul h1234 h5 (by norm_num) (by positivity); linarith
      have hφ_ge : (16 / 77 : ℝ) * n ≤ Nat.totient n := by
        rw [hφ_eq]; exact mul_le_mul_of_nonneg_right hθ_ge (Nat.cast_nonneg _)
      have hδ_ge : (218 / 1155 : ℝ) ≤ theta E * sieveDelta S := by
        have := mul_le_mul hθE_ge hΔ_ge (by norm_num) (by linarith); linarith
      have hS_ne : S ≠ ∅ := by simp [S]
      have hE_card : E.card = 2 := Finset.card_pair h01
      have hS_card : S.card = 3 := by
        dsimp [S]; rw [Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34.1]
      have hK_le : K_CHT E S ≤ 4606 / 218 := by
        dsimp [K_CHT]; rw [ite_eq_right hS_ne, hE_card, hS_card]
        have hdiv : (2 : ℝ) / sieveDelta S ≤ 2 / (218 / 385) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hΔ_ge
        linarith
      have hK_nn : 0 ≤ K_CHT E S := by
        dsimp [K_CHT]; rw [ite_eq_right hS_ne, hE_card, hS_card]
        have : (0 : ℝ) ≤ 2 / sieveDelta S := div_nonneg (by norm_num) hΔ_pos.le; linarith
      exact ce_of_const_bounds (nlo := 8099) (θlo := 16/77) (Khi := 4606/218) (δlo := 218/1155)
        (sqhi := 90) (u0 := 235/1000) (c0 := 1/1500) (α0 := 191/1000)
        h6 hsieved.1 hsieved.2 (by positivity) hK_nn
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by exact_mod_cast hn_8099) (by norm_num) hφ_ge hK_le hδ_ge
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · -- r = 6
      have hlen6 : ps.length = 6 := hps_len.trans hr
      have ⟨p0, p1, p2, p3, p4, p5, hps_eq⟩ :
          ∃ p0 p1 p2 p3 p4 p5, ps = [p0, p1, p2, p3, p4, p5] := by
        match ps, hlen6 with
        | [p0, p1, p2, p3, p4, p5], _ => exact ⟨p0, p1, p2, p3, p4, p5, rfl⟩
      have hp0 : 2 ≤ p0 := by
        have h := hp0_ge (by omega); simp [hps_eq] at h; exact h
      have hp1 : 3 ≤ p1 := by
        have h := hp1_ge (by omega); simp [hps_eq] at h; exact h
      have hp2 : 5 ≤ p2 := by
        have h := hp2_ge (by omega); simp [hps_eq] at h; exact h
      have hp3 : 7 ≤ p3 := by
        have h := hp3_ge (by omega); simp [hps_eq] at h; exact h
      have hp4 : 11 ≤ p4 := by
        have h := hp4_ge (by omega); simp [hps_eq] at h; exact h
      have hp5 : 13 ≤ p5 := by
        have h := hp5_ge (by omega); simp [hps_eq] at h; exact h
      have hn_30030 : 30030 ≤ n := by
        have h12 : 2 * 3 ≤ p0 * p1 := Nat.mul_le_mul hp0 hp1
        have h34 : 5 * 7 ≤ p2 * p3 := Nat.mul_le_mul hp2 hp3
        have h56 : 11 * 13 ≤ p4 * p5 := Nat.mul_le_mul hp4 hp5
        have h1234 : (2 * 3) * (5 * 7) ≤ (p0 * p1) * (p2 * p3) := Nat.mul_le_mul h12 h34
        have h123456 : ((2 * 3) * (5 * 7)) * (11 * 13) ≤ ((p0 * p1) * (p2 * p3)) * (p4 * p5) :=
          Nat.mul_le_mul h1234 h56
        have hprod6 : ([p0, p1, p2, p3, p4, p5] : List ℕ).prod ≤ n := hps_eq ▸ hps_prod
        simp only [List.prod_cons, List.prod_nil, mul_one] at hprod6; linarith
      have hnd6 : ([p0, p1, p2, p3, p4, p5] : List ℕ).Nodup := hps_eq ▸ hps_nodup
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
        List.nodup_nil, and_true] at hnd6
      rcases hnd6 with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩,
        ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
      let E : Finset ℕ := {p0, p1}
      let S : Finset ℕ := {p2, p3, p4, p5}
      have hdisj : Disjoint E S := by
        simp only [E, S, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
          Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨⟨h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩⟩
      have hun : E ∪ S = n.primeFactors := by
        rw [← hps_set, hps_eq]; dsimp [E, S]
        simp only [List.toFinset_cons, List.toFinset_nil,
          Finset.insert_union, Finset.singleton_union]
        rfl
      have hS_sum : ∑ p ∈ S, (1 / (p : ℝ)) =
          1 / (p2 : ℝ) + 1 / (p3 : ℝ) + 1 / (p4 : ℝ) + 1 / (p5 : ℝ) := by
        dsimp [S]
        rw [Finset.sum_insert (by simp [h23, h24, h25]),
          Finset.sum_insert (by simp [h34, h35]), Finset.sum_pair h45.1]
        ring
      have hΔ_ge : (2449 / 5005 : ℝ) ≤ sieveDelta S := by
        dsimp [sieveDelta]; rw [hS_sum]
        have h1 : 1 / (p2 : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast
            hp2)
        have h2 : 1 / (p3 : ℝ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast
            hp3)
        have h3 : 1 / (p4 : ℝ) ≤ 1 / 11 := one_div_le_one_div_of_le (by norm_num) (by
            exact_mod_cast hp4)
        have h4 : 1 / (p5 : ℝ) ≤ 1 / 13 := one_div_le_one_div_of_le (by norm_num) (by
            exact_mod_cast hp5)
        linarith
      have hΔ_pos : 0 < sieveDelta S := lt_of_lt_of_le (by norm_num) hΔ_ge
      have hsieved := h78 E S hdisj hun hΔ_pos; dsimp [L_CHT] at hsieved; rw [hq_eq] at hsieved
      have hθE_ge : (1 / 3 : ℝ) ≤ theta E := by
        dsimp [theta, E]; rw [Finset.prod_pair h01]
        have h1 : (1 - 1 / (2 : ℝ)) ≤ 1 - 1 / (p0 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp0
        have h2 : (1 - 1 / (3 : ℝ)) ≤ 1 - 1 / (p1 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp1
        have := mul_le_mul h1 h2 (by norm_num) (by linarith); linarith
      have hθ_ge : (192 / 1001 : ℝ) ≤ theta n.primeFactors := by
        rw [hθ_prod, hps_eq]; simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
        have h1 : (1 - 1 / (2 : ℝ)) ≤ 1 - 1 / (p0 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp0
        have h2 : (1 - 1 / (3 : ℝ)) ≤ 1 - 1 / (p1 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp1
        have h3 : (1 - 1 / (5 : ℝ)) ≤ 1 - 1 / (p2 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp2
        have h4 : (1 - 1 / (7 : ℝ)) ≤ 1 - 1 / (p3 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp3
        have h5 : (1 - 1 / (11 : ℝ)) ≤ 1 - 1 / (p4 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp4
        have h6' : (1 - 1 / (13 : ℝ)) ≤ 1 - 1 / (p5 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp5
        have h12 := mul_le_mul h1 h2 (by norm_num) (by linarith)
        have h34 := mul_le_mul h3 h4 (by norm_num) (by linarith)
        have h56 := mul_le_mul h5 h6' (by norm_num) (by linarith)
        have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
        have h123456 := mul_le_mul h1234 h56 (by positivity) (by positivity); linarith
      have hφ_ge : (192 / 1001 : ℝ) * n ≤ Nat.totient n := by
        rw [hφ_eq]; exact mul_le_mul_of_nonneg_right hθ_ge (Nat.cast_nonneg _)
      have hδ_ge : (2449 / 15015 : ℝ) ≤ theta E * sieveDelta S := by
        have := mul_le_mul hθE_ge hΔ_ge (by norm_num) (by linarith); linarith
      have hS_ne : S ≠ ∅ := by simp [S]
      have hE_card : E.card = 2 := Finset.card_pair h01
      have hS_card : S.card = 4 := by
        dsimp [S]
        rw [Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
          Finset.card_insert_of_notMem (by simp [h34, h35]), Finset.card_pair h45.1]
      have hK_le : K_CHT E S ≤ 77203 / 2449 := by
        dsimp [K_CHT]; rw [ite_eq_right hS_ne, hE_card, hS_card]
        have hdiv : (3 : ℝ) / sieveDelta S ≤ 3 / (2449 / 5005) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hΔ_ge
        linarith
      have hK_nn : 0 ≤ K_CHT E S := by
        dsimp [K_CHT]; rw [ite_eq_right hS_ne, hE_card, hS_card]
        have : (0 : ℝ) ≤ 3 / sieveDelta S := div_nonneg (by norm_num) hΔ_pos.le; linarith
      exact ce_of_const_bounds (nlo := 30030) (θlo := 192/1001) (Khi := 77203/2449)
        (δlo := 2449/15015) (sqhi := 174) (u0 := 19/100) (c0 := 1/4000) (α0 := 16/100)
        h6 hsieved.1 hsieved.2 (by positivity) hK_nn
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by exact_mod_cast hn_30030) (by norm_num) hφ_ge hK_le hδ_ge
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · -- r = 7
      have hlen7 : ps.length = 7 := hps_len.trans hr
      have ⟨p0, p1, p2, p3, p4, p5, p6, hps_eq⟩ :
          ∃ p0 p1 p2 p3 p4 p5 p6, ps = [p0, p1, p2, p3, p4, p5, p6] := by
        match ps, hlen7 with
        | [p0, p1, p2, p3, p4, p5, p6], _ => exact ⟨p0, p1, p2, p3, p4, p5, p6, rfl⟩
      have hp0 : 2 ≤ p0 := by
        have h := hp0_ge (by omega); simp [hps_eq] at h; exact h
      have hp1 : 3 ≤ p1 := by
        have h := hp1_ge (by omega); simp [hps_eq] at h; exact h
      have hp2 : 5 ≤ p2 := by
        have h := hp2_ge (by omega); simp [hps_eq] at h; exact h
      have hp3 : 7 ≤ p3 := by
        have h := hp3_ge (by omega); simp [hps_eq] at h; exact h
      have hp4 : 11 ≤ p4 := by
        have h := hp4_ge (by omega); simp [hps_eq] at h; exact h
      have hp5 : 13 ≤ p5 := by
        have h := hp5_ge (by omega); simp [hps_eq] at h; exact h
      have hp6 : 17 ≤ p6 := by
        have h := hp6_ge (by omega); simp [hps_eq] at h; exact h
      have hn_510510 : 510510 ≤ n := by
        have h12 : 2 * 3 ≤ p0 * p1 := Nat.mul_le_mul hp0 hp1
        have h34 : 5 * 7 ≤ p2 * p3 := Nat.mul_le_mul hp2 hp3
        have h56 : 11 * 13 ≤ p4 * p5 := Nat.mul_le_mul hp4 hp5
        have h1234 : (2 * 3) * (5 * 7) ≤ (p0 * p1) * (p2 * p3) := Nat.mul_le_mul h12 h34
        have h123456 : ((2 * 3) * (5 * 7)) * (11 * 13) ≤ ((p0 * p1) * (p2 * p3)) * (p4 * p5) :=
          Nat.mul_le_mul h1234 h56
        have h1234567 : (((2 * 3) * (5 * 7)) * (11 * 13)) * 17 ≤
            (((p0 * p1) * (p2 * p3)) * (p4 * p5)) * p6 := Nat.mul_le_mul h123456 hp6
        have hprod7 : ([p0, p1, p2, p3, p4, p5, p6] : List ℕ).prod ≤ n := hps_eq ▸ hps_prod
        simp only [List.prod_cons, List.prod_nil, mul_one] at hprod7; linarith
      have hθ_ge : (3072 / 17017 : ℝ) ≤ theta n.primeFactors := by
        rw [hθ_prod, hps_eq]; simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
        have h1 : (1 - 1 / (2 : ℝ)) ≤ 1 - 1 / (p0 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp0
        have h2 : (1 - 1 / (3 : ℝ)) ≤ 1 - 1 / (p1 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp1
        have h3 : (1 - 1 / (5 : ℝ)) ≤ 1 - 1 / (p2 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp2
        have h4 : (1 - 1 / (7 : ℝ)) ≤ 1 - 1 / (p3 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp3
        have h5 : (1 - 1 / (11 : ℝ)) ≤ 1 - 1 / (p4 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp4
        have h6' : (1 - 1 / (13 : ℝ)) ≤ 1 - 1 / (p5 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp5
        have h7' : (1 - 1 / (17 : ℝ)) ≤ 1 - 1 / (p6 : ℝ) := one_sub_inv_le_of_le (by norm_num) hp6
        have h12 := mul_le_mul h1 h2 (by norm_num) (by linarith)
        have h34 := mul_le_mul h3 h4 (by norm_num) (by linarith)
        have h56 := mul_le_mul h5 h6' (by norm_num) (by linarith)
        have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
        have h123456 := mul_le_mul h1234 h56 (by positivity) (by positivity)
        have h1234567 := mul_le_mul h123456 h7' (by norm_num) (by positivity); linarith
      have hφ_ge : (3072 / 17017 : ℝ) * n ≤ Nat.totient n := by
        rw [hφ_eq]; exact mul_le_mul_of_nonneg_right hθ_ge (Nat.cast_nonneg _)
      exact ce_of_const_bounds (nlo := 510510) (θlo := 3072/17017) (Khi := 127)
        (δlo := 3072/17017) (sqhi := 715) (u0 := 18/100) (c0 := 1/90000) (α0 := 153/1000)
        h6 hunsieved.1 hunsieved.2 hθ_pos (by rw [hr]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by exact_mod_cast hn_510510) (by norm_num) hφ_ge (by rw [hr]; norm_num) hθ_ge
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
end CharacterAndSieves
end WS36A
namespace WS36B
section Core
/-- A circular permutation `a : Fin m ≃ Fˣ` is valid for shift `a0 : F` if every adjacent
product plus `a0` is a primitive `m`-th root of unity in `F` (where `m = |F| - 1`). -/
def ValidCircPerm {F : Type*} [Field F] [Fintype F] (a0 : F)
    (a : Fin (Fintype.card F - 1) ≃ Fˣ) : Prop :=
  let m := Fintype.card F - 1
  ∀ i : Fin m, IsPrimitiveRoot
    ((a i : F) * (a ⟨(i.val + 1) % m,
      Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ : F) + a0) m
def ExistsCircPerm (F : Type*) [Field F] [Fintype F] (a0 : F) : Prop :=
  ∃ a : Fin (Fintype.card F - 1) ≃ Fˣ, ValidCircPerm a0 a
theorem exists_circ_perm_of_ringEquiv {F F' : Type*} [Field F] [Fintype F]
    [Field F'] [Fintype F'] (e : F ≃+* F') {a0 : F}
    (h : ExistsCircPerm F a0) : ExistsCircPerm F' (e a0) := by
  rcases h with ⟨a, ha⟩
  have hcard : Fintype.card F = Fintype.card F' := Fintype.card_congr e.toEquiv
  have hm : Fintype.card F - 1 = Fintype.card F' - 1 := by omega
  let eU : Fˣ ≃* F'ˣ := Units.mapEquiv e.toMulEquiv
  let a' : Fin (Fintype.card F' - 1) ≃ F'ˣ :=
    (finCongr hm.symm).trans (a.trans eU.toEquiv)
  refine ⟨a', fun i => ?_⟩
  let j : Fin (Fintype.card F - 1) := Fin.cast hm.symm i
  have h1 : IsPrimitiveRoot
      (e ((a j : F) * (a ⟨(j.val + 1) % (Fintype.card F - 1),
          Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ : F) + a0))
      (Fintype.card F - 1) :=
    (ha j).map_of_injective e.injective
  have h1' : IsPrimitiveRoot
      (e ((a j : F) * (a ⟨(j.val + 1) % (Fintype.card F - 1),
          Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ : F) + a0))
      (Fintype.card F' - 1) := by
    rwa [← hm]
  have ha2 : (a' i : F') = e (a j : F) := rfl
  have ha3 : (a' ⟨(i.val + 1) % (Fintype.card F' - 1),
      Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ : F') =
      e (a ⟨(j.val + 1) % (Fintype.card F - 1),
        Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ : F) := by
    dsimp [a', eU]; congr 2; ext; simp [j, hm]
  rw [ha2, ha3, ← map_mul, ← map_add]; exact h1'
end Core
section SignTransport
private lemma neg_isPrimitiveRoot_of_mod4 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F > 7) (hmod : Fintype.card F % 4 = 1)
    {x : F} (hx : IsPrimitiveRoot x (Fintype.card F - 1)) :
    IsPrimitiveRoot (-x) (Fintype.card F - 1) := by
  set m := Fintype.card F - 1
  have hm_eq : m = 4 * (m / 4) := by omega
  set k := m / 4
  have hk_pos : 0 < k := by omega
  have hx0 : x ≠ 0 := hx.ne_zero (by omega)
  let u : Fˣ := Units.mk0 x hx0
  have hu_ord : orderOf u = m := by
    have h1 : orderOf (u : F) = m := hx.eq_orderOf.symm
    rw [← orderOf_injective (Units.coeHom F) Units.val_injective u]; exact h1
  have hu2k_sq : u ^ (2 * k) * u ^ (2 * k) = 1 := by
    rw [← pow_add, show 2 * k + 2 * k = 4 * k by ring, ← hm_eq, ← hu_ord, pow_orderOf_eq_one]
  have hu2k_ne : u ^ (2 * k) ≠ 1 := by
    intro h; have hdvd : m ∣ 2 * k := hu_ord ▸ orderOf_dvd_of_pow_eq_one h
    have hle := Nat.le_of_dvd (by omega) hdvd; omega
  have hu2k_val : (u ^ (2 * k) : F) = -1 := by
    have hsq : ((u ^ (2 * k) : F) - 1) * ((u ^ (2 * k) : F) + 1) = 0 := by
      have : (u ^ (2 * k) : F) * (u ^ (2 * k) : F) = 1 := by
        simpa using congr_arg Units.val hu2k_sq
      linear_combination this
    rcases mul_eq_zero.mp hsq with h | h
    · exact absurd (Units.ext (sub_eq_zero.mp h)) hu2k_ne
    · exact eq_neg_of_add_eq_zero_left h
  have hneg : -x = x ^ (2 * k + 1) := by
    calc -x = (-1 : F) * x := by ring
      _ = (u ^ (2 * k) : F) * (u : F) := by rw [hu2k_val]; rfl
      _ = ((u ^ (2 * k + 1) : Fˣ) : F) := by rw [pow_succ]; rfl
      _ = x ^ (2 * k + 1) := by push_cast; rfl
  rw [hneg]
  have hcop : Nat.Coprime (2 * k + 1) m := by
    rw [hm_eq]; refine Nat.coprime_of_dvd' fun p hp h1 h2 => ?_
    have hd : p ∣ 2 * (2 * k + 1) - 4 * k := Nat.dvd_sub (dvd_mul_of_dvd_right h1 2) h2
    rw [show 2 * (2 * k + 1) - 4 * k = 2 by omega] at hd
    have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one
    subst hp2; omega
  exact hx.pow_of_coprime (2 * k + 1) hcop
theorem exists_plus_one_of_minus_one_mod4 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F > 7) (hmod : Fintype.card F % 4 = 1)
    (h : ExistsCircPerm F (-1 : F)) : ExistsCircPerm F (1 : F) := by
  classical
  set m := Fintype.card F - 1
  have hm_eq : m = 4 * (m / 4) := by omega
  set k := m / 4
  have hk_pos : 0 < k := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg_ord : orderOf g = m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  let s : Fˣ := g ^ k
  have hs4 : s ^ 2 * s ^ 2 = 1 := by
    dsimp [s]
    rw [← pow_mul, ← pow_add, show k * 2 + k * 2 = 4 * k by ring,
      ← hm_eq, ← hg_ord, pow_orderOf_eq_one]
  have hs2_ne : s ^ 2 ≠ 1 := by
    dsimp [s]; rw [← pow_mul]; intro h1
    have hdvd : m ∣ k * 2 := hg_ord ▸ orderOf_dvd_of_pow_eq_one h1
    have hle := Nat.le_of_dvd (by omega) hdvd; omega
  have hs2_val : (s : F) ^ 2 = -1 := by
    have hsq : ((s : F) ^ 2 - 1) * ((s : F) ^ 2 + 1) = 0 := by
      have : (s : F) ^ 2 * (s : F) ^ 2 = 1 := by simpa [pow_two] using congr_arg Units.val hs4
      linear_combination this
    rcases mul_eq_zero.mp hsq with h1 | h1
    · exact absurd (Units.ext (by push_cast; exact sub_eq_zero.mp h1)) hs2_ne
    · exact eq_neg_of_add_eq_zero_left h1
  rcases h with ⟨a, ha⟩
  refine ⟨a.trans (Equiv.mulLeft s), fun i => ?_⟩
  have hai := neg_isPrimitiveRoot_of_mod4 hcard hmod (ha i)
  convert hai using 1
  simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Units.val_mul]
  linear_combination (a i : F) * (a ⟨(i.val + 1) % m,
    Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ : F) * hs2_val
theorem exists_plus_one_of_minus_one_even {F : Type*} [Field F] [Fintype F]
    (heven : 2 ∣ Fintype.card F) (h : ExistsCircPerm F (-1 : F)) :
    ExistsCircPerm F (1 : F) := by
  obtain ⟨p, _hp⟩ := CharP.exists F; obtain ⟨n, hp_prime, hcard⟩ := FiniteField.card F p
  have hp2 : p = 2 := by
    have hdvd : 2 ∣ p ^ (n : ℕ) := hcard ▸ heven
    exact (Nat.dvd_prime hp_prime).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd)
      |>.resolve_left Nat.prime_two.ne_one |>.symm
  subst hp2; have hneg : (-1 : F) = 1 := CharTwo.neg_eq 1
  rwa [← hneg]
end SignTransport
section GF16_GF27
private lemma isPrimitiveRoot_pow_of_orderOf {F : Type*} [Field F] [Fintype F]
    {g : Fˣ} (hg : orderOf g = Fintype.card F - 1) {k : ℕ}
    (hk : Nat.Coprime k (Fintype.card F - 1)) :
    IsPrimitiveRoot ((g : F) ^ k) (Fintype.card F - 1) := by
  have hg1 : IsPrimitiveRoot (g : F) (Fintype.card F - 1) := by
    rw [IsPrimitiveRoot.iff_def]
    have hpow : g ^ (Fintype.card F - 1) = 1 := hg ▸ pow_orderOf_eq_one g
    refine ⟨by rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one], fun l hl => ?_⟩
    have hl' : g ^ l = 1 := Units.ext (by push_cast; exact hl)
    exact hg ▸ orderOf_dvd_of_pow_eq_one hl'
  exact hg1.pow_of_coprime k hk
private lemma pow_inj_of_orderOf {G : Type*} [Group G] {g : G} {m : ℕ}
    (hg : orderOf g = m) : Function.Injective (fun i : Fin m => g ^ i.val) := by
  intro i j hij
  dsimp only at hij
  rcases le_total i.val j.val with hle | hle
  · have hdiff : g ^ (j.val - i.val) = 1 := by
      rw [← mul_right_inj (g ^ i.val), ← pow_add, Nat.add_sub_cancel' hle, hij, mul_one]
    have hdvd := hg ▸ orderOf_dvd_of_pow_eq_one hdiff
    have : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); ext; omega
  · have hdiff : g ^ (i.val - j.val) = 1 := by
      rw [← mul_right_inj (g ^ j.val), ← pow_add, Nat.add_sub_cancel' hle, hij.symm, mul_one]
    have hdvd := hg ▸ orderOf_dvd_of_pow_eq_one hdiff
    have : i.val - j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); ext; omega
private def gf16Perm : Fin 15 → Fin 15 :=
  ![0, 1, 2, 4, 5, 3, 6, 10, 7, 9, 14, 13, 8, 11, 12]
private lemma gf16Perm_bij : Function.Bijective gf16Perm := by decide
private lemma gf16_adj_mem (i : Fin 15) :
    ((gf16Perm i).val + (gf16Perm ⟨(i.val + 1) % 15, Nat.mod_lt _ (by omega)⟩).val) % 15 ∈
      ([1, 2, 3, 4, 6, 8, 9, 12] : List ℕ) := by
  revert i
  decide
theorem exists_circ_perm_gf16 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 16) :
    ExistsCircPerm F (-1 : F) ∧ ExistsCircPerm F (1 : F) := by
  classical
  have h2 : (2 : F) = 0 := by
    obtain ⟨p, _hp⟩ := CharP.exists F; obtain ⟨n, hp_prime, hcard'⟩ := FiniteField.card F p
    have hp2 : p = 2 := by
      have hdvd : 2 ∣ p ^ (n : ℕ) := by rw [← hcard', hcard]; decide
      exact (Nat.dvd_prime hp_prime).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd)
        |>.resolve_left Nat.prime_two.ne_one |>.symm
    subst hp2; exact CharP.cast_eq_zero F 2
  obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg0_ord : orderOf g0 = 15 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
  have hg0_15 : (g0 : F) ^ 15 = 1 := by
    have hpow : g0 ^ 15 = 1 := hg0_ord ▸ pow_orderOf_eq_one g0
    rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  have hpoly : ((g0 : F) ^ 4 + (g0 : F) + 1) *
      ((g0 : F) ^ 4 + (g0 : F) ^ 3 + 1) *
      ((g0 : F) ^ 4 + (g0 : F) ^ 3 + (g0 : F) ^ 2 + (g0 : F) + 1) *
      ((g0 : F) ^ 2 + (g0 : F) + 1) *
      ((g0 : F) + 1) = 0 := by
    have hsum : (g0 : F) ^ 15 + 1 = 0 := by rw [hg0_15]; linear_combination h2
    calc _ = (g0 : F) ^ 15 + 1 + 2 * (2 * (g0 : F) + 4 * (g0 : F) ^ 2 + 6 * (g0 : F) ^ 3 +
        9 * (g0 : F) ^ 4 + 13 * (g0 : F) ^ 5 + 16 * (g0 : F) ^ 6 + 17 * (g0 : F) ^ 7 +
        17 * (g0 : F) ^ 8 + 16 * (g0 : F) ^ 9 + 13 * (g0 : F) ^ 10 + 9 * (g0 : F) ^ 11 +
        6 * (g0 : F) ^ 12 + 4 * (g0 : F) ^ 13 + 2 * (g0 : F) ^ 14) := by ring
      _ = 0 := by rw [hsum, h2]; ring
  have h1 : (g0 : F) + 1 ≠ 0 := by
    intro h
    have hpow : g0 ^ 2 = 1 := Units.ext (by
      have hg : (g0 : F) = -1 := eq_neg_of_add_eq_zero_left h; push_cast; rw [hg]; ring)
    have := orderOf_dvd_of_pow_eq_one hpow; rw [hg0_ord] at this; omega
  have h3 : (g0 : F) ^ 2 + (g0 : F) + 1 ≠ 0 := by
    intro h
    have hpow : g0 ^ 3 = 1 := Units.ext (by
      have : (g0 : F) ^ 3 - 1 = ((g0 : F) - 1) * ((g0 : F) ^ 2 + (g0 : F) + 1) := by ring
      rw [h, mul_zero] at this; push_cast; exact sub_eq_zero.mp this)
    have := orderOf_dvd_of_pow_eq_one hpow; rw [hg0_ord] at this; omega
  have h5 : (g0 : F) ^ 4 + (g0 : F) ^ 3 + (g0 : F) ^ 2 + (g0 : F) + 1 ≠ 0 := by
    intro h
    have hpow : g0 ^ 5 = 1 := Units.ext (by
      have : (g0 : F) ^ 5 - 1 =
          ((g0 : F) - 1) * ((g0 : F) ^ 4 + (g0 : F) ^ 3 + (g0 : F) ^ 2 + (g0 : F) + 1) := by ring
      rw [h, mul_zero] at this; push_cast; exact sub_eq_zero.mp this)
    have := orderOf_dvd_of_pow_eq_one hpow; rw [hg0_ord] at this; omega
  have hg_ex : ∃ g : Fˣ, orderOf g = 15 ∧ (g : F) ^ 4 = (g : F) + 1 := by
    rcases mul_eq_zero.mp hpoly with hpoly1 | h1'
    · rcases mul_eq_zero.mp hpoly1 with hpoly2 | h3'
      · rcases mul_eq_zero.mp hpoly2 with hpoly3 | h5'
        · rcases mul_eq_zero.mp hpoly3 with hA | hB
          · refine ⟨g0, hg0_ord, ?_⟩
            linear_combination hA - h2 * (g0 : F) - h2
          · refine ⟨g0⁻¹, by rw [orderOf_inv, hg0_ord], ?_⟩
            have hinv : (g0 : F)⁻¹ * (g0 : F) = 1 := inv_mul_cancel₀ g0.ne_zero
            have h4 : (g0 : F)⁻¹ ^ 4 + (g0 : F)⁻¹ + 1 = 0 := by
              have hz : ((g0 : F)⁻¹ ^ 4) * ((g0 : F) ^ 4 + (g0 : F) ^ 3 + 1) = 0 := by
                rw [hB, mul_zero]
              calc (g0 : F)⁻¹ ^ 4 + (g0 : F)⁻¹ + 1
                  = (g0 : F)⁻¹ ^ 4 * ((g0 : F) ^ 4 + (g0 : F) ^ 3 + 1) +
                      (1 - ((g0 : F)⁻¹ * (g0 : F)) ^ 4) +
                      (g0 : F)⁻¹ * (1 - ((g0 : F)⁻¹ * (g0 : F)) ^ 3) := by ring
                _ = 0 := by rw [hz, hinv]; ring
            simpa only [Units.val_inv_eq_inv_val] using
              show ((g0 : F)⁻¹ ^ 4 = (g0 : F)⁻¹ + 1) by linear_combination h4 - h2 * (g0 : F)⁻¹ - h2
        · exact absurd h5' h5
      · exact absurd h3' h3
    · exact absurd h1' h1
  rcases hg_ex with ⟨g, hg_ord, hg4⟩
  have hg15 : (g : F) ^ 15 = 1 := by
    have hpow : g ^ 15 = 1 := hg_ord ▸ pow_orderOf_eq_one g
    rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  let x : F := (g : F)
  have hx0 : x ≠ 0 := g.ne_zero; have hx4 : x ^ 4 = x + 1 := hg4
  have h2mul : ∀ y : F, 2 * y = 0 := fun y => by rw [h2, zero_mul]
  have hz_step : ∀ a b : F, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2mul, add_zero]
  have hz1 : x ^ 1 + 1 = x ^ 4 := by rw [pow_one, hx4]
  have hz2 : x ^ 2 + 1 = x ^ 8 := by
    calc x ^ 2 + 1 = (x + 1) ^ 2 := by rw [hz_step, one_pow]
      _ = (x ^ 4) ^ 2 := by rw [hx4]
      _ = x ^ 8 := by ring
  have hz4 : x ^ 4 + 1 = x ^ 1 := by
    calc x ^ 4 + 1 = x + 2 := by rw [hx4]; ring
      _ = x ^ 1 := by rw [h2, add_zero, pow_one]
  have hz8 : x ^ 8 + 1 = x ^ 2 := by
    calc x ^ 8 + 1 = x ^ 2 + 2 := by rw [← hz2]; ring
      _ = x ^ 2 := by rw [h2, add_zero]
  have hz3 : x ^ 3 + 1 = x ^ 14 := by
    apply mul_left_cancel₀ (pow_ne_zero 1 hx0)
    calc x ^ 1 * (x ^ 3 + 1) = x ^ 4 + x := by ring
      _ = 2 * x + 1 := by rw [hx4]; ring
      _ = 1 := by rw [h2mul, zero_add]
      _ = x ^ 15 := hg15.symm
      _ = x ^ 1 * x ^ 14 := by ring
  have hz6 : x ^ 6 + 1 = x ^ 13 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx0)
    calc x ^ 2 * (x ^ 6 + 1) = x ^ 8 + x ^ 2 := by ring
      _ = 2 * x ^ 2 + 1 := by rw [← hz2]; ring
      _ = 1 := by rw [h2mul, zero_add]
      _ = x ^ 15 := hg15.symm
      _ = x ^ 2 * x ^ 13 := by ring
  have hz9 : x ^ 9 + 1 = x ^ 7 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hx0)
    calc x ^ 6 * (x ^ 9 + 1) = x ^ 15 + x ^ 6 := by ring
      _ = x ^ 6 + 1 := by rw [hg15]; ring
      _ = x ^ 13 := hz6
      _ = x ^ 6 * x ^ 7 := by ring
  have hz12 : x ^ 12 + 1 = x ^ 11 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hx0)
    calc x ^ 3 * (x ^ 12 + 1) = x ^ 15 + x ^ 3 := by ring
      _ = x ^ 3 + 1 := by rw [hg15]; ring
      _ = x ^ 14 := hz3
      _ = x ^ 3 * x ^ 11 := by ring
  have hprim : ∀ k ∈ ([1, 2, 3, 4, 6, 8, 9, 12] : List ℕ),
      IsPrimitiveRoot (x ^ k + 1) (Fintype.card F - 1) := by
    have hp : ∀ z : ℕ, Nat.Coprime z 15 → IsPrimitiveRoot (x ^ z) (Fintype.card F - 1) :=
      fun z hz => isPrimitiveRoot_pow_of_orderOf (by rw [hcard]; exact hg_ord)
        (by rw [hcard]; exact hz)
    intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hz1]; exact hp 4 (by decide)
    · rw [hz2]; exact hp 8 (by decide)
    · rw [hz3]; exact hp 14 (by decide)
    · rw [hz4]; exact hp 1 (by decide)
    · rw [hz6]; exact hp 13 (by decide)
    · rw [hz8]; exact hp 2 (by decide)
    · rw [hz9]; exact hp 7 (by decide)
    · rw [hz12]; exact hp 11 (by decide)
  have hpow_bij : Function.Bijective (fun i : Fin 15 => g ^ i.val) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨pow_inj_of_orderOf hg_ord, by rw [Fintype.card_fin, Fintype.card_units, hcard]⟩
  let perm15 : Fin 15 ≃ Fin 15 := Equiv.ofBijective _ gf16Perm_bij
  let powEquiv : Fin 15 ≃ Fˣ := Equiv.ofBijective _ hpow_bij
  let a : Fin (Fintype.card F - 1) ≃ Fˣ :=
    (finCongr (by rw [hcard])).trans (perm15.trans powEquiv)
  have ha_plus : ValidCircPerm (1 : F) a := by
    intro i
    let j : Fin 15 := Fin.cast (by rw [hcard]) i
    have hsum : (a i : F) * (a ⟨(i.val + 1) % (Fintype.card F - 1),
        Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ : F) + 1 =
        x ^ (((gf16Perm j).val +
          (gf16Perm ⟨(j.val + 1) % 15, Nat.mod_lt _ (by omega)⟩).val) % 15) + 1 := by
      have hm15 : Fintype.card F - 1 = 15 := by rw [hcard]
      have ha1 : (a i : F) = x ^ (gf16Perm j).val := by simp [a, j, perm15, powEquiv, x]
      have ha2 : (a ⟨(i.val + 1) % (Fintype.card F - 1),
          Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ : F) =
          x ^ (gf16Perm ⟨(j.val + 1) % 15, Nat.mod_lt _ (by omega)⟩).val := by
        have hid : Fin.cast (by rw [hcard]) ⟨(i.val + 1) % (Fintype.card F - 1),
            Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ =
            (⟨(j.val + 1) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) := by
          ext; simp [j, hm15]
        simp only [a, perm15, powEquiv, Equiv.trans_apply, finCongr_apply,
          Equiv.ofBijective_apply, Units.val_pow_eq_pow_val, x]
        congr 2; exact congrArg gf16Perm hid
      rw [ha1, ha2, ← pow_add]
      set s := (gf16Perm j).val + (gf16Perm ⟨(j.val + 1) % 15, Nat.mod_lt _ (by omega)⟩).val
      have hdiv : x ^ s = x ^ (s % 15) := by
        conv_lhs => rw [← Nat.div_add_mod s 15, pow_add, pow_mul, hg15, one_pow, one_mul]
      rw [hdiv]
    rw [hsum]; exact hprim _ (gf16_adj_mem j)
  have hplus : ExistsCircPerm F (1 : F) := ⟨a, ha_plus⟩
  have hneg : (-1 : F) = 1 := by
    calc (-1 : F) = -1 + 2 := by rw [h2, add_zero]
      _ = 1 := by ring
  exact ⟨by rwa [hneg], hplus⟩
private def gf27MinusPerm : Fin 26 → Fin 26 :=
  ![0, 4, 23, 6, 2, 25, 10, 13, 17, 21, 8, 12, 15, 19,
    5, 18, 7, 20, 3, 9, 1, 11, 16, 14, 22, 24]
private def gf27PlusPerm : Fin 26 → Fin 26 :=
  ![0, 1, 2, 3, 17, 18, 6, 14, 4, 5, 15, 13, 16, 12,
    19, 22, 23, 9, 10, 25, 7, 8, 11, 20, 21, 24]
private lemma gf27MinusPerm_bij : Function.Bijective gf27MinusPerm := by decide
private lemma gf27PlusPerm_bij : Function.Bijective gf27PlusPerm := by decide
private lemma gf27_minus_adj_mem (i : Fin 26) :
    ((gf27MinusPerm i).val +
      (gf27MinusPerm ⟨(i.val + 1) % 26, Nat.mod_lt _ (by omega)⟩).val) % 26 ∈
      ([1, 3, 4, 8, 9, 10, 12, 20, 23, 24, 25] : List ℕ) := by
  revert i; decide
private lemma gf27_plus_adj_mem (i : Fin 26) :
    ((gf27PlusPerm i).val +
      (gf27PlusPerm ⟨(i.val + 1) % 26, Nat.mod_lt _ (by omega)⟩).val) % 26 ∈
      ([1, 2, 3, 5, 6, 9, 15, 18, 19, 20, 24] : List ℕ) := by
  revert i; decide
private lemma gf27_exists_gen {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 27) :
    (3 : F) = 0 ∧ ∃ g : Fˣ, orderOf g = 26 ∧ (g : F) ^ 3 = (g : F) - 1 := by
  classical
  have h3 : (3 : F) = 0 := by
    obtain ⟨p, _hp⟩ := CharP.exists F; obtain ⟨n, hp_prime, hcard'⟩ := FiniteField.card F p
    have hp3 : p = 3 := by
      have hdvd : 3 ∣ p ^ (n : ℕ) := by rw [← hcard', hcard]; decide
      exact (Nat.dvd_prime hp_prime).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd)
        |>.resolve_left Nat.prime_three.ne_one |>.symm
    subst hp3; exact CharP.cast_eq_zero F 3
  refine ⟨h3, ?_⟩; obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg0_ord : orderOf g0 = 26 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
  have hg0_26 : (g0 : F) ^ 26 = 1 := by
    have hpow : g0 ^ 26 = 1 := hg0_ord ▸ pow_orderOf_eq_one g0
    rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  have hg0_13_ne : g0 ^ 13 ≠ 1 := by
    intro h; have hdvd := hg0_ord ▸ orderOf_dvd_of_pow_eq_one h; omega
  have hg0_13 : (g0 : F) ^ 13 = -1 := by
    have hsq : ((g0 : F) ^ 13 - 1) * ((g0 : F) ^ 13 + 1) = 0 := by
      have : (g0 : F) ^ 13 * (g0 : F) ^ 13 = 1 := by
        calc (g0 : F) ^ 13 * (g0 : F) ^ 13 = (g0 : F) ^ 26 := by ring
          _ = 1 := hg0_26
      linear_combination this
    rcases mul_eq_zero.mp hsq with h | h
    · exact absurd (Units.ext (by push_cast; exact sub_eq_zero.mp h)) hg0_13_ne
    · exact eq_neg_of_add_eq_zero_left h
  have hpoly : ((g0 : F) + 1) *
      ((g0 : F) ^ 3 - (g0 : F) + 1) *
      ((g0 : F) ^ 3 - (g0 : F) ^ 2 + (g0 : F) + 1) *
      ((g0 : F) ^ 3 + (g0 : F) ^ 2 - (g0 : F) + 1) *
      ((g0 : F) ^ 3 - (g0 : F) ^ 2 + 1) = 0 := by
    have hsum : (g0 : F) ^ 13 + 1 = 0 := by rw [hg0_13]; ring
    calc _ = (g0 : F) ^ 13 + 1 + 3 * (-(g0 : F) ^ 2 + 2 * (g0 : F) ^ 3 + (g0 : F) ^ 4 -
        4 * (g0 : F) ^ 5 + 3 * (g0 : F) ^ 6 + 3 * (g0 : F) ^ 7 - 4 * (g0 : F) ^ 8 +
        (g0 : F) ^ 9 + 2 * (g0 : F) ^ 10 - (g0 : F) ^ 11) := by ring
      _ = 0 := by rw [hsum, h3]; ring
  have h1 : (g0 : F) + 1 ≠ 0 := by
    intro h; have hg : (g0 : F) = -1 := eq_neg_of_add_eq_zero_left h
    have hpow : g0 ^ 2 = 1 := Units.ext (by push_cast; rw [hg]; ring)
    have := hg0_ord ▸ orderOf_dvd_of_pow_eq_one hpow; omega
  have h3mul : ∀ y : F, 3 * y = 0 := fun y => by rw [h3, zero_mul]
  rcases mul_eq_zero.mp hpoly with hpoly1 | hc4
  · rcases mul_eq_zero.mp hpoly1 with hpoly2 | hc3
    · rcases mul_eq_zero.mp hpoly2 with hpoly3 | hc2
      · rcases mul_eq_zero.mp hpoly3 with h1' | hc1
        · exact absurd h1' h1
        · refine ⟨g0, hg0_ord, ?_⟩
          linear_combination hc1
      · refine ⟨g0 ^ 7, ?_, ?_⟩
        · rw [orderOf_pow' g0 (by omega), hg0_ord]
          decide
        · have hx21 : (g0 : F) ^ 21 = -(g0 : F) ^ 8 := by
            calc (g0 : F) ^ 21 = (g0 : F) ^ 13 * (g0 : F) ^ 8 := by ring
              _ = -(g0 : F) ^ 8 := by rw [hg0_13]; ring
          have hid : -(g0 : F) ^ 8 - (g0 : F) ^ 7 + 1 =
              (-(g0 : F) ^ 5 + (g0 : F) ^ 4 - (g0 : F) ^ 3 - (g0 : F) ^ 2 - (g0 : F) + 1) *
                ((g0 : F) ^ 3 - (g0 : F) ^ 2 + (g0 : F) + 1) +
              3 * ((g0 : F) ^ 2 + (g0 : F) ^ 6 - (g0 : F) ^ 7) := by ring
          have hz : -(g0 : F) ^ 8 - (g0 : F) ^ 7 + 1 = 0 := by
            rw [hid, hc2, mul_zero, zero_add, h3mul]
          calc ((g0 ^ 7 : Fˣ) : F) ^ 3 = (g0 : F) ^ 21 := by push_cast; ring
            _ = -(g0 : F) ^ 8 := hx21
            _ = (g0 : F) ^ 7 - 1 := eq_sub_of_add_eq (by linear_combination hz)
            _ = ((g0 ^ 7 : Fˣ) : F) - 1 := by push_cast; rfl
    · refine ⟨g0 ^ 5, ?_, ?_⟩
      · rw [orderOf_pow' g0 (by omega), hg0_ord]
        decide
      · have hx15 : (g0 : F) ^ 15 = -(g0 : F) ^ 2 := by
          calc (g0 : F) ^ 15 = (g0 : F) ^ 13 * (g0 : F) ^ 2 := by ring
            _ = -(g0 : F) ^ 2 := by rw [hg0_13]; ring
        have hid : -(g0 : F) ^ 5 - (g0 : F) ^ 2 + 1 =
            (-(g0 : F) ^ 2 + (g0 : F) + 1) * ((g0 : F) ^ 3 + (g0 : F) ^ 2 - (g0 : F) + 1) +
            3 * (-(g0 : F) ^ 3) := by ring
        have hz : -(g0 : F) ^ 5 - (g0 : F) ^ 2 + 1 = 0 := by
          rw [hid, hc3, mul_zero, zero_add, h3mul]
        calc ((g0 ^ 5 : Fˣ) : F) ^ 3 = (g0 : F) ^ 15 := by push_cast; ring
          _ = -(g0 : F) ^ 2 := hx15
          _ = (g0 : F) ^ 5 - 1 := eq_sub_of_add_eq (by linear_combination hz)
          _ = ((g0 ^ 5 : Fˣ) : F) - 1 := by push_cast; rfl
  · refine ⟨g0⁻¹, by rw [orderOf_inv, hg0_ord], ?_⟩
    have hinv : (g0 : F)⁻¹ * (g0 : F) = 1 := inv_mul_cancel₀ g0.ne_zero
    have hz : (g0 : F)⁻¹ ^ 3 - (g0 : F)⁻¹ + 1 = 0 := by
      have hmul : (g0 : F)⁻¹ ^ 3 * ((g0 : F) ^ 3 - (g0 : F) ^ 2 + 1) = 0 := by rw [hc4, mul_zero]
      calc (g0 : F)⁻¹ ^ 3 - (g0 : F)⁻¹ + 1
          = (g0 : F)⁻¹ ^ 3 * ((g0 : F) ^ 3 - (g0 : F) ^ 2 + 1) +
              (1 - ((g0 : F)⁻¹ * (g0 : F)) ^ 3) -
              (g0 : F)⁻¹ * (1 - ((g0 : F)⁻¹ * (g0 : F)) ^ 2) := by ring
        _ = 0 := by rw [hmul, hinv]; ring
    simpa only [Units.val_inv_eq_inv_val] using eq_sub_of_add_eq (by linear_combination hz)
private lemma gf27_zech {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 27) :
    ∃ g : Fˣ, orderOf g = 26 ∧
      (∀ k ∈ ([1, 3, 4, 8, 9, 10, 12, 20, 23, 24, 25] : List ℕ),
        IsPrimitiveRoot ((g : F) ^ k - 1) (Fintype.card F - 1)) ∧
      (∀ k ∈ ([1, 2, 3, 5, 6, 9, 15, 18, 19, 20, 24] : List ℕ),
        IsPrimitiveRoot ((g : F) ^ k + 1) (Fintype.card F - 1)) := by
  obtain ⟨h3, g, hg_ord, hg3⟩ := gf27_exists_gen hcard
  have hg26 : (g : F) ^ 26 = 1 := by
    have hpow : g ^ 26 = 1 := hg_ord ▸ pow_orderOf_eq_one g
    rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  have hg13_ne : g ^ 13 ≠ 1 := by
    intro h; have hdvd := hg_ord ▸ orderOf_dvd_of_pow_eq_one h; omega
  have hg13 : (g : F) ^ 13 = -1 := by
    have hsq : ((g : F) ^ 13 - 1) * ((g : F) ^ 13 + 1) = 0 := by
      have : (g : F) ^ 13 * (g : F) ^ 13 = 1 := by
        calc (g : F) ^ 13 * (g : F) ^ 13 = (g : F) ^ 26 := by ring
          _ = 1 := hg26
      linear_combination this
    rcases mul_eq_zero.mp hsq with h | h
    · exact absurd (Units.ext (by push_cast; exact sub_eq_zero.mp h)) hg13_ne
    · exact eq_neg_of_add_eq_zero_left h
  let x : F := (g : F)
  have hx3 : x ^ 3 = x - 1 := hg3; have hx13 : x ^ 13 = -1 := hg13
  have h3mul : ∀ y : F, 3 * y = 0 := fun y => by rw [h3, zero_mul]
  have hx4 : x ^ 4 = x ^ 2 - x := by calc x ^ 4 = x * x ^ 3 := by ring
    _ = x * (x - 1) := by rw [hx3]
    _ = x ^ 2 - x := by ring
  have hx5 : x ^ 5 = -x ^ 2 + x - 1 := by calc x ^ 5 = x * x ^ 4 := by ring
    _ = x ^ 3 - x ^ 2 := by rw [hx4]; ring
    _ = -x ^ 2 + x - 1 := by rw [hx3]; ring
  have hx6 : x ^ 6 = x ^ 2 + x + 1 := by
    calc x ^ 6 = x * x ^ 5 := by ring
      _ = -x ^ 3 + x ^ 2 - x := by rw [hx5]; ring
      _ = x ^ 2 - 2 * x + 1 := by rw [hx3]; ring
      _ = x ^ 2 + x + 1 - 3 * x := by ring
      _ = x ^ 2 + x + 1 := by rw [h3mul, sub_zero]
  have hx7 : x ^ 7 = x ^ 2 - x - 1 := by
    calc x ^ 7 = x * x ^ 6 := by ring
      _ = x ^ 3 + x ^ 2 + x := by rw [hx6]; ring
      _ = x ^ 2 + 2 * x - 1 := by rw [hx3]; ring
      _ = x ^ 2 - x - 1 + 3 * x := by ring
      _ = x ^ 2 - x - 1 := by rw [h3mul, add_zero]
  have hx8 : x ^ 8 = -x ^ 2 - 1 := by
    calc x ^ 8 = x * x ^ 7 := by ring
      _ = x ^ 3 - x ^ 2 - x := by rw [hx7]; ring
      _ = -x ^ 2 - 1 := by rw [hx3]; ring
  have hx9 : x ^ 9 = x + 1 := by
    calc x ^ 9 = x * x ^ 8 := by ring
      _ = -x ^ 3 - x := by rw [hx8]; ring
      _ = -2 * x + 1 := by rw [hx3]; ring
      _ = x + 1 - 3 * x := by ring
      _ = x + 1 := by rw [h3mul, sub_zero]
  have hx10 : x ^ 10 = x ^ 2 + x := by calc x ^ 10 = x * x ^ 9 := by ring
    _ = x ^ 2 + x := by rw [hx9]; ring
  have hx11 : x ^ 11 = x ^ 2 + x - 1 := by
    calc x ^ 11 = x * x ^ 10 := by ring
      _ = x ^ 3 + x ^ 2 := by rw [hx10]; ring
      _ = x ^ 2 + x - 1 := by rw [hx3]; ring
  have hx12 : x ^ 12 = x ^ 2 - 1 := by
    calc x ^ 12 = x * x ^ 11 := by ring
      _ = x ^ 3 + x ^ 2 - x := by rw [hx11]; ring
      _ = x ^ 2 - 1 := by rw [hx3]; ring
  have hshift : ∀ k : ℕ, x ^ (13 + k) = -x ^ k := fun k => by
    rw [pow_add, hx13, neg_one_mul]
  have hp : ∀ z : ℕ, Nat.Coprime z 26 → IsPrimitiveRoot (x ^ z) (Fintype.card F - 1) :=
    fun z hz => isPrimitiveRoot_pow_of_orderOf (by rw [hcard]; exact hg_ord)
      (by rw [hcard]; exact hz)
  refine ⟨g, hg_ord, ?_, ?_⟩
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show x ^ 1 - 1 = x ^ 3 by rw [pow_one, hx3]]; exact hp 3 (by decide)
    · rw [show x ^ 3 - 1 = x ^ 9 by
        calc x ^ 3 - 1 = x + 1 - 3 := by rw [hx3]; ring
          _ = x ^ 9 := by rw [hx9, h3, sub_zero]]; exact hp 9 (by decide)
    · rw [show x ^ 4 - 1 = x ^ 7 by rw [hx4, hx7]]; exact hp 7 (by decide)
    · rw [show x ^ 8 - 1 = x ^ 25 by
        calc x ^ 8 - 1 = -x ^ 2 + 1 - 3 := by rw [hx8]; ring
          _ = -(x ^ 2 - 1) := by rw [h3, sub_zero]; ring
          _ = -x ^ 12 := by rw [hx12]
          _ = x ^ 25 := (hshift 12).symm]; exact hp 25 (by decide)
    · rw [show x ^ 9 - 1 = x ^ 1 by rw [hx9, pow_one]; ring]; exact hp 1 (by decide)
    · rw [show x ^ 10 - 1 = x ^ 11 by rw [hx10, hx11]]; exact hp 11 (by decide)
    · rw [show x ^ 12 - 1 = x ^ 21 by
        calc x ^ 12 - 1 = x ^ 2 + 1 - 3 := by rw [hx12]; ring
          _ = -(-x ^ 2 - 1) := by rw [h3, sub_zero]; ring
          _ = -x ^ 8 := by rw [hx8]
          _ = x ^ 21 := (hshift 8).symm]; exact hp 21 (by decide)
    · rw [show x ^ 20 - 1 = x ^ 17 by
        calc x ^ 20 - 1 = -x ^ 7 - 1 := by rw [show (20 : ℕ) = 13 + 7 by rfl, hshift]
          _ = -(x ^ 2 - x) := by rw [hx7]; ring
          _ = -x ^ 4 := by rw [hx4]
          _ = x ^ 17 := (hshift 4).symm]; exact hp 17 (by decide)
    · rw [show x ^ 23 - 1 = x ^ 19 by
        calc x ^ 23 - 1 = -x ^ 10 - 1 := by rw [show (23 : ℕ) = 13 + 10 by rfl, hshift]
          _ = -(x ^ 2 + x + 1) := by rw [hx10]; ring
          _ = -x ^ 6 := by rw [hx6]
          _ = x ^ 19 := (hshift 6).symm]; exact hp 19 (by decide)
    · rw [show x ^ 24 - 1 = x ^ 23 by
        calc x ^ 24 - 1 = -x ^ 11 - 1 := by rw [show (24 : ℕ) = 13 + 11 by rfl, hshift]
          _ = -(x ^ 2 + x) := by rw [hx11]; ring
          _ = -x ^ 10 := by rw [hx10]
          _ = x ^ 23 := (hshift 10).symm]; exact hp 23 (by decide)
    · rw [show x ^ 25 - 1 = x ^ 15 by
        calc x ^ 25 - 1 = -x ^ 12 - 1 := by rw [show (25 : ℕ) = 13 + 12 by rfl, hshift]
          _ = -x ^ 2 := by rw [hx12]; ring
          _ = x ^ 15 := (hshift 2).symm]; exact hp 15 (by decide)
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show x ^ 1 + 1 = x ^ 9 by rw [pow_one, hx9]]; exact hp 9 (by decide)
    · rw [show x ^ 2 + 1 = x ^ 21 by
        calc x ^ 2 + 1 = -(-x ^ 2 - 1) := by ring
          _ = -x ^ 8 := by rw [hx8]
          _ = x ^ 21 := (hshift 8).symm]; exact hp 21 (by decide)
    · rw [show x ^ 3 + 1 = x ^ 1 by rw [hx3, pow_one]; ring]; exact hp 1 (by decide)
    · rw [show x ^ 5 + 1 = x ^ 17 by
        calc x ^ 5 + 1 = -(x ^ 2 - x) := by rw [hx5]; ring
          _ = -x ^ 4 := by rw [hx4]
          _ = x ^ 17 := (hshift 4).symm]; exact hp 17 (by decide)
    · rw [show x ^ 6 + 1 = x ^ 11 by
        calc x ^ 6 + 1 = x ^ 2 + x - 1 + 3 := by rw [hx6]; ring
          _ = x ^ 11 := by rw [hx11, h3, add_zero]]; exact hp 11 (by decide)
    · rw [show x ^ 9 + 1 = x ^ 3 by
        calc x ^ 9 + 1 = x - 1 + 3 := by rw [hx9]; ring
          _ = x ^ 3 := by rw [hx3, h3, add_zero]]; exact hp 3 (by decide)
    · rw [show x ^ 15 + 1 = x ^ 25 by
        calc x ^ 15 + 1 = -x ^ 2 + 1 := by rw [show (15 : ℕ) = 13 + 2 by rfl, hshift]
          _ = -x ^ 12 := by rw [hx12]; ring
          _ = x ^ 25 := (hshift 12).symm]; exact hp 25 (by decide)
    · rw [show x ^ 18 + 1 = x ^ 7 by
        calc x ^ 18 + 1 = -x ^ 5 + 1 := by rw [show (18 : ℕ) = 13 + 5 by rfl, hshift]
          _ = x ^ 2 - x - 1 + 3 := by rw [hx5]; ring
          _ = x ^ 7 := by rw [hx7, h3, add_zero]]; exact hp 7 (by decide)
    · rw [show x ^ 19 + 1 = x ^ 23 by
        calc x ^ 19 + 1 = -x ^ 6 + 1 := by rw [show (19 : ℕ) = 13 + 6 by rfl, hshift]
          _ = -(x ^ 2 + x) := by rw [hx6]; ring
          _ = -x ^ 10 := by rw [hx10]
          _ = x ^ 23 := (hshift 10).symm]; exact hp 23 (by decide)
    · rw [show x ^ 20 + 1 = x ^ 5 by
        calc x ^ 20 + 1 = -x ^ 7 + 1 := by rw [show (20 : ℕ) = 13 + 7 by rfl, hshift]
          _ = -x ^ 2 + x - 1 + 3 := by rw [hx7]; ring
          _ = x ^ 5 := by rw [hx5, h3, add_zero]]; exact hp 5 (by decide)
    · rw [show x ^ 24 + 1 = x ^ 19 by
        calc x ^ 24 + 1 = -x ^ 11 + 1 := by rw [show (24 : ℕ) = 13 + 11 by rfl, hshift]
          _ = -(x ^ 2 + x + 1) + 3 := by rw [hx11]; ring
          _ = -x ^ 6 := by rw [hx6, h3, add_zero]
          _ = x ^ 19 := (hshift 6).symm]; exact hp 19 (by decide)
theorem exists_circ_perm_gf27_minus {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 27) : ExistsCircPerm F (-1 : F) := by
  classical
  obtain ⟨g, hg_ord, hzm, _⟩ := gf27_zech hcard
  have hg26 : (g : F) ^ 26 = 1 := by
    have hpow : g ^ 26 = 1 := hg_ord ▸ pow_orderOf_eq_one g
    rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  have hpow_bij : Function.Bijective (fun i : Fin 26 => g ^ i.val) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨pow_inj_of_orderOf hg_ord, by rw [Fintype.card_fin, Fintype.card_units, hcard]⟩
  let perm26 : Fin 26 ≃ Fin 26 := Equiv.ofBijective gf27MinusPerm gf27MinusPerm_bij
  let powEquiv : Fin 26 ≃ Fˣ := Equiv.ofBijective (fun i => g ^ i.val) hpow_bij
  let a : Fin (Fintype.card F - 1) ≃ Fˣ :=
    (finCongr (by rw [hcard])).trans (perm26.trans powEquiv)
  refine ⟨a, fun i => ?_⟩
  let j : Fin 26 := Fin.cast (by rw [hcard]) i
  have hm26 : Fintype.card F - 1 = 26 := by rw [hcard]
  have hsum : (a i : F) * (a ⟨(i.val + 1) % (Fintype.card F - 1),
      Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ : F) + (-1 : F) =
      (g : F) ^ (((gf27MinusPerm j).val +
        (gf27MinusPerm ⟨(j.val + 1) % 26, Nat.mod_lt _ (by omega)⟩).val) % 26) - 1 := by
    have ha1 : (a i : F) = (g : F) ^ (gf27MinusPerm j).val := by simp [a, j, perm26, powEquiv]
    have ha2 : (a ⟨(i.val + 1) % (Fintype.card F - 1),
        Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ : F) =
        (g : F) ^ (gf27MinusPerm ⟨(j.val + 1) % 26, Nat.mod_lt _ (by omega)⟩).val := by
      have hid : Fin.cast (by rw [hcard]) ⟨(i.val + 1) % (Fintype.card F - 1),
          Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ =
          (⟨(j.val + 1) % 26, Nat.mod_lt _ (by omega)⟩ : Fin 26) := by
        ext; simp [j, hm26]
      simp only [a, perm26, powEquiv, Equiv.trans_apply, finCongr_apply,
        Equiv.ofBijective_apply, Units.val_pow_eq_pow_val]
      congr 2; exact congrArg gf27MinusPerm hid
    rw [ha1, ha2, ← pow_add, ← sub_eq_add_neg]
    set s := (gf27MinusPerm j).val +
      (gf27MinusPerm ⟨(j.val + 1) % 26, Nat.mod_lt _ (by omega)⟩).val
    have hdiv : (g : F) ^ s = (g : F) ^ (s % 26) := by
      conv_lhs => rw [← Nat.div_add_mod s 26, pow_add, pow_mul, hg26, one_pow, one_mul]
    rw [hdiv]
  rw [hsum]; exact hzm _ (gf27_minus_adj_mem j)
theorem exists_circ_perm_gf27_plus {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 27) : ExistsCircPerm F (1 : F) := by
  classical
  obtain ⟨g, hg_ord, _, hzp⟩ := gf27_zech hcard
  have hg26 : (g : F) ^ 26 = 1 := by
    have hpow : g ^ 26 = 1 := hg_ord ▸ pow_orderOf_eq_one g
    rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  have hpow_bij : Function.Bijective (fun i : Fin 26 => g ^ i.val) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨pow_inj_of_orderOf hg_ord, by rw [Fintype.card_fin, Fintype.card_units, hcard]⟩
  let perm26 : Fin 26 ≃ Fin 26 := Equiv.ofBijective gf27PlusPerm gf27PlusPerm_bij
  let powEquiv : Fin 26 ≃ Fˣ := Equiv.ofBijective (fun i => g ^ i.val) hpow_bij
  let a : Fin (Fintype.card F - 1) ≃ Fˣ :=
    (finCongr (by rw [hcard])).trans (perm26.trans powEquiv)
  refine ⟨a, fun i => ?_⟩
  let j : Fin 26 := Fin.cast (by rw [hcard]) i
  have hm26 : Fintype.card F - 1 = 26 := by rw [hcard]
  have hsum : (a i : F) * (a ⟨(i.val + 1) % (Fintype.card F - 1),
      Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ : F) + (1 : F) =
      (g : F) ^ (((gf27PlusPerm j).val +
        (gf27PlusPerm ⟨(j.val + 1) % 26, Nat.mod_lt _ (by omega)⟩).val) % 26) + 1 := by
    have ha1 : (a i : F) = (g : F) ^ (gf27PlusPerm j).val := by simp [a, j, perm26, powEquiv]
    have ha2 : (a ⟨(i.val + 1) % (Fintype.card F - 1),
        Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ : F) =
        (g : F) ^ (gf27PlusPerm ⟨(j.val + 1) % 26, Nat.mod_lt _ (by omega)⟩).val := by
      have hid : Fin.cast (by rw [hcard]) ⟨(i.val + 1) % (Fintype.card F - 1),
          Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ =
          (⟨(j.val + 1) % 26, Nat.mod_lt _ (by omega)⟩ : Fin 26) := by
        ext; simp [j, hm26]
      simp only [a, perm26, powEquiv, Equiv.trans_apply, finCongr_apply,
        Equiv.ofBijective_apply, Units.val_pow_eq_pow_val]
      congr 2; exact congrArg gf27PlusPerm hid
    rw [ha1, ha2, ← pow_add]
    set s := (gf27PlusPerm j).val +
      (gf27PlusPerm ⟨(j.val + 1) % 26, Nat.mod_lt _ (by omega)⟩).val
    have hdiv : (g : F) ^ s = (g : F) ^ (s % 26) := by
      conv_lhs => rw [← Nat.div_add_mod s 26, pow_add, pow_mul, hg26, one_pow, one_mul]
    rw [hdiv]
  rw [hsum]; exact hzp _ (gf27_plus_adj_mem j)
end GF16_GF27
section CycleCheckers
def stripFactor (n r : ℕ) : ℕ :=
  if r ≤ 1 then n
  else match n with
  | 0 => 0
  | n' + 1 => if (n' + 1) % r == 0 then stripFactor ((n' + 1) / r) r else n' + 1
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n') (by omega)
def stripFactors (n : ℕ) : List ℕ → ℕ
  | [] => n
  | r :: rs => stripFactors (stripFactor n r) rs
def unpackChunk (q : ℕ) : ℕ → List ℕ
  | 0 => []
  | c + 1 =>
    if hq : q ≤ 1 then [] else ((c + 1) % q) :: unpackChunk q ((c + 1) / q)
termination_by c => c
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos c) (Nat.lt_of_not_ge hq)
def unpackChunks (q : ℕ) (chunks : List ℕ) : List ℕ :=
  chunks.flatMap (unpackChunk q)
def checkAdj (primMask : ℕ) (stepFn : ℕ → ℕ → ℕ) (v0 : ℕ) : List ℕ → Bool
  | [] => false
  | [u] => primMask.testBit (stepFn u v0)
  | u :: w :: rs => primMask.testBit (stepFn u w) && checkAdj primMask stepFn v0 (w :: rs)
def checkCycleList (q : ℕ) (primMask : ℕ) (stepFn : ℕ → ℕ → ℕ) (vs : List ℕ) : Bool :=
  vs.length == q - 1 &&
  vs.all (fun v => 0 < v && v < q) &&
  (vs.foldl (fun m v => m ||| (1 <<< v)) 0 == ((1 <<< (q - 1)) - 1) <<< 1) &&
  match vs with
  | [] => false
  | v0 :: _ => checkAdj primMask stepFn v0 vs
def buildPrimMaskAux (n : ℕ) (mulFn : ℕ → ℕ → ℕ) (g : ℕ) (pf : List ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, mask => mask
  | rem + 1, t, cur, mask =>
    let cur' := mulFn cur g
    let mask' := if pf.all (fun r => t % r != 0) then mask ||| (1 <<< cur') else mask
    buildPrimMaskAux n mulFn g pf rem (t + 1) cur' mask'
def checkGen (n : ℕ) (powFn : ℕ → ℕ → ℕ) (g : ℕ) (pf : List ℕ) : Bool :=
  powFn g n == 1 &&
  stripFactors n pf == 1 &&
  pf.all (fun r => Nat.Prime r && n % r == 0 && powFn g (n / r) != 1)
def checkCycleZMod (p a0 g : ℕ) (pf : List ℕ) (chunks : List ℕ) : Bool :=
  0 < g && g < p &&
  checkGen (p - 1) (fun x e => (x ^ e) % p) g pf &&
  let primMask := buildPrimMaskAux (p - 1) (fun x y => (x * y) % p) g pf (p - 1) 1 1 0
  let vs := unpackChunks p chunks
  checkCycleList p primMask (fun x y => (x * y + a0) % p) vs
def quadMulNat (p d x y : ℕ) : ℕ :=
  let u1 := x % p
  let v1 := x / p
  let u2 := y % p
  let v2 := y / p
  let u := (u1 * u2 + d * v1 * v2) % p
  let v := (u1 * v2 + v1 * u2) % p
  u + p * v
def quadPowNat (p d x : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 =>
    let half := quadPowNat p d x ((e + 1) / 2)
    let sq := quadMulNat p d half half
    if (e + 1) % 2 == 0 then sq else quadMulNat p d sq x
termination_by e => e
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos e) Nat.one_lt_two
def checkCycleQuad (p d a0 g : ℕ) (pf : List ℕ) (chunks : List ℕ) : Bool :=
  ((List.range p).all (fun x => (x * x) % p != d % p)) &&
  0 < g && g < p * p &&
  checkGen (p * p - 1) (quadPowNat p d) g pf &&
  let primMask := buildPrimMaskAux (p * p - 1) (quadMulNat p d) g pf (p * p - 1) 1 1 0
  let vs := unpackChunks (p * p) chunks
  checkCycleList (p * p) primMask
    (fun x y =>
      let m := quadMulNat p d x y
      ((m % p + a0) % p) + p * (m / p))
    vs
end CycleCheckers
section Soundness
private lemma stripFactor_spec (n r : ℕ) (hr : 1 < r) :
    ∃ k, n = r ^ k * stripFactor n r ∧ (n ≠ 0 → ¬ r ∣ stripFactor n r) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨0, ?_, fun h => absurd rfl h⟩; simp [stripFactor]
    | succ n' =>
      unfold stripFactor; rw [ite_eq_right (by omega)]
      by_cases hmod : (n' + 1) % r = 0
      · simp only [beq_iff_eq, hmod, ↓reduceIte]
        have hlt : (n' + 1) / r < n' + 1 := Nat.div_lt_self (Nat.succ_pos n') hr
        obtain ⟨k, hk, hnd⟩ := ih ((n' + 1) / r) hlt
        refine ⟨k + 1, ?_, fun _ => hnd (by
          have : 0 < (n' + 1) / r := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n')
            (Nat.dvd_of_mod_eq_zero hmod)) (by omega)
          omega)⟩
        calc n' + 1 = r * ((n' + 1) / r) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
          _ = r * (r ^ k * stripFactor ((n' + 1) / r) r) := by rw [← hk]
          _ = r ^ (k + 1) * stripFactor ((n' + 1) / r) r := by ring
      · simp only [beq_iff_eq, hmod, ↓reduceIte]
        exact ⟨0, by simp, fun _ hdvd => hmod (Nat.mod_eq_zero_of_dvd hdvd)⟩
private lemma prime_mem_of_stripFactors_eq_one {n : ℕ} {pf : List ℕ}
    (hstrip : stripFactors n pf = 1) (hpf : ∀ r ∈ pf, Nat.Prime r)
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ n) : q ∈ pf := by
  induction pf generalizing n with
  | nil =>
    simp only [stripFactors] at hstrip; subst hstrip; exact absurd (Nat.dvd_one.mp hdvd) hq.ne_one
  | cons r rs ih =>
    simp only [stripFactors] at hstrip; have hr : r.Prime := hpf r (by simp)
    obtain ⟨k, hk, _⟩ := stripFactor_spec n r hr.one_lt; rw [hk] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqk | hqs
    · have hqr : q ∣ r := hq.dvd_of_dvd_pow hqk
      have heq : q = r := (Nat.dvd_prime hr).mp hqr |>.resolve_left hq.ne_one; subst heq
      simp
    · exact List.mem_cons_of_mem r (ih hstrip (fun x hx => hpf x (by simp [hx])) hqs)
private lemma orderOf_eq_of_checkGen {G : Type*} [Group G] {n : ℕ} (hn : 0 < n)
    {u : G} (hu_pow : u ^ n = 1) {pf : List ℕ}
    (hstrip : stripFactors n pf = 1)
    (hpf : ∀ r ∈ pf, r.Prime ∧ r ∣ n ∧ u ^ (n / r) ≠ 1) :
    orderOf u = n := by
  have hdvd : orderOf u ∣ n := orderOf_dvd_of_pow_eq_one hu_pow
  rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd hn hdvd) with heq | hlt
  · exact heq
  · have hq_pos : 1 < n / orderOf u := by
      rw [Nat.lt_div_iff_mul_lt' hdvd, mul_one]; exact hlt
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n / orderOf u ≠ 1)
    have hq_n : q ∣ n := dvd_trans hq_dvd (Nat.div_dvd_of_dvd hdvd)
    have hq_mem : q ∈ pf := prime_mem_of_stripFactors_eq_one hstrip
      (fun r hr => (hpf r hr).1) hq_prime hq_n
    have hne := (hpf q hq_mem).2.2
    have hord_dvd : orderOf u ∣ n / q := by
      obtain ⟨k, hk⟩ := hq_dvd
      have hn_eq : n = orderOf u * (q * k) := by
        calc n = orderOf u * (n / orderOf u) := (Nat.mul_div_cancel' hdvd).symm
          _ = orderOf u * (q * k) := by rw [hk]
      have hdiv : n / q = orderOf u * k := by
        rw [hn_eq, show orderOf u * (q * k) = q * (orderOf u * k) by ring,
          Nat.mul_div_cancel_left _ hq_prime.pos]
      exact ⟨k, hdiv⟩
    exact absurd (orderOf_dvd_iff_pow_eq_one.mp hord_dvd) hne
private lemma coprime_of_all_mod_ne {n : ℕ} {pf : List ℕ}
    (hstrip : stripFactors n pf = 1) (hpf : ∀ r ∈ pf, Nat.Prime r)
    {t : ℕ} (hall : pf.all (fun r => t % r != 0) = true) :
    Nat.Coprime t n := by
  refine Nat.coprime_of_dvd' fun q hq hqt hqn => ?_
  have hmem := prime_mem_of_stripFactors_eq_one hstrip hpf hq hqn; rw [List.all_eq_true] at hall
  have hmod := hall q hmem
  simp only [bne_iff_ne, ne_eq] at hmod; exact absurd (Nat.mod_eq_zero_of_dvd hqt) hmod
private lemma testBit_or_shiftLeft (m v k : ℕ) :
    (m ||| (1 <<< v)).testBit k = true ↔ m.testBit k = true ∨ k = v := by
  rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft]
  by_cases hkv : v ≤ k
  · simp only [hkv, decide_true, Bool.true_and, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor <;> rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by omega);
      exact Or.inl h; exact Or.inr (by omega)]
  · simp [hkv]
    omega
private lemma foldl_or_testBit (vs : List ℕ) (m0 : ℕ) (k : ℕ) :
    (vs.foldl (fun m v => m ||| (1 <<< v)) m0).testBit k = true ↔
      m0.testBit k = true ∨ k ∈ vs := by
  induction vs generalizing m0 with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldl_cons, List.mem_cons]; rw [ih, testBit_or_shiftLeft]; tauto
private lemma testBit_all_ones (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (((1 <<< n) - 1) <<< 1).testBit k = true := by
  rw [Nat.testBit_shiftLeft]; have hk1' : 1 ≤ k := hk1
  simp only [hk1', decide_true, Bool.true_and]
  have hlt : k - 1 < n := by omega
  have h1 : (1 <<< n) - 1 = 2 ^ n - 1 := by simp [Nat.shiftLeft_eq]
  rw [h1, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt
private lemma list_nodup_of_length_and_Ico {q : ℕ} {vs : List ℕ}
    (hlen : vs.length = q - 1)
    (_hmem : ∀ v ∈ vs, 0 < v ∧ v < q)
    (hvis : vs.foldl (fun m v => m ||| (1 <<< v)) 0 = ((1 <<< (q - 1)) - 1) <<< 1) :
    vs.Nodup := by
  have hsub : Finset.Ico 1 q ⊆ vs.toFinset := by
    intro k hk; rw [Finset.mem_Ico] at hk
    have hbit : (vs.foldl (fun m v => m ||| (1 <<< v)) 0).testBit k = true := by
      rw [hvis]; exact testBit_all_ones (q - 1) k hk.1 (by omega)
    rw [foldl_or_testBit] at hbit
    rcases hbit with h0 | hmem_k
    · simp at h0
    · exact List.mem_toFinset.mpr hmem_k
  have hcard1 : q - 1 ≤ vs.toFinset.card := by simpa [Nat.card_Ico] using Finset.card_le_card hsub
  have hcard2 : vs.toFinset.card ≤ vs.length := List.toFinset_card_le vs
  have heq : vs.toFinset.card = vs.length := by omega
  clear hlen _hmem hvis hsub hcard1 hcard2
  induction vs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.toFinset_cons, List.length_cons] at heq
    by_cases hx : x ∈ xs
    · have h1 : insert x xs.toFinset = xs.toFinset :=
        Finset.insert_eq_of_mem (List.mem_toFinset.mpr hx)
      rw [h1] at heq; have hle := List.toFinset_card_le xs; omega
    · have h1 : (insert x xs.toFinset).card = xs.toFinset.card + 1 :=
        Finset.card_insert_of_notMem (by simpa using hx)
      rw [h1] at heq; exact List.nodup_cons.mpr ⟨hx, ih (by omega)⟩
private lemma checkAdj_sound (primMask : ℕ) (stepFn : ℕ → ℕ → ℕ)
    (v0 : ℕ) (vs : List ℕ) (hne : vs ≠ [])
    (hchk : checkAdj primMask stepFn v0 vs = true) :
    (∀ i (hi : i + 1 < vs.length),
      primMask.testBit (stepFn vs[i] vs[i + 1]) = true) ∧
    primMask.testBit
      (stepFn (vs[vs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)) v0) =
      true := by
  induction vs with
  | nil => exact absurd rfl hne
  | cons u rs ih =>
    cases rs with
    | nil =>
      simp only [checkAdj] at hchk; refine ⟨fun i hi => by simp at hi, ?_⟩
      simpa using hchk
    | cons w ts =>
      simp only [checkAdj, Bool.and_eq_true] at hchk; obtain ⟨ih1, ih2⟩ := ih (by simp) hchk.2
      refine ⟨fun i hi => ?_, ?_⟩
      · cases i with
        | zero => simpa using hchk.1
        | succ i' => exact ih1 i' (by simpa using hi)
      · simpa using ih2
private lemma zmod_ne_zero_of_lt {p v : ℕ} [Fact p.Prime] (hv0 : 0 < v) (hvp : v < p) :
    (v : ZMod p) ≠ 0 := by
  intro h; have hdvd : p ∣ v := (ZMod.natCast_eq_zero_iff v p).mp h
  have := Nat.le_of_dvd hv0 hdvd; omega
private lemma buildPrimMask_zmod_sound {p : ℕ} [Fact p.Prime]
    {g : ℕ} (hg_ord : IsPrimitiveRoot (g : ZMod p) (p - 1))
    {pf : List ℕ} (hstrip : stripFactors (p - 1) pf = 1) (hpf : ∀ r ∈ pf, Nat.Prime r)
    (rem t cur mask : ℕ)
    (hcur : (cur : ZMod p) = (g : ZMod p) ^ (t - 1)) (ht : 1 ≤ t)
    (hmask : ∀ k, mask.testBit k = true → IsPrimitiveRoot (k : ZMod p) (p - 1)) :
    ∀ k, (buildPrimMaskAux (p - 1) (fun x y => (x * y) % p) g pf rem t cur mask).testBit k = true →
      IsPrimitiveRoot (k : ZMod p) (p - 1) := by
  induction rem generalizing t cur mask with
  | zero => exact hmask
  | succ rem' ih =>
    simp only [buildPrimMaskAux]
    have hcur' : (((cur * g) % p : ℕ) : ZMod p) = (g : ZMod p) ^ t := by
      push_cast [ZMod.natCast_mod]; rw [hcur, ← pow_succ, Nat.sub_add_cancel ht]
    apply ih (t + 1) ((cur * g) % p) _ (by simpa using hcur') (by omega); intro k hk
    split_ifs at hk with hall
    · rw [testBit_or_shiftLeft] at hk
      rcases hk with hk | rfl
      · exact hmask k hk
      · rw [hcur']
        exact hg_ord.pow_of_coprime t (coprime_of_all_mod_ne hstrip hpf hall)
    · exact hmask k hk
/-- Soundness of `checkCycleZMod`: a passing check yields `ExistsCircPerm (ZMod p) (a0 : ZMod p)`.
-/
theorem exists_circ_perm_zmod_of (p a0 g : ℕ) (pf : List ℕ) (chunks : List ℕ)
    (hp_prime : Nat.Prime p)
    (hchk : checkCycleZMod p a0 g pf chunks = true) :
    ∃ _hp : Fact p.Prime, @ExistsCircPerm (ZMod p) _ _ (a0 : ZMod p) := by
  simp only [checkCycleZMod, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hg0, hgp⟩, hgen⟩, hcyc⟩
  have : Fact p.Prime := ⟨hp_prime⟩; refine ⟨⟨hp_prime⟩, ?_⟩
  simp only [checkGen, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at hgen
  rcases hgen with ⟨⟨hg_pow, hstrip⟩, hpf_b⟩
  have hg_ne : (g : ZMod p) ≠ 0 := zmod_ne_zero_of_lt (by simpa using hg0) (by simpa using hgp)
  let u : (ZMod p)ˣ := Units.mk0 (g : ZMod p) hg_ne
  have hu_pow : u ^ (p - 1) = 1 := Units.ext (by
    simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    norm_cast
    rw [← ZMod.natCast_mod, show g ^ (p - 1) % p = 1 by simpa using hg_pow, Nat.cast_one])
  have hpf_spec : ∀ r ∈ pf, r.Prime ∧ r ∣ p - 1 ∧ u ^ ((p - 1) / r) ≠ 1 := by
    intro r hr; obtain ⟨⟨hrp, hrd⟩, hrpow⟩ := hpf_b r hr
    refine ⟨by simpa using hrp, Nat.dvd_of_mod_eq_zero (by simpa using hrd), fun heq => ?_⟩
    have hval : ((u ^ ((p - 1) / r) : (ZMod p)ˣ) : ZMod p) = 1 := by rw [heq, Units.val_one]
    simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0] at hval
    have h1 : ((g ^ ((p - 1) / r) : ℕ) : ZMod p) = 1 := by push_cast; exact hval
    have hmod : g ^ ((p - 1) / r) % p = 1 := by
      have h' := congr_arg ZMod.val h1; rw [ZMod.val_natCast, ZMod.val_one] at h'; exact h'
    exact hrpow hmod
  have hu_ord : orderOf u = p - 1 :=
    orderOf_eq_of_checkGen (Nat.sub_pos_of_lt hp_prime.one_lt) hu_pow hstrip hpf_spec
  have hg_prim : IsPrimitiveRoot (g : ZMod p) (p - 1) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by simpa [u] using congr_arg Units.val hu_pow, fun l hl => ?_⟩
    have hl' : u ^ l = 1 := Units.ext (by simpa [u] using hl)
    exact hu_ord ▸ orderOf_dvd_of_pow_eq_one hl'
  have hmask_sound : ∀ k, (buildPrimMaskAux (p - 1) (fun x y => (x * y) % p) g pf
      (p - 1) 1 1 0).testBit k = true → IsPrimitiveRoot (k : ZMod p) (p - 1) :=
    buildPrimMask_zmod_sound hg_prim hstrip (fun r hr => (hpf_spec r hr).1)
      (p - 1) 1 1 0 (by simp) (by omega) (fun k hk => by simp at hk)
  set vs := unpackChunks p chunks
  simp only [checkCycleList, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcyc
  rcases hcyc with ⟨⟨⟨hlen, hmem⟩, hvis⟩, hadj⟩
  have hmem' : ∀ v ∈ vs, 0 < v ∧ v < p := fun v hv => by
    have := hmem v hv
    simpa [Bool.and_eq_true, decide_eq_true_eq] using this
  have hnodup : vs.Nodup := list_nodup_of_length_and_Ico hlen hmem' hvis
  have hm_eq : Fintype.card (ZMod p) - 1 = p - 1 := by rw [ZMod.card]
  clear hvis
  have hne : vs ≠ [] := by
    intro h; rw [h] at hlen; have := hp_prime.one_lt; simp only [List.length_nil] at hlen; omega
  cases hvs : vs with
  | nil => exact absurd hvs hne
  | cons v0 rest =>
    rw [hvs] at hadj
    have hadj' := checkAdj_sound _ (fun x y => (x * y + a0) % p) v0 vs hne (by rwa [hvs])
    have hinj : Function.Injective (fun i : Fin (p - 1) =>
        Units.mk0 (vs[i.val]'(by omega) : ZMod p)
          (zmod_ne_zero_of_lt (hmem' _ (List.getElem_mem _)).1
            (hmem' _ (List.getElem_mem _)).2)) := by
      intro i j hij
      have hval : (vs[i.val]'(by omega) : ZMod p) = (vs[j.val]'(by omega) : ZMod p) :=
        congr_arg Units.val hij
      have h1 : vs[i.val]'(by omega) < p := (hmem' _ (List.getElem_mem _)).2
      have h2 : vs[j.val]'(by omega) < p := (hmem' _ (List.getElem_mem _)).2
      have hnat : vs[i.val]'(by omega) = vs[j.val]'(by omega) := by
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using
          congr_arg ZMod.val hval
      exact Fin.ext (hnodup.getElem_inj_iff.mp hnat)
    have hbij : Function.Bijective (fun i : Fin (p - 1) =>
        Units.mk0 (vs[i.val]'(by omega) : ZMod p)
          (zmod_ne_zero_of_lt (hmem' _ (List.getElem_mem _)).1
            (hmem' _ (List.getElem_mem _)).2)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hinj, by rw [Fintype.card_fin, Fintype.card_units, ZMod.card]⟩
    let a : Fin (Fintype.card (ZMod p) - 1) ≃ (ZMod p)ˣ :=
      (finCongr hm_eq).trans (Equiv.ofBijective _ hbij)
    refine ⟨a, fun i => ?_⟩
    have ha1 : (a i : ZMod p) = (vs[i.val]'(by omega) : ZMod p) := by simp [a]
    have hmod_lt : (i.val + 1) % (p - 1) < vs.length := by
      rw [hlen]; exact Nat.mod_lt _ (Nat.sub_pos_of_lt hp_prime.one_lt)
    have ha2 : (a ⟨(i.val + 1) % (Fintype.card (ZMod p) - 1),
        Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ : ZMod p) =
        (vs[(i.val + 1) % (p - 1)]'hmod_lt : ZMod p) := by
      simp [a]
    rw [ha1, ha2]
    suffices hpr : IsPrimitiveRoot
        ((vs[i.val]'(by omega) : ZMod p) *
          (vs[(i.val + 1) % (p - 1)]'hmod_lt : ZMod p) + (a0 : ZMod p)) (p - 1) from
      (congrArg (IsPrimitiveRoot _) hm_eq.symm).mp hpr
    by_cases hi : i.val + 1 < p - 1
    · have hmod : (i.val + 1) % (p - 1) = i.val + 1 := Nat.mod_eq_of_lt hi
      simp only [hmod]; have hbit := hadj'.1 i.val (by omega)
      have hpr := hmask_sound _ hbit; push_cast [ZMod.natCast_mod] at hpr; exact hpr
    · have hilast : i.val = p - 2 := by omega
      have hmod : (i.val + 1) % (p - 1) = 0 := by
        rw [hilast, show p - 2 + 1 = p - 1 by omega, Nat.mod_self]
      simp only [hmod]
      have hv0_eq : vs[0]'(by omega) = v0 := by simp [hvs]
      rw [hv0_eq]; have hbit := hadj'.2
      have hlen1 : vs.length - 1 = i.val := by omega
      simp only [hlen1] at hbit; have hpr := hmask_sound _ hbit
      push_cast [ZMod.natCast_mod] at hpr; exact hpr
@[ext]
structure QuadElem (p d : ℕ) where
  u : ZMod p
  v : ZMod p
  deriving DecidableEq
section QuadField
variable {p d : ℕ}
instance : Zero (QuadElem p d) := ⟨⟨0, 0⟩⟩
instance : One (QuadElem p d) := ⟨⟨1, 0⟩⟩
instance : Add (QuadElem p d) := ⟨fun x y => ⟨x.u + y.u, x.v + y.v⟩⟩
instance : Neg (QuadElem p d) := ⟨fun x => ⟨-x.u, -x.v⟩⟩
instance : Sub (QuadElem p d) := ⟨fun x y => ⟨x.u - y.u, x.v - y.v⟩⟩
instance : Mul (QuadElem p d) :=
  ⟨fun x y => ⟨x.u * y.u + (d : ZMod p) * x.v * y.v, x.u * y.v + x.v * y.u⟩⟩
@[simp] lemma QuadElem.zero_u : (0 : QuadElem p d).u = 0 := rfl
@[simp] lemma QuadElem.zero_v : (0 : QuadElem p d).v = 0 := rfl
@[simp] lemma QuadElem.one_u : (1 : QuadElem p d).u = 1 := rfl
@[simp] lemma QuadElem.one_v : (1 : QuadElem p d).v = 0 := rfl
@[simp] lemma QuadElem.add_u (x y : QuadElem p d) : (x + y).u = x.u + y.u := rfl
@[simp] lemma QuadElem.add_v (x y : QuadElem p d) : (x + y).v = x.v + y.v := rfl
@[simp] lemma QuadElem.neg_u (x : QuadElem p d) : (-x).u = -x.u := rfl
@[simp] lemma QuadElem.neg_v (x : QuadElem p d) : (-x).v = -x.v := rfl
@[simp] lemma QuadElem.sub_u (x y : QuadElem p d) : (x - y).u = x.u - y.u := rfl
@[simp] lemma QuadElem.sub_v (x y : QuadElem p d) : (x - y).v = x.v - y.v := rfl
@[simp] lemma QuadElem.mul_u (x y : QuadElem p d) :
    (x * y).u = x.u * y.u + (d : ZMod p) * x.v * y.v := rfl
@[simp] lemma QuadElem.mul_v (x y : QuadElem p d) :
    (x * y).v = x.u * y.v + x.v * y.u := rfl
instance : CommRing (QuadElem p d) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
noncomputable instance [Fact p.Prime] : Inv (QuadElem p d) :=
  ⟨fun x =>
    let n := x.u * x.u - (d : ZMod p) * x.v * x.v
    ⟨x.u * n⁻¹, -x.v * n⁻¹⟩⟩
noncomputable instance [hp : Fact p.Prime] [hd : Fact (∀ x : ZMod p, x ^ 2 ≠ (d : ZMod p))] :
    Field (QuadElem p d) where
  exists_pair_ne := ⟨0, 1, fun h => by
    have : (0 : ZMod p) = 1 := congr_arg QuadElem.u h; exact zero_ne_one this⟩
  mul_inv_cancel x hx := by
    have hn : x.u * x.u - (d : ZMod p) * x.v * x.v ≠ 0 := by
      intro h0
      by_cases hv : x.v = 0
      · have hu : x.u = 0 := by
          simp only [hv, mul_zero, sub_zero] at h0; exact mul_self_eq_zero.mp h0
        exact hx (QuadElem.ext hu hv)
      · have hsq : (x.u * x.v⁻¹) ^ 2 = (d : ZMod p) := by
          have h1 : x.u * x.u = (d : ZMod p) * x.v * x.v := sub_eq_zero.mp h0
          calc (x.u * x.v⁻¹) ^ 2 = (x.u * x.u) * (x.v⁻¹ * x.v⁻¹) := by ring
            _ = ((d : ZMod p) * x.v * x.v) * (x.v⁻¹ * x.v⁻¹) := by rw [h1]
            _ = (d : ZMod p) * ((x.v * x.v⁻¹) * (x.v * x.v⁻¹)) := by ring
            _ = (d : ZMod p) := by rw [mul_inv_cancel₀ hv, mul_one, mul_one]
        exact hd.out (x.u * x.v⁻¹) hsq
    ext
    · change x.u * (x.u * (x.u * x.u - (d : ZMod p) * x.v * x.v)⁻¹) +
          (d : ZMod p) * x.v * (-x.v * (x.u * x.u - (d : ZMod p) * x.v * x.v)⁻¹) = 1
      calc _ = (x.u * x.u - (d : ZMod p) * x.v * x.v) *
            (x.u * x.u - (d : ZMod p) * x.v * x.v)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hn
    · change x.u * (-x.v * (x.u * x.u - (d : ZMod p) * x.v * x.v)⁻¹) +
          x.v * (x.u * (x.u * x.u - (d : ZMod p) * x.v * x.v)⁻¹) = 0
      ring
  inv_zero := by
    change (⟨(0 : ZMod p) * _, -(0 : ZMod p) * _⟩ : QuadElem p d) = 0; ext <;> simp
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl
instance [Fact p.Prime] : Fintype (QuadElem p d) :=
  Fintype.ofEquiv (ZMod p × ZMod p)
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => (x.u, x.v)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
lemma QuadElem.card [Fact p.Prime] : Fintype.card (QuadElem p d) = p * p := by
  rw [Fintype.card_congr (Equiv.mk (fun x : QuadElem p d => (x.u, x.v))
    (fun x => ⟨x.1, x.2⟩) (fun ⟨_, _⟩ => rfl) (fun ⟨_, _⟩ => rfl)),
    Fintype.card_prod, ZMod.card]
end QuadField
private def natToQuad (p d x : ℕ) : QuadElem p d :=
  ⟨((x % p : ℕ) : ZMod p), ((x / p : ℕ) : ZMod p)⟩
private lemma natToQuad_mul {p d : ℕ} (hp : 0 < p) (x y : ℕ) :
    natToQuad p d (quadMulNat p d x y) = natToQuad p d x * natToQuad p d y := by
  simp only [natToQuad, quadMulNat]
  have hlt1 : (x % p * (y % p) + d * (x / p) * (y / p)) % p < p := Nat.mod_lt _ hp; ext
  · simp only [QuadElem.mul_u]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]; push_cast [ZMod.natCast_mod]; ring
  · simp only [QuadElem.mul_v]
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt1, zero_add]
    push_cast [ZMod.natCast_mod]; ring
private lemma natToQuad_pow {p d : ℕ} (hp : 0 < p) (x e : ℕ) :
    natToQuad p d (quadPowNat p d x e) = (natToQuad p d x) ^ e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero =>
      rw [quadPowNat.eq_1, pow_zero]
      by_cases hp1 : p = 1
      · subst hp1; ext <;> apply Subsingleton.elim
      · ext <;> simp [natToQuad, Nat.div_eq_of_lt (by omega : 1 < p)]
    | succ e' =>
      rw [quadPowNat.eq_2]
      have hlt : (e' + 1) / 2 < e' + 1 := Nat.div_lt_self (Nat.succ_pos e') Nat.one_lt_two
      have ih' := ih ((e' + 1) / 2) hlt
      split_ifs with heven
      · rw [natToQuad_mul hp, ih', ← pow_add]
        have h2 : (e' + 1) / 2 + (e' + 1) / 2 = e' + 1 := by
          have : (e' + 1) % 2 = 0 := by simpa using heven
          omega
        rw [h2]
      · rw [natToQuad_mul hp, natToQuad_mul hp, ih', ← pow_add, ← pow_succ]
        have h2 : (e' + 1) / 2 + (e' + 1) / 2 + 1 = e' + 1 := by
          have : (e' + 1) % 2 ≠ 0 := by simpa using heven
          omega
        rw [h2]
private lemma quadMulNat_lt {p d : ℕ} (hp : 1 < p) (x y : ℕ) :
    quadMulNat p d x y < p * p := by
  simp only [quadMulNat]
  have h1 : (x % p * (y % p) + d * (x / p) * (y / p)) % p < p := Nat.mod_lt _ (by omega)
  have h2 : (x % p * (y / p) + x / p * (y % p)) % p < p := Nat.mod_lt _ (by omega)
  nlinarith
private lemma quadPowNat_lt {p d : ℕ} (hp : 1 < p) (x e : ℕ) :
    quadPowNat p d x e < p * p := by
  cases e with
  | zero =>
    rw [quadPowNat.eq_1]
    nlinarith
  | succ e' =>
    rw [quadPowNat.eq_2]
    split_ifs <;> exact quadMulNat_lt hp _ _
private lemma natToQuad_ne_zero {p d v : ℕ} [Fact p.Prime] (hv0 : 0 < v) (hvp : v < p * p) :
    natToQuad p d v ≠ 0 := by
  intro h; have hu : ((v % p : ℕ) : ZMod p) = 0 := congr_arg QuadElem.u h
  have hv : ((v / p : ℕ) : ZMod p) = 0 := congr_arg QuadElem.v h
  have h1 : p ∣ v % p := (ZMod.natCast_eq_zero_iff (v % p) p).mp hu
  have h2 : p ∣ v / p := (ZMod.natCast_eq_zero_iff (v / p) p).mp hv
  have hp : 0 < p := Fact.out (p := p.Prime) |>.pos
  have hmod : v % p = 0 := Nat.eq_zero_of_dvd_of_lt h1 (Nat.mod_lt _ hp)
  have hdiv : v / p = 0 := Nat.eq_zero_of_dvd_of_lt h2 (Nat.div_lt_of_lt_mul hvp)
  have hv_eq : v = p * (v / p) + v % p := (Nat.div_add_mod v p).symm
  rw [hmod, hdiv] at hv_eq; omega
private lemma buildPrimMask_quad_sound {p d : ℕ} [Fact p.Prime]
    [Fact (∀ x : ZMod p, x ^ 2 ≠ (d : ZMod p))]
    {g : ℕ} (hg_ord : IsPrimitiveRoot (natToQuad p d g) (p * p - 1))
    {pf : List ℕ} (hstrip : stripFactors (p * p - 1) pf = 1) (hpf : ∀ r ∈ pf, Nat.Prime r)
    (rem t cur mask : ℕ)
    (hcur : natToQuad p d cur = (natToQuad p d g) ^ (t - 1)) (ht : 1 ≤ t)
    (hmask : ∀ k, mask.testBit k = true →
      IsPrimitiveRoot (natToQuad p d k) (p * p - 1)) :
    ∀ k, (buildPrimMaskAux (p * p - 1) (quadMulNat p d) g pf rem t cur mask).testBit k = true →
      IsPrimitiveRoot (natToQuad p d k) (p * p - 1) := by
  have hp_pos : 0 < p := Fact.out (p := p.Prime) |>.pos
  induction rem generalizing t cur mask with
  | zero => exact hmask
  | succ rem' ih =>
    simp only [buildPrimMaskAux]
    have hcur' : natToQuad p d (quadMulNat p d cur g) = (natToQuad p d g) ^ t := by
      calc natToQuad p d (quadMulNat p d cur g)
          = natToQuad p d cur * natToQuad p d g := natToQuad_mul hp_pos cur g
        _ = (natToQuad p d g) ^ (t - 1) * natToQuad p d g := by rw [hcur]
        _ = (natToQuad p d g) ^ (t - 1 + 1) := (pow_succ (natToQuad p d g) (t - 1)).symm
        _ = (natToQuad p d g) ^ t := by rw [Nat.sub_add_cancel ht]
    apply ih (t + 1) (quadMulNat p d cur g) _ hcur' (by omega); intro k hk
    split_ifs at hk with hall
    · rw [testBit_or_shiftLeft] at hk
      rcases hk with hk | rfl
      · exact hmask k hk
      · rw [hcur']
        exact hg_ord.pow_of_coprime t (coprime_of_all_mod_ne hstrip hpf hall)
    · exact hmask k hk
theorem exists_circ_perm_quad_of (p d a0 g : ℕ) (pf : List ℕ) (chunks : List ℕ)
    (hp_prime : Nat.Prime p) (ha0 : a0 = p - 1)
    (hchk : checkCycleQuad p d a0 g pf chunks = true) :
    ∃ (_hp : Fact p.Prime) (_hd : Fact (∀ x : ZMod p, x ^ 2 ≠ (d : ZMod p))),
      @ExistsCircPerm (QuadElem p d) _ _ (-1 : QuadElem p d) := by
  classical
  simp only [checkCycleQuad, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    bne_iff_ne, ne_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hnsq, hg0⟩, hgp⟩, hgen⟩, hcyc⟩
  have : Fact p.Prime := ⟨hp_prime⟩
  have hd_fact : ∀ x : ZMod p, x ^ 2 ≠ (d : ZMod p) := by
    intro x hx; have hlt : x.val < p := ZMod.val_lt x; have hne := hnsq x.val hlt; apply hne
    have : ((x.val * x.val : ℕ) : ZMod p) = (d : ZMod p) := by simpa [pow_two] using hx
    have hval := congr_arg ZMod.val this
    simpa [ZMod.val_natCast, ZMod.val_mul] using hval
  have : Fact (∀ x : ZMod p, x ^ 2 ≠ (d : ZMod p)) := ⟨hd_fact⟩
  refine ⟨⟨hp_prime⟩, ⟨hd_fact⟩, ?_⟩
  simp only [checkGen, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at hgen
  rcases hgen with ⟨⟨hg_pow, hstrip⟩, hpf_b⟩
  have hg_ne : natToQuad p d g ≠ 0 := natToQuad_ne_zero (by simpa using hg0) (by simpa using hgp)
  let u : (QuadElem p d)ˣ := Units.mk0 (natToQuad p d g) hg_ne
  have hu_pow : u ^ (p * p - 1) = 1 := Units.ext (by
    simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [← natToQuad_pow hp_prime.pos, hg_pow]
    ext <;> simp [natToQuad, Nat.mod_eq_of_lt hp_prime.one_lt, Nat.div_eq_of_lt hp_prime.one_lt])
  have hpf_spec : ∀ r ∈ pf, r.Prime ∧ r ∣ p * p - 1 ∧ u ^ ((p * p - 1) / r) ≠ 1 := by
    intro r hr; obtain ⟨⟨hrp, hrd⟩, hrpow⟩ := hpf_b r hr
    refine ⟨of_decide_eq_true hrp, Nat.dvd_of_mod_eq_zero (by simpa using hrd), fun heq => ?_⟩
    have hval : ((u ^ ((p * p - 1) / r) : (QuadElem p d)ˣ) : QuadElem p d) = 1 := by
      rw [heq, Units.val_one]
    simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0] at hval
    rw [← natToQuad_pow hp_prime.pos] at hval; have hmod_u := congr_arg QuadElem.u hval
    have hmod_v := congr_arg QuadElem.v hval
    simp only [natToQuad, QuadElem.one_u, QuadElem.one_v] at hmod_u hmod_v
    have hlt_q := quadPowNat_lt (d := d) hp_prime.one_lt g ((p * p - 1) / r)
    have h1 : quadPowNat p d g ((p * p - 1) / r) % p = 1 := by
      have := congr_arg ZMod.val hmod_u
      simpa [ZMod.val_natCast, ZMod.val_one, Nat.mod_eq_of_lt hp_prime.one_lt] using this
    have h2 : quadPowNat p d g ((p * p - 1) / r) / p = 0 := by
      have := congr_arg ZMod.val hmod_v
      have hdiv_lt : quadPowNat p d g ((p * p - 1) / r) / p < p := Nat.div_lt_of_lt_mul hlt_q
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt] using this
    have hval_eq : quadPowNat p d g ((p * p - 1) / r) = 1 := by
      have := (Nat.div_add_mod (quadPowNat p d g ((p * p - 1) / r)) p).symm
      rw [h1, h2] at this; omega
    exact hrpow hval_eq
  have hm_pos : 0 < p * p - 1 := by
    have h2 : 2 ≤ p := hp_prime.two_le; have h4 : 4 ≤ p * p := Nat.mul_le_mul h2 h2; omega
  have hu_ord : orderOf u = p * p - 1 :=
    orderOf_eq_of_checkGen hm_pos hu_pow hstrip hpf_spec
  have hg_prim : IsPrimitiveRoot (natToQuad p d g) (p * p - 1) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by simpa [u] using congr_arg Units.val hu_pow, fun l hl => ?_⟩
    have hl' : u ^ l = 1 := Units.ext (by simpa [u] using hl)
    exact hu_ord ▸ orderOf_dvd_of_pow_eq_one hl'
  have hmask_sound : ∀ k, (buildPrimMaskAux (p * p - 1) (quadMulNat p d) g pf
      (p * p - 1) 1 1 0).testBit k = true →
      IsPrimitiveRoot (natToQuad p d k) (p * p - 1) :=
    buildPrimMask_quad_sound hg_prim hstrip (fun r hr => (hpf_spec r hr).1)
      (p * p - 1) 1 1 0 (by
        ext <;> simp [natToQuad, Nat.mod_eq_of_lt hp_prime.one_lt,
          Nat.div_eq_of_lt hp_prime.one_lt])
      (by omega) (fun k hk => by simp at hk)
  set vs := unpackChunks (p * p) chunks
  simp only [checkCycleList, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcyc
  rcases hcyc with ⟨⟨⟨hlen, hmem⟩, hvis⟩, hadj⟩
  have hmem' : ∀ v ∈ vs, 0 < v ∧ v < p * p := fun v hv => by
    have := hmem v hv
    simpa [Bool.and_eq_true, decide_eq_true_eq] using this
  have hnodup : vs.Nodup := list_nodup_of_length_and_Ico hlen hmem' hvis
  have hm_eq : Fintype.card (QuadElem p d) - 1 = p * p - 1 := by rw [QuadElem.card]
  clear hvis
  have hne : vs ≠ [] := by
    intro h; rw [h] at hlen; simp only [List.length_nil] at hlen; omega
  let stepFn : ℕ → ℕ → ℕ := fun x y =>
    let m := quadMulNat p d x y
    (m % p + a0) % p + p * (m / p)
  have hstep_eq : ∀ x y : ℕ, natToQuad p d (stepFn x y) =
      natToQuad p d x * natToQuad p d y + (-1 : QuadElem p d) := by
    intro x y; rw [← natToQuad_mul hp_prime.pos x y]
    set m := quadMulNat p d x y; have hlt1 : (m % p + a0) % p < p := Nat.mod_lt _ hp_prime.pos
    have ha0_cast : (a0 : ZMod p) = -1 := by
      rw [ha0, Nat.cast_sub hp_prime.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
    ext
    · simp only [stepFn, natToQuad, QuadElem.add_u, QuadElem.neg_u, QuadElem.one_u]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]; push_cast [ZMod.natCast_mod]
      rw [ha0_cast]
    · simp only [stepFn, natToQuad, QuadElem.add_v, QuadElem.neg_v, QuadElem.one_v]
      rw [Nat.add_mul_div_left _ _ hp_prime.pos, Nat.div_eq_of_lt hlt1, zero_add, neg_zero,
        add_zero]
  cases hvs : vs with
  | nil => exact absurd hvs hne
  | cons v0 rest =>
    rw [hvs] at hadj; have hadj' := checkAdj_sound _ stepFn v0 vs hne (by rwa [hvs])
    have hinj : Function.Injective (fun i : Fin (p * p - 1) =>
        Units.mk0 (natToQuad p d (vs[i.val]'(by omega)))
          (natToQuad_ne_zero (hmem' _ (List.getElem_mem _)).1
            (hmem' _ (List.getElem_mem _)).2)) := by
      intro i j hij
      have hval : natToQuad p d (vs[i.val]'(by omega)) = natToQuad p d (vs[j.val]'(by omega)) :=
        congr_arg Units.val hij
      have hi_lt : vs[i.val]'(by omega) < p * p := (hmem' _ (List.getElem_mem _)).2
      have hj_lt : vs[j.val]'(by omega) < p * p := (hmem' _ (List.getElem_mem _)).2
      have hu := congr_arg ZMod.val (congr_arg QuadElem.u hval)
      have hv := congr_arg ZMod.val (congr_arg QuadElem.v hval)
      simp only [natToQuad, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hp_prime.pos),
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hi_lt),
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hj_lt)] at hu hv
      have hnat : vs[i.val]'(by omega) = vs[j.val]'(by omega) := by
        rw [← Nat.div_add_mod (vs[i.val]'(by omega)) p,
          ← Nat.div_add_mod (vs[j.val]'(by omega)) p, hu, hv]
      exact Fin.ext (hnodup.getElem_inj_iff.mp hnat)
    have hbij : Function.Bijective (fun i : Fin (p * p - 1) =>
        Units.mk0 (natToQuad p d (vs[i.val]'(by omega)))
          (natToQuad_ne_zero (hmem' _ (List.getElem_mem _)).1
            (hmem' _ (List.getElem_mem _)).2)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hinj, by rw [Fintype.card_fin, Fintype.card_units, QuadElem.card]⟩
    let a : Fin (Fintype.card (QuadElem p d) - 1) ≃ (QuadElem p d)ˣ :=
      (finCongr hm_eq).trans (Equiv.ofBijective _ hbij)
    refine ⟨a, fun i => ?_⟩
    have ha1 : (a i : QuadElem p d) = natToQuad p d (vs[i.val]'(by omega)) := by simp [a]
    have hmod_lt : (i.val + 1) % (p * p - 1) < vs.length := by
      rw [hlen]; exact Nat.mod_lt _ hm_pos
    have ha2 : (a ⟨(i.val + 1) % (Fintype.card (QuadElem p d) - 1),
        Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)⟩ : QuadElem p d) =
        natToQuad p d (vs[(i.val + 1) % (p * p - 1)]'hmod_lt) := by
      simp [a, hm_eq]
    rw [ha1, ha2, ← hstep_eq]
    suffices hpr : IsPrimitiveRoot
        (natToQuad p d (stepFn (vs[i.val]'(by omega)) (vs[(i.val + 1) % (p * p - 1)]'hmod_lt)))
        (p * p - 1) from
      (congrArg (IsPrimitiveRoot _) hm_eq.symm).mp hpr
    by_cases hi : i.val + 1 < p * p - 1
    · have hmod : (i.val + 1) % (p * p - 1) = i.val + 1 := Nat.mod_eq_of_lt hi
      simp only [hmod]; exact hmask_sound _ (hadj'.1 i.val (by omega))
    · have hilast : i.val = p * p - 2 := by omega
      have hmod : (i.val + 1) % (p * p - 1) = 0 := by
        rw [hilast, show p * p - 2 + 1 = p * p - 1 by omega, Nat.mod_self]
      simp only [hmod]
      have hv0_eq : vs[0]'(by omega) = v0 := by simp [hvs]
      rw [hv0_eq]; have hbit := hadj'.2
      have hlen1 : vs.length - 1 = i.val := by omega
      simp only [hlen1] at hbit; exact hmask_sound _ hbit
end Soundness
section E44Cycles
private def chunks_13_minus : List ℕ :=
    [7977479437566]
private theorem chk_zmod_13_minus :
    checkCycleZMod 13 12 2 [2, 3] chunks_13_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_13_minus :
    ∃ _hp : Fact (Nat.Prime 13),
      @ExistsCircPerm (ZMod 13) _ _ (12 : ZMod 13) :=
  exists_circ_perm_zmod_of 13 12 2 [2, 3]
    chunks_13_minus (by norm_num) chk_zmod_13_minus
private def chunks_29_minus : List ℕ :=
    [37094462221393060808804045936993328, 189666]
private theorem chk_zmod_29_minus :
    checkCycleZMod 29 28 2 [2, 7] chunks_29_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_29_minus :
    ∃ _hp : Fact (Nat.Prime 29),
      @ExistsCircPerm (ZMod 29) _ _ (28 : ZMod 29) :=
  exists_circ_perm_zmod_of 29 28 2 [2, 7]
    chunks_29_minus (by norm_num) chk_zmod_29_minus
private def chunks_37_minus : List ℕ :=
    [15081083465113326160216273606675840967, 1981735847381493427]
private theorem chk_zmod_37_minus :
    checkCycleZMod 37 36 2 [2, 3] chunks_37_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_37_minus :
    ∃ _hp : Fact (Nat.Prime 37),
      @ExistsCircPerm (ZMod 37) _ _ (36 : ZMod 37) :=
  exists_circ_perm_zmod_of 37 36 2 [2, 3]
    chunks_37_minus (by norm_num) chk_zmod_37_minus
private def chunks_41_minus : List ℕ :=
    [435395529583517465156496160673839867891, 30195589581074961093175529]
private theorem chk_zmod_41_minus :
    checkCycleZMod 41 40 6 [2, 5] chunks_41_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_41_minus :
    ∃ _hp : Fact (Nat.Prime 41),
      @ExistsCircPerm (ZMod 41) _ _ (40 : ZMod 41) :=
  exists_circ_perm_zmod_of 41 40 6 [2, 5]
    chunks_41_minus (by norm_num) chk_zmod_41_minus
private def chunks_61_minus : List ℕ :=
    [4755580699318991604782228236163554021329774, 1642876920321694434487984406399056677494428,
     2287497540389664699008]
private theorem chk_zmod_61_minus :
    checkCycleZMod 61 60 2 [2, 3, 5] chunks_61_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_61_minus :
    ∃ _hp : Fact (Nat.Prime 61),
      @ExistsCircPerm (ZMod 61) _ _ (60 : ZMod 61) :=
  exists_circ_perm_zmod_of 61 60 2 [2, 3, 5]
    chunks_61_minus (by norm_num) chk_zmod_61_minus
private def chunks_181_minus : List ℕ :=
    [414535853181983221167612369425696149252546405741295415,
     105136019232473583250204264593932445592814985547645390,
     1322056444351808498476065211443945612393261855764062429,
     354625956035981770675733541492687896718724416364218801,
     901215066189917647862661302746362240251658035356926632,
     804143755387686832839894025144266225576202432111908002,
     1255633933089241214684314447347216746549299500178061184, 975498605585585003414151717]
private theorem chk_zmod_181_minus :
    checkCycleZMod 181 180 2 [2, 3, 5] chunks_181_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_181_minus :
    ∃ _hp : Fact (Nat.Prime 181),
      @ExistsCircPerm (ZMod 181) _ _ (180 : ZMod 181) :=
  exists_circ_perm_zmod_of 181 180 2 [2, 3, 5]
    chunks_181_minus (by norm_num) chk_zmod_181_minus
private def chunks_241_minus : List ℕ :=
    [1451214715417196000464962775909131536870530373901545478076,
     1409979762053359110592672956696934032976278693204693864996,
     194219449623313805912095091182921204758749416457455439378,
     1000520293386275341043200757936097455668765722384693291986,
     14893569696092822190534940989441214917104549484613654110,
     748883601608302628756782204779540985102561341429334925425,
     246222074225326695552266153846222886916818237446182398809,
     1044026629925035211585153535214032788767706855639376418973,
     952662243470945289985971977072270118002976148913648454206,
     295634501098701102161750261724458405957910890060493249681]
private theorem chk_zmod_241_minus :
    checkCycleZMod 241 240 7 [2, 3, 5] chunks_241_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_241_minus :
    ∃ _hp : Fact (Nat.Prime 241),
      @ExistsCircPerm (ZMod 241) _ _ (240 : ZMod 241) :=
  exists_circ_perm_zmod_of 241 240 7 [2, 3, 5]
    chunks_241_minus (by norm_num) chk_zmod_241_minus
private def chunks_421_minus : List ℕ :=
    [462281763948259541918416722556433202800582759562094735396070724,
     592268019766414428458277706451612459449702761460000644700883723,
     534355297106385024304351572925707229492346192863083977322349873,
     430313087077745698182339248516331578667103120143631308806063113,
     950562150419911007104160246914668275927984766425632558314320241,
     146088745720931403661643913625661573032059942811123572089485720,
     878890807495125099249279824972885592829258943904025906529518541,
     570989748770243052899245741431360415864542549039968149756731609,
     351378421180242652785053110348624144065615445600734236763796623,
     260069070845386393009506163704913448177377791346197944011747625,
     450746804615649013792492667202847512028405136740639626042200766,
     108379933505138923484539884475657478847387310455982544712412165,
     221995433301511856936879419504765706874673833955587861310990514,
     339421977021006362433201624840679430282873776563997391679451778,
     799123730686992495039685949400759716996666533787560110193904263,
     918117231731208894061238471328055201287081938363451097671257494,
     625962715521165094554468276747916170253320695042680033327985183,
     30909416392067608592409469454415]
private theorem chk_zmod_421_minus :
    checkCycleZMod 421 420 2 [2, 3, 5, 7] chunks_421_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_421_minus :
    ∃ _hp : Fact (Nat.Prime 421),
      @ExistsCircPerm (ZMod 421) _ _ (420 : ZMod 421) :=
  exists_circ_perm_zmod_of 421 420 2 [2, 3, 5, 7]
    chunks_421_minus (by norm_num) chk_zmod_421_minus
private def chunks_661_minus : List ℕ :=
    [10716051976678046009386734970571611277074601752837849526516449125205,
     3321632324351620954552411213077514794252026502837567446512514759628,
     8611758857555478137336125974213171273040150606087213483359301792184,
     39529841827317780156538247378914872860295724163715111068506153136399,
     15554372659692432308228798736715009278433200746963137509836421816551,
     41490098378618670655213252407108607021670210244196866363541019048288,
     5605942729604067798867678945758568374429736356773889682604240892710,
     570490048890686042774347133657040643293253189899166676033994724758,
     1009773895150692215204873618125383226682954501514990942798765405984,
     33477621761238366426927582508086164027504268986138953581760220471286,
     26111885094801916134098970896359291105232850520719309188230914571932,
     24002001544768124391162927353405018943466653664341539331775083769022,
     9709672275362224150200168381279549222527829626004834382269207480525,
     18547906169228195064170862528529194847725789419298895538007821024994,
     1842735475998043315446535950686818020040017925391756213986377099848,
     30831844879026894616362079252480220590060269622079304495531442966671,
     42355811938433102536711002817520830667103698052674482515308382041582,
     23863305630321930453154706676612600813837176130482513487586699646782,
     4185419974996944499806564731518545137447970023745524293126357999882,
     12929781169732208528094843689529482623851325602525766930499663998785,
     37617051254485115009059906764787763995691733028735855364691822523691,
     9147979103381902442107882021799099162865888821845876758298693801035,
     10556855408182729314078353019291137937240737586092155268128601444916,
     10275257957088454651934109746183545331577652894467283007095405342124,
     36177956096118083747306632835776135590222413978329363599440832806139,
     21082654111201824556595861444168965554296134889442251913511942684326,
     47675869297097414724576132693283321418407010624010428435742322494538,
     635723140809219852539115878346325]
private theorem chk_zmod_661_minus :
    checkCycleZMod 661 660 2 [2, 3, 5, 11] chunks_661_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_661_minus :
    ∃ _hp : Fact (Nat.Prime 661),
      @ExistsCircPerm (ZMod 661) _ _ (660 : ZMod 661) :=
  exists_circ_perm_zmod_of 661 660 2 [2, 3, 5, 11]
    chunks_661_minus (by norm_num) chk_zmod_661_minus
private def chunks_4621_minus : List ℕ :=
    [891546242219516073869759211334149351313014584743390344472190159381202523050191823287737,
     1051682337358714914129944154004446695412240809751635881721543612023927075635143150439109,
     1516915486389708044253036513921905736574386158904588077839124389156836805697144977484897,
     5134498710706238022642613200937415431685589168154554511559423113249964300864532363035289,
     3360160879644859102065942728323940915454481143639116149133929101727667027988040493869467,
     4457159340145294757866596643258996061205754822378637651263934065858472709236867311179695,
     7006058259215310488877178735423241328201954571046588433604908270990214658556930706564015,
     603300249759811847133078958169920616759988661080377693784819336364174941238433835731155,
     6028286809553097497403982905402497358983868441998898367037968147083195609698150187041604,
     1902376051443683483022775701339567160448661223602209733524097715950827207183881662212702,
     963111686890500207095871349373462208987911631172159188301660480730113318976460350464278,
     4792640117433980509459816623069200287973099237124324032265557197837618436879303131357656,
     6797034699828585876120965881107112098151628668360034966666645891472863642928552431408538,
     1801174602446731154288781576660511658196204346607701882239816317942641391650113315786244,
     7604683923662776979627083884581666139560962234010198162230464480711008765167267345848981,
     6100134018524887834306905162053530822059333057386352126352904782648381235551895643286706,
     750997374550700355920331229265803357649569771740034347639358461930903392825485119767776,
     2531660213727459517263234377203110219764843018878092853405183873304223580563600539133584,
     1836420853333585830736120756449020180634184365088101314930419889771782218095382634657382,
     2711092673127942804080600621517797614734760105898287332418889895705588333246112469315597,
     2931356297407206991864587289100258254365850056413503949200183424735656747477430571501419,
     3938909048273592166539633458864485597266846382060649976554824538345874003527045699821159,
     6351417142811139635795401146337455770002335064926832585511970982790513231799241689998003,
     933723104158069467595879548611876617312152357164605582873529291117738557603207361225059,
     3514461652692807077198781663360121746263045524949741518032486183331673937313682300320403,
     6969092591499072360753153447488263705042746379466783977996785961966110476441236022065678,
     7205689917543702856390670861872538115050465282778374226153551594817833813245710905543159,
     3187746497328530961372942366158266823864174064274233163522400267344545138962854733661367,
     3714891668321825992516279754577635367014016929380239311275694436931480379749908626578985,
     8057260286466078222552489742416312291342813206496244685557707104173387778838394909126036,
     5746531521443455039059992374673251744628057388767903633860937506605358678466998573244733,
     979494760330067241532481578776572144437681113352632261949063244381496236685843733361144,
     6673798688404127328923923978217102667638040905433302733837165635962624069373117942966130,
     3411396994252714916269737138742129842583673466153049440757447807384550562950896982610987,
     6005180844351857887106193767335032442865386842633338725095398284490826822895198068543889,
     8125700616247656274510075056013614696141185136021221424887061989177914362706181352323475,
     2941214036127732146257156088284217616589400596800542851238705239815753350613222628149098,
     2998771639896499413470576444358296697932635446729356591174221431537797987297141434684623,
     790111190766200803436515704081952085458733559787247381661724476266412878496011311875169,
     5162862351910617161658299680538492476549962208534135050356630959892855738620254801143292,
     3507197643217422631321276098109011393121730915186231047267207264842886460769241657348819,
     6435364094127127083608790791790235419004131151743914134910935531662584794017380247444766,
     8573401738479166550803188751267164844680205800283202920764486863789815235583702528537640,
     6545273859664063952495794198630642242095387672002760742923591802885535981899674058229370,
     3708209809979683033111989795951412296819280079111161856445890386681971875517237739740979,
     5216104159928961703574064178235015680704762567263095267382905481209243560037171109378849,
     5068550853127089455734815604206426334862060143942333100486710164789509887140016330369961,
     2173851592405487235821648141059110585992030468404762527321005803494209016645580721401822,
     1809973159300685222497532686054414622835501460985430362214370459104835931510788740246441,
     2017528304076224657176352168052334569697918324561538657946274620891637733464044796248743,
     843371736873292487517770741440734211909288518354227863825384772002315075246261015109218,
     2504157381023376136103219132326299850962566626727061861106861549919292247628073455670166,
     4870123744192223843443147535249947020257837412758726379701398947757097365381463018950817,
     2913797796905522322804460858533715323100854873468369460980996895577388850730664610335582,
     2838708364419151339234271875520669542986987037792279796626578317749543168565344931278418,
     426497236775823799450020524511181359519960596506136784177572323901874693903283998120305,
     7727183118235415360087339880278286457854025026585820385474738730833928129003066094268826,
     2362043513151281647825518403661493400403383898141564741454168413384304712183534674799052,
     6933684322610031979916071262327314159736498995693015926543992714987398297706989337076919,
     2740461928913350987004156859509241387451733968311480780320318964315715145590367047707824,
     7657044617302543161133513146989823210661532900146586814516085489079697441308002127466394,
     7284181157756981369690232254547040958002206196404927504463250079607900225045417856379043,
     2527401509206454834273920618728829360192404601181722063341315275305783363308176001667219,
     8485779538325033462356867927894622097025119446830447655869414756458591728486876701704863,
     7834781591724975864618073058034224842648298137934616015590733438332103249035833834611394,
     7819173113714686417816131647885408688862999123156493740578104179300544582902155366220667,
     5605604552989478499232213602490390059206866169487725941671952873493170798024855404198984,
     4821915081212615917222921715725378642045723554181876040984915524508681168130455659772345,
     3316757281215386184735379198004021214798863524097244868152551185095559417816661157540608,
     5963944034308428532054081854476331769725554693500037756343234672130432138416640378659743,
     7696857794590523254171425682914106796486406280131598037835767328261661546582450521660065,
     6418138597605237354326712978952826143494363562295652998145479866552479569520613806268259,
     4859660120117897234537153301596837503673720074712975529422337965485943152571405572538316,
     3017420802315111950305279457780216497416267753258504797686001916638834042532619634047656,
     3929571224785195002222554148293830315579141276183031303778010963206541402793099042463632,
     394237616500543410593793371722722413817021261719955752727727640523566058426887378692328,
     3425845889673255911301843135558662876882082812170906891569399117375459680152938405011341,
     1605070025661067784604360236625775971962461568438842283626106591889848230943291879047816,
     7892874601664920692548781422836345807641975494188000025282307413003344588409686314307446,
     477279264692655667049713178609104078210751720358650740856500466045666688810521808294043,
     5771292429513787521160638295714490359807904405454544416807132151620912811869013757747859,
     4098234493190396473881104021965269356759664417998908469431188675895893502427230368775351,
     4775629673980046213756949216297448832924095965526000790225876281884656607698845997755120,
     6659755414319872909701029211425026345564377346237932288097012873006438375525863744157839,
     5113592394893752869640143289691898040019148589809044175865895868642099652977531113542107,
     5908232928884513572767633866598915465356348825825171300363514231276503337932125281823332,
     8722543805258108613681230213067641255517899558002620482347265135973262527364087853518795,
     7867581278758714824243722866141913952320761494748619576093638818050403114431351592881075,
     1861155980564477166706909000945874288865843669671627572195902805027634713107605745402091,
     6480853531248007616452174926853805593876051315132160713426341349616034909715527070687714,
     8901659388821604481612302120123930658764693723505768099556748317433832219986575575485844,
     1203135148373746255503162975842515881704768825367259055549663712113664541175155882702948,
     1177527312117481806306424690961489416750075506056722374218110625845304843383063450360233,
     3132531052689296451813924021219321886984265098109720670253271954650003892857168072894178,
     8360823204795109677516407929547423677085064958208083828643092583580682145350739266705285,
     4232007429781496018746735962609571120735219454647561085904079479345850225662679088724327,
     767229634244111319273205882614737904377193419294944011037536749136132331033778581194349,
     2578948094474863558666652196579371800868974368964624759170527992011720265080644025146856,
     7861192013189436983919162717800417609854436481042204637260639891418761500344225237202073,
     4613676146926364632573526849952912019834749683437912340138251788100529914632001527696973,
     5612192173214582615878181234751509692110031752190871127625926673930130360166682351047992,
     549863293025138847341466127059476452147747472697899746912755040827911434361799431960254,
     6725116724678577501942181980655101230588096335567563023770472756350078692438674418577630,
     1054084357293514460248122831149860060780046941292433135298895130576893065973319605380888,
     4956646535208960846135481651587686889518666606869756325741906376221222350367973493745736,
     7320538230458052718086586186928331324039210847296825213006063091624898626622958775470633,
     6692678831758938958426217366054882738183978163231951535993830873767269535302970185482410,
     8967004807121583245299362514170652431037663572996680132501485946353488760078304077715095,
     7023033253467610666137192910713282083994566057186881877522509302780583737980228052600872,
     7638854925419011827021714413240928106373813347502454389879808171355754750675174236804996,
     4215593076504794315738468084887898561991629458856613521754336724313536242460543648545042,
     6849397387733649388801507044373660620073330846205811075782916593628691329145155660679358,
     3760042917941840592459942816451179558636184480992287187242582702821933311060391908209692,
     2290696139940243239294377106609878512866788050425829015518941772975192772932388674895071,
     1727960019520759019763062736748458731754886205570303225546519430938601586547987654848353,
     685917605186722921812022134143597628723581219436685149061771228579900191804302347763188,
     3844135481641800116093634038332355343561094306289857856290474897331660127895695801449771,
     7332730448392652207307938471411110611556666306612707378265133632470549655030139032719705,
     7346366531863196690979070872879311643735618810415416847406245328611374284347398629074336,
     1896357216520413659323734704390057183286626706932821794841393047705496150010247900697899,
     6983482257629587651631161057834509800563592265234911863301684573991590130774079107758638,
     1216882772696579872380774923803927299318415388364208944481016978250405920883916689723662,
     2429085854648185065399014633596602010461523816931890915668790570411562002333063219492573,
     2771217375760523543043082854149652749867368066448412173676847926980592305205079430947681,
     235921242650474328928197486055825358789792463204429855319671481258374249271760830229831,
     8560606491357008888263981976821185453279443019601370511613068446981210930582104813766124,
     2208115027507711680834790829266724365446001965958931521172714837515363506838178942056013,
     4598243255529333899311271779277100112963788445935269435916093480409438084680898934488501,
     8230618477094684321304730977016654111437357192549343452043608169597326120749239214914528,
     6884241024004593629466276193467237866697188834460018237335620293577567335252468691454106,
     4252568289150821731778501727720388421622848631471414377755247909197618682378042101549335,
     7612068592657762537515028025927874520500106773507202012045018595080347259141453570701720,
     7540208521497937446125197321580241786991887302147779714502580876124338554993209390773212,
     1622607036036649123454360222266486432339127032018444327275440308952581843319145152921174,
     7851422802913576768057194515350092696938511505858148365519739821646957035215269990902467,
     6948674680607986883941327634391943237891888754125108826456083429520552017787910904637801,
     3062577138963533771703191504894296255506763460872615752928221496860017032892265921021893,
     3975372414382764396130483945977863670149820647799964297275478540432390779798724167452133,
     5231862640791293813475180610463313047780491908552892479810127499145449288833199450419657,
     6666034480299198260966405680174682793221858567813435236517993655009910516124410616830037,
     188436476940048239564620382474454700420867420439912659188750475886325879514434941388941,
     6502177073683557116438564749437927138254570035187700055709813217135980595799900756348832,
     8509413271978153977914252321841889350323950545130491224135023665990763089872353847713203,
     4651442397560402300632141283627418147961300590005471560974086482251274771012594312479433,
     6586495101180119742094864121309794033099888388605145953389182308601908140808315043368740,
     8126548852935758601566622005534987003377044818972420333689614643359021973144160135892140,
     4217495017802639850796372364408916858644757753141171128394791352117039856428776148744744,
     8171827850318378161952584790664477616940076736672367601027637850715084861950404324005373,
     1626501220646475983767285122474032017905294056255733525094552069654845319065453926297863,
     1714760575838192209430674238907842516771121353265428975175211830396488292975012473480068,
     5642410667198105983705855348530493156386982470651554092707749660349862066400278927860427,
     1678191789606362941771839701566921533980843009370456866190749531295769461603345909270596,
     528968180067216202471933449253712626116637614498008208562000484888205548769910210514296,
     8544321130438602888554880598592492937794241869714403246211607157051741379291411252000124,
     3486920217101532577302951568916703661646617040910718600613123566300952401899197105684570,
     2570704565467109153691781899498229783759870519659577784616482545932768146865929442638959,
     6664948319284355539864602073873740905872551465922873874257815546547927030048284493528028,
     6299625894176721268201828678008992920253638049592672168121057660662711135537084524125043,
     1701465931964487733903584795946662162510084334172450548670409568440980838300360560467508,
     6404715066299370927295118634779094489731590170733056705987311064648472338530790232624152,
     4553048378686909654383543280962202671938108496604059844174001150243243848038331677926471,
     4115634126115712414019376991529640780703870314158596438021679108532606235575102553814013,
     4407723103474684550312774513981718552683550931476790411983646802061664486709434918575558,
     1935626561377750811507438621895215831291178058637371831472969956459134160103910936840986,
     5303824819367658825370485095802488085281270695623347012466568150308756957744165306515368,
     1573332557768218516276538705050616286906807279670169030430828914376818533224691722480476,
     645985576329157934922410151840002046317558159233240889358242003824216734328589416057530,
     2676717606339439170694387444342973904455656601282244466900713090426397838289662426837010,
     8981404639345705709888977693931698806037437422129172877364949238304768501783404645867196,
     5441139806415988835609742342153003776602161017912741047569263722925943023002939091992417,
     3701442469370416596465708809323784990334975935452471622599716240566516597009017823882183,
     1385189321032190580804246151557386739897412048259940109571494225031542810411888019778157,
     5475073854075827731313388810452327481922919216938945861246575038072041632087935466525340,
     6654988364216045796299121790091285823094310898328533647960130378517329047611528590569896,
     7619959719276579605225014600267517481949594117193691108309204231050294164705137435330265,
     8275272000641296041742908122530118117718429751953898986102092170395750261701207584420266,
     3193045190162452135731763031517719382104674201569116757656598367581134909011462233138032,
     53402570704059086915946204911849054360950118333292293332442460672661778623986842219970,
     2460114529218833474323898861517448231844434189748547891073701011243418656871607889425860,
     7475477771508096755223875495283978622627866226927746136546151317885140317783119300713612,
     7610260179028624926579685377002514266739969802341586224337642016724726429683404203524118,
     1329044755444720470665502862005966477975298232828647947869385745624197464741589900062852,
     3630190810207221433011768951437728731323663379070620206396432084775842258784158559840908,
     5087174309135593297994468748849075052049419113453044588415590339148718620241439134942046,
     7528702253879809286184920392513886125279824105448669763728481934789450485744486501593063,
     6399196896648231574897737589790997981365293461749534037908871062453426940944620789854972,
     4179735035105859377994446340433800516257578135628390333657573079310823100527671147085635,
     8345731158903180193725087141271276263308795210140718052557360423871643429658183865739277,
     2792091066931113296009396097008218520073860872477679302647568749034720762488706586302042,
     2564964446968044499378403046792245694393456777785616559506556394968689487668037673200156,
     8710150406667156014259189090694584435316865621222516448467917459440094851692963844224299,
     1829918126643702412527508138158543557187447608993552127115373303993622617130231571697282,
     66897947769472993750858792138776031051137879]
private theorem chk_zmod_4621_minus :
    checkCycleZMod 4621 4620 2 [2, 3, 5, 7, 11] chunks_4621_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_4621_minus :
    ∃ _hp : Fact (Nat.Prime 4621),
      @ExistsCircPerm (ZMod 4621) _ _ (4620 : ZMod 4621) :=
  exists_circ_perm_zmod_of 4621 4620 2 [2, 3, 5, 7, 11]
    chunks_4621_minus (by norm_num) chk_zmod_4621_minus
private def chunks_11_minus : List ℕ :=
    [17118557435]
private theorem chk_zmod_11_minus :
    checkCycleZMod 11 10 2 [2, 5] chunks_11_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_11_minus :
    ∃ _hp : Fact (Nat.Prime 11),
      @ExistsCircPerm (ZMod 11) _ _ (10 : ZMod 11) :=
  exists_circ_perm_zmod_of 11 10 2 [2, 5]
    chunks_11_minus (by norm_num) chk_zmod_11_minus
private def chunks_11_plus : List ℕ :=
    [6205156345]
private theorem chk_zmod_11_plus :
    checkCycleZMod 11 1 2 [2, 5] chunks_11_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_11_plus :
    ∃ _hp : Fact (Nat.Prime 11),
      @ExistsCircPerm (ZMod 11) _ _ (1 : ZMod 11) :=
  exists_circ_perm_zmod_of 11 1 2 [2, 5]
    chunks_11_plus (by norm_num) chk_zmod_11_plus
private def chunks_19_minus : List ℕ :=
    [13535574224326610849505]
private theorem chk_zmod_19_minus :
    checkCycleZMod 19 18 2 [2, 3] chunks_19_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_19_minus :
    ∃ _hp : Fact (Nat.Prime 19),
      @ExistsCircPerm (ZMod 19) _ _ (18 : ZMod 19) :=
  exists_circ_perm_zmod_of 19 18 2 [2, 3]
    chunks_19_minus (by norm_num) chk_zmod_19_minus
private def chunks_19_plus : List ℕ :=
    [9090166561301148999435]
private theorem chk_zmod_19_plus :
    checkCycleZMod 19 1 2 [2, 3] chunks_19_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_19_plus :
    ∃ _hp : Fact (Nat.Prime 19),
      @ExistsCircPerm (ZMod 19) _ _ (1 : ZMod 19) :=
  exists_circ_perm_zmod_of 19 1 2 [2, 3]
    chunks_19_plus (by norm_num) chk_zmod_19_plus
private def chunks_23_minus : List ℕ :=
    [75007356880499498725276089237]
private theorem chk_zmod_23_minus :
    checkCycleZMod 23 22 5 [2, 11] chunks_23_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_23_minus :
    ∃ _hp : Fact (Nat.Prime 23),
      @ExistsCircPerm (ZMod 23) _ _ (22 : ZMod 23) :=
  exists_circ_perm_zmod_of 23 22 5 [2, 11]
    chunks_23_minus (by norm_num) chk_zmod_23_minus
private def chunks_23_plus : List ℕ :=
    [709322604995623366377503569025]
private theorem chk_zmod_23_plus :
    checkCycleZMod 23 1 5 [2, 11] chunks_23_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_23_plus :
    ∃ _hp : Fact (Nat.Prime 23),
      @ExistsCircPerm (ZMod 23) _ _ (1 : ZMod 23) :=
  exists_circ_perm_zmod_of 23 1 5 [2, 11]
    chunks_23_plus (by norm_num) chk_zmod_23_plus
private def chunks_31_minus : List ℕ :=
    [367100637414526670235030327309457687, 182072888]
private theorem chk_zmod_31_minus :
    checkCycleZMod 31 30 3 [2, 3, 5] chunks_31_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_31_minus :
    ∃ _hp : Fact (Nat.Prime 31),
      @ExistsCircPerm (ZMod 31) _ _ (30 : ZMod 31) :=
  exists_circ_perm_zmod_of 31 30 3 [2, 3, 5]
    chunks_31_minus (by norm_num) chk_zmod_31_minus
private def chunks_31_plus : List ℕ :=
    [468871984756293444530606606370834757, 227072348]
private theorem chk_zmod_31_plus :
    checkCycleZMod 31 1 3 [2, 3, 5] chunks_31_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_31_plus :
    ∃ _hp : Fact (Nat.Prime 31),
      @ExistsCircPerm (ZMod 31) _ _ (1 : ZMod 31) :=
  exists_circ_perm_zmod_of 31 1 3 [2, 3, 5]
    chunks_31_plus (by norm_num) chk_zmod_31_plus
private def chunks_43_minus : List ℕ :=
    [273073545917446380769773714925988649518, 227241503645243163861574288999]
private theorem chk_zmod_43_minus :
    checkCycleZMod 43 42 3 [2, 3, 7] chunks_43_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_43_minus :
    ∃ _hp : Fact (Nat.Prime 43),
      @ExistsCircPerm (ZMod 43) _ _ (42 : ZMod 43) :=
  exists_circ_perm_zmod_of 43 42 3 [2, 3, 7]
    chunks_43_minus (by norm_num) chk_zmod_43_minus
private def chunks_43_plus : List ℕ :=
    [521640158026590763331974446998793378682, 41693406397944366593473365167]
private theorem chk_zmod_43_plus :
    checkCycleZMod 43 1 3 [2, 3, 7] chunks_43_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_43_plus :
    ∃ _hp : Fact (Nat.Prime 43),
      @ExistsCircPerm (ZMod 43) _ _ (1 : ZMod 43) :=
  exists_circ_perm_zmod_of 43 1 3 [2, 3, 7]
    chunks_43_plus (by norm_num) chk_zmod_43_plus
private def chunks_67_minus : List ℕ :=
    [25443630486442663919187322032812204859945493, 29003769324966680831838126787692310264093795,
     157993201108901440839651650397679]
private theorem chk_zmod_67_minus :
    checkCycleZMod 67 66 2 [2, 3, 11] chunks_67_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_67_minus :
    ∃ _hp : Fact (Nat.Prime 67),
      @ExistsCircPerm (ZMod 67) _ _ (66 : ZMod 67) :=
  exists_circ_perm_zmod_of 67 66 2 [2, 3, 11]
    chunks_67_minus (by norm_num) chk_zmod_67_minus
private def chunks_67_plus : List ℕ :=
    [62938351203796646753653934807570099005977922, 46758574982142266394286689206647231795999156,
     444937316310864948673912827614515]
private theorem chk_zmod_67_plus :
    checkCycleZMod 67 1 2 [2, 3, 11] chunks_67_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_67_plus :
    ∃ _hp : Fact (Nat.Prime 67),
      @ExistsCircPerm (ZMod 67) _ _ (1 : ZMod 67) :=
  exists_circ_perm_zmod_of 67 1 2 [2, 3, 11]
    chunks_67_plus (by norm_num) chk_zmod_67_plus
private def chunks_71_minus : List ℕ :=
    [82527960601129190132743252571409903471038222, 65133702647193022226376514313060906365881438,
     16773854338715787631587735189504284902125]
private theorem chk_zmod_71_minus :
    checkCycleZMod 71 70 7 [2, 5, 7] chunks_71_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_71_minus :
    ∃ _hp : Fact (Nat.Prime 71),
      @ExistsCircPerm (ZMod 71) _ _ (70 : ZMod 71) :=
  exists_circ_perm_zmod_of 71 70 7 [2, 5, 7]
    chunks_71_minus (by norm_num) chk_zmod_71_minus
private def chunks_71_plus : List ℕ :=
    [182950865463580306460383367040775197899943575, 67298377914211833245732456551337525112900955,
     7543566792744467702262473897908631639165]
private theorem chk_zmod_71_plus :
    checkCycleZMod 71 1 7 [2, 5, 7] chunks_71_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_71_plus :
    ∃ _hp : Fact (Nat.Prime 71),
      @ExistsCircPerm (ZMod 71) _ _ (1 : ZMod 71) :=
  exists_circ_perm_zmod_of 71 1 7 [2, 5, 7]
    chunks_71_plus (by norm_num) chk_zmod_71_plus
private def chunks_79_minus : List ℕ :=
    [1614370884522553232596324762015071138615260682,
     2529807849288028438003183579466761353331690681,
     1234428050557362072628740047281278894599966384, 91432145208]
private theorem chk_zmod_79_minus :
    checkCycleZMod 79 78 3 [2, 3, 13] chunks_79_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_79_minus :
    ∃ _hp : Fact (Nat.Prime 79),
      @ExistsCircPerm (ZMod 79) _ _ (78 : ZMod 79) :=
  exists_circ_perm_zmod_of 79 78 3 [2, 3, 13]
    chunks_79_minus (by norm_num) chk_zmod_79_minus
private def chunks_79_plus : List ℕ :=
    [2799736895131573693421723352456675867771183859,
     3322587537557541677765377230005270531040417290,
     458492307703667103878841214822633941069806031, 229584033891]
private theorem chk_zmod_79_plus :
    checkCycleZMod 79 1 3 [2, 3, 13] chunks_79_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_79_plus :
    ∃ _hp : Fact (Nat.Prime 79),
      @ExistsCircPerm (ZMod 79) _ _ (1 : ZMod 79) :=
  exists_circ_perm_zmod_of 79 1 3 [2, 3, 13]
    chunks_79_plus (by norm_num) chk_zmod_79_plus
private def chunks_103_minus : List ℕ :=
    [136775851125723392303597502810518726886091472505,
     1475816321747864541941308095160666025270309216516,
     1681509452515329582805485760276673622725657862007,
     1137731786683911529080315953508277863807561288472, 854210245577]
private theorem chk_zmod_103_minus :
    checkCycleZMod 103 102 5 [2, 3, 17] chunks_103_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_103_minus :
    ∃ _hp : Fact (Nat.Prime 103),
      @ExistsCircPerm (ZMod 103) _ _ (102 : ZMod 103) :=
  exists_circ_perm_zmod_of 103 102 5 [2, 3, 17]
    chunks_103_minus (by norm_num) chk_zmod_103_minus
private def chunks_103_plus : List ℕ :=
    [1782846929326730778288458527683273513695373603246,
     1445068070050135710346957259336426652906768831231,
     785318259479000912142121845287334485163808971816,
     88015493977646097612462264969153650463318869469, 998899371873]
private theorem chk_zmod_103_plus :
    checkCycleZMod 103 1 5 [2, 3, 17] chunks_103_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_103_plus :
    ∃ _hp : Fact (Nat.Prime 103),
      @ExistsCircPerm (ZMod 103) _ _ (1 : ZMod 103) :=
  exists_circ_perm_zmod_of 103 1 5 [2, 3, 17]
    chunks_103_plus (by norm_num) chk_zmod_103_plus
private def chunks_127_minus : List ℕ :=
    [146832601680222047539549984764227391632033826331490,
     58250751754277024308292318719014375335621273161540,
     223798057068541979226734219165652265990580332756260,
     40230660393552051328844942303771671257093892258475,
     303719407286365550000375964825185188242651464524693, 2667861443097]
private theorem chk_zmod_127_minus :
    checkCycleZMod 127 126 3 [2, 3, 7] chunks_127_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_127_minus :
    ∃ _hp : Fact (Nat.Prime 127),
      @ExistsCircPerm (ZMod 127) _ _ (126 : ZMod 127) :=
  exists_circ_perm_zmod_of 127 126 3 [2, 3, 7]
    chunks_127_minus (by norm_num) chk_zmod_127_minus
private def chunks_127_plus : List ℕ :=
    [117468051271479794652892334308819217069866362862993,
     150969603852722472340639742095416447651594855940447,
     124460396898798109421856926776964545243790192853263,
     228667502996775192466093774745649803442509921901688,
     225967097376690181632808812994534150063876243123611, 3408285891385]
private theorem chk_zmod_127_plus :
    checkCycleZMod 127 1 3 [2, 3, 7] chunks_127_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_127_plus :
    ∃ _hp : Fact (Nat.Prime 127),
      @ExistsCircPerm (ZMod 127) _ _ (1 : ZMod 127) :=
  exists_circ_perm_zmod_of 127 1 3 [2, 3, 7]
    chunks_127_plus (by norm_num) chk_zmod_127_plus
private def chunks_151_minus : List ℕ :=
    [12044160407672374474940448888907419974979209933165378,
     3827330283791761940671085603635410257040504759087408,
     15416844894040886383540033188645681420955746835292970,
     9462182159397961723314537464884024126989470441763541,
     13036767804888231042058474476112671011337875570722665,
     5836316373683490044900815132609746930605276954684960, 4800307475053]
private theorem chk_zmod_151_minus :
    checkCycleZMod 151 150 6 [2, 3, 5] chunks_151_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_151_minus :
    ∃ _hp : Fact (Nat.Prime 151),
      @ExistsCircPerm (ZMod 151) _ _ (150 : ZMod 151) :=
  exists_circ_perm_zmod_of 151 150 6 [2, 3, 5]
    chunks_151_minus (by norm_num) chk_zmod_151_minus
private def chunks_151_plus : List ℕ :=
    [5821199904564807292623160162407532766871119955065049,
     13243595417599159327082867658232398246425410570087129,
     7330736614400255813584016071920595693217804939342444,
     7048775372339916634990353535629692427892041739686329,
     8412370121218690812972926041508071741957346492323845,
     602328344769788079863987151353661727188761119693288, 8570560102941]
private theorem chk_zmod_151_plus :
    checkCycleZMod 151 1 6 [2, 3, 5] chunks_151_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_151_plus :
    ∃ _hp : Fact (Nat.Prime 151),
      @ExistsCircPerm (ZMod 151) _ _ (1 : ZMod 151) :=
  exists_circ_perm_zmod_of 151 1 6 [2, 3, 5]
    chunks_151_plus (by norm_num) chk_zmod_151_plus
private def chunks_211_minus : List ℕ :=
    [2205633580829934353756219755062438505865051537174020160,
     1410427587009042943814298810002015417885819707551401516,
     14497934491678511382939917407872682771229152769867988270,
     52389053420117044416341343110083922532515702159040618281,
     52613070257726696503319047718887499109072372222134016282,
     44024454521193134357028944463704550020282551766984014810,
     31792255653944992997569895554483344961160496613049248041,
     16207582670967124871997282429004126415665580825314313042,
     572270691363943096056328390424775671464683]
private theorem chk_zmod_211_minus :
    checkCycleZMod 211 210 2 [2, 3, 5, 7] chunks_211_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_211_minus :
    ∃ _hp : Fact (Nat.Prime 211),
      @ExistsCircPerm (ZMod 211) _ _ (210 : ZMod 211) :=
  exists_circ_perm_zmod_of 211 210 2 [2, 3, 5, 7]
    chunks_211_minus (by norm_num) chk_zmod_211_minus
private def chunks_211_plus : List ℕ :=
    [44232345803681882177394104500793509777550924558770223385,
     31969773867440473495690746692934029123010759147385911960,
     6683873443158525408220756699394622071759001251954521892,
     43202096548791230972076601844582849186629498558222444326,
     36877412396110204505849433469703437502385188723376219276,
     56242372756999225862253353519609197666048760963855682963,
     26006771060048418393514105931868762306899974025349331014,
     577189128829080677601288956002477226393470882792477705,
     509256866233234847812868776334173094501934]
private theorem chk_zmod_211_plus :
    checkCycleZMod 211 1 2 [2, 3, 5, 7] chunks_211_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_211_plus :
    ∃ _hp : Fact (Nat.Prime 211),
      @ExistsCircPerm (ZMod 211) _ _ (1 : ZMod 211) :=
  exists_circ_perm_zmod_of 211 1 2 [2, 3, 5, 7]
    chunks_211_plus (by norm_num) chk_zmod_211_plus
private def chunks_271_minus : List ℕ :=
    [9402125129908203283001495208341768777145443897947020487805,
     24329051817800432615444912403221760562106429862889612255831,
     5507680003694541980418436046469025363680006009082059978286,
     24158671087104866896072554677430528385212186029754938943637,
     16932524457494327880883267696031595185528815247205233215361,
     16820608925022843992106145546159714599674464027822781436247,
     14417651489669046967845850159500959368455589993938371737379,
     19562214155300297732800055124630803420473623148322066353075,
     1384461703187985950935091436634933348224314806733687052108,
     20844019982363397922431867962209004210823172396476971117326,
     20250729033393023279771519117633857201005430177044438980549, 150510705388051]
private theorem chk_zmod_271_minus :
    checkCycleZMod 271 270 6 [2, 3, 5] chunks_271_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_271_minus :
    ∃ _hp : Fact (Nat.Prime 271),
      @ExistsCircPerm (ZMod 271) _ _ (270 : ZMod 271) :=
  exists_circ_perm_zmod_of 271 270 6 [2, 3, 5]
    chunks_271_minus (by norm_num) chk_zmod_271_minus
private def chunks_271_plus : List ℕ :=
    [15745966865496868473428482221230023395828858801699801958534,
     6816794838297924302562904441737859542351299120118862314379,
     19255623037259421902654320604417078488038577960332583568656,
     3950734679032822571659009071873935932279149145181839665904,
     14164640070880817829015416202388079564650739797657150955264,
     9924186508807855606223527595726383938005224538656176488540,
     14654889157019706475412059935765271983231084832114477913664,
     5229759710303264925311758011778825784391936606025206144214,
     1855585212578485706047190480481550756520250335320879653189,
     2726395123151548621184638643675528884017549609449784581974,
     11041176804758358742043763056408506107292096250377752861144, 67564124118203]
private theorem chk_zmod_271_plus :
    checkCycleZMod 271 1 6 [2, 3, 5] chunks_271_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_271_plus :
    ∃ _hp : Fact (Nat.Prime 271),
      @ExistsCircPerm (ZMod 271) _ _ (1 : ZMod 271) :=
  exists_circ_perm_zmod_of 271 1 6 [2, 3, 5]
    chunks_271_plus (by norm_num) chk_zmod_271_plus
private def chunks_331_minus : List ℕ :=
    [519924441488518059511099991624476540803123666160535635481836,
     550517932729097388872363335246678952966517388651415366607474,
     463833239009257837156504865039997919742957192772662449778198,
     1611200577474675285189624548829940499715714280306046206685412,
     724706227243769152136562988001877730930017932213073831668343,
     1282430996754960433816513212382914292320141070912785923251931,
     627170947245516040424473003491322709168479681847979645543605,
     869078228072466907014780311558494557812304552333172821351679,
     1304292882799469771385139668549926887732762331070109996497064,
     1559187343660320799964015200648071876383152571050445928507727,
     1834534063527115100585186806738298479079221107312528106917418,
     799814783774442924430851158218158805748577734681613757641269,
     1806942469577079984429272338085997432365449780014123018444637,
     1885518772907274675130298817287762896024130752]
private theorem chk_zmod_331_minus :
    checkCycleZMod 331 330 3 [2, 3, 5, 11] chunks_331_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_331_minus :
    ∃ _hp : Fact (Nat.Prime 331),
      @ExistsCircPerm (ZMod 331) _ _ (330 : ZMod 331) :=
  exists_circ_perm_zmod_of 331 330 3 [2, 3, 5, 11]
    chunks_331_minus (by norm_num) chk_zmod_331_minus
private def chunks_331_plus : List ℕ :=
    [2164110456104924613060346154765083306092801471296470442541645,
     886534071800669221690468667099141375665079663836937261551094,
     439756975202864567046006740574546340704905242001342848618562,
     945796125046320195725297901013812870205653123917118107902129,
     1847096948158060892833870413044152892160696208296373351351032,
     834948243022590686129813011480001220514819591719976019718461,
     424085515348996947793894569166891155836668546027776932512883,
     714318786990667791934492457485720693794429947443912401214732,
     531948552398395722140627713852236555904045971254118671642617,
     1586418680233936333316497073533638325814125198222294487873731,
     802415784678397687692009563239237111279091410908126961215149,
     1174610115463641550142025757045457975434994391899463724801711,
     920602287974194757205004299810681780911756868279247962213161,
     649630542684304783382115978958895686855046158]
private theorem chk_zmod_331_plus :
    checkCycleZMod 331 1 3 [2, 3, 5, 11] chunks_331_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_331_plus :
    ∃ _hp : Fact (Nat.Prime 331),
      @ExistsCircPerm (ZMod 331) _ _ (1 : ZMod 331) :=
  exists_circ_perm_zmod_of 331 1 3 [2, 3, 5, 11]
    chunks_331_plus (by norm_num) chk_zmod_331_plus
private def chunks_463_minus : List ℕ :=
    [6535370276426604272427959667096334729639840183095269740652238861,
     8659517972148388904658729752158832581059187905391033965480656678,
     2178020377461883167603695008697909335797298714294616123207528538,
     4796147268547305900680510819443553836457095498661238900011263709,
     3494126019160668770053898126271679779945674535267732149690440895,
     8157073472230703981104564088161065724773933489557125568338424039,
     6887244039824090085058386828992763450917030321558373771190601287,
     7061933757750414289862136816544241390335085347776628006547810855,
     5808835066937787434413356799877002610716822379545851798327423701,
     4155615794979312525552370646186983266573758913255256430512952091,
     918717875171192443319988656724340877698050986827636569056460973,
     7129847127733761469610952602926236761043327069008461224052331297,
     4966746793355507695672239228360169184285681943818070359230718483,
     1504109512899561509512947112760197246126972795823441136386548595,
     2351577630595752086503826813699827810392120177805149040873334210,
     9397502068207270173180440151396432979014170770977577106550909649,
     9064805009702875126111360550408138370957738026154901944533126178,
     9223524268570431287610483235738372785796815677375368822818975042,
     3684996056414710479635157518520700668942726518866377927175500636, 992941932728536]
private theorem chk_zmod_463_minus :
    checkCycleZMod 463 462 3 [2, 3, 7, 11] chunks_463_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_463_minus :
    ∃ _hp : Fact (Nat.Prime 463),
      @ExistsCircPerm (ZMod 463) _ _ (462 : ZMod 463) :=
  exists_circ_perm_zmod_of 463 462 3 [2, 3, 7, 11]
    chunks_463_minus (by norm_num) chk_zmod_463_minus
private def chunks_463_plus : List ℕ :=
    [6016488183735354308850625793037436597503831543090018075875871308,
     5186570838747834120853005339236536854935167412572888484331263759,
     7356938372110366483276291914902061706638503427651950131678486312,
     7325894536234420149266566052130291337661174651221217431328987417,
     6939828932722272229729406241222998987701385120525591021785367121,
     8777640241173562372121792149848565578078880196859823920252631199,
     4389974860126777350196821812444446691333139452446741122006593632,
     7467005455900575105874734048079177648181976747108344083509321701,
     807322326987191889031439603717699922893819093842143453137213095,
     381761431443727911226843765642554929232192538777862684882594679,
     3852978772644007031231665401303400919276373504086271251382828235,
     7015730695602098228302321793179105068487576517609110559424240221,
     7140563867755538989422057793534006825695553703762200570625514080,
     1459247985418599903407451338369883089363051692512283455646886448,
     2225044470811621645503647198838853163116284630347920767581915644,
     6256267296444196560275102351579207762854353121138092417986880538,
     8290869766035796425209879098630565008940562616368724474215483334,
     6180685418372462750286947053124706659967544896164458303546309339,
     4178694421351789324706673279155824452896435932569575523561460687, 7837177789439086]
private theorem chk_zmod_463_plus :
    checkCycleZMod 463 1 3 [2, 3, 7, 11] chunks_463_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_463_plus :
    ∃ _hp : Fact (Nat.Prime 463),
      @ExistsCircPerm (ZMod 463) _ _ (1 : ZMod 463) :=
  exists_circ_perm_zmod_of 463 1 3 [2, 3, 7, 11]
    chunks_463_plus (by norm_num) chk_zmod_463_plus
private def chunks_547_minus : List ℕ :=
    [514166523048641845377979925972961533952614278483591126271342630185,
     276938675821889949138773734433898208693471493117146403378921105122,
     340937459373852796641045635779225135132633902302430128063103470152,
     108526283936242455848471034165527107825655835692510211282109859829,
     196487927321365984950061414239361003118046258657938091788229810984,
     35553577410987738127198827625722349611408449343128453318716852801,
     41317952646717826558440645827788229423553293234810075375912794426,
     36713116156487361169773475666463524857637681233483362709433136781,
     104721638069009784945140692609828922273082876415594545913597542672,
     404843603456990816683624402438954768289450427960879727134828697787,
     218349676211849094683513183951850341303946604282759614858478374760,
     315146401997840860325030317859530974654672276170902461418388444737,
     354650442929774855839953008102528380308710546244876733720748113961,
     456291060739958963646576122036473811117396308844390766822224558967,
     377637193135961280494373316013377607977479524757931442620294592792,
     177749726804217845005657021207278207605833248128990949289348431409,
     1615269252871710802310125711710215092649203764296359102054905372,
     143874967436179495455358294180376164643253593794264027335316720653,
     113328427943884529091673646806080509125329046761450210492849139179,
     498590835096981590815854923233803309356674826283162677143406138723,
     257516459268667972248037396146539746485592285641202084361414102198,
     65519085860158397990025034213451904300428452940275462117326459572,
     3805515090408697757786007120537402915109778380597]
private theorem chk_zmod_547_minus :
    checkCycleZMod 547 546 2 [2, 3, 7, 13] chunks_547_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_547_minus :
    ∃ _hp : Fact (Nat.Prime 547),
      @ExistsCircPerm (ZMod 547) _ _ (546 : ZMod 547) :=
  exists_circ_perm_zmod_of 547 546 2 [2, 3, 7, 13]
    chunks_547_minus (by norm_num) chk_zmod_547_minus
private def chunks_547_plus : List ℕ :=
    [339222857849456275670317167567808168556445035341253266494656531431,
     428824609851865600906379580310598569999762177884895220091125240679,
     397595344211507584604508193084896202408713325003518887516654158171,
     301618228883945584847037622316117206703431935704496540082325077433,
     132246609868121926307558685620566244071847227693712894885502578051,
     40585799444700822424488621309874202779540815431220981983449643169,
     178307057041551213166733157286094273384159495946220396333364555724,
     474786635263290376365978173295129979346455417113926881819839309537,
     445283436008631692929777655832772966804092316935617165178211407523,
     464264670884721821793588767172667463038908960547289604610985572586,
     12362770607056995519476344944554612515277535722694922497642371844,
     172085978456666957137740959353520554600970338231108260303834379739,
     324064578352355131988658945924775309891123801954163314356436490193,
     34173309809121007943903143965921380198251277181968682160013570324,
     321617497627807474365941318305532425537924120661794503347859766841,
     353627920368174776687552253434586098813591821966859890774720336739,
     348602103991466682755889854000588413697348790810880298796618153272,
     493858332254019677656286509054584926018618238450164875254592995099,
     128050155831688059193663753978419838168521427431446502852498029526,
     225945620985727318552999839637073274078233579593041717658700702437,
     492929058913261220650085718982807523723866712109770671189438287701,
     382411214169654889603788545671600735824427127003056478512415975892,
     4763947164304875514968311250720105495650054136776]
private theorem chk_zmod_547_plus :
    checkCycleZMod 547 1 2 [2, 3, 7, 13] chunks_547_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_547_plus :
    ∃ _hp : Fact (Nat.Prime 547),
      @ExistsCircPerm (ZMod 547) _ _ (1 : ZMod 547) :=
  exists_circ_perm_zmod_of 547 1 2 [2, 3, 7, 13]
    chunks_547_plus (by norm_num) chk_zmod_547_plus
private def chunks_571_minus : List ℕ :=
    [930574471105818397926467586133361116135852442225640885902404413793,
     211908497379075417946261257441976589296441973254866505650591052691,
     524875361583101613843379954125574576441529352139038135094517281751,
     1212794444175042530403949059251078845681683498427252138234939231058,
     884962635359521479068360940059725374885887460496783305727866233834,
     21223273289789583071554620237594518753930398030954693226962698642,
     1234895815360495235106241063664568147905224627331581012654254081254,
     88360768189751114057379626201038062708308083779484729392327585105,
     167330327024886836645140128981095296722727840827588085134701831162,
     68076203372856028382468229816457791640971252176548921038838886583,
     656769359331186162926589405481071053031440332941535440358344585642,
     544589431598132859844771471694654423105890760993296659165333526380,
     1090198840739680623833524891163101122078252425804039542336463203416,
     380525598200852260467807947181220974620475934811042749978953897667,
     1370988785999633932069265812774135315554713980676731264603277440022,
     47985426062713798200147391092112728447345929309121487026616817101,
     1117567246475829465940435829142722321593160057295075781426090984395,
     982325843218590595971235396023888204430890869045650077867158114099,
     1006299031755256280638945557541604386230131298982641612554886957234,
     294582082136104774624842451733594536436898855509799006922728856904,
     714018097749522202362038117349342483148423077743295675536412701404,
     677878988063576653832898326803443798401026059328194883398817483156,
     82798810064223769200783138366228255841849802343994332463527719967,
     16686031249269127450037322521415821423469663643465]
private theorem chk_zmod_571_minus :
    checkCycleZMod 571 570 3 [2, 3, 5, 19] chunks_571_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_571_minus :
    ∃ _hp : Fact (Nat.Prime 571),
      @ExistsCircPerm (ZMod 571) _ _ (570 : ZMod 571) :=
  exists_circ_perm_zmod_of 571 570 3 [2, 3, 5, 19]
    chunks_571_minus (by norm_num) chk_zmod_571_minus
private def chunks_571_plus : List ℕ :=
    [829829113098145121715658860920687660559412920395013318303502017852,
     1202325317674914684069859003952596263442124669624455094491497382868,
     1349291123076181250126414304951834600821146525917460841359119538243,
     1162929439366663085927572489162166425562516318132360647602726694576,
     638831093376801802638122967268537275784885511566926549476548180898,
     520820581646120888429522126934814718520605182174692790229620911246,
     476068569472323541589030112546961669300773784179955509403167314669,
     97879635588506098139582889505800445979753191822367329208612546702,
     628338225026823796377118539996558330583134352060997035291502651518,
     460413456708926550552635043917537353286250651272599996731451469237,
     146923032128813688376414097582646204092761007416211865292249912296,
     715245105707889544628862215137304288924686426805744651656577178439,
     1062446488384983642853161179632235305057509775144354854756624978957,
     1094103374624142814950052720489580246043108436359816169553046689525,
     729257336852277003399918284321844748429588975242988565214486669073,
     739137009391915333636395520864991515707640980497395630272011092641,
     82104932509983814850213532340188473630954665556122045132476578011,
     736290518572371011184334716100135905227840183006236236746776904302,
     535092921658935381349871321247337246181758256171284028502781555553,
     160483628804420923794942428864725828682992341751202276860111285391,
     614142030110029258739460796364596248412401539408427720966623725994,
     1287215318573188625154850184249251161610679719410359544175258507029,
     351543025876381954836887607609673010292658754808696380665098730132,
     22724289070127602060606851669209889081980280684223]
private theorem chk_zmod_571_plus :
    checkCycleZMod 571 1 3 [2, 3, 5, 19] chunks_571_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_571_plus :
    ∃ _hp : Fact (Nat.Prime 571),
      @ExistsCircPerm (ZMod 571) _ _ (1 : ZMod 571) :=
  exists_circ_perm_zmod_of 571 1 3 [2, 3, 5, 19]
    chunks_571_plus (by norm_num) chk_zmod_571_plus
private def chunks_631_minus : List ℕ :=
    [50031064945086435159406957842576020232751213710666693644042703492,
     3497189865784240000199849971975726100937488436765244019789929359287,
     14760592415473302575089204742190996532077479003846546552024965117299,
     11284992750495016640980650567954997695847384883563729689103841678735,
     9952992739009975904120980988657513497374837974998683407425404601349,
     2259355015392066667438569585984432716853238962995409734511116639847,
     5521852980674670300760284931295158443749291464104502769787245456566,
     4655352273376423442093565607920169645403824089733395509881735168047,
     4350252890232002818328601036758335310074516989778577831052193179106,
     1704809513748111044325104434261738995229974940905835167727761874277,
     6575292022174260994711404741877788307885453893351505307660596316241,
     1611749246643641559489685135098885169377295509662331359907631518333,
     1590227526705189646569674090860732648040911995596383065675097030302,
     1264645775590388528312568523850103028790067744333378417374161879990,
     12266375543477952552177894911276803800198628223130734416915949304185,
     7538546553692130149892118986453968425764058280016094754785521036529,
     6442755637536904667406322569025818278910932031484412705436130143446,
     6089381321641083663191131387192743015945219914634211260585862102614,
     4490330057826568960451630299494518132528037173746241930593576369620,
     9643391792839430611683364866906304123222700242190657863752743950363,
     170562469423766295242299018628995630714314368649239912185025860813,
     10416780616768695813187348379650149259488353201143325372103591217119,
     5656327513676746061936350064046247166663971987328952095362945186831,
     12624007417017765847389437004809078090924449353996742693714230974045,
     13361903191918760135729939347072539347653125635088608433189593489973,
     15187672868458481641074660863859320511268823744386203304770559444141, 40450732665389315]
private theorem chk_zmod_631_minus :
    checkCycleZMod 631 630 3 [2, 3, 5, 7] chunks_631_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_631_minus :
    ∃ _hp : Fact (Nat.Prime 631),
      @ExistsCircPerm (ZMod 631) _ _ (630 : ZMod 631) :=
  exists_circ_perm_zmod_of 631 630 3 [2, 3, 5, 7]
    chunks_631_minus (by norm_num) chk_zmod_631_minus
private def chunks_631_plus : List ℕ :=
    [358204698314198937788134429628786869252083509155931331331899639449,
     2509135129716856047535828585012327479547151437993571092272044623393,
     4844991504627658546841100163538879698679183119580942117077896796902,
     7263658879325231094344555053102492910733472006330321659189101455260,
     1802119109107854924417458800074517534272224882915838313134909150264,
     11750800065226429128614652036710202264267156988508776760962874542535,
     8592674545490742086254077221543747470277727018082699707633164903585,
     13155771353898853874762916138264495148794367416873968595775730631547,
     12942102752344834874579390448319804730208240647896274379794996078493,
     10906940391548537423388531256063925838764133383801011270707484889668,
     7959300067661257366215797206289752340266933731611031625680728884762,
     11569746219451206342546032304976548221208634865929672333668365495291,
     10341679295480884375304525985311517624369498734260546611493069352127,
     8427425280667884156301640287847746725834275177737954693730725931395,
     13000724537930174335952194028308361190341625368811310636554420329397,
     1352474863801382084560651741112859581461883071682960442296962166364,
     13863129194034599310114771795397529962029049875047286260994586853320,
     15363300832414317718492939679820763865714299229844005659231726407507,
     15182996251008731041299295585167801803113462144387211150112186400311,
     141886230179146896765816746751393208438303845311990254820186347937,
     3803164839129463463304892358309990555765081691689499378948505787522,
     13953479488636783003665459607986075486015318232983567680339649640390,
     5321007800767210644617988216880872040585530489646666360805911995441,
     5074271697700567319670228643119644541813051272497984846778692603395,
     797921179744273736434757918763695493891115260957334242845424280396,
     9565564300713594992820297265379870096409578712176795514628431989911, 13440567249183903]
private theorem chk_zmod_631_plus :
    checkCycleZMod 631 1 3 [2, 3, 5, 7] chunks_631_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_631_plus :
    ∃ _hp : Fact (Nat.Prime 631),
      @ExistsCircPerm (ZMod 631) _ _ (1 : ZMod 631) :=
  exists_circ_perm_zmod_of 631 1 3 [2, 3, 5, 7]
    chunks_631_plus (by norm_num) chk_zmod_631_plus
private def chunks_991_minus : List ℕ :=
    [661918167065022313012199886707753442045216000977779646733866352456853796,
     149359019524167070229676907166981902152167021627360806876416514574922042,
     331933679653090503221520859358389303854178166391831628185991947192093473,
     779825306935749191894126871230170509334438671237967332727426433974343258,
     293001418666977286624156408989674049505116088021937093221511251246661580,
     489208990963158798423665013233272292362520436376959231531643565756027385,
     144086820009976107995814167592737027780404867627985997070220195793619959,
     251132541993920144325039053195398835110260442268569507901114348599817295,
     655283714564616443236531171398684272978806422579181085938899188967228071,
     521768614633019984593987303837798972294830872379452483540597162414665307,
     27777691828501948249256765200145442397579533898812374712934158528710226,
     743310680963133203478839115479642101820176326478956211939698524725039809,
     366254024491631793347771389128162975210497655035000688009029372108947872,
     711696312767525914717164374366316327264210707532351019611205838636654616,
     115280774407973546740826767386866999119909623601829768779366144076392697,
     547939766910126907155800487995641206918760391281283279182091733324477739,
     450288071708563879840442902626181412248811796466507288442539300259689671,
     168139721911858989086181000319959615480465172845555649664702694983591215,
     515441543732508862083666572009271496373539673483482697350598484681781071,
     260613968847942704799091160627797870654474683844796680152274791150117875,
     729758778284106167518389195920193358200335814943530922100449024145534200,
     761823490202865603105954627894717892659935405832456136480092816615844963,
     482232664975057238335314485736031772047321276994389972036529492460144741,
     650344962361395040757291504875214526540152296865984470934083606101451766,
     588946968305237300760188001524932538126060065299513933625916366412970003,
     164795150085671242203273960123113498746424759731656908097580877083532091,
     536445392834861124561420352508031851874491029519317993661770197534375117,
     137841819517430193232203093989677738067561316515616176166451146864716960,
     48305610489431474287543114274920446348330472811561651298271305989884400,
     736803949794858196916142944959007721268711881128968550977980031458770949,
     603597892411462759036262274552204238293120520795411165149639527043078016,
     34660362014285291102054811290118698831520349820270104142578003174573099,
     63018199943340456157263152605505218370841592051207523116334375132658681,
     311192498750636562287835998283388042793073963233094825580187209010499460,
     114340706283178522096693196680553953087453086889896560129785289911396842,
     799513645063690737661148497505314019488162803207239960502640898059410695,
     2904487370743010356572548520680596182839052208062392229732127017491153,
     259765657683409876246044955438829974675014052331550723409070763705373620,
     178098940903926137237975470992378648016106073338799372284154115360374679,
     50069125059212565677430370252321778282025548492601671004223047752824445,
     66962798898871824705069513280247435601304256570048613422512057668234677, 521777494848424941]
private theorem chk_zmod_991_minus :
    checkCycleZMod 991 990 6 [2, 3, 5, 11] chunks_991_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_991_minus :
    ∃ _hp : Fact (Nat.Prime 991),
      @ExistsCircPerm (ZMod 991) _ _ (990 : ZMod 991) :=
  exists_circ_perm_zmod_of 991 990 6 [2, 3, 5, 11]
    chunks_991_minus (by norm_num) chk_zmod_991_minus
private def chunks_991_plus : List ℕ :=
    [39549960298122179342615176415565756191903397036609590326024840403064938,
     499203389765703602900465628255191722327922956505412636045455554578201309,
     247405432982921030046580315414857515514081127619543571133056478054257719,
     662535115680963473141184809404029706369968285589966263041627991017317791,
     803926285723048442913689847183842438665501076681300213222980287195818789,
     688583862811256855578961766835734128629215460414036850079752864384816488,
     626612708016298527427035476564488421618577978852953914663994548644871150,
     49093900561325009701046004797734784653996808033550953719567550027267271,
     724706854009569324777273088306581741358985243387531375342439571863936189,
     704543830515380754185456004792479408471580107245158718469606692581857232,
     300864395905462327981249026980038360601373733259474871309677087576225774,
     33892628112783755390412660587393902910152362732539795583513381475209440,
     623019351272438240218489655427612183503810416968607517760256746886631255,
     358132157200512787950686201691038213805939283287449003720275411544830083,
     455928115047172117006275567504509383330355345093255555099712714776901117,
     51735991583380462588095081436829128199236033761963090757095880345912778,
     601452677562975150728703774280013259244899726086343617803811886582206542,
     481014000624992713396765856150029679173947744261971774346877416095571836,
     647020367666927138826338761503104084507150965510983278056396924753454855,
     126737464716047935038066625492307744100657201482445185150351606771664730,
     565711010208219539517054570825653674514570056328101169292365450626953361,
     780832422666403691352609400280969501822088610933175232909589050163593022,
     131043213842675033194471319793762224435428872868057656688898278891430290,
     470998527390233913214089498735913873241926420519435871675494766502870603,
     709403066356643047445317475563270695967351324416602125632416287606059015,
     553919195365451767449183245093342545903008271436046462996508492674778461,
     35053979768346012685426608683111099438074413199490717240180896600296139,
     189923188508044115381909899515888511234197545850281277059242526514065125,
     551619796206091305235405342863208279097018543561908343554687087783939560,
     722411632384656637583449796355322672543384159214572370514021514823189476,
     750074681817096715792191342926759841593868152218006220215080662822219035,
     383684900919293450451112984735938147098749104243962457995639207503899200,
     360706454531753406362637860113409532632275148602278490643444518666678400,
     563316089563158266382309071283443925939054595527381366024908378571931937,
     236776497370841093872553963947957606586117744909979630932740505767965773,
     380083291045223550629494759270151309025984791292381730043564919211703187,
     9343124600721593375819992386504389854562782059172703998703967369377621,
     337788903956609554898063368334405895977663187775945602723561618026523801,
     622903361267019540178761332463724714617919480372247463224066911639927829,
     318005731864369430393389190714174124523540227913273653908981670982260472,
     225803300489816197564691206791714712847745679879558122694554086697640958, 924394972596808174]
private theorem chk_zmod_991_plus :
    checkCycleZMod 991 1 6 [2, 3, 5, 11] chunks_991_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_991_plus :
    ∃ _hp : Fact (Nat.Prime 991),
      @ExistsCircPerm (ZMod 991) _ _ (1 : ZMod 991) :=
  exists_circ_perm_zmod_of 991 1 6 [2, 3, 5, 11]
    chunks_991_plus (by norm_num) chk_zmod_991_plus
private def chunks_1051_minus : List ℕ :=
    [151933347304481871194508016383507081237159279567695350063948211579702147,
     1121033892118116607083879685521211931885676832617101359238504626196149406,
     2597176463023972795074599988112349371648600448679613234467274536457906212,
     650772391073869636017643904086727052771694229675247466603683340788254982,
     2009817906353372095613274652158472374818820189283367835931461336195782007,
     2857456054858702962850252231852056289472721301911533371395416286094241372,
     724202921633876209624338175339244114351028312499381927313386612670572761,
     678030280028286109903607922856629685686295853803467764137448235442090184,
     2842621451643649259071122271628057341429472107208444375064745866190550816,
     1638857371098290478656216326360514103682694089987161160088838405748674335,
     452613659564094885953259948536106223882263233627894967019664960939397008,
     1721472260208772483891566741081501261095918413208829028526235242083760854,
     1140702126189006417211498679641456911434501004683818137132968956362787325,
     1147677499688588626262621322221701719680971171195344029553435848125264186,
     2867167741511020404891627207660830233774044087163412104134974092583340631,
     3220427104953485355774627195564386006385450391211216933620300375515300050,
     3250971750709472772415073908923108607092663901402600978242406445336367775,
     1692773411853617396854342218426401787303946777641928360596074763182898903,
     3293475089116688307186428584877051524425505465994670809385782174545259448,
     1364712529996396401626909331757175237138554829605807579219763481270716032,
     1616203715918671778654337534064030381012272972173771855102424272992193486,
     340031636015206444787690874191197541083482915379294110686193842331207832,
     2695160458126447357383698364397307849820494143190000330011359133498654076,
     257731564784076974144373522090352525068798773667055994765258493851181013,
     1032828179798125178631719947035816347314765388736683511903288773888351917,
     2364734545211481793484170617025370855968468090726859809077089894055685953,
     1302941580610757209171826366349556957611655102017347031309859370622853405,
     1443204647050320353344853201996901796408370620851136250601497859510278995,
     805368564811748935057224569997948765426611488527991907341476240488834796,
     2411184788359388426046288209450079002930215794185196276700706854605367035,
     2518659787981226858742639037283363573831005019588802753665396005460444859,
     1835841171561707167689074392910963258230557144061642111504923347693386162,
     3160678590543713653375039576741449928597273285921748190764576283128794739,
     3099098466556815514036229304107168201717488375870195572009443118676231001,
     631717265491771841321996286710722644850795017723068778739547470868466582,
     29193938030087020238645418300308389035578468597840628932096355288922512,
     2177020370983196330197202382294042119073416066183959237391255434630669478,
     2403440866317171353957463567442108552671652393275663664213561212082013125,
     237522743099622151005553958043881227563358704290350054960184687536959292,
     2933704572372518618303009869459673205468536344841398337607556698238069613,
     3210720867991457409270004018075103038122033486962309617540855498209384609,
     2282721897839857670937127786604123269475488354640929327886538463260928361,
     1992119643925516175111903152011035560835730017979019575167213963177627935,
     818306389765373398631815226460015791644983619922693765]
private theorem chk_zmod_1051_minus :
    checkCycleZMod 1051 1050 7 [2, 3, 5, 7] chunks_1051_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_1051_minus :
    ∃ _hp : Fact (Nat.Prime 1051),
      @ExistsCircPerm (ZMod 1051) _ _ (1050 : ZMod 1051) :=
  exists_circ_perm_zmod_of 1051 1050 7 [2, 3, 5, 7]
    chunks_1051_minus (by norm_num) chk_zmod_1051_minus
private def chunks_1051_plus : List ℕ :=
    [2582577983762746392094546391110456371797254636585172804954563880261755584,
     1998435083381900425063852277815507127238957846494359248912687558908367771,
     620833544204785757963211975738234032003032064812643299692581305680316729,
     1753389626230995922993640059195539979749405760417169482991832357379568536,
     1592568543533009348537341397103804854825990983503509797704614645145451301,
     2928774108893758957635334768466289047324921141247538876441883397247581071,
     3035808985186124742995220630925215510844455370287210820551689474795482992,
     2569146214681211962909273445452413710672074093060781070286703563746567676,
     2106248907098123884429042084430560205198924573078321903702081388984782587,
     2234717641511290168795116740390813468932542635034615004830659904884307173,
     3047798624195986211317377155040536565601593293653253373048206005696111393,
     241295988852469298220367297128136815965646271541198412555298745394767821,
     2360438136926655715326875100385393571904796930499227865015277699610947688,
     1454645548482937765517768111597761700989414444223410033005538375456185920,
     1145623634787823659641587708426479090806208469142805732438601444127507038,
     10970043302325822873960872998058176535215650027476436315410077330804571,
     3001713989968895087175128779651211664439395760202246392599106680194692042,
     2390618209318868850381033974521615913861714373825798489511202138351078748,
     570033314936178700898512744960612459729734970819164973312739814733194226,
     2672956365184550690273065784541256621773427901564063265288234629354389591,
     2097454764620470740056165597838232694327313545683209794402523801706758296,
     980409375977859267584962279600739152465860869487481286132228603605861073,
     4597385690375906314968863860542862490806715743513015859832592035426643,
     637944688089622137885339505676705562171205715803408359681648129452294388,
     1587255685542177753564874673949295780613175068124122671890654762792107545,
     2048830740013297936231187391292991566092057413385320797530857373484733036,
     1758424358202309248031461637585871080996170313200179988806409500833039125,
     867494219161315281321318372593131226058082810658753656273214588524345462,
     73680977531943745642831016438375320053004078502176459355117126924799574,
     3204525577806843099767646905385923962582000855240934169450385969181057246,
     1857684861037876737104387199413626924892095389379570697977296486291247920,
     214085527571776596200957271344282985340965138040004502402433752123834991,
     469207606626928338539815238415643583387665891346614677743473421566249945,
     1365068928086850458901469102057132169583125593730967601816747097947059973,
     3104772821310770786759313853585974908143939564786675962051247379739672790,
     2800466332740163403916568719661312384837255646400204675360298443413632870,
     1159210700627718508187791600541776964618195628292812294234921985450947512,
     2160667603075221342211836448333952124875926218165489842414781793697767694,
     2432042987236272448944215817237950592165377694768452722199331427731493306,
     1755459770288235152327806856706261610145429106694453978419539026673548302,
     3019276836857469903953886043663312979711397569002811449116453016059632276,
     1514872503558373849375534856809891465594586022018551634836784443364834033,
     595313654844973365121530124073667664237775901552634271752416750756862464,
     52425093696138166946595503356730736873043603934798503]
private theorem chk_zmod_1051_plus :
    checkCycleZMod 1051 1 7 [2, 3, 5, 7] chunks_1051_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_1051_plus :
    ∃ _hp : Fact (Nat.Prime 1051),
      @ExistsCircPerm (ZMod 1051) _ _ (1 : ZMod 1051) :=
  exists_circ_perm_zmod_of 1051 1 7 [2, 3, 5, 7]
    chunks_1051_plus (by norm_num) chk_zmod_1051_plus
private def chunks_1471_minus : List ℕ :=
    [6481360358921947092772703791273372742033989703031282958105233819376643500645,
     2400750354806885760596487011119743170998320110268974019985352001725779830866,
     4078661011292915144482995616720684719367894530201261161278301283291646944357,
     4042003287627372213874975026077585376418876495683943285638603365669800825192,
     1216925968647872264862068590933343973146089607740180099340924486384424168309,
     7019593564054950873970528435819243680122005898740745342303455301978300143173,
     3514670790655287232734614775546249670247486480751914266002528102164505123569,
     10032108262999864690494982203748029694279663934336811982320306719019754353065,
     7333776500964616627013580001709688720012498754340664498440400268574793608992,
     4281206447403325508899998944186146708984322106260992959601688781858167350538,
     10493262298037029493147663254038715000385730768596998528634507438178817730237,
     5317831963956420282747689726541607819934376369090284075423440158858155882674,
     7317575210242928386413308011768766789225843605424367947279243497560272981891,
     6995511417842355048180884124443030707151027009772714737332776590971396701545,
     8394691253857479392272790922807874735561652735783086405325949690369060169542,
     7181997917425522254412591468735325358545817934208650283014389423999151490467,
     6830028091789694635661986968460954383287269783371052368252350519088564143846,
     2245824584219430654211608595294263095373389415018844249504848214446884188545,
     7398373944328785541299781319309741546045590052325840138562617775725513964487,
     10156862547439443489420501650613153811613781065419000607980512655835293691134,
     7463273058589612390106776899139765841949846834032705813049508960146382445389,
     6822718854942980660391431633439978774869085575545305916010681705988102691626,
     1570551078220413675611454987368717640894664884501320684156727349449594054477,
     6002082048352995066168162209531780280414106372883962184596682479077080621566,
     1756350580397779233196248163963206110387442057854061298770104000477007460278,
     3998722740500238968912926271609829403581480507963711019888912495342864475079,
     3071600266814403882062001115737404181004245376524362267804922418037394444486,
     8076882046761720917511081408215618071806670416135496097907731183160639213162,
     1798175142204319824695431709864428377908829460930483629904657117065390117117,
     1229435279691664428565544704181320578934277634305786642364609685676001592146,
     6962827979156560156239256849754349916478814469341332384613802737812678423372,
     5188827549894334900429872458357789546099762417030700776511873473714644438561,
     3128719995017618406381640923717079674083382105387934205939285148075644856073,
     3148078264732776902932560804010607145982071028415271111030753699624329234140,
     8937453608546563501118650488871043191342671055468154663378558510196946547912,
     4254703510926708077741642886250684132398366993438641540225751062063975919430,
     3241647195992666902802889695858869056494709345401182114522305300960921169812,
     9046121788389568419466244373546699417069684843524356028378637813206088588911,
     5084318479137203049160595930277478807682182484968431909655498245239216929741,
     8154825364734576975328552197176853820930832001744939532973711263089800083958,
     4259322667760384792183358459908532214580828748386918634641573632201593666696,
     7832249867132765658286715115525437778686317419865193030300533222869212558537,
     9303632820893984166588479339641653824815499870816563911571284181955800364003,
     6173550192670652277564827139630060794450413402666156625667351436751474240160,
     8875702129022705665512824039728464068990096620999652240248091358057263087575,
     6809441600748853837814543462840443983207847794642231900158270808130812373201,
     8971671510922279670683742985016495982358697736187074429597428862344552217344,
     7064101096737750430220391225874637722430672654059697346168594169166196315379,
     9847367925225602232841468686296199283766914367360610132809692275320277817123,
     8205203260033386758187130074617173121596162548849929946837419915857143807448,
     6800169135783648794995109346523503721778738592430042139783696943737648830165,
     2000802682218491839788900323379639119281637337272796012386201289070735800328,
     6930251363000305111733921470182682857521160486032204205740462171399971531045,
     2164650294648549948281592622780671209239757978035814254254268677332300657519,
     9468995911880730441590315100290093847108617070484787099865314896930617123341,
     6331400261296873310603410759632760257064389502096257114190715644057118108495,
     10109914309281502453980182767473967236111783437982491836478549719899791328662,
     6713687831253652572209030879354955349810876336023879550162306182914394495895,
     8404292899400166221826250227978724873140758660536612698066849164405379785224,
     7841072914237805427309954553865219728280659136930997034573314655302354798813,
     5448993490755319347339635704348990947319843688093728535129570114537394225518,
     9331692570338876684]
private theorem chk_zmod_1471_minus :
    checkCycleZMod 1471 1470 6 [2, 3, 5, 7] chunks_1471_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_1471_minus :
    ∃ _hp : Fact (Nat.Prime 1471),
      @ExistsCircPerm (ZMod 1471) _ _ (1470 : ZMod 1471) :=
  exists_circ_perm_zmod_of 1471 1470 6 [2, 3, 5, 7]
    chunks_1471_minus (by norm_num) chk_zmod_1471_minus
private def chunks_1471_plus : List ℕ :=
    [10213003759361440688404403554090928037489130833665684498960127040883089007616,
     5054092479555818786107922226600716241224631495883415264254602306276068424568,
     8627658361410739037806650269544233614893038594412928744116796986537895895994,
     4334970522050458958653813712370212936743662349966925670899932054823809413213,
     2860536629349539164422426809511621693378685110300838191059466287517481231524,
     9886736673379525363578832406770662201512122558719348541187319596767796186171,
     4906874742975608600853641880386875394973227733286994047007351014555076497303,
     2088587534685124796083173020394015367097823316315966362638856104357218728747,
     6373747342352528308630948832584852251456060435552232449995084277083420682427,
     3406612876231446704458680579409774565075388947894897969381280057353043475993,
     9672846180306495507884004529988094978960706636807683134874439070533558567111,
     4419530621734804155318520184542759673907447692215667068275178002185193264991,
     2174950398468329586820396116328714915038821292291939664423730829737224469017,
     10242884351884933401962649962975214060735157255916304343907118503956148203616,
     2496714975429519327041776804480806345127456171560049573023386864507921897236,
     2604105197784134514354820844762462779138785148038563994260262157887845394370,
     5106540194939376446805531151248019634044936353406864864249119791455408560689,
     7403685538309001843847961851226143911151504302887336172015168684163968509613,
     5496956746477991134166026124525361069335267917181356590738236871098685054444,
     5258654510933239020788276877191425023898640393116585332222630953269125367113,
     2633112377567003010619987839020281172272153158701983816409971991376578703455,
     9034471222468122089269490022906008327491997434052159688424542985957028714224,
     7909977244758226766760366693163195470477083391017274119039737755500866299602,
     72406508381661678964501729875011912091929875645585625634876992863891490936,
     1582531949834789669904237053612332546812210712459716512349338927742774533197,
     6069636953792126550054913502484443608815008820212463147402607646827972784779,
     1955461512527569368796208242566139505213553821913052949620040393889053999827,
     9849258723569895301917449102459244471274944843868255490908208858736621082056,
     4978783368432724075180444781344771188068758094570562861795809661530881521345,
     3868630217809750764352476204689134519238742659794884558166466079021113506310,
     7103013192734623926700027985316798069313762099839682674492611741201440734221,
     450355490790831584758193285178254994558973702245094119519514665286958510699,
     8930888222300685894824703858515741159428404812084245163909462101955195884209,
     6714956178169876505926026019223291437449427664233621688531109082319445995711,
     374809732833126436387112401640771692245739392839995797528847499298460846166,
     3295937218582587075147266893155564503260543834919471612657435082299219884151,
     6682102155217551850935290840945341350912912863418895819980961680399180042956,
     1161657174787814255786512215048803407342273108551656908822233387553620156211,
     8657811070132446870890662440950508268869340206591633625231991683420786980579,
     8883200755151687161641044237731985206978536130848171692230909078170216680032,
     7577379430515954402351289108710077578644800026599758330705358814810511640109,
     1375200639954297213463718801537402907371656077373632990192988291187981525561,
     5848449156010657926654567527504100932474192901793442186925542912227170707376,
     8003463123489874699859389180906836304294659360962362541824331156264447113389,
     9231129527838525815115930284205213494381955326088783802500901319775247448681,
     9612905682961690421237329317793144760523553776250487654888150212766004793235,
     855483201481702346967586174442037349234822120536376192489099991209825398588,
     890657899408211284087051956214680897826812981164442785685143881559264921876,
     1297541505964188317846402960297991067035578028354974806795991224274273218213,
     5297169415791727786021514105195181813906387212716443594890690767909649539038,
     3647941421524272166028004537603850289390983612685575879391785109465570599849,
     9539361432345668352198034356970281742013094897964084854262895715372515800288,
     8273745943425948745098656010802236610358849019628303923877133483753456738655,
     305562418042175928222427171825371068998099185066635368224684873174568020373,
     7891440401477767067377027447430768522755204402625082894549106535136614161373,
     332234840907079625661706300285867876559069542352207998413264290755907250273,
     6830794490758441659862985294074278095713412409156279813975735686047702969970,
     7213945219344115799414346651579807375268649273548532591364524839695280738189,
     7324172869895455409003221380874373660559833271699281213472523454401194406060,
     8599913091339590532111731971852115205795951842078878554387226102278562862816,
     2237994836781289347527108124403973514707226034849628607334240816625730530933,
     3310330779603795318]
private theorem chk_zmod_1471_plus :
    checkCycleZMod 1471 1 6 [2, 3, 5, 7] chunks_1471_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_1471_plus :
    ∃ _hp : Fact (Nat.Prime 1471),
      @ExistsCircPerm (ZMod 1471) _ _ (1 : ZMod 1471) :=
  exists_circ_perm_zmod_of 1471 1 6 [2, 3, 5, 7]
    chunks_1471_plus (by norm_num) chk_zmod_1471_plus
private def chunks_2311_minus : List ℕ :=
    [338917647360667018270061809839633019635597188056107155010565092966992686672148040,
     55729885143874723362227881287795374117985354082665308736686195770194599796724002,
     422725755913399404159009433936322393822003093000008094627064094592233539141441376,
     306909508827723046232306586084093695222220819030389400680069770418056881688122051,
     430965448200771514149064046907723009082128444817804504963458421969092282361864196,
     174275752637281547379683843658189364182345919135652193048856547353600644525257269,
     16865683791437568046699331346022761236530925317872072321264303386148237847891769,
     206948266272843865317560341956534046770319045699063363546568179931805108854638863,
     415486709357555126349346849399542965097144936577473370225558267732772828735365962,
     95691537425006707069968630287866378417879691243591089496743834266796902628183667,
     237931244860989019578639805001519936507682079509615603670904250840716990775342809,
     406548541567769819636941446530964103435763112508005411009345837840109130303047445,
     474583356258212226624101685826679139204576351512434360824114989853049151354425635,
     194798641930460365765126123854126329035985908173584430724907475097016599313746376,
     403449823317551884046733908084592568718782654078447470962452213531260629971996201,
     347874644673356984572966686060602821842972451937253209244876518549414607491656543,
     484506531084200630563121262718580087756794107461821556800132192719312887046029644,
     105208062117349717270988987856573340050224659895428734312488295885688026760272858,
     281933919836282709548622156203456796928724332877386504955945512370177398793075014,
     273179206612370265429550209080641049012867078377542235435315488953682097149095379,
     12601361614925753654523986066256814773440142097919590075728494761228424083313554,
     213577990471127680140968492142591363394814221262454674990647065018759362234221198,
     67236400084697639489236866075276325828049921861504890330322645892722980883479166,
     527823775376918897823274711216225761504625268757029686427708401098595453925691048,
     156182788685339009381270158901704550921098214019466875081495447376391318776150193,
     61086656788294269300761935296420656048882189934457907046092002744345461243360975,
     504499158371715438100034583427709990975056636292402792540477039395914612138352010,
     343803919747733392222683041618772173981914440295735945224773458289532258652690818,
     103185544930494927023129175241001422029364264779280550602346233897022358803191433,
     349724187950906049258560806263232006208909692795513107316806388337251750001126995,
     172676838501061638152808571315223671619868769928610707720915974915592206801658609,
     139864237144088444085255970787052235100394824219758523624518143864941036657998167,
     490149259840027379636445701141051331389684772676021265599904379180835304608109945,
     279053535059933774524233388134182523703881859079803398938450691518270301431612833,
     251247093745877359878653353939600498168064868403063899431096225127117921561783381,
     466555923616344489110627958867243311713741953535507801486782608600515838772734144,
     122190646788837733699275470966655829169078484667676198575693296309445763198590769,
     476809425971117538237513967350088031421291695636826093809906408918418542894736018,
     511960159196564958453383901423545878882189250146339573723515864295618537155095945,
     29106823840628936691442937824994634715559389945886805347432258101758792469905172,
     272711422851430554176569400762933791989194514867645314610063713280978606123307442,
     290327484469548524315435523123909207506138331230122258482815040246882606921114891,
     21742974201386951047561221505866063217393466300239282470767423838475054341026095,
     21218681087663998745046717556622009771799328723096567838115470260389925802155690,
     536488922633863627670215920644161155558306953301496607976501818832011897738477933,
     54739915001988533685941206689389359248216834900454161859962759878445694985371172,
     287434942733343753719633712825081213790498389646171224642247667475879651773369025,
     309387170588040484564420493158680667955524835670306861069181181841409202532233950,
     275051432616546956566240350442744875058841680484672003963424972885866100399489480,
     298689870340368419389012252065792676267826939329788288235591993490378638446137273,
     434427720146211825356091892680333846626141341578705650088004041742675986127463778,
     356651370381790833460316661882363867954480929937440446406706210781943624520677746,
     377344236027972047265797471453923784046850094314753325251304321146538041297595007,
     515388659583537814850063248350788159059966653520714342800807937082233320086451216,
     91186478993455167541561281165743895381559010210593224144934278926727885605351199,
     287089940191163827125214996572158505646341280207685336678169151415506509067979073,
     440515226048754439193977201770536375834442318351879663089095970573574352850619302,
     516011004345173363402582363602676031079441937262819314837362406779055359418590634,
     448811049056701690068421670275075672551601625338897227316903474719598992276535322,
     83154229580642870377942180071036667555964125804752817185403724859679505340529008,
     243331754268820159977154237046072472511126349287808813579151793975569831430770096,
     269076684988334022891460680220267089422747663127831262916457807363804160417076212,
     422434714773965776522051314694118755848238764503110177320101693976037878027586750,
     220524705551853833837891085838108685897394870540499499127070805456273600236805162,
     7631843478787264876810648177190152872268464772064348904859884891754943314248237,
     22663890714884355395484233547734432375097305361246465180166465577876079552408244,
     122723571195690230669421965432680553452704704255085608807620782350262996752138313,
     224104766156322768151302829014154418371782510354931994930433815617487049725399340,
     414732920411358567543635714079128751893685990972657768831087911827001087877685909,
     351791173928722304627709993403909121675461600881901657634533812336489098232460234,
     323407006666479321235149254536309603157559726683306942621927010952364686527153241,
     465257605652179738098001768541401236956693425637164438879456914957188590941712172,
     363533421892070615710437339390393699716018768763557678247177601103371720624219539,
     385587836455624988117066480316363530064045920252644193507054933144168192680320898,
     537328493432049196881550162566808705383083242629340040795290457835758772597810365,
     17721796599115497760904763859739384119061021801169602038107870637352195289298934,
     487656410560868636427048093399334877394284629148046948990195500303673301768334231,
     149225358206083278060990187995429701199665933970324256637562364111284095158074026,
     454710098096255424442936415713804538906330313678663537911900592601945980584672909,
     449113668265999208962898004564940462290987511386215419423952237309706467539681416,
     520437780961961430183172712018968892179100545400624708422853575774766333606897530,
     332652049255383069621728103133820505805350063202348473198204613867228405751770568,
     412558842174954010721548861361180008110710842523565824786811405872275772555070240,
     99934839971976105002433565396317067396565745607682062274833398784325105425095221,
     496166747808491566413853168687286917515535952188540145519276690607406725544045190,
     523605655650414918471511359189265649566535551476795811537443947889176874158807281,
     344894084785388128531721696211114554136403245089998043493596727566233268164894918,
     191010574136108492098151109285992366002989410336498628141900557985820020839827743,
     365879812016578544242456890949217888496244800480716729486915122165700442634274934,
     136727731469999870718009039182885057549689930891244089409140908964041894188514401,
     72272780513831804004333480224194041422656045994599538147819835885355967429598389,
     516586353712809263032098855146724946508265794022337126299324643395535740816866734,
     418488485055762051457368398678931895261801833075371561448402735748874531940798321,
     403314532635952223802960248350572913563483059366285159999121288279262212414305671,
     390813529504411518691665757814890290297909947026647744854287275422325937486747151,
     369961142491915976634981371611680065805563101636366686461688662130140710222608747,
     50373687368098643300]
private theorem chk_zmod_2311_minus :
    checkCycleZMod 2311 2310 3 [2, 3, 5, 7, 11] chunks_2311_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_2311_minus :
    ∃ _hp : Fact (Nat.Prime 2311),
      @ExistsCircPerm (ZMod 2311) _ _ (2310 : ZMod 2311) :=
  exists_circ_perm_zmod_of 2311 2310 3 [2, 3, 5, 7, 11]
    chunks_2311_minus (by norm_num) chk_zmod_2311_minus
private def chunks_2311_plus : List ℕ :=
    [519701870869100192131729472074959168721708987354607766362196045964939872160899652,
     367264341424914329741024377272879184293603214632876090052596665236441309655505696,
     472701253791034789078199602546208520200893672184813755837641518407260527003010730,
     36616768038823131724805578551826866282907586919053055934047263245488094139071204,
     442212242525727774409183170995376148128247037055352655363613266728652251438837965,
     434541360801013641253284910196482793888727826222871520782368267340015791074308275,
     309458222578737158480799426289124160709507802551228244313269749752554628748747772,
     501263999379962038504040622758062530475593503623690292864282968504334901922624492,
     282107303085369329415024884319278723590874172891598902850351282429376336203613873,
     406249020859747600212089487441239407873015138501784541328532333963721774985078449,
     446281938338197272070112776882925749393859841485169165090405740847233316884824204,
     23695283318715395250164092715866235813531075281293922088479477582119785645847218,
     225639238977124785612383762191170503729961786280192879873873196396972074750495089,
     289657484436165951895332198724607322381137041734923436139547966323296096772070000,
     182371200008096588506964169571297634711596278143096038554373254477093124575900190,
     141795011531640374197934909333908367578641663243947524740834389121913240679767870,
     273578342622374086830719179335902700430715273256762398961171165216417204969758528,
     29671132817263900601091349001096294845110546904891732316112075332358011659036542,
     429536761665594233579051652497266260525102933906181698133757674123061001555508163,
     428336769898402170370018994992220172370783333742333119476875408221404419917952667,
     123808642296413229443486762971083997154875775255626374901214025056530053884601443,
     335879865946292416422145243812937658036358998499479270114406434044313489154068202,
     321144134979856875157212030050295751717344576212316862404728866356291165083236339,
     333929141605006004235256980586749746321674819211020589838517518067031198866910782,
     441847649700244799675532036453040279667472910648281373713836067704710618046908433,
     155850311117999136246076423807759765951068088009375948816044685767429987523903252,
     418387135855800188605296844704577750949406804340913577297962970139112473047658204,
     152115689028036040652242390419402964086452306144510317716914387950267638636597085,
     340849626681925346217927195639172733230327965320117909968541904188419814135842918,
     532006230882357812492024390563761525898662020580200179089308892782837743378004886,
     351679833215782224081343900454191893435294494149823566108630929380573044230468587,
     167323050332305567219293938143385687124999828670153396368349606479361027139580963,
     67087717519419529651906375341800543145361897766870151827561729382199812642937796,
     362092737152534013590023695152222677690719881792690853338825149240848758328130329,
     498550983213667542633258687108856399459112247015649051885963737589762171174034880,
     156047602896853589354602476888345686660656708022955838176668171812819819184650545,
     286134358459308120170830166586262829923084065084618766946330254762392597270159336,
     115473230680138293189554902890663775124938426761973983175865197497632682921429178,
     426459882597568358185033276244184045271142145654770242291486436722715619580335447,
     113043625045917423649944248194661297936703779510863419726185765484045374519539952,
     345201737407840154081815430820829004636199262419665227293783766224802185643653402,
     515642130554971885225088084237770300179217215539788934588597007139221465668613311,
     290967402254249735715731056980877605087568787595728357639896284394807859045971779,
     302350254154062763549345454498904743269768651053221991074254942172142356065683848,
     94292900267329786218162635024251679759474611298805030447767357524258803856830045,
     194079066279906541060510737411777720418110116774001536066589608217863044933945287,
     484653712681816060972727026415216595765087633664655549087983618082870029176179856,
     350838795831268952206069760216072275743320262860666524726901515760959433250865410,
     244066093355590639391889959381361153021369611095610324455830365855711015092006447,
     227598760245112092109955966368591682021903375417044217570816785562208172441882071,
     39010494213632828429545390328540844250940782040186197297759054319638913124404001,
     105447574349453780431304044465137286115523039241948000115058712178873427621752478,
     410597154050855529472439426156721659065276644736237236078370694808579604072704168,
     96678211397975454685847576008833207276704735233894451855767580610445365955872876,
     146937591889463212459312277373409157016855440111593487515798574477691653772617941,
     43496762441055750117184703152485244075162684071412686769863038642801106025960252,
     460235297315704036784654315617054886469906453010467559952960349927098588522827834,
     464702738798902026229161943342059166504720413295054805491367957234783532376172992,
     463617628354371680746465663402153454853470251440813184392068510301423373402812555,
     449631739762830770674813783750832807191235620335274142858458045508470733510243286,
     24856475826043322605840740075301261872563269686916019621425807598129756382070899,
     481691337959102584117123083377627952380665349624897087020568410799108872052060607,
     276308226195938951893663789192441111225205931748890596950581022769476149126792649,
     454374116087888628844024330102780059075489847812792144960890904368169610576865915,
     71239332051866877948009180646111507706617489905692313766750281660518018635324594,
     6643851505143732590729254985664298969802524485760932963379606547776320770362441,
     164329888099397579848332869516580703439859338464925655650330894540632000768303780,
     513394019081152831818133366847685145514612181080118381297770067068477312797690315,
     401867253451643829621416042152485093526013957149475734490212527179109869132776419,
     229612162483213435963337874090534791432180699961233759691582033044217146829816668,
     450266591055739548361331423171465441503528033286851377172755760634426826491572756,
     443372855114227980896898945973611971332167308035117538496909612939042145160286108,
     522730389984191264221821141806922003088610881505322827958561497944317859058100134,
     121300563947513203673998383200341886324718312244833085612935174118601884909384019,
     189787584660579525612978436687897652501722861370941105786356260065374535592160196,
     532451613086223311636712510192765830019127976219270000313887802314961479731037889,
     159807743468137069507638331494937082198711977312029798870936011119022898850211444,
     51367585543490201576113650459151034550662644006009177834126973957810322709813143,
     328537339408620368566102543456414499776663870609664658058245353428332732182023967,
     429784431066407402376083031114232569251389181713449605568936412125242871780104451,
     7655014586746022954936903594669149746431385567766396223291063601044578701538251,
     266082608024559847370802062004922013762276052788227112758222875101451840832841342,
     250447120031570928036598381892777092855953856348430875092981674890606529241417156,
     280227769663969398151708723060645244350572336213484741227849290546853331167322026,
     535246154846136126590223801360174933877839216840448477904506494263700726472935527,
     233369881840374196370868429878303623529117622302974227716944961760550143312652612,
     201377779352363908158279627098767585737171599446684953151129906742674919516370437,
     212946821067386789971243840372886190799081132918547579786588449189384606545742159,
     172950720858499745714648600351639712962851645444605623876638551698004172084056054,
     169881330258620475389135976723547820783919573081927004727106122517394650602912851,
     59494146444374279952292673703654017754659655186698704610900604385820355461598558,
     30129886391525687996510487757195524373406922715404191948288280910320840976430709,
     126214333452130415561494392662102746244700801635485963202172821879024513450916594,
     203382410936460484210570722344978128221310685183666526188665500269881657911836472,
     43230553289325061914440621370750309297232152440614256460905812947247184267031057,
     34597515836845142938250085005327844494399457447154043923868025383981593594621249,
     50118916004803458342]
private theorem chk_zmod_2311_plus :
    checkCycleZMod 2311 1 3 [2, 3, 5, 7, 11] chunks_2311_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_2311_plus :
    ∃ _hp : Fact (Nat.Prime 2311),
      @ExistsCircPerm (ZMod 2311) _ _ (1 : ZMod 2311) :=
  exists_circ_perm_zmod_of 2311 1 3 [2, 3, 5, 7, 11]
    chunks_2311_plus (by norm_num) chk_zmod_2311_plus
private def chunks_2731_minus : List ℕ :=
    [10740228417481048402848810963675672521108717728517742322467872042957661116519147342,
     29508735858633333502688355828616206260878969297700581984686892688137472509602771242,
     11781578401039844066477273737204700339853318842873979336789789711142677008787142804,
     2987634090869019069535785563139633656140767462344447020195528994497284777512630087,
     19090726274412271135150833517359105242401815024271662295659852954668960507573310458,
     13241950345612045161023649699112176629543856290955835832515805750233033766555074774,
     28649704085611028460315196685986862160551738424199775743675550106896246392920734745,
     20209074443159578422177548293073519234748840182841230348994942683326661084364163759,
     26242532027623019115494012370704385027204366941118170317204730781573759048207654276,
     6848629965548207899027835074965224761868800077274250495338907350849383633897788092,
     5797516563023766932627201883875487969723240652130708211905091740453124468928198598,
     8951945772420445459935398477525459744032911752318231079509524613031213618033262078,
     28086214317609524480816009026447067564149768397871031311103896375271428685391055056,
     8985970220203049546141306546316352201905856217164099801148369762790722229258705906,
     6271481161342133704676825975665943536318396725930393166031368539002988582608635796,
     20566435317607891597718241700734226277110187063779568590348192955326173438811824852,
     872284885614383688514106478066324183965409624352674688913020451686567696279933199,
     26570969070023365045218716004477257647871547023541612843849889226303330520923811040,
     11130287361353426073088519366340684268702182913892262693813292271738184975622067285,
     4611350080431930363581080484608885075547376619290277015802222145061623375140352652,
     24378861074840144765578925951882194938181718012298203125010236802519852415800139505,
     13160110549758437380981370635672328417557396123878192925318809036028292946021898249,
     21190507960130386061519532639839916206041750516649693222864001258143562457794620149,
     4308170779225507281959298208102254708101998034866852842674723573611359969071328395,
     2254881946624250426720304074300961836743590811089063882145928280515848736824768650,
     10587247064734190142033910485569015574138035336723324505563666802432132839725223687,
     28959237240015566826468675400910699908963541321917034344540562929317650080369384837,
     2432506191187152773347244691948425684268166058359950290660021435024824880294928072,
     16616886784745935581547858730078672930065315738747556765327888749015522223026500147,
     13093039800947990372405500658855934194455070030067968304369141232612265000625259989,
     23824440674771397924020114351073867954504717950836110741235467804841381883646590631,
     26312859715827601187611227062601443862879264728464944934505711678119972556171858454,
     110834163984212030341468060976941187229547339874300327340844487280760417929495652,
     26305878008358035050292660790042014561370555898923781018197521722331591325345520578,
     3723818314576591289818292130888645893233346440335447237922624691001102882320010386,
     19442037080055091118228005068957238239873262706557411488811204591349506179254543319,
     16259390829903575182818239686108675463554622092430138555344811924641518988146455779,
     21940947929323047311357231116592926452431212792083336985546288983086563386803909520,
     1826317242965626133627650685279102618729926397519271874789657823567605884101807407,
     29107012679563244896386625968043511242867706880783160389831638354877234629302341630,
     16590995779736706569279947094770602193027733127983641529123244690108401197808894117,
     8765078072816986766285187670755615398113263525023079315783827702412178219258017313,
     17510008116887900988353124016733249759745606978195754559917175116382210537789286103,
     7049211026054158657691349685185851885739051966565892282026855045032320009671546337,
     18053685244406278748681300239302027774561452495724514328396987996864344974097569588,
     10514264901111457691780018591581377216332155538984340289327732157787632240769167354,
     6234318729090317127219053951839456536708483575896868969816757465018238849679040038,
     25227576379293291060343989758803609694258167637721144522139606845106378931715728875,
     961089178128852233939959363368202898219906164394071383948494483568706337669423497,
     15632791722879959769281497952455061914888933071833750302959522632513317666527249010,
     4481765978596228285286615042266402820544828514889666817349688449147477780392586886,
     14607845605476775535484594865762857226388145106126545648056921751694269004955388036,
     27291881480363869548980883177844362630477171138815427914380633810594720869193554600,
     17390164568020874491422133789741693543504426192185574986724092789510052532930898754,
     10102576252743707987195838284667584083545326688927637677880494562205587128625221276,
     25340835565563196383858037315810054992528019239503612345018890794826647751080330888,
     19620503275642295527163343053161219854183328964779724204887284672836618578995224126,
     25140104566498941824529939232157176089282934657178971562418105233763595956039006665,
     10249598362626692595491502081690841991179039045604880531351224845413587936786139743,
     20672621622616618362515875293429926952172078777476686169767701966351742370497434178,
     6641025105736931963695755853991890136339176694468171826457223337796921345801868222,
     7892724712498282298375002975267461141059274993290707943513087622454286097543201369,
     6990472275817929143859282071513900860944538708921344485882514206046838906496725567,
     27434680281714418875987836755896636268695277003428899131194615027886172785091580833,
     29019269168199587463010602066320439012508653808355692505248519205272328895097291783,
     7271238946165140870075352188650860535045277959094354180946822953595935945132242839,
     243610406141859496088682241493213972415209246144228778497196791691664598467036780,
     1577269441036129797165175467754919175547153201363623880793980368575604525845106301,
     25763813748027368097814669115134485513669967955728739452734731918650171366829797672,
     8657355867724000871371697065348226821010546434733757279229748979018446619807560858,
     8490121438481420456898425782149018038619763301458380548560917783810792066591991247,
     2765248900748891651787247817086511539407291599295084995781732040154646320552489660,
     10376189261466063892803155504343087591726148538975399440410248839000813990107237535,
     15253948305623239381703895080675524168064962032602579837957617305017511108282848921,
     2396887966177293153210673472186958445812080203977180602051912948986567446391085066,
     3867276012175786551318478186243561753115158449352544651663313255035089916544387102,
     9395148547770428046206199587877967716831194290199997845929823063882045419071606624,
     10307565627766701151431741768997185844138268931732558818909061045968652722313059338,
     28654817169621984731550632880456897478940427523307254854140876399383709014737292519,
     4642241107957350965296764855718574573847140324624957153362460000262152198797262821,
     11578615059108197589731449288826928871300288928397963646551019640067584004262834954,
     1751440352817906792913359214011367270550469388849212889156716121730683279035936488,
     15360132703375139340726952091452699356647338336058079664379257216331616612929664840,
     27670565997973871130816091327698705969615454089768579272482344466100620482587851642,
     27190669647593505870462636663237961975498716329727659461681985072683441697252085814,
     17033705189342952046394770057678693315434652921854873356341569319476757653368656913,
     9912374193133010167094941179020772970874765982777530621926361017530595617402049426,
     2343835177828045554706594176740418426285193339470299765791642984505100332113735357,
     3102722450656747593514746715901172080741115066573898531756562235646463157219202951,
     5806978869904407004134832385645264797489743789152817666487717939716836941440153277,
     2625196960004802452249359762017585553488572601672226634876861881166462045205235945,
     13404291697183518575572708160291086295710631753092731489668158735226968610625032916,
     22108579736545713608126345992278524460649065525251603504306343074465656536431858153,
     11607390996555692009064808021018946506307744965293993380739590350461048632904175025,
     28329366207750023078470438173533537663932289615654157247875793393080184252668703358,
     16191000029321720199841441707960503676151017574511192857410687659722273349731928304,
     12978998277887746148838602042272682116183057908591701642994973466929400447166858124,
     7784226247805220643411273658115636494541892644643365764030261782519954872062546183,
     19188855612022160079914538478767579608351022101712844588753065026560240282742955327,
     11091492779470367237585984501626829719795487677066007680003356848484783962214067702,
     3969980242769920818912755208694539377147084500410223430536965149802183661474755934,
     22154557837636849475716873926918634751552467816681383070162643273298768335953830738,
     11086253716890680636972290873886305864043481727561651492144362923618496478691686078,
     930304555374487394942680799283022925826619727582324735451152791453865124856755127,
     24281955292915763467298427304017066584777980255508913558743764196431786218558132066,
     3999493955668179718006430409377031246032579799750935970329419676266203865859287451,
     26718852789280153097760943145241967711363825578427847802647142273132731345286801979,
     14616706051202612490331245157458400884478764394627683591296820471932041230962756426,
     9359906722975332091032294825475794408747678098607440058648464687105708020480135392,
     7244218456094364965971512365660872250073672203924046789878320714958110457770915311,
     14912126116285197757467217873058993921665063035541666847765230245679833124522981692,
     2725232634725534427050277579998550815086922031457363540308976897391821331407128547,
     18931823163032512612713157996796655881943494117331858001227166745776483588438257166,
     52791621032257202562401028505910011110555674221524561130314381]
private theorem chk_zmod_2731_minus :
    checkCycleZMod 2731 2730 3 [2, 3, 5, 7, 13] chunks_2731_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_2731_minus :
    ∃ _hp : Fact (Nat.Prime 2731),
      @ExistsCircPerm (ZMod 2731) _ _ (2730 : ZMod 2731) :=
  exists_circ_perm_zmod_of 2731 2730 3 [2, 3, 5, 7, 13]
    chunks_2731_minus (by norm_num) chk_zmod_2731_minus
private def chunks_2731_plus : List ℕ :=
    [7483227234057740928196172849391646849550823329990527842243045144595895477007602855,
     12819704566690120557147327709286091567318971998937852215222813522212898407347357120,
     16538843965435201449916064765409495891903295540387509130733831197723721651129446314,
     17476278479183988980384597413102524714216657083528193049006448698716431375969789518,
     4224927162681746174293122935744157020014005673720009150106275154360907576202298581,
     12366252303919203048532672215673397434419081678012425453321704860018863785183557212,
     11914570743145949777916900286236261452950571853171321002378292833532889487331219624,
     20650082235165895325928951877111615532864448275482071287103849675640439382991710653,
     5601195877869926886218826059892958693672937591910032943540452194929032036703517826,
     16561227219630028553126646080383513990131624206650268312490451759105977830013238716,
     13027754026306874879301652238969821438375158168680838965191773274559144373307440669,
     29403866374612565631528574000293539523624882546919001259972405707189841798054859989,
     20639927961674785123177055373259115018320732140945937135064526778684827340319370107,
     14474262426264210517351888183910883344377782324097421558946651260807380529381412779,
     18285874342066481104525753416143540536881093082252790249865189381554136026462660025,
     15706673960337906755471194817070542214327804140294503388423307429969178163800062085,
     2811003491184052496573566455320357722327312873136011418265711883636994919439749761,
     11682401200885320992257581023372045064357657963925201518969971681760260333687766381,
     11967030148786144142997140923691068164267328751799587104680061213283800108147658697,
     5164890078308705933325288852839047370933567735406930268430741888221842471952535358,
     11948978908537581950748355230791667181459007795337833646752101404477125048139878764,
     21975232772620219495409147088946175749267505026871456959953440993056652488305439829,
     13945399211684591952032815583946278374580518104209061574210748048688920434558428887,
     23837836217239477477336626145537483395034737454710219366684833098090707145497736469,
     27447286811450198737523857130772790557192356821098521421802859093874877594079400288,
     668106449910394287336701573832746059220090163886249516350114982465451924602250796,
     10286503871038525929147067185644010973775465453237529302994863136543822250004050283,
     29364321232930429238902766052093171870124022353789832003888366115069997594936554109,
     20714461461102697322815339903845546000592992949427275321222681800011217728340415767,
     1371192380236666108649157291578255805217206947229981338373683019682369386881997422,
     2768360102126133961170203514708733856795022090560371064002560124164939760235829366,
     652365087187222054109187505701578928957202134620787809403045682300405513081630927,
     29015471429834358392882400016547093528810055564454704055879843246706462235904865075,
     26268773061233292509379879021877055954971117022689760631656130328128382722459636468,
     23183560181987120386402077135884977022662826833969683778611547857727647345263094238,
     20288761552835146978514199462803756490193886750287600386280763590443711962796580261,
     10854691204528200017222050038011433756522367723408326714145720014169687644255708063,
     22676006491660893063331266441691592784683551299257885869822807193639888493724011953,
     26569088471649065265148609776557519299854157642634918631987771047866365183271133348,
     9736679450821502112492192328378489234420889498555231951964702883440818889303408270,
     10318824168125064817468007007806117483307801707787559308117426890368837132244218858,
     5284993767717349258865368698908593554653378867843511912154927303665171748198231242,
     23859629651443942720216668199030946921722014078225515767923321097118733040872609784,
     10261369620182325708695026683854615336876370961921326537309707962709898417863210952,
     23758992233339399987765084774419217274421353556507060757418485449719136855902390326,
     3293276062093697832081895416081408369159183305441087505689234405770311486707491790,
     5041332604958437494208224205045775008396039059861536933389877823998079409786842846,
     29271950966481875527284047682860976250947352633211134876989704507976636335158986227,
     13303016730357711099946958766826818351157066339951046988421087273557376102424228445,
     26758790810568370742364817092142016599283675045430909552060107663087916025381129134,
     5747236204013619596183630430659868845662103861810514964536944111556757419142195983,
     29479667872046038578066179878506517937857709553462646089846789884092581454966851282,
     22748471033809879419322032931724019280014076353906647586856828114884822180916831934,
     20124894995669447242883298739517507117586401134794051411438926711271371619794636230,
     28089474834990355563366232824649193451651984214048841226658624395673578181329632819,
     20040458300215463893667873150989815881088278326909947063093876982825914886396633709,
     1420374437703212487943165738001974568006834533568083478644641964864219020589092048,
     7106716450153099509054242489641317352542467923354187499512012275351561707957546498,
     6764292867475589159269655916270573773307966614872482243480585540762101954260509668,
     9998038459548160595399291260647662817283630754996061386514867123215605322117583335,
     636971054549164241516380427511357976249499320708568345494539290860371103210154805,
     18690620111106965709858171661278012978850755413616886480656647035293313883948666770,
     15893367555496670751077342480639284936948190169826411278794291652337256443390200316,
     19496753995816806038204237555385663246615515695373877906127993587433254872760035028,
     29205616321364958605096025177266106775353893371072988819038502628987606171382565499,
     8260314564482242135438761212928504920134350773257913696542746994667610802552550262,
     5723160701599964283799594917446572021267273536911234172387666977161377498063332372,
     19241743969541039635126544670522419729240611436464806067427488802552496668687317228,
     6266690532368488260021978735389188184667089478722869268604456903627512757073835543,
     22417893619384850483007276494021190091023593317795626656763568606037543026183108794,
     17846562804985942960912447143528491585683174472337349384870587635529405392928167102,
     16823734415988251742267058772655447113339625701631050300298590786558075337999687074,
     5339279332157474881921213434957515270674923675682824608603836754669779144761762989,
     11059334575544072941628309491003578867708670862500858143174612508388648876372848490,
     12183680717131973235194958191552110993660184073948758438069167807867685615487680984,
     22113483202160343872908075848726128759889963453801594825287245897459527946976145855,
     13486391753271293216653913942737877262663840216183535570291990845867923037943433150,
     12306961925720905971987876285852476927733430593537399916062223781440296967064395920,
     3610814741903013602786926969120361676384748760908513133307710623035906445912833437,
     8003832927209112826526472752848783184902292670364281013255137818595111730681735699,
     5433581908510801073476330191809028804290462750836715475289679106062077317986439713,
     6009184761227802976622181005853310811648473988035776574375327307719589510306742200,
     26264674943908670977095749050775315084970676560025078410217773164279657478957842757,
     26786240658470793323338644304549534701173786997927675136019054849267223843710302606,
     7743589140438371928583266843345221685394679729806345203372367528518134349395554682,
     10149597679834600582603871381999649183526909428075753410784372269120917742975814808,
     425287082910576881764294217427962158041463073531228529063291269648246684717802048,
     503157896351356194646007449777923341160114059908087945236697575186614080057132874,
     23507664637990828503706967266982770113184807040603006965914085820324413458097224735,
     14940131014791276826347109162153931637618442722676480471380561819916217135105162047,
     20542373628419451347183550481339325829143133927793019394014013348593576608669475230,
     7307611713580764629096017260377387937764271932906000844074024000935524652064830658,
     11320501694101227665581082408242245411183017946135666049976464165580936557850131261,
     20842471468160979552297393028368453244249713985552385835359751534576557279247914416,
     5635994026939585188369745594626654311588260628539325525203564270684159683853064003,
     5127692810242079397044566313598871144633073981759055698198468516349459038422372230,
     419370337318238885735195010561887128380029665455075171474937946585186731415571111,
     17955944993873870380857152248756629205617732356590574047061093214390443517541340960,
     6497179912659094817777541902115979783457160042743318434571066199802477781149126389,
     26971289611979531560163006445410220464983557914278301401598547552883935016663071714,
     16291827524465063994557907277170292668602114818841623977417781169168167991136934120,
     7658839718154334223890309229387682747103883705594511698508566919456313358132558499,
     27085264974275711889326224251709171296724051413839847621681749578385018123605838131,
     4863712550005867876613181148639153372729186849973204916405304683330241714852492603,
     27219762772352506973961442433551645894835523641418553594892316397908468083992277095,
     26198226985582322329668257658224851456698838787757570860280731699407558276728487481,
     21292113606172209965189888146272693042348052808217040706264015741832190603040307039,
     12707571640152893319413173499713326252957280101172313508966265901521628629323882779,
     5971153516089532106286193536981056189486742038670289696300350797847870405202547726,
     24029551665516783969325550973840141515857675611384658738529749083266511204126818601,
     21960106524277323784788917635174155945935023918983044131635992050774490299492467321,
     28246225655643693201528726792013732783245440015228370201751906699885443154683374577,
     10936373386501181851871044665684211634530247963702342868400769216109260763968986676,
     34125851130741016195675842821901743268445644151865014671563365]
private theorem chk_zmod_2731_plus :
    checkCycleZMod 2731 1 3 [2, 3, 5, 7, 13] chunks_2731_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_2731_plus :
    ∃ _hp : Fact (Nat.Prime 2731),
      @ExistsCircPerm (ZMod 2731) _ _ (1 : ZMod 2731) :=
  exists_circ_perm_zmod_of 2731 1 3 [2, 3, 5, 7, 13]
    chunks_2731_plus (by norm_num) chk_zmod_2731_plus
private def chunks_3571_minus : List ℕ :=
    [3104480062857841325084135520390529008994935369418893088755474563708030140715637497236,
     15625572438048663626833521303513878288436109694706698348450179843542034925491748786006,
     13685386287514990430339950947042264282295746130751922021438368277604577052933026328585,
     9744570001741440167838215882612939850573158561685800414802183568493668883209151305059,
     11915758546129354073791915794255859358875761034106848411614157622899658341246675615460,
     2625972068409024523864687451044933577511983044945944412665603000464617425348955176147,
     9337350029601083391872314568350724674562177068914771191461531731150118354050532333537,
     4237362944126022795823762947841548872744888949722199421761063191236306813224539612332,
     5461714601011676582341907385962077833384528545285675197286969957541732451716407629550,
     13542726599864897595425486094792732590676451553397959147930790493989420669000818896807,
     12947227407613932993835889186691030368688083567088611226606066373234683432746026062162,
     9393313865450682260741738602604688424139208721346097247727073499943683438004408796198,
     1008487779886419943579009774036048781757152977307422076381436767855317492868658915584,
     3157261843041177457035338630459936943606661912380892019377060495515473393303476792199,
     17010254136019137783462651673886304664062131268670016873179999591216656437157089039742,
     16991171443222827655275910286877781578174572913728757726494884047181972887879676952860,
     4349737866740663640242676362647447210768844308275885706807970957390127476837872485856,
     6626103646415868263928518396706569129102030943951950049538345142814814015992699754888,
     12516796442948523866344575063352549252124741219055310378476446428483563335193351234438,
     7389835633995072537699600378390349039890141658240866424189355565222311258061935063679,
     1977620606233051145009379650566480854645214893268591696828144664123163448168583953388,
     9153729790551758410461791388950265069338625937733231162497958787472101008544038033928,
     9739082078039864215016292434155411851786056693535670282790284788030459453349990061887,
     15080642836304951991568157277029226408421371243664279331491843370586251737954516177959,
     12013370797107717537904158229968710822385114905279125209271019945642357735855777076939,
     15898889981009625229182433655772459373591476040408265763569790124031862330043826256508,
     12621444391421718966564632588296126925714642170379745442175909093820188446478000572622,
     2371593517802296875762380342246108622829018636812810897605926150929613278533510960635,
     10826342470422000875902011283555173399880369395721980867205686888868737554454133933612,
     11389133265857352078699310191180440212171313207437007892682708973941358695868692151139,
     10986554474454467112137831937649174852500755049526404130398713003810936994970879681596,
     9079343190990328679453377444039267431252875586686474823898801674875488082112484855509,
     11336859792506126304795457717304572023581495254886716078687597393773797800547490824446,
     11599035554954601370832866319679533852241877627903302801143800473825340493851326590933,
     16051985421672000666883672405777014400737994511781481535554747564157744151679429645954,
     2936025068087025521298937924984171360835565650723379858826992289762544196938396946943,
     12810823737648522238760934614703184335854421620468396089817520430381101500891870280801,
     9638259586658600315991532209953790266452114614790400153912195176421771781083869985764,
     9864913287887949388852999961878313380031958345586454702803719829881228016082566129676,
     15889704183947031644616514308933844131360828768766723641557219495578486799805798382373,
     14936280546151936260651036029102443185086495812078951545142441404628286362352147102948,
     12807989999697598151110261640524205275791243949565743062190915521702553280834935433618,
     1828727660527041987485568141379673448315287134603458764870738222766773110140746641411,
     9208309777905085232355249771621013519378705023705520978189403787306479784315732399837,
     2228400252640492634265441192455196550793300147006019037988872781440599750512525818509,
     2486025453318792172271263229938809238585082131726971488242151369806003770469917194241,
     11129596668178108883300185418251678002397518810047196257664241085192046737860496347146,
     10888961640781837489686352711473641724299432698213866360702810030847346771299111663851,
     10175973096786136297859927032305300650129766017729579963412748548580267971398472385235,
     3041278717353461080438568275062295467650150880939906109230627823856081869628562827367,
     11487598952367576828684325090802923050870893497388559663484898722098099495131211367812,
     16645257098607235720307481718604650416737559353703772987696725019152534361502122200747,
     12885424837603615500544898469847219108055443126643691425030050495277539204498928879034,
     488132048441869964542606324352522078818428041824855584032954487643686237101145367921,
     13928200440915734885094344144646084276023730385689171116501845359047577773282329683694,
     8971516413843945605876594861463777675048370034255232301941318046052143663711628530599,
     10100837471553401508006612094343062433951540895042697951952601480267259540474304864584,
     4903938653993742242721031595656113491226445449193009664159807639895448010283993863235,
     6730971094569834925865724623585385881311151154825183785131330263456613905174947252983,
     13630688713343116858254806602949656658858543960546442926135612136574048118749378028277,
     11366449561408893619791153314389935586371611552054041775741808806398443076116334377306,
     1555213943092313982382766408245431468707776946536855808187446233002064076965374156166,
     8149965122298657683888344131268512751690474398979765754505617196888134106998388120449,
     11983952321633096844443915665124782196711270752501092219375709813676307410231119554389,
     5729622089922114444189736613871475221045046611571118584606145510592047441618611270408,
     5742450192233814926959392695949488932384861650287738065641979320156379880411654041255,
     17703910675539410921217966430522332905851591709755106484533513218215753042446446397070,
     7071714671016355830184557074769532933303136359111712940693942680628654715556047186188,
     17782182797844866428567214288553162372125413411430654744497567645586122230211007312629,
     4862154540715484290226602400950340469365192445410130651200337224127717262921695073774,
     2335556914932470232695143565788499814436802367048177128938244922539961579334021646181,
     2458129971987689098713955116664655403972710472405052873162765336736028807700655014959,
     14036043484565024456422345032694897793623049631137836698130331043110693336761905885500,
     13695938918693062337084140263112772758272782912173472315530412871975933789355305627365,
     12864408715913197378979910173237714227404457454216019092244835813540021470625059352474,
     13174487599455775852104726258541928190263243015795930376493993880458586386113004861180,
     1969504915518157970807516459167762499190642402122371378797504905083129615818822049958,
     3115449839310943508060412838030098262087716496114707768933918877069070859716333978140,
     6462166471648220155635562869015224092203030611439941161792220100870564487322353654839,
     18340825373519896557830262890117297137954548389784539322392912657395671971315517521253,
     18049903775027279296558144430030734351588704216019254752887634674621180438258234929219,
     1724904388247743415278435948369850198604410520735645543072651355053194571597085800699,
     17280624427640160400294175092161100908112590979540773261310920131624859354901020148712,
     5332342370855248459350319685122777749678978286695207751058430637275962466825463601754,
     294751122424564992203945755858919800115172833087648302188040183547793347688156522013,
     14200554707116426880407897104498637733968544621080755268117385877928085281709670930198,
     611733056253703279060577052375574502293750235901484294374834483155666086728384665128,
     4566120238050905292847489430918958627206793957629559876248195958959891458203047540976,
     6801785913900107591641989286369251693652518737818425321874357118718068101370438497681,
     15738989948593747469379027104431114952622664181421193090844982857266653237823664872773,
     1923351277204663980561501743791263397985575044839130888647532883404361973435485401103,
     991471857265775387759238863304858682887897647089967605008835831889944622528802274566,
     11062014358058589034530183254313861418764087176178135434306384243967481206443948516936,
     13540153978175379021705238279811907487077792689435674987333286032424839508975990738816,
     3668493452321805676530727277132869507771687699402662405367502084549329142308223247164,
     4429988258188903619441048083141222009011606786881656833917159687882896679131798979909,
     3717939675254216431119151611703777999222767366098265287626360403796975960883155423339,
     15909133487098699405946924922183965586598022883676874014036898748591544567895599894412,
     8962478068595732505563574958920053850029175083416657105606090431172548903450908301294,
     12413995627041375626982934352645376502655942505599037754103885556190001568310682630522,
     14958546241558368565396197428145605292223103258177417545024618065681769002099223122164,
     3678832048425997289692026805297731204922742890191766586340721820085567104370256363763,
     192672677908166829251511206882337173082708439040779368053989349673150305762751857205,
     17755432355708321502860498499358839494557973614066288337581211371328733385602259385499,
     2979737772216544831051849489568401670645055819175739980763986245129910558719450698515,
     17934939595121252181537645559294390237567946628196012961730775743041724628499406094355,
     14665229607568160250381812233004349280884078885809924385720725730548365728949405691089,
     15105246446322394859963497478255345311610909733006243431640197872415944396928679394358,
     7935253842308285527694456040813537990378901358843817734006214194241743876886100385325,
     6673065566311626216812470006568083294651842989921580377551321892188180614490198699569,
     9986637371883611977793790248942923451660405320570028965513496100310288533504226832084,
     3509270795398821516146422372240237368867239180634575967665353618501095891984157476076,
     15089694824008313695159530476058948645735959635238852619111971650009891303202097722960,
     11534365571187603733839858985300306992350446046500084896599557150907345294371478452729,
     9240136055881542749253288294545014407540281292315901793703393548757452413888053079347,
     12211162941493905955419098406323434956065617429802069664700342649843468341244419799036,
     6788292418926898871630171208079780510426081846586944517160727382880438945496588712737,
     18287492229564565676983102439650967416194010444614882339274632283097183967806156304377,
     10630145561017043473476753784817776256654734796392283419201193383214052061829901659378,
     946551383810042069857296058973663357016524053507841765704800428082108117265406482696,
     7668495530224381044962312310685483183386191143458438636476488619221235825260073320097,
     15939022135426105194203394474872842766497309747381442738358758319978514776533276878906,
     1380711556735088087434103985257693720063920492078034831297612820061541839704853734585,
     8894043686219527573341235964075551914343336615067420953946254261686571705099012421557,
     11934177626476879681199468048425124516258715737421137710535754240844310276411568924561,
     7757550080241837958412378839280167270852176121490573396719922802917319218813882706383,
     15160157627296426783539344256230635735866752843742132309962744480317309260718342158122,
     18373830879436822004569289533996191081546113635404610233632456917369542026398890078308,
     17333123152892875450095565864612561317686147631286515309235758800137171285699251546322,
     1896740432286703885270493820945982772183330234734362472839960070121442886582022616340,
     11684541758091439950181302018493974662166066396986047788034844888169769997477368800857,
     13853175219429258482626373002576697410688235435056949486886100171319517940446002516628,
     2088144450771220941207191319908969926853924021092160452423825293825962976997273744925,
     8693842226227644490691312869855697578845209152919242183928513417757091840262761076944,
     12405149538997959998836082884358659203411072860650408250034125371368229305742139076168,
     6331941543887291759401844583968218272141112854355623332699313506314191014564014200397,
     11835589033739928184881455076523665641697852168506688613542503427586208598423341635072,
     8234024215114388488279213269225284440321170195136567310456586419205996435484580223210,
     8061975815712009355159208650297903580972406022443654939790676086503933343876179894202,
     826281613410656151961672812042961811377439636844231926946346781553286944907603642279,
     14257920035277181170685829678994967043992316411950090834635175152300077303675819190944,
     5876023825294712364132918925192442732008360144587226498665814460389761412527719915381,
     1861192363278309489393077690169475077374520422991753119901822762701032719969812547352,
     17341345489649777110850900913305133824399063740331322409343500287815349562294570585773,
     17124911788519209774049191747816820708193183156484548121951518978759880551193662532889,
     6085902759690791625004950846184883037800327710052439721170237058536828570341901324339,
     3431216768032612268795377150995862835948885225397554047678103096354904700039699976335,
     6332920538300261145116473654547489394570727848885121356360367919747979446347037230300,
     4706813040584521761781205731233425788447136632855862205097122224]
private theorem chk_zmod_3571_minus :
    checkCycleZMod 3571 3570 2 [2, 3, 5, 7, 17] chunks_3571_minus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_3571_minus :
    ∃ _hp : Fact (Nat.Prime 3571),
      @ExistsCircPerm (ZMod 3571) _ _ (3570 : ZMod 3571) :=
  exists_circ_perm_zmod_of 3571 3570 2 [2, 3, 5, 7, 17]
    chunks_3571_minus (by norm_num) chk_zmod_3571_minus
private def chunks_3571_plus : List ℕ :=
    [1692221193767946876657571342307971154312441983638118008578954613280049615380822558247,
     7491786925915548813301161708226493671686575656447029907616773182744950674421021355012,
     3097501475279483720149550085980729049615883213237682862976634431356995227028578753493,
     15590078636417907848999376189185929406188659793067090056915395427993606074012134007900,
     1387952411633913917104884224321659579723572913815791298224536671402283937584591886290,
     7602718481666770435828586334696614702728417831797847969010561565336538915028398098264,
     16742953295024372054983015989424854607075416843032581482670637544492299145521369808004,
     16590144926149011230437045437311768861036545042557155704783379354393325857118465113201,
     2513146702976219278083545495734627601861588096801913897823698564633701008086263340861,
     10281363459420783371710805172839867042348504483721719042764299338441663818512520872225,
     17248727438121250319550832161898491131465715730743615513323794777071359812872589938220,
     5652913043426074824247706424581078664688972672228471184223564353752735881013889252628,
     12522844351904713376146953135364826404119276619034638283139950795811404696385881670825,
     13274466359336665283537649251084471174565853939876525568545524990108367583096053447232,
     17905227495791692919082826255248267073664056481351019697094990565489149757121007730762,
     6838105367608228450671341041457599395833184194257427201541859261676235167441038937180,
     7245828067424601002642965772025994875818065150634211407135753905431024130805339859752,
     17277340152120659342034320948607040059063618677032342643498864919103596884604599446321,
     14855715988375248454815524784817513664837086040921183472811209673313174665076624246765,
     17932680019707893567676770874226766141955920018446229144983704004921915255439346132865,
     8420105506624737650185200085468160863367121302681718230807573936146127911753837242491,
     5287826937144525607945224642624434629980103911612627935614092337551575458220236406226,
     10893360536474256351437061566165748551971279109709297851714430368713523267258944872989,
     4350004382566586260282212020906405014516143589363228243366587112008667409169635107396,
     11989692204364992674400841072834993381368547309224222700991276725778818888146265754528,
     16381050090917966709660228571369945513173823862178809407206447540776192060289959142837,
     15444375166270968812839085226453059222231912964122154952988439657373722261800999533776,
     3230860931702174397913293514057221179938503919193108209619448707400113062825250390075,
     11513210096091729955306368941318346793375227685941725933648394916472643487775993772778,
     9064181853019153180523341495008882783439669395655155950992793976479784224070521857668,
     3074148455766854706619069564986063299142359026550230596802051530923913727920842851616,
     10059468733161359985974147601351547039105762566177657559324311152274553827607595087675,
     10920925496188484244146425580361170866423350097347437375938311143047950128892675751226,
     10833602764370462068036029817637410327342023694616537672559063937416470938694919285989,
     9694115320030433222113690681970197970438995652789604720792820060619688422285497663550,
     11825733653457852666198419020359294560555301592659611812761830108274174879321865291677,
     10511835081955028832596386207399542025298265861583415438506935904825858252070042424140,
     8560066031337031548233238565984994489403778304825657350717865577812871526912695726655,
     12566584662997116080261145050156567589152123651520566087060398260407462865382971064570,
     15292918727210741278270424472410816338465490515874893151206446553764152221213214179688,
     15460619752521020517016872630872166311680530915152017646157173236440378153788141187111,
     10895701548619294362304512060692497376597613495181462863249161598984880419883954264914,
     8722995551754174386414247271694637297421379734317974787031334095854657524258159590509,
     13597613617424788770656263392469809210269176752510759514119767264745254953644538762095,
     13398668685297015076891423115750216117135447249751052338920278373361187085523054795872,
     12858694200388988825922007168814160697555524364589229703292906470211544579052594387537,
     11528168031303751254182254240607624544546974292398728091888804857085639710566354667382,
     1150226622115855608864338836482538358263002058676027300315990734187627406382329687781,
     13764769613784463247507211130921292300024187090694388389484608529524987235656568126959,
     288213192784343268398815193507004685140124402668359171838298332876530516152203766164,
     16909851556350756278064713824322287973081210967236977124937485231900905593112816155183,
     4337669621005282657030506028545917428521501598806257269092533286715957465322248891052,
     10627613203753926926222265881299000294084735224538827574171336900451928031141605240769,
     4464825666224929090780797549950098575602877189554452815617967634113235862067665942171,
     7159391870546881518397774018598429119943273461112768331848918665734832684868305593835,
     9745373362305901349516251319077145596340026160897010330731559704972169002238204810870,
     9153743461222290924329411988692095668240235933767110404075780713812629621829201448598,
     16914065572245148416390796180205304478402585187761980379294145271987149157869945952543,
     11420431093298024756520747972201761832523446223310433590320509313126739942905794437088,
     11693431433258077760240977049863640384565325738740571658512798846728390345737594035186,
     13604639158546658739695378599211976169118881988000032934350259269715324768570220083957,
     7456430422750051631817047936542426028566033593316647662275493010284615495741105893212,
     10245338315659741244317873607844146471458455951776294931451920722083922998123616021668,
     4049799848458499806984108291739454776508469239338722213191950202611810268175901283248,
     8373226611351324902685772824937389846774167977587750639438216980710101822454427174257,
     15880552134315867881106573295237563563726243759032506392746560668434620571680696135297,
     1145567218445880285187996508302767212677193407771900332153944221053608780865113015040,
     10119074637684297499179561341111363035916428008269741584713124510049471520328655009606,
     6587300408919582488255239304203010627718696944701497579477893405447302991420118010228,
     5340773822996158312990755278328081070616623595497933386844624449990723353914982401298,
     7373873067101444996253551775438175678114365672095358897010360308650381060298485641277,
     15717981862318664970149028312081035186719095959743929108698193159737214857553816823745,
     6538621849652670202210358248601297810435874760612418168511893931708119264022255158491,
     14417721804734529315360242261586882133476053010879589998972938030925405579230480333160,
     15053549019676678135314719603538101524530940860298416539242789913923107838156386113324,
     11931512835471565613154625814751792994545822310209972269784615574266257351220458102985,
     3066762868453076014690651948774752005976791111306772449560704355110772494390412742717,
     15739253608025336796348651984791570501194418137312983018554266741986260461996746586893,
     3496563318860736749279809618063603984540862257374453718800478144202969660102602224953,
     9319397332832073520839488027651874367926368652686528259958090424485352265110000494105,
     11898662946949495716000384878938502385630515527106183421080099475042941279051779823886,
     12368821400402576266143652755907389320353880991334994816530910400468618003018136447643,
     276933776178029470973304466953559038868270389540199034054877594701091517631897964686,
     12601593246599432833438480062831699768923308009225288976819082150593807059521805961532,
     2141081685738274415483095057397205550617246495264872597999774828021449120816637353864,
     17753877706325298457001464347940105439131564158343609507327362268723870424989498471947,
     6031700283940491649046026197819052326030743707973660801795757709635934692707401193355,
     8096358295256976520174196889101517611828609588293492194753943360939717973119637363465,
     7325057385628838452693158664067293601833811024450338494048904275176271264246070594698,
     9513897655653523133653601535542951270434701319443296472356843404532448279346972377579,
     15388103546990433291112311445274123242845867220529355628141939230432950056419618914284,
     3007603974052918556214507617317827357529662766702342595410083892365175594023292438893,
     15436470500167528160028305322188643948289733487749044927842577155508059035651375490259,
     16547949971327118785268321202890754715014100362693995753340680903606583542819172340919,
     7633440354236584787090028152334912523031861206918063786055210389143871725809535333078,
     4877518978944021593266162363260994376742787014653641053280067872742311499700419623029,
     1093570923467606282725542467834020465582599436841378654915163734746323362987571447172,
     5401229785922790686569233831665420505517634147812284023342867013177733044168455289656,
     3250893978269565999937273300901160894289026294229330127460177489654490264417306021127,
     939780541594465116064348364602819262953882639867321395184027042395308999725727306555,
     15898407337076399290932488667441903451008434135772997430179491842100972356138472908837,
     17031886625163298915809527147032743524932775165942204460767382091672387790576804683393,
     8819321899154838623650293707574499743450089074052206177624664873849446598790224168025,
     3331394797953809759071588996628812068689411694745576011346406541495068561246084236526,
     11554127857799640194368335576415849053693745913439109020639864606370461582147767357460,
     8144651363208927457741945346313147727772422311560868947164887487166475806990407106903,
     4022591364185025667894230711696720150158927614082618256076481179734872461637176693248,
     15805060123703736913031645224655805034437367557375149457612532677599436545325701528777,
     2736105410808078511097236062891503871745476552999726978291909109598517045629930541240,
     1242197018662372060840282552984187036017389645732732180533555619773292495731682250024,
     7427858063345656538142715450542343502113229483035284431285695334508604629242621916283,
     8948793666441613021843197341806026663109185290169013564973726432104620995289819197563,
     17041812369721474956323447400824490236354081498444862738127489942723007948971878374289,
     13580809531133850660909814840523383829962981061706763842164047736843936692975152788697,
     14103923258640711578352454764129209500733937921373085840086863771916059809438975996196,
     7775353528251102726663440430263701163360438816979575057770537419071276773598772217826,
     15781620756642196755747756573549559641918772995747783637274949281725481852997440225796,
     659687133298113942683673828419281246941915395575030292804530569486565695779445744567,
     16149535931434543356231732977761831789466677904700825148804846031450023575180272651247,
     3110782911570677930275675880672543646302153668662160663499924317536007131199268911680,
     10903214403403238568457193350098524007952703498185434033728031876252480971230567918631,
     15151218011190079181974890662786966185390840892782140548027642882790532046664439678197,
     7936056545161108385963098605549586839260373905695061403695697159003746747515734620549,
     7012025986967086899493759828546618730331034933461827953518415173039317161978380469854,
     12421638823192896771056211616925307086229976865160972526508194040307437338571838299376,
     17172264243102728878791863793524593534412918810667946757924595566317213703618995875044,
     15975671841854055081949854201520334482356542033221198548957055641240508604651207495733,
     13153463211724118300289302536977415539305327213078769382499111424933038492414774180512,
     12781882385205148853894836965662981112292830650066911262145635177307591608272427772301,
     11863712798565493230731125354603549837453346544034743332894342261887702630836342251698,
     6256141919230797708927130102935556962097348998125289580651950151751018866901583870950,
     1515218821573152898336397630407930540810332471327819858225293158601561504870076186184,
     17022894338819761589684697928664623430205833392529849803740168003255471598716416938410,
     2236716837030786491568990169255208937267103673029305858338561704077276088264843267313,
     2016610316299434122355023115005879070816569646822382047845877979666694318882022952526,
     13812719314803411716884427842125485188249784484674754350713473015501636883128349840348,
     18188045455641684867777142812144681672940670834351358411627052369978251894198660836160,
     1139333775878440660918092880472308221337797547173234654282498057111116965773688257656,
     7735210804255671867789677440019140246407109298459308925134061148467786280757374456247,
     7957719029014049030255034176187124534602265107005275688339676222755897384884227489570,
     13260114223395390626221351440303398792168227137087117780825761653786029396991221316811,
     15982275636268192101255204651284781505812064633793076488221935816269336964469012766517,
     15759421567011031536324501072376943927732669645744165567653806823420675427255089730459,
     3589565430872307151222927596864274025562115753266384295450028967165841524105861230460,
     4827186737679940481721306308501737460681216802481656775864696114640062962136878692968,
     2828310462536055080767369863839972326089177784534104286971735708999839472737121180246,
     6483040386037202185719433085781706750253724697234138617503232417390007643255376496621,
     6761495217353565547819400752235179343848057751116597902603902783472339046702629899177,
     4318509541946489190155026207822806903534522172212272039477644266]
private theorem chk_zmod_3571_plus :
    checkCycleZMod 3571 1 2 [2, 3, 5, 7, 17] chunks_3571_plus = true := by
  decide +kernel
private theorem exists_circ_perm_zmod_3571_plus :
    ∃ _hp : Fact (Nat.Prime 3571),
      @ExistsCircPerm (ZMod 3571) _ _ (1 : ZMod 3571) :=
  exists_circ_perm_zmod_of 3571 1 2 [2, 3, 5, 7, 17]
    chunks_3571_plus (by norm_num) chk_zmod_3571_plus
private def chunks_quad_3_minus : List ℕ :=
    [6723044]
private theorem chk_quad_3_minus :
    checkCycleQuad 3 2 2 4 [2]
      chunks_quad_3_minus = true := by
  decide +kernel
private theorem exists_circ_perm_quad_3_minus :
    ∃ (_hp : Fact (Nat.Prime 3))
      (_hd : Fact (∀ x : ZMod 3, x ^ 2 ≠ (2 : ZMod 3))),
      @ExistsCircPerm (QuadElem 3 2) _ _ (-1 : QuadElem 3 2) :=
  exists_circ_perm_quad_of 3 2 2 4 [2]
    chunks_quad_3_minus (by norm_num) rfl chk_quad_3_minus
private def chunks_quad_5_minus : List ℕ :=
    [3520015029058235795827461077220516]
private theorem chk_quad_5_minus :
    checkCycleQuad 5 2 4 7 [2, 3]
      chunks_quad_5_minus = true := by
  decide +kernel
private theorem exists_circ_perm_quad_5_minus :
    ∃ (_hp : Fact (Nat.Prime 5))
      (_hd : Fact (∀ x : ZMod 5, x ^ 2 ≠ (2 : ZMod 5))),
      @ExistsCircPerm (QuadElem 5 2) _ _ (-1 : QuadElem 5 2) :=
  exists_circ_perm_quad_of 5 2 4 7 [2, 3]
    chunks_quad_5_minus (by norm_num) rfl chk_quad_5_minus
private def chunks_quad_7_minus : List ℕ :=
    [21671290392090553636388094200455320812020, 35683510170699637017207195342396737793860]
private theorem chk_quad_7_minus :
    checkCycleQuad 7 3 6 8 [2, 3]
      chunks_quad_7_minus = true := by
  decide +kernel
private theorem exists_circ_perm_quad_7_minus :
    ∃ (_hp : Fact (Nat.Prime 7))
      (_hd : Fact (∀ x : ZMod 7, x ^ 2 ≠ (3 : ZMod 7))),
      @ExistsCircPerm (QuadElem 7 3) _ _ (-1 : QuadElem 7 3) :=
  exists_circ_perm_quad_of 7 3 6 8 [2, 3]
    chunks_quad_7_minus (by norm_num) rfl chk_quad_7_minus
private def chunks_quad_11_minus : List ℕ :=
    [73744061985318466132012513383636012190124476720465,
     63702472868973257678038136068773775898768997709090,
     89446389468831590112553614694967253688156675398645,
     36054141052208165445190383001081457275906885414965,
     8420491477701344094731472986859399205354470614215]
private theorem chk_quad_11_minus :
    checkCycleQuad 11 2 10 13 [2, 3, 5]
      chunks_quad_11_minus = true := by
  decide +kernel
private theorem exists_circ_perm_quad_11_minus :
    ∃ (_hp : Fact (Nat.Prime 11))
      (_hd : Fact (∀ x : ZMod 11, x ^ 2 ≠ (2 : ZMod 11))),
      @ExistsCircPerm (QuadElem 11 2) _ _ (-1 : QuadElem 11 2) :=
  exists_circ_perm_quad_of 11 2 10 13 [2, 3, 5]
    chunks_quad_11_minus (by norm_num) rfl chk_quad_11_minus
private def chunks_quad_13_minus : List ℕ :=
    [50941905975574307263707671967195455350300922248883311,
     22464169220418828977669584292182193725167550635983247,
     111812403542607968750894680793726116162819156495487090,
     4014576077999113678134886350005087400627179215453545,
     268914732899084788579251629417805283601829490922949284,
     138737323095303479945921229512826943887720774617065604,
     122973043689106090866983654252965948600508208343135619]
private theorem chk_quad_13_minus :
    checkCycleQuad 13 2 12 15 [2, 3, 7]
      chunks_quad_13_minus = true := by
  decide +kernel
private theorem exists_circ_perm_quad_13_minus :
    ∃ (_hp : Fact (Nat.Prime 13))
      (_hd : Fact (∀ x : ZMod 13, x ^ 2 ≠ (2 : ZMod 13))),
      @ExistsCircPerm (QuadElem 13 2) _ _ (-1 : QuadElem 13 2) :=
  exists_circ_perm_quad_of 13 2 12 15 [2, 3, 7]
    chunks_quad_13_minus (by norm_num) rfl chk_quad_13_minus
private def chunks_quad_19_minus : List ℕ :=
    [13883241404036893088485332996732684888659650517559687258337431,
     21197165776475542485804977911570282410909074803336413682722633,
     14861399548657357500644616676246668041888734056303988788149783,
     16201566604787498463481776579640624084092146104561784749842821,
     15537549938932118535136335865277803666695619602598318644525339,
     19174630762894110601740983271175675928952381600512144254633324,
     10158526274675878830740383777253723909147775007385786990108699,
     13915899690938818395608257504704657064904950443531753455099128,
     3042315837267657062222484762478481076073199184221880179391785,
     8850848717853387016069463312051229964049963735130580258734018,
     23864183248899188446810855764384353256632297169015423398238656,
     19030679139957504169811376346417339089171614061144115260312825,
     1068089435320511689984379657349429231267447112010133901417826,
     5778250506089583442427627506608204391656177171750892097553912,
     9395110491905454504916338408141080884436210779868950286388160]
private theorem chk_quad_19_minus :
    checkCycleQuad 19 2 18 21 [2, 3, 5]
      chunks_quad_19_minus = true := by
  decide +kernel
private theorem exists_circ_perm_quad_19_minus :
    ∃ (_hp : Fact (Nat.Prime 19))
      (_hd : Fact (∀ x : ZMod 19, x ^ 2 ≠ (2 : ZMod 19))),
      @ExistsCircPerm (QuadElem 19 2) _ _ (-1 : QuadElem 19 2) :=
  exists_circ_perm_quad_of 19 2 18 21 [2, 3, 5]
    chunks_quad_19_minus (by norm_num) rfl chk_quad_19_minus
private def chunks_quad_29_minus : List ℕ :=
    [1153670203133115896745409257573772969356267595550491978322357685175658,
     7326590968577193918273888120475870250234879707791922685745173072443707,
     435272183913302623232980559010472835317365920526533634143548266469263,
     10456674156450121244474669332238559874680900230096701065017556790260001,
     9813854006340701338443353668876085393626880270537287237699215414371520,
     3409356211147338429881950130258343442257992659466485167634738575565443,
     15414136561292308338320595841802951180668000198736090341610624416303436,
     10829459807458734554720646118713164518926720020972573728983834113045935,
     9647477709541890711850557207697176163518581379166377136766830722716320,
     5825055970397995152511552413335532590859285398941274279587979836044997,
     6399312030704211013314035018371951737147959965730245601475878514907571,
     320145044539109012422914925260536234767016833619416726421522600254354,
     166869786434093555173487541996439708128939782880454162214183674418376,
     3056775307707127946359924915155136318890226352416292362077687367035540,
     12780774837441561380036392881611835436551848324785133294345912094551096,
     8364309091325697567664424420744681508770353682899797192480265852920762,
     9246219441650995886207953901358850586123694897592306676855867006019680,
     4583584971697663628374650013030167198536383789117994248763031341629816,
     7648970473506869796643521627935635873198037670814445468697365057446162,
     4170205181074387191417210590252232160001357593561510611902708123047685,
     11116451718707468704393151440902382614979257262263604406632674601377554,
     6997624980858139660336397351860657184350175628491223429397073397970807,
     15574064041865319301400719264896661311944997819063325544610050208999604,
     9886913737712429757193568726064125991383959948769908090707186668470153,
     11570813384028670021499039312083787783413725648430794108015756488416372,
     8965331123799346353090889602089299735898281096518460120787910031485016,
     14453640652498327246655046855969596756285603355514524232942334650949018,
     11817855250266702190368136474022758594002457091548837202675076008053708,
     2039677541611107115911985776654818854658808109109469143328983871923759,
     4883607045587039836161084251379165259192068846702895483423269630783620,
     10215872993142272970017432138772012386088977708774465225471492646899780,
     5208443226236978170984945766906058877834798360940958506606183099241903,
     10717482727431385808330744277224584445229181311702547092487143873640121,
     9740528203785928838612742728186977352749000595887221400706612845766748,
     3913479320487647352258625736657648179784169659726975546630157045220415]
private theorem chk_quad_29_minus :
    checkCycleQuad 29 2 28 33 [2, 3, 5, 7]
      chunks_quad_29_minus = true := by
  decide +kernel
private theorem exists_circ_perm_quad_29_minus :
    ∃ (_hp : Fact (Nat.Prime 29))
      (_hd : Fact (∀ x : ZMod 29, x ^ 2 ≠ (2 : ZMod 29))),
      @ExistsCircPerm (QuadElem 29 2) _ _ (-1 : QuadElem 29 2) :=
  exists_circ_perm_quad_of 29 2 28 33 [2, 3, 5, 7]
    chunks_quad_29_minus (by norm_num) rfl chk_quad_29_minus
private def chunks_quad_41_minus : List ℕ :=
    [63620586711220633784806234323451467937469171336767124119419286683169740089053,
     141399801483549118866192868097934783344177877608589822449602761117547715831769,
     96573640596780500112086987708485728944249142690064974551051665984978118870434,
     160540642063694918171411314511186211887199985534033665124149348923267225194090,
     218664157484081678244973846880477011774638832742704878659786827262735637216673,
     22862695311004681404474565851139527831677773532913710549052251657708418626986,
     255180645396621516600158119633236515490846954878826319983716145614738657709777,
     177892572937772540724077642805988977163892411014759422521209194244696893298610,
     65170704000915706201843556583518943955469948496303331796232135830011217277454,
     174878085614305985594743244418718148199508020080413366587071893197998758965524,
     9399982849097872116102028203563782575477284486520851075568148538311964181682,
     112917841384744721974593364394854950819793782174526953352220915936009554030054,
     57233542958628263465959360371049369317248175784353011419148970384176382270794,
     73735464602943203564852804621507438244712965249694371207970776068910351204866,
     86295850778657799265740205858871578241413682332120547166848111580740299567058,
     255766498519858733161490015193031748097233076800718688332455754879708542843159,
     54011968885868453253659350335753796986476274424478521661159471020233263812989,
     174230004537630213434570860281866502049204891928833026118012898707313927763998,
     12940771871120711473952115027616996060536536214861927473300949954560180544556,
     183750534929092180147296501434028221986958090139856728489362318826480295798560,
     95697814725006070232820060083945415372205110032398770877805061290096578745670,
     118225671879144334693104210336876968697135530885917372415920810506663352336030,
     167190747782292197168350386599826380876835928203547896391343454379927975488114,
     49012364471108005752410844670933718723497207122442091950498213658189496968038,
     143289610868576754757602166560146677167667203655292320481687341544946210968011,
     108980304142581437424313178004506996806354945850756271432393652726456211399650,
     61679582575406459889633795810451419450628884071916797981317474419823679572385,
     13898841157517888707655546051383133858355608094259129209255002577405427948280,
     110239052448487021894291844691936742590803221470676389408828215397308454426359,
     243395745119719176636120668577279639885550318173268960333820880809303774518796,
     127190107852790738720705519433085834848530644494712543138768659669067657767339,
     100209904055622248197025639091238411320374073102607749078326406253047841891539,
     206367939372486378596485192473039638022965375272197282322821975200406462686112,
     223771011987342522118104785939029443885488852598220133079806185122126957857935,
     166603156493848613862534346661456692669105605193558396304857393906342983051814,
     197912766721377072846478652852253356302660795826974819945297739963327295356439,
     189698295653958829363501348057946938701132417650063268655827098003325788623438,
     59148602014985002965454141113838823504517283872715596684890380742743818486378,
     83178135499374471511296087476720127244150196829168685418571693630424390197280,
     62152835041720030269946521688669946884771879084142378418789375691565912057455,
     251981181472565062831744535163966771685127149788041931326185685043000094757957,
     173332020114661445368245083449673167213270652999231469437585570476505215278104,
     191692629712188388074371119111164778426384761304137774851341627843198008460882,
     91944757102346171938529913765753811677734342291783077470040395010663228212135,
     154985995334081674576199371364244551935211541574037129574164230546537432473469,
     256100947659903280428963324322922832652627870956955371336113864355388129698613,
     100283967774287435953741048517074693907205180743396415838773259451575691379862,
     61970332635677169920166798679495802193025074173440923623695434114328717945962,
     18497756041970733328273333873182102609458208750921001154136212935766214729259,
     5912643342737013874390637044576209892784130020512095631882853525704850080825,
     243909842803201188929816833540371236714248046151145612770459482712442700422555,
     228448348591407811281632354927224454687306077654349356253847755793903928674531,
     13825202025321291870343540744510394416174944772422947818815621993077697056552,
     118407379398215709057495621885852471522280708647591870053924800459017028186054,
     207229105938999691033209686572189943315654117955896628925586598556399118154863,
     56687051472638516527162217722222836304152302989327659947674883314618800109752,
     256937887267998841782327378148764100998020659151790950121066324771829114221841,
     12795810533618328910535591383155099646165491129696831658065154510782299458578,
     207309320852453317543628835004452338814573946090025018339805683117065924843842,
     152647991534490368956955252134934907006298348431946972741370040237324785844319,
     44518955475315116770443072108542716244297503934332333491582972890904284429808,
     153408462166319495890901373565645847609959831458558386256830029128449872308554,
     100605238608121889212241864680164067951094084589994648355966452531129524440133,
     27951070115753333598244528305386908115677099712951460051589435116267572788529,
     28274480750785652386429967813619518195004263521210043966806288143658949213620,
     70797971075663634558453111491942234614812884253399886472397359792868954367088,
     163567821235722942694669949721836497921897694084816305784080270607406110792672,
     168375643481309649269811474563697773078352716279116414928336750703078306033761,
     778252840190730689493306326860124140390196348281695351354924124450806740327,
     90053877404448157931479950869865001853729706555535909215416065275048422272765]
private theorem chk_quad_41_minus :
    checkCycleQuad 41 3 40 45 [2, 3, 5, 7]
      chunks_quad_41_minus = true := by
  decide +kernel
private theorem exists_circ_perm_quad_41_minus :
    ∃ (_hp : Fact (Nat.Prime 41))
      (_hd : Fact (∀ x : ZMod 41, x ^ 2 ≠ (3 : ZMod 41))),
      @ExistsCircPerm (QuadElem 41 3) _ _ (-1 : QuadElem 41 3) :=
  exists_circ_perm_quad_of 41 3 40 45 [2, 3, 5, 7]
    chunks_quad_41_minus (by norm_num) rfl chk_quad_41_minus
private lemma transport_zmod_minus {F : Type*} [Field F] [Fintype F] {p : ℕ}
    (hcard : Fintype.card F = p)
    (hz : ∃ _hp : Fact (Nat.Prime p), @ExistsCircPerm (ZMod p) _ _ ((p - 1 : ℕ) : ZMod p)) :
    ExistsCircPerm F (-1 : F) := by
  obtain ⟨hp, h⟩ := hz
  let e : ZMod p ≃+* F := FiniteField.ringEquivOfCardEq (by rw [ZMod.card, hcard])
  have hm : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.out.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [hm] at h
  simpa using exists_circ_perm_of_ringEquiv e h
private lemma transport_zmod_plus {F : Type*} [Field F] [Fintype F] {p : ℕ}
    (hcard : Fintype.card F = p)
    (hz : ∃ _hp : Fact (Nat.Prime p), @ExistsCircPerm (ZMod p) _ _ ((1 : ℕ) : ZMod p)) :
    ExistsCircPerm F (1 : F) := by
  obtain ⟨_, h⟩ := hz
  let e : ZMod p ≃+* F := FiniteField.ringEquivOfCardEq (by rw [ZMod.card, hcard])
  simpa using exists_circ_perm_of_ringEquiv e h
private lemma transport_quad_minus {F : Type*} [Field F] [Fintype F] {p d : ℕ}
    (hcard : Fintype.card F = p * p)
    (hq : ∃ (_hp : Fact (Nat.Prime p)) (_hd : Fact (∀ x : ZMod p, x ^ 2 ≠ (d : ZMod p))),
      @ExistsCircPerm (QuadElem p d) _ _ (-1 : QuadElem p d)) :
    ExistsCircPerm F (-1 : F) := by
  obtain ⟨_, _, h⟩ := hq
  let e : QuadElem p d ≃+* F := FiniteField.ringEquivOfCardEq (by rw [QuadElem.card, hcard])
  simpa using exists_circ_perm_of_ringEquiv e h
def except44 : List ℕ :=
  [9, 11, 13, 16, 19, 23, 25, 27, 29, 31, 37, 41, 43, 49, 61, 67, 71, 79,
   103, 121, 127, 151, 169, 181, 211, 241, 271, 331, 361, 421, 463, 547,
   571, 631, 661, 841, 991, 1051, 1471, 1681, 2311, 2731, 3571, 4621]
theorem exists_circ_perm_of_mem_except44 {F : Type*} [Field F] [Fintype F]
    (hmem : Fintype.card F ∈ except44) :
    ExistsCircPerm F (-1 : F) ∧ ExistsCircPerm F (1 : F) := by
  simp only [except44, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hc9 | hc11 | hc13 | hc16 | hc19 | hc23 | hc25 | hc27 | hc29 | hc31 | hc37 |
    hc41 | hc43 | hc49 | hc61 | hc67 | hc71 | hc79 | hc103 | hc121 | hc127 | hc151 | hc169 |
    hc181 | hc211 | hc241 | hc271 | hc331 | hc361 | hc421 | hc463 | hc547 | hc571 | hc631 |
    hc661 | hc841 | hc991 | hc1051 | hc1471 | hc1681 | hc2311 | hc2731 | hc3571 | hc4621
  · have hm := transport_quad_minus (p := 3) hc9 exists_circ_perm_quad_3_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc9]; decide) (by rw [hc9]) hm⟩
  · exact ⟨transport_zmod_minus hc11 exists_circ_perm_zmod_11_minus,
      transport_zmod_plus hc11 exists_circ_perm_zmod_11_plus⟩
  · have hm := transport_zmod_minus hc13 exists_circ_perm_zmod_13_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc13]; decide) (by rw [hc13]) hm⟩
  · exact exists_circ_perm_gf16 hc16
  · exact ⟨transport_zmod_minus hc19 exists_circ_perm_zmod_19_minus,
      transport_zmod_plus hc19 exists_circ_perm_zmod_19_plus⟩
  · exact ⟨transport_zmod_minus hc23 exists_circ_perm_zmod_23_minus,
      transport_zmod_plus hc23 exists_circ_perm_zmod_23_plus⟩
  · have hm := transport_quad_minus (p := 5) hc25 exists_circ_perm_quad_5_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc25]; decide) (by rw [hc25]) hm⟩
  · exact ⟨exists_circ_perm_gf27_minus hc27, exists_circ_perm_gf27_plus hc27⟩
  · have hm := transport_zmod_minus hc29 exists_circ_perm_zmod_29_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc29]; decide) (by rw [hc29]) hm⟩
  · exact ⟨transport_zmod_minus hc31 exists_circ_perm_zmod_31_minus,
      transport_zmod_plus hc31 exists_circ_perm_zmod_31_plus⟩
  · have hm := transport_zmod_minus hc37 exists_circ_perm_zmod_37_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc37]; decide) (by rw [hc37]) hm⟩
  · have hm := transport_zmod_minus hc41 exists_circ_perm_zmod_41_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc41]; decide) (by rw [hc41]) hm⟩
  · exact ⟨transport_zmod_minus hc43 exists_circ_perm_zmod_43_minus,
      transport_zmod_plus hc43 exists_circ_perm_zmod_43_plus⟩
  · have hm := transport_quad_minus (p := 7) hc49 exists_circ_perm_quad_7_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc49]; decide) (by rw [hc49]) hm⟩
  · have hm := transport_zmod_minus hc61 exists_circ_perm_zmod_61_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc61]; decide) (by rw [hc61]) hm⟩
  · exact ⟨transport_zmod_minus hc67 exists_circ_perm_zmod_67_minus,
      transport_zmod_plus hc67 exists_circ_perm_zmod_67_plus⟩
  · exact ⟨transport_zmod_minus hc71 exists_circ_perm_zmod_71_minus,
      transport_zmod_plus hc71 exists_circ_perm_zmod_71_plus⟩
  · exact ⟨transport_zmod_minus hc79 exists_circ_perm_zmod_79_minus,
      transport_zmod_plus hc79 exists_circ_perm_zmod_79_plus⟩
  · exact ⟨transport_zmod_minus hc103 exists_circ_perm_zmod_103_minus,
      transport_zmod_plus hc103 exists_circ_perm_zmod_103_plus⟩
  · have hm := transport_quad_minus (p := 11) hc121 exists_circ_perm_quad_11_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc121]; decide) (by rw [hc121]) hm⟩
  · exact ⟨transport_zmod_minus hc127 exists_circ_perm_zmod_127_minus,
      transport_zmod_plus hc127 exists_circ_perm_zmod_127_plus⟩
  · exact ⟨transport_zmod_minus hc151 exists_circ_perm_zmod_151_minus,
      transport_zmod_plus hc151 exists_circ_perm_zmod_151_plus⟩
  · have hm := transport_quad_minus (p := 13) hc169 exists_circ_perm_quad_13_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc169]; decide) (by rw [hc169]) hm⟩
  · have hm := transport_zmod_minus hc181 exists_circ_perm_zmod_181_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc181]; decide) (by rw [hc181]) hm⟩
  · exact ⟨transport_zmod_minus hc211 exists_circ_perm_zmod_211_minus,
      transport_zmod_plus hc211 exists_circ_perm_zmod_211_plus⟩
  · have hm := transport_zmod_minus hc241 exists_circ_perm_zmod_241_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc241]; decide) (by rw [hc241]) hm⟩
  · exact ⟨transport_zmod_minus hc271 exists_circ_perm_zmod_271_minus,
      transport_zmod_plus hc271 exists_circ_perm_zmod_271_plus⟩
  · exact ⟨transport_zmod_minus hc331 exists_circ_perm_zmod_331_minus,
      transport_zmod_plus hc331 exists_circ_perm_zmod_331_plus⟩
  · have hm := transport_quad_minus (p := 19) hc361 exists_circ_perm_quad_19_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc361]; decide) (by rw [hc361]) hm⟩
  · have hm := transport_zmod_minus hc421 exists_circ_perm_zmod_421_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc421]; decide) (by rw [hc421]) hm⟩
  · exact ⟨transport_zmod_minus hc463 exists_circ_perm_zmod_463_minus,
      transport_zmod_plus hc463 exists_circ_perm_zmod_463_plus⟩
  · exact ⟨transport_zmod_minus hc547 exists_circ_perm_zmod_547_minus,
      transport_zmod_plus hc547 exists_circ_perm_zmod_547_plus⟩
  · exact ⟨transport_zmod_minus hc571 exists_circ_perm_zmod_571_minus,
      transport_zmod_plus hc571 exists_circ_perm_zmod_571_plus⟩
  · exact ⟨transport_zmod_minus hc631 exists_circ_perm_zmod_631_minus,
      transport_zmod_plus hc631 exists_circ_perm_zmod_631_plus⟩
  · have hm := transport_zmod_minus hc661 exists_circ_perm_zmod_661_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc661]; decide) (by rw [hc661]) hm⟩
  · have hm := transport_quad_minus (p := 29) hc841 exists_circ_perm_quad_29_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc841]; decide) (by rw [hc841]) hm⟩
  · exact ⟨transport_zmod_minus hc991 exists_circ_perm_zmod_991_minus,
      transport_zmod_plus hc991 exists_circ_perm_zmod_991_plus⟩
  · exact ⟨transport_zmod_minus hc1051 exists_circ_perm_zmod_1051_minus,
      transport_zmod_plus hc1051 exists_circ_perm_zmod_1051_plus⟩
  · exact ⟨transport_zmod_minus hc1471 exists_circ_perm_zmod_1471_minus,
      transport_zmod_plus hc1471 exists_circ_perm_zmod_1471_plus⟩
  · have hm := transport_quad_minus (p := 41) hc1681 exists_circ_perm_quad_41_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc1681]; decide) (by rw [hc1681]) hm⟩
  · exact ⟨transport_zmod_minus hc2311 exists_circ_perm_zmod_2311_minus,
      transport_zmod_plus hc2311 exists_circ_perm_zmod_2311_plus⟩
  · exact ⟨transport_zmod_minus hc2731 exists_circ_perm_zmod_2731_minus,
      transport_zmod_plus hc2731 exists_circ_perm_zmod_2731_plus⟩
  · exact ⟨transport_zmod_minus hc3571 exists_circ_perm_zmod_3571_minus,
      transport_zmod_plus hc3571 exists_circ_perm_zmod_3571_plus⟩
  · have hm := transport_zmod_minus hc4621 exists_circ_perm_zmod_4621_minus
    exact ⟨hm, exists_plus_one_of_minus_one_mod4
      (by rw [hc4621]; decide) (by rw [hc4621]) hm⟩
end E44Cycles
end WS36B
namespace WS36C
def except44 : List ℕ :=
  [9, 11, 13, 16, 19, 23, 25, 27, 29, 31, 37, 41, 43, 49, 61, 67, 71, 79,
   103, 121, 127, 151, 169, 181, 211, 241, 271, 331, 361, 421, 463, 547,
   571, 631, 661, 841, 991, 1051, 1471, 1681, 2311, 2731, 3571, 4621]
def IsPrimePowerNat (q : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ q = p ^ k
noncomputable def theta (E : Finset ℕ) : ℝ :=
  ∏ p ∈ E, (1 - (1 : ℝ) / p)
noncomputable def deltaS (S : Finset ℕ) : ℝ :=
  1 - ∑ p ∈ S, (1 : ℝ) / p
noncomputable def sieveK (E S : Finset ℕ) : ℝ :=
  if S = ∅ then (2 : ℝ) ^ E.card - 1
  else (2 : ℝ) ^ E.card * (((S.card : ℝ) - 1) / deltaS S + 2) - 1
noncomputable def sieveL (n : ℕ) (E S : Finset ℕ) : ℝ :=
  sieveK E S * Real.sqrt (n + 1 : ℝ) + 1
noncomputable def upperL (n : ℕ) (E : Finset ℕ) : ℝ :=
  ((2 : ℝ) ^ E.card - 1) * Real.sqrt (n + 1 : ℝ) + 1
def AnalyticConds (n α k a b : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ b ∧ a + b + k = n ∧ k < α ∧ α ≤ n ∧ Nat.totient n ≤ a + k ∧
  (∀ E S : Finset ℕ, Disjoint E S → E ∪ S = n.primeFactors → 0 < deltaS S →
    let δ := theta E * deltaS S
    let L := sieveL n E S
    (α : ℝ) * (n + L) ≤ (n : ℝ) * (L + 1 / δ) ∧
    (n : ℝ) ^ 2 * a * b ≤ L ^ 2 * (a + k) * (b + k)) ∧
  (∀ E : Finset ℕ, E ⊆ n.primeFactors →
    let θ := theta E
    let LE := upperL n E
    ((Nat.totient n : ℝ) - 1) * n ≤ θ * (n - α) * (n + LE) ∧
    (a : ℝ) * ((Nat.totient n : ℝ) - 1) * n ≤
      θ * a * (a + k) * n + θ * LE * Real.sqrt (a * b * (a + k) * (b + k)))
def stripFactor : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => m
  | fuel + 1, m, d =>
    if d ≥ 2 ∧ m ≠ 0 ∧ m % d = 0 then
      stripFactor fuel (m / d) d
    else m
def findMinDiv : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | fuel + 1, q, d =>
    if d * d ≤ q then
      if q % d = 0 then some d
      else findMinDiv fuel q (d + 1)
    else none
def isPrimePowerBool (q : ℕ) : Bool :=
  if q < 2 then false
  else match findMinDiv q q 2 with
  | none => true
  | some d => stripFactor q q d == 1
def factorAux : ℕ → ℕ → ℕ → List ℕ
  | 0, m, _ => if m > 1 then [m] else []
  | fuel + 1, m, d =>
    if d * d ≤ m then
      if m % d = 0 then
        d :: factorAux fuel (stripFactor m m d) (d + 1)
      else
        factorAux fuel m (d + 1)
    else if m > 1 then [m] else []
def listProd (l : List ℕ) : ℕ :=
  l.foldl (· * ·) 1
def listPhi (l : List ℕ) : ℕ :=
  l.foldl (fun acc p => acc * (p - 1)) 1
def lowerSieveStep (n sq16 : ℕ) (ps : List ℕ) (s : ℕ)
    (state : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let r := ps.length
  let E := ps.take (r - s)
  let S := ps.drop (r - s)
  let PE := listProd E
  let PhiE := listPhi E
  let PS := listProd S
  let sumInv := S.foldl (fun acc p => acc + PS / p) 0
  if s ≠ 0 ∧ PS ≤ sumInv then state
  else
    let Dnum := if s = 0 then 1 else PS - sumInv
    let Knum := if s = 0 then 2 ^ r - 1
      else 2 ^ (r - s) * ((s - 1) * PS + 2 * Dnum) - Dnum
    let Kden := Dnum
    let Ln0 := Knum * sq16 + 16 * Kden
    let Ld0 := 16 * Kden
    let g := Nat.gcd Ln0 Ld0
    let Ln := Ln0 / g
    let Ld := Ld0 / g
    let (alphaLow, bestLn, bestLd) := state
    let (newLn, newLd) :=
      if bestLd = 0 ∨ Ln * bestLd < bestLn * Ld then (Ln, Ld) else (bestLn, bestLd)
    let num := n * Ln * PhiE * Dnum + n * Ld * PE * PS
    let den := (n * Ld + Ln) * PhiE * Dnum
    let aS := num / den
    (min alphaLow aS, newLn, newLd)
def buildPrefixes (n phi sq16 : ℕ) (ps : List ℕ) :
    ℕ × List (ℕ × ℕ × ℕ) :=
  let rec go (rem : List ℕ) (t PEt PhiEt bestA : ℕ)
      (acc : List (ℕ × ℕ × ℕ)) : ℕ × List (ℕ × ℕ × ℕ) :=
    match rem with
    | [] => (bestA, acc.reverse)
    | p :: rest =>
      let t' := t + 1
      let PEt' := PEt * p
      let PhiEt' := PhiEt * (p - 1)
      let leNum := (2 ^ t' - 1) * sq16 + 16
      let num := (phi - 1) * PEt' * n * 16
      let den := PhiEt' * (16 * n + leNum)
      let ceilVal := (num + den - 1) / den
      let alphaUp := n - ceilVal
      go rest t' PEt' PhiEt' (min bestA alphaUp) ((PEt', PhiEt', leNum) :: acc)
  go ps 0 1 1 (n + 1) []
def findACut : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, n, _, _, _, _, _ => n / 2 + 1
  | fuel + 1, n, kMax, bestLn, bestLd, a, hi =>
    if a ≤ hi then
      if bestLn ^ 2 * (a + kMax) * (n - a) <
          n ^ 2 * bestLd ^ 2 * a * (n - kMax - a) then a
      else findACut fuel n kMax bestLn bestLd (a + 1) hi
    else n / 2 + 1
def checkSmallARange : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | fuel + 1, n, phi, kMax, prefixes, a, aCut =>
    if a < aCut then
      let M := a + kMax
      let killed := prefixes.any fun (PEt, PhiEt, leNum) =>
        let lhs0 := n * PEt * (phi - 1)
        let rhs0 := n * PhiEt * M
        lhs0 > rhs0 &&
          (16 * (lhs0 - rhs0)) ^ 2 * a >
            (PhiEt * leNum) ^ 2 * (n - phi) * M * (n - a)
      if killed then checkSmallARange fuel n phi kMax prefixes (a + 1) aCut
      else false
    else true
def checkAnalyticQ (q : ℕ) : Bool :=
  if q ≤ 7 then false
  else if except44.contains q then true
  else if !isPrimePowerBool q then true
  else
    let n := q - 1
    let ps := factorAux n n 2
    let r := ps.length
    let phi := ps.foldl (fun acc p => (acc / p) * (p - 1)) n
    let sq16 := Nat.sqrt (256 * q - 1) + 1
    let (alphaLow, bestLn, bestLd) :=
      (List.range (r + 1)).foldl (fun st s => lowerSieveStep n sq16 ps s st) (n + 1, 0, 0)
    let (alphaUpMin, prefixes) := buildPrefixes n phi sq16 ps
    let bestA := min alphaLow alphaUpMin
    if bestA = 0 then true
    else
      let kMax := bestA - 1
      let aLo := max 1 (phi - kMax)
      if 2 * phi > n + kMax || aLo > n / 2 then true
      else if bestLd = 0 then false
      else
        let aCut :=
          if bestLn < n * bestLd then
            findACut ((n - kMax) / 2 + 1 - aLo) n kMax bestLn bestLd aLo ((n - kMax) / 2)
          else n / 2 + 1
        checkSmallARange (aCut - aLo) n phi kMax prefixes aLo aCut
def checkAllLoop : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, q =>
    if checkAnalyticQ q then checkAllLoop fuel (q + 1)
    else false
def checkAllBelow8100 : Bool :=
  checkAllLoop (8100 - 8) 8
private theorem stripFactor_dvd (fuel m d : ℕ) : stripFactor fuel m d ∣ m := by
  induction fuel generalizing m with
  | zero => exact dvd_refl m
  | succ fuel ih =>
    unfold stripFactor
    split_ifs with h
    · exact dvd_trans (ih (m / d)) (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h.2.2))
    · exact dvd_refl m
private theorem stripFactor_pos (fuel m d : ℕ) (hm : 0 < m) :
    0 < stripFactor fuel m d := by
  induction fuel generalizing m with
  | zero => exact hm
  | succ fuel ih =>
    unfold stripFactor
    split_ifs with h
    · have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero h.2.2
      have hle : d ≤ m := Nat.le_of_dvd hm hdvd; exact ih (m / d) (Nat.div_pos hle (by omega))
    · exact hm
private theorem stripFactor_lt (fuel m d : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (hmod : m % d = 0) (hfuel : 1 ≤ fuel) :
    stripFactor fuel m d < m := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
    unfold stripFactor; rw [ite_eq_left ⟨hd, hm.ne', hmod⟩]
    have hle : stripFactor fuel' (m / d) d ≤ m / d :=
      Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero hmod)) (by omega))
        (stripFactor_dvd fuel' (m / d) d)
    exact lt_of_le_of_lt hle (Nat.div_lt_self hm hd)
private theorem stripFactor_not_dvd (fuel m d : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (hfuel : m ≤ fuel) : ¬ d ∣ stripFactor fuel m d := by
  induction fuel generalizing m with
  | zero => omega
  | succ fuel ih =>
    unfold stripFactor
    split_ifs with h
    · have hm' : 0 < m / d :=
        Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero h.2.2)) (by omega)
      have hlt : m / d < m := Nat.div_lt_self hm hd; exact ih (m / d) hm' (by omega)
    · intro hdvd
      apply h; exact ⟨hd, hm.ne', Nat.mod_eq_zero_of_dvd hdvd⟩
private theorem stripFactor_coprime_prime_dvd (fuel m d r : ℕ) (hd : d.Prime)
    (hr : r.Prime) (hne : r ≠ d) (hrd : r ∣ m) :
    r ∣ stripFactor fuel m d := by
  induction fuel generalizing m with
  | zero => exact hrd
  | succ fuel ih =>
    unfold stripFactor
    split_ifs with h
    · have hdm : d ∣ m := Nat.dvd_of_mod_eq_zero h.2.2
      have hmul : r ∣ (m / d) * d := by rwa [Nat.div_mul_cancel hdm]
      rcases hr.dvd_mul.mp hmul with h1 | h2
      · exact ih (m / d) h1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hd).mp h2) hne
    · exact hrd
private theorem findMinDiv_spec (fuel q d p : ℕ)
    (h : findMinDiv fuel q d = some p) :
    d ≤ p ∧ p * p ≤ q ∧ p ∣ q ∧ ∀ j, d ≤ j → j < p → ¬ j ∣ q := by
  induction fuel generalizing d with
  | zero => simp [findMinDiv] at h
  | succ fuel ih =>
    unfold findMinDiv at h
    split_ifs at h with hsq hmod
    · cases h
      exact ⟨le_rfl, hsq, Nat.dvd_of_mod_eq_zero hmod, fun j hj1 hj2 => by omega⟩
    · rcases ih (d + 1) h with ⟨h1, h2, h3, h4⟩
      refine ⟨by omega, h2, h3, fun j hj1 hj2 hdvd => ?_⟩
      by_cases hjd : j = d
      · subst hjd; exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact h4 j (by omega) hj2 hdvd
private theorem prime_of_min_dvd (q p : ℕ) (hp2 : 2 ≤ p) (hdvd : p ∣ q)
    (hmin : ∀ j, 2 ≤ j → j < p → ¬ j ∣ q) : p.Prime := by
  rw [Nat.prime_def_lt']; refine ⟨hp2, fun j hj1 hj2 hjp => ?_⟩
  exact hmin j hj1 hj2 (dvd_trans hjp hdvd)
theorem isPrimePowerBool_false_sound (q : ℕ) (hq : isPrimePowerBool q = false) :
    ¬ IsPrimePowerNat q := by
  rintro ⟨r, k, hr, hk, rfl⟩
  have hrk2 : 2 ≤ r ^ k := by
    have : 2 ≤ r := hr.two_le
    calc 2 = 2 ^ 1 := by simp
      _ ≤ r ^ 1 := Nat.pow_le_pow_left this 1
      _ ≤ r ^ k := Nat.pow_le_pow_right (by omega) hk
  unfold isPrimePowerBool at hq; rw [ite_eq_right (by omega)] at hq
  cases hfind : findMinDiv (r ^ k) (r ^ k) 2 with
  | none => rw [hfind] at hq; simp at hq
  | some p =>
    rw [hfind] at hq; simp only [beq_eq_false_iff_ne, ne_eq] at hq
    rcases findMinDiv_spec (r ^ k) (r ^ k) 2 p hfind with ⟨hp2, _, hpdvd, hmin⟩
    have hp : p.Prime := prime_of_min_dvd (r ^ k) p hp2 hpdvd hmin
    have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpdvd); subst hpr
    set m := stripFactor (p ^ k) (p ^ k) p
    have hm_pos : 0 < m := stripFactor_pos (p ^ k) (p ^ k) p (by omega)
    have hm_gt1 : 1 < m := by omega
    have hm_dvd : m ∣ p ^ k := stripFactor_dvd (p ^ k) (p ^ k) p
    have hm_ndvd : ¬ p ∣ m :=
      stripFactor_not_dvd (p ^ k) (p ^ k) p hp2 (by omega) le_rfl
    have ht_prime : m.minFac.Prime := Nat.minFac_prime hm_gt1.ne'
    have ht_dvd : m.minFac ∣ p ^ k := dvd_trans (Nat.minFac_dvd m) hm_dvd
    have ht_eq : m.minFac = p :=
      (Nat.prime_dvd_prime_iff_eq ht_prime hp).mp (ht_prime.dvd_of_dvd_pow ht_dvd)
    exact hm_ndvd (ht_eq ▸ Nat.minFac_dvd m)
private theorem factorAux_spec (fuel m d : ℕ) (hm : 1 ≤ m) (hd : 2 ≤ d)
    (hfuel : m + 1 - d ≤ fuel) (hmin : ∀ j, 2 ≤ j → j < d → ¬ j ∣ m) :
    (factorAux fuel m d).Pairwise (· < ·) ∧
    (∀ p ∈ factorAux fuel m d, d ≤ p ∧ p.Prime ∧ p ∣ m) ∧
    (∀ r, r.Prime → r ∣ m → r ∈ factorAux fuel m d) := by
  induction fuel generalizing m d with
  | zero =>
    have hm_lt_d : m < d := by omega
    have hm1 : m = 1 := by
      by_contra hne
      have hm2 : 2 ≤ m := by omega
      exact hmin m hm2 hm_lt_d (dvd_refl m)
    subst hm1
    simp only [factorAux, Nat.lt_irrefl, ↓reduceIte, List.Pairwise.nil, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, Nat.dvd_one, true_and]
    exact fun _ hr => hr.ne_one
  | succ fuel ih =>
    unfold factorAux
    split_ifs with hsq hmod
    · have hd_prime : d.Prime := prime_of_min_dvd m d hd (Nat.dvd_of_mod_eq_zero hmod) hmin
      set m' := stripFactor m m d; have hm'_pos : 1 ≤ m' := stripFactor_pos m m d hm
      have hm'_lt : m' < m := stripFactor_lt m m d hd hm hmod hm
      have hd_le_m : d ≤ m := by nlinarith
      have hfuel' : m' + 1 - (d + 1) ≤ fuel := by omega
      have hmin' : ∀ j, 2 ≤ j → j < d + 1 → ¬ j ∣ m' := by
        intro j hj1 hj2 hj_dvd
        by_cases hjd : j = d
        · subst hjd
          exact stripFactor_not_dvd m m j hd hm le_rfl hj_dvd
        · exact hmin j hj1 (by omega) (dvd_trans hj_dvd (stripFactor_dvd m m d))
      rcases ih m' (d + 1) hm'_pos (by omega) hfuel' hmin' with ⟨hpw, hmem, hrec⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        exact ⟨fun p hp => by have := (hmem p hp).1; omega, hpw⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨le_rfl, hd_prime, Nat.dvd_of_mod_eq_zero hmod⟩
        · rcases hmem p hp with ⟨hp1, hp2, hp3⟩
          exact ⟨by omega, hp2, dvd_trans hp3 (stripFactor_dvd m m d)⟩
      · intro r hr hrd
        simp only [List.mem_cons]
        by_cases hrd_eq : r = d
        · exact Or.inl hrd_eq
        · right
          apply hrec r hr; exact stripFactor_coprime_prime_dvd m m d r hd_prime hr hrd_eq hrd
    · have hd_le_m : d ≤ m := by nlinarith
      have hmin' : ∀ j, 2 ≤ j → j < d + 1 → ¬ j ∣ m := by
        intro j hj1 hj2 hdvd
        by_cases hjd : j = d
        · subst hjd; exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact hmin j hj1 (by omega) hdvd
      rcases ih m (d + 1) hm (by omega) (by omega) hmin' with ⟨hpw, hmem, hrec⟩
      exact ⟨hpw, fun p hp => let ⟨h1, h2, h3⟩ := hmem p hp; ⟨by omega, h2, h3⟩, hrec⟩
    · have hm1 : m > 1 := by omega
      have hm_lt_sq : m < d * d := by omega
      have hm_prime : m.Prime := by
        rw [Nat.prime_def_lt']; refine ⟨hm1, fun j hj1 hj2 hjm => ?_⟩
        have hjd : d ≤ j := by
          by_contra hlt
          exact hmin j hj1 (by omega) hjm
        have hq_pos : 2 ≤ m / j := by
          have : m / j * j = m := Nat.div_mul_cancel hjm
          nlinarith
        have hq_dvd : m / j ∣ m := Nat.div_dvd_of_dvd hjm
        have hqd : d ≤ m / j := by
          by_contra hlt
          exact hmin (m / j) hq_pos (by omega) hq_dvd
        have : m / j * j = m := Nat.div_mul_cancel hjm
        nlinarith
      have hd_le_m : d ≤ m := by
        by_contra hlt
        exact hmin m hm1 (by omega) (dvd_refl m)
      refine ⟨List.pairwise_singleton _ _, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_singleton] at hp
        rcases hp with rfl
        exact ⟨hd_le_m, hm_prime, dvd_refl p⟩
      · intro r hr hrd
        simp only [List.mem_singleton]; exact (Nat.prime_dvd_prime_iff_eq hr hm_prime).mp hrd
    · have hm1 : m = 1 := by omega
      subst hm1; refine ⟨List.Pairwise.nil, fun p hp => by simp at hp, fun r hr hrd => ?_⟩
      exfalso
      exact hr.not_dvd_one hrd
private theorem listProd_foldl_eq (l : List ℕ) (init : ℕ) :
    l.foldl (· * ·) init = init * l.prod := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.prod_cons]; rw [ih (init * x), mul_assoc]
private theorem listProd_eq_finset_prod (l : List ℕ) (hn : l.Nodup) :
    listProd l = ∏ p ∈ l.toFinset, p := by
  unfold listProd; rw [listProd_foldl_eq, one_mul]
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hn; simp only [List.prod_cons, List.toFinset_cons]
    rw [Finset.prod_insert (by simp [hn.1]), ih hn.2]
private theorem listPhi_foldl_eq (l : List ℕ) (init : ℕ) :
    l.foldl (fun acc p => acc * (p - 1)) init = init * (l.map (· - 1)).prod := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih (init * (x - 1)), mul_assoc]
private theorem listPhi_eq_finset_prod (l : List ℕ) (hn : l.Nodup) :
    listPhi l = ∏ p ∈ l.toFinset, (p - 1) := by
  unfold listPhi; rw [listPhi_foldl_eq, one_mul]
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hn; simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
    rw [Finset.prod_insert (by simp [hn.1]), ih hn.2]
private theorem foldl_totient_aux (l : List ℕ) (acc : ℕ)
    (hn : l.Nodup) (hmem : ∀ p ∈ l, p.Prime ∧ p ∣ acc) :
    l.foldl (fun a p => (a / p) * (p - 1)) acc * listProd l = acc * listPhi l := by
  induction l generalizing acc with
  | nil => simp [listProd, listPhi]
  | cons p rest ih =>
    rw [List.nodup_cons] at hn
    rcases hmem p (by simp) with ⟨hp, hpdvd⟩
    have hrest : ∀ q ∈ rest, q.Prime ∧ q ∣ (acc / p) * (p - 1) := by
      intro q hq
      rcases hmem q (by simp [hq]) with ⟨hq_prime, hqdvd⟩
      refine ⟨hq_prime, ?_⟩; have hqp : q ≠ p := fun heq => hn.1 (heq ▸ hq)
      have hmul : q ∣ (acc / p) * p := by rwa [Nat.div_mul_cancel hpdvd]
      rcases hq_prime.dvd_mul.mp hmul with h1 | h2
      · exact dvd_mul_of_dvd_left h1 (p - 1)
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp h2) hqp
    simp only [List.foldl_cons]
    have hprod_cons : listProd (p :: rest) = p * listProd rest := by
      unfold listProd; rw [listProd_foldl_eq, listProd_foldl_eq, one_mul, one_mul, List.prod_cons]
    have hphi_cons : listPhi (p :: rest) = (p - 1) * listPhi rest := by
      unfold listPhi
      rw [listPhi_foldl_eq, listPhi_foldl_eq, one_mul, one_mul, List.map_cons, List.prod_cons]
    rw [hprod_cons, hphi_cons]
    calc List.foldl (fun a p => a / p * (p - 1)) (acc / p * (p - 1)) rest * (p * listProd rest)
        = (List.foldl (fun a p => a / p * (p - 1)) (acc / p * (p - 1)) rest * listProd rest) * p :=
          by ring
      _ = ((acc / p * (p - 1)) * listPhi rest) * p := by rw [ih ((acc / p) * (p - 1)) hn.2 hrest]
      _ = ((acc / p) * p) * ((p - 1) * listPhi rest) := by ring
      _ = acc * ((p - 1) * listPhi rest) := by rw [Nat.div_mul_cancel hpdvd]
private theorem foldl_totient_eq (n : ℕ) (hn : 1 ≤ n) :
    let ps := factorAux n n 2
    ps.foldl (fun acc p => (acc / p) * (p - 1)) n = Nat.totient n := by
  intro ps
  have hspec := factorAux_spec n n 2 hn (by omega) (by omega) (fun j hj1 hj2 => by omega)
  rcases hspec with ⟨hpw, hmem, hrec⟩
  have hnodup : ps.Nodup := hpw.nodup
  have hfin : ps.toFinset = n.primeFactors := by
    ext p; simp only [List.mem_toFinset, Nat.mem_primeFactors, ne_eq]; constructor
    · intro hp
      rcases hmem p hp with ⟨_, hp_prime, hp_dvd⟩
      exact ⟨hp_prime, hp_dvd, by omega⟩
    · rintro ⟨hp_prime, hp_dvd, _⟩
      exact hrec p hp_prime hp_dvd
  have h1 := foldl_totient_aux ps n hnodup (fun p hp => (hmem p hp).2)
  rw [listProd_eq_finset_prod ps hnodup, listPhi_eq_finset_prod ps hnodup, hfin] at h1
  have h2 := Nat.totient_mul_prod_primeFactors n
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos (fun p hp => Nat.pos_of_mem_primeFactors hp)
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
private theorem sq16_bound (q : ℕ) (hq : 7 < q) :
    Real.sqrt (q : ℝ) ≤ ((Nat.sqrt (256 * q - 1) + 1 : ℕ) : ℝ) / 16 := by
  set sq16 := Nat.sqrt (256 * q - 1) + 1
  have hlt : 256 * q - 1 < sq16 * sq16 := Nat.lt_succ_sqrt (256 * q - 1)
  have hle_nat : 256 * q ≤ sq16 * sq16 := by omega
  have hle_real : (q : ℝ) ≤ ((sq16 : ℝ) / 16) ^ 2 := by
    have h1 : (256 : ℝ) * (q : ℝ) ≤ (sq16 : ℝ) ^ 2 := by
      have hnat : 256 * q ≤ sq16 ^ 2 := by nlinarith
      exact_mod_cast hnat
    linarith
  calc Real.sqrt (q : ℝ) ≤ Real.sqrt (((sq16 : ℝ) / 16) ^ 2) := Real.sqrt_le_sqrt hle_real
    _ = (sq16 : ℝ) / 16 := Real.sqrt_sq (by positivity)
private theorem theta_eq_div (E : Finset ℕ) (hE : ∀ p ∈ E, 0 < p) :
    theta E = ((∏ p ∈ E, (p - 1) : ℕ) : ℝ) / ((∏ p ∈ E, p : ℕ) : ℝ) := by
  unfold theta
  push_cast; rw [← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hE p hp
  have hp1 : 1 ≤ p := hE p hp; rw [Nat.cast_sub hp1, Nat.cast_one]; field_simp
private theorem deltaS_eq_div (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) :
    let PS := ∏ p ∈ S, p
    let sumInv := ∑ p ∈ S, PS / p
    deltaS S = ((PS : ℝ) - (sumInv : ℝ)) / (PS : ℝ) := by
  intro PS sumInv
  have hPS_pos : (0 : ℝ) < PS := by exact_mod_cast Finset.prod_pos hS
  unfold deltaS
  have hsum : ∑ p ∈ S, (1 : ℝ) / p = (sumInv : ℝ) / (PS : ℝ) := by
    rw [eq_div_iff hPS_pos.ne', Finset.sum_mul]; simp only [sumInv, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hS p hp
    have hdvd : p ∣ PS := Finset.dvd_prod_of_mem _ hp
    have hnat : (PS / p : ℕ) * p = PS := Nat.div_mul_cancel hdvd
    have hreal : ((PS / p : ℕ) : ℝ) * (p : ℝ) = (PS : ℝ) := by exact_mod_cast hnat
    field_simp; linarith
  rw [hsum]; field_simp
private theorem list_sumInv_foldl (S : List ℕ) (PS init : ℕ) :
    S.foldl (fun acc p => acc + PS / p) init = init + (S.map (fun p => PS / p)).sum := by
  induction S generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih (init + PS / x)]; ring
private theorem list_sumInv_eq (S : List ℕ) (hn : S.Nodup) (PS : ℕ) :
    S.foldl (fun acc p => acc + PS / p) 0 = ∑ p ∈ S.toFinset, PS / p := by
  rw [list_sumInv_foldl S PS 0, zero_add]
  induction S with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hn; simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simp [hn.1]), ih hn.2]
private theorem lowerSieveStep_sound (n α k a b sq16 : ℕ) (ps : List ℕ)
    (hcond : AnalyticConds n α k a b) (hn_pos : 0 < n)
    (hsq : Real.sqrt (n + 1 : ℝ) ≤ (sq16 : ℝ) / 16)
    (hpw : ps.Pairwise (· < ·)) (hmem : ∀ p ∈ ps, p.Prime ∧ p ∣ n)
    (hfin : ps.toFinset = n.primeFactors)
    (s : ℕ) (hs : s ≤ ps.length)
    (st : ℕ × ℕ × ℕ)
    (hst : α ≤ st.1 ∧ (st.2.2 = 0 ∨ (0 < st.2.2 ∧ ∃ E S : Finset ℕ,
      Disjoint E S ∧ E ∪ S = n.primeFactors ∧ 0 < deltaS S ∧
      sieveL n E S ≤ (st.2.1 : ℝ) / (st.2.2 : ℝ)))) :
    let st' := lowerSieveStep n sq16 ps s st
    α ≤ st'.1 ∧ (st'.2.2 = 0 ∨ (0 < st'.2.2 ∧ ∃ E S : Finset ℕ,
      Disjoint E S ∧ E ∪ S = n.primeFactors ∧ 0 < deltaS S ∧
      sieveL n E S ≤ (st'.2.1 : ℝ) / (st'.2.2 : ℝ))) := by
  unfold lowerSieveStep
  dsimp only
  set r := ps.length; set S_l := ps.drop (r - s)
  set PS := listProd S_l; set sumInv := S_l.foldl (fun acc p => acc + PS / p) 0
  by_cases hskip : s ≠ 0 ∧ PS ≤ sumInv
  · rw [ite_eq_left hskip]; exact hst
  · rw [ite_eq_right hskip]
    set E_l := ps.take (r - s); set E := E_l.toFinset
    set S := S_l.toFinset; have hnodup : ps.Nodup := hpw.nodup
    have hsplit : E_l ++ S_l = ps := List.take_append_drop (r - s) ps
    have hnodup_app : (E_l ++ S_l).Nodup := hsplit ▸ hnodup
    have hnodupE : E_l.Nodup := (List.nodup_append.mp hnodup_app).1
    have hnodupS : S_l.Nodup := (List.nodup_append.mp hnodup_app).2.1
    have hdisj_l : List.Disjoint E_l S_l :=
      fun _ ha hb => (List.nodup_append.mp hnodup_app).2.2 _ ha _ hb rfl
    have hdisj : Disjoint E S := by
      rw [Finset.disjoint_left]; intro p hpE hpS
      exact hdisj_l (List.mem_toFinset.mp hpE) (List.mem_toFinset.mp hpS)
    have hunion : E ∪ S = n.primeFactors := by rw [← hfin, ← List.toFinset_append, hsplit]
    have hE_pos : ∀ p ∈ E, 0 < p := fun p hp => by
      have hp' : p ∈ ps := hsplit ▸ List.mem_append_left _ (List.mem_toFinset.mp hp)
      exact (hmem p hp').1.pos
    have hS_pos : ∀ p ∈ S, 0 < p := fun p hp => by
      have hp' : p ∈ ps := hsplit ▸ List.mem_append_right _ (List.mem_toFinset.mp hp)
      exact (hmem p hp').1.pos
    set PE := listProd E_l; set PhiE := listPhi E_l
    have hPE_eq : PE = ∏ p ∈ E, p := listProd_eq_finset_prod E_l hnodupE
    have hPhiE_eq : PhiE = ∏ p ∈ E, (p - 1) := listPhi_eq_finset_prod E_l hnodupE
    have hPS_eq : PS = ∏ p ∈ S, p := listProd_eq_finset_prod S_l hnodupS
    have hsumInv_eq : sumInv = ∑ p ∈ S, PS / p := list_sumInv_eq S_l hnodupS PS
    have hPE_pos : 0 < PE := hPE_eq ▸ Finset.prod_pos hE_pos
    have hPhiE_pos : 0 < PhiE := hPhiE_eq ▸ Finset.prod_pos fun p hp => by
      have hp' : p ∈ ps := hsplit ▸ List.mem_append_left _ (List.mem_toFinset.mp hp)
      have := (hmem p hp').1.two_le; omega
    have hPS_pos : 0 < PS := hPS_eq ▸ Finset.prod_pos hS_pos
    set Dnum := if s = 0 then 1 else PS - sumInv
    set Knum := if s = 0 then 2 ^ r - 1
      else 2 ^ (r - s) * ((s - 1) * PS + 2 * Dnum) - Dnum
    set Kden := Dnum
    have hDnum_pos : 0 < Dnum := by
      by_cases hs0 : s = 0
      · simp [Dnum, hs0]
      · simp only [Dnum, ite_eq_right hs0]
        push Not at hskip
        exact Nat.sub_pos_of_lt (hskip hs0)
    have hdelta_eq : deltaS S = (Dnum : ℝ) / (PS : ℝ) := by
      by_cases hs0 : s = 0
      · have hS_nil : S_l = [] := by
          rw [List.drop_eq_nil_iff]; omega
        have hS_empty : S = ∅ := by simp [S, hS_nil]
        have hPS1 : PS = 1 := by simp [PS, hS_nil, listProd]
        simp [Dnum, hs0, hS_empty, hPS1, deltaS]
      · simp only [Dnum, ite_eq_right hs0]
        rw [deltaS_eq_div S hS_pos, ← hPS_eq, ← hsumInv_eq]
        have hle : sumInv ≤ PS := by push Not at hskip; exact le_of_lt (hskip hs0)
        rw [Nat.cast_sub hle]
    have hdelta_pos : 0 < deltaS S := by rw [hdelta_eq]; positivity
    have hE_card : E.card = r - s := by
      rw [List.toFinset_card_of_nodup hnodupE, List.length_take]; omega
    have hS_card : S.card = s := by
      rw [List.toFinset_card_of_nodup hnodupS, List.length_drop]; omega
    have hsieveK_eq : sieveK E S = (Knum : ℝ) / (Kden : ℝ) := by
      by_cases hs0 : s = 0
      · have hS_nil : S_l = [] := by rw [List.drop_eq_nil_iff]; omega
        have hS_empty : S = ∅ := by simp [S, hS_nil]
        simp only [sieveK, ite_eq_left hS_empty, Knum, Kden, Dnum, ite_eq_left hs0]
        rw [hE_card, hs0, Nat.sub_zero]; have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        rw [Nat.cast_sub hpow]; norm_num
      · have hS_ne : S ≠ ∅ := by
          intro h
          have : S.card = 0 := by simp [h]
          omega
        simp only [sieveK, ite_eq_right hS_ne, Knum, Kden, ite_eq_right hs0]
        rw [hE_card, hS_card, hdelta_eq]
        have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
        have hD_pos_r : (0 : ℝ) < Dnum := by exact_mod_cast hDnum_pos
        have hPS_pos_r : (0 : ℝ) < PS := by exact_mod_cast hPS_pos
        have hle_sub : Dnum ≤ 2 ^ (r - s) * ((s - 1) * PS + 2 * Dnum) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
        rw [Nat.cast_sub hle_sub]; push_cast; rw [Nat.cast_sub hs1]; field_simp; ring
    set Ln0 := Knum * sq16 + 16 * Kden; set Ld0 := 16 * Kden
    set g := Nat.gcd Ln0 Ld0; set Ln := Ln0 / g; set Ld := Ld0 / g
    have hLd0_pos : 0 < Ld0 := by omega
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right Ln0 hLd0_pos
    have hg_dvd_n : g ∣ Ln0 := Nat.gcd_dvd_left Ln0 Ld0
    have hg_dvd_d : g ∣ Ld0 := Nat.gcd_dvd_right Ln0 Ld0
    have hLd_pos : 0 < Ld := Nat.div_pos (Nat.le_of_dvd hLd0_pos hg_dvd_d) hg_pos
    have hLn_div_Ld : (Ln : ℝ) / (Ld : ℝ) = (Ln0 : ℝ) / (Ld0 : ℝ) := by
      have hn_eq : Ln * g = Ln0 := Nat.div_mul_cancel hg_dvd_n
      have hd_eq : Ld * g = Ld0 := Nat.div_mul_cancel hg_dvd_d
      have hn_r : (Ln : ℝ) * (g : ℝ) = (Ln0 : ℝ) := by exact_mod_cast hn_eq
      have hd_r : (Ld : ℝ) * (g : ℝ) = (Ld0 : ℝ) := by exact_mod_cast hd_eq
      have hg_r : (0 : ℝ) < g := by exact_mod_cast hg_pos
      have hLd_r : (0 : ℝ) < Ld := by exact_mod_cast hLd_pos
      have hLd0_r : (0 : ℝ) < Ld0 := by exact_mod_cast hLd0_pos
      field_simp
      nlinarith
    have hL_le : sieveL n E S ≤ (Ln : ℝ) / (Ld : ℝ) := by
      rw [hLn_div_Ld]; unfold sieveL; rw [hsieveK_eq]
      have hK_nonneg : (0 : ℝ) ≤ (Knum : ℝ) / (Kden : ℝ) := by positivity
      have h1 : (Knum : ℝ) / (Kden : ℝ) * Real.sqrt (n + 1 : ℝ) + 1 ≤
          (Knum : ℝ) / (Kden : ℝ) * ((sq16 : ℝ) / 16) + 1 := by
        gcongr
      refine le_trans h1 ?_
      have hKden_r : (0 : ℝ) < Kden := by exact_mod_cast hDnum_pos
      push_cast [Ln0, Ld0]; field_simp; exact le_rfl
    have h78 := hcond.2.2.2.2.2.2.1 E S hdisj hunion hdelta_pos; have h7 := h78.1
    have halpha_le_n : (α : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcond.2.2.2.2.1
    have hL_diff : 0 ≤ (Ln : ℝ) / (Ld : ℝ) - sieveL n E S := sub_nonneg.mpr hL_le
    have h7_sq : (α : ℝ) * ((n : ℝ) + (Ln : ℝ) / (Ld : ℝ)) ≤
        (n : ℝ) * ((Ln : ℝ) / (Ld : ℝ) + 1 / (theta E * deltaS S)) := by
      have hadd := mul_le_mul_of_nonneg_right halpha_le_n hL_diff; linarith
    have htheta_eq : theta E = (PhiE : ℝ) / (PE : ℝ) := by
      rw [theta_eq_div E hE_pos, hPhiE_eq, hPE_eq]
    rw [htheta_eq, hdelta_eq] at h7_sq
    have hden_pos : 0 < (n * Ld + Ln) * PhiE * Dnum := by positivity
    have hα_mul : α * ((n * Ld + Ln) * PhiE * Dnum) ≤
        n * Ln * PhiE * Dnum + n * Ld * PE * PS := by
      have hreal : (α : ℝ) * (((n : ℝ) * Ld + Ln) * PhiE * Dnum) ≤
          (n : ℝ) * Ln * PhiE * Dnum + (n : ℝ) * Ld * PE * PS := by
        have hLd_r : (0 : ℝ) < Ld := by exact_mod_cast hLd_pos
        have hPhi_r : (0 : ℝ) < PhiE := by exact_mod_cast hPhiE_pos
        have hPE_r : (0 : ℝ) < PE := by exact_mod_cast hPE_pos
        have hD_r : (0 : ℝ) < Dnum := by exact_mod_cast hDnum_pos
        have hPS_r : (0 : ℝ) < PS := by exact_mod_cast hPS_pos
        field_simp at h7_sq
        nlinarith
      exact_mod_cast hreal
    have hα_le_aS : α ≤ (n * Ln * PhiE * Dnum + n * Ld * PE * PS) /
        ((n * Ld + Ln) * PhiE * Dnum) :=
      (Nat.le_div_iff_mul_le hden_pos).mpr hα_mul
    by_cases hs0 : s = 0
    · simp only [Dnum, Knum, Kden, Ln0, Ld0, g, Ln, Ld, hs0, ↓reduceIte, mul_one] at hα_le_aS
      simp only [Dnum, Knum, Kden, Ln0, Ld0, g, Ln, Ld, hs0, ↓reduceIte, mul_one] at hLd_pos hL_le ⊢
      refine ⟨le_min hst.1 hα_le_aS, Or.inr ?_⟩
      split_ifs with hbest
      · exact ⟨hLd_pos, E, S, hdisj, hunion, hdelta_pos, hL_le⟩
      · rcases hst.2 with h0 | ⟨hLd_old, E', S', hdisj', hunion', hdelta', hL'⟩
        · exfalso; exact hbest (Or.inl h0)
        · exact ⟨hLd_old, E', S', hdisj', hunion', hdelta', hL'⟩
    · simp only [Dnum, Knum, Kden, Ln0, Ld0, g, Ln, Ld, hs0, ↓reduceIte] at hα_le_aS
      simp only [Dnum, Knum, Kden, Ln0, Ld0, g, Ln, Ld, hs0, ↓reduceIte] at hLd_pos hL_le ⊢
      refine ⟨le_min hst.1 hα_le_aS, Or.inr ?_⟩
      split_ifs with hbest
      · exact ⟨hLd_pos, E, S, hdisj, hunion, hdelta_pos, hL_le⟩
      · rcases hst.2 with h0 | ⟨hLd_old, E', S', hdisj', hunion', hdelta', hL'⟩
        · exfalso; exact hbest (Or.inl h0)
        · exact ⟨hLd_old, E', S', hdisj', hunion', hdelta', hL'⟩
private theorem buildPrefixes_sound (n α k a b phi sq16 : ℕ) (ps : List ℕ)
    (hcond : AnalyticConds n α k a b) (hphi : phi = Nat.totient n)
    (hsq : Real.sqrt (n + 1 : ℝ) ≤ (sq16 : ℝ) / 16)
    (hpw : ps.Pairwise (· < ·)) (hmem : ∀ p ∈ ps, p.Prime ∧ p ∣ n)
    (hfin : ps.toFinset = n.primeFactors) :
    let (alphaUpMin, prefixes) := buildPrefixes n phi sq16 ps
    α ≤ alphaUpMin ∧
    ∀ PEt PhiEt leNum, (PEt, PhiEt, leNum) ∈ prefixes →
      ∃ E : Finset ℕ, E ⊆ n.primeFactors ∧
        0 < PEt ∧ 0 < PhiEt ∧
        theta E = (PhiEt : ℝ) / (PEt : ℝ) ∧
        upperL n E ≤ (leNum : ℝ) / 16 := by
  unfold buildPrefixes
  suffices hgo : ∀ (rem : List ℕ) (t PEt PhiEt bestA : ℕ)
      (acc : List (ℕ × ℕ × ℕ)) (pref : List ℕ),
      pref ++ rem = ps →
      t = pref.length →
      PEt = listProd pref →
      PhiEt = listPhi pref →
      α ≤ bestA →
      (∀ x ∈ acc, ∃ E : Finset ℕ, E ⊆ n.primeFactors ∧
        0 < x.1 ∧ 0 < x.2.1 ∧
        theta E = (x.2.1 : ℝ) / (x.1 : ℝ) ∧
        upperL n E ≤ (x.2.2 : ℝ) / 16) →
      let res := buildPrefixes.go n phi sq16 rem t PEt PhiEt bestA acc
      α ≤ res.1 ∧
      ∀ x ∈ res.2, ∃ E : Finset ℕ, E ⊆ n.primeFactors ∧
        0 < x.1 ∧ 0 < x.2.1 ∧
        theta E = (x.2.1 : ℝ) / (x.1 : ℝ) ∧
        upperL n E ≤ (x.2.2 : ℝ) / 16 by
    have h1 := hgo ps 0 1 1 (n + 1) [] [] rfl rfl rfl rfl (le_trans hcond.2.2.2.2.1 (Nat.le_succ n))
      (fun x hx => by simp at hx)
    refine ⟨h1.1, fun PEt PhiEt leNum hx => h1.2 (PEt, PhiEt, leNum) hx⟩
  intro rem
  induction rem with
  | nil =>
    intro t PEt PhiEt bestA acc pref _ _ _ _ hbest hacc; refine ⟨hbest, fun x hx => ?_⟩
    dsimp only [buildPrefixes.go] at hx; rw [List.mem_reverse] at hx; exact hacc x hx
  | cons p rest ih =>
    intro t PEt PhiEt bestA acc pref happ ht hPE hPhi hbest hacc; set pref' := pref ++ [p]
    have happ' : pref' ++ rest = ps := by simp [pref', happ]
    have ht' : t + 1 = pref'.length := by simp [pref', ht]
    have hPE' : PEt * p = listProd pref' := by
      simp only [pref', listProd, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hPE, listProd]
    have hPhi' : PhiEt * (p - 1) = listPhi pref' := by
      simp only [pref', listPhi, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hPhi, listPhi]
    set E := pref'.toFinset; have hnodup_ps : ps.Nodup := hpw.nodup
    have hnodup_pref' : pref'.Nodup :=
      (List.nodup_append.mp (happ' ▸ hnodup_ps)).1
    have hE_sub : E ⊆ n.primeFactors := by
      rw [← hfin]; intro x hx
      rw [List.mem_toFinset] at hx ⊢; exact happ' ▸ List.mem_append_left _ hx
    have hE_pos : ∀ q ∈ E, 0 < q := fun q hq => by
      have hq' : q ∈ ps := happ' ▸ List.mem_append_left _ (List.mem_toFinset.mp hq)
      exact (hmem q hq').1.pos
    have hPE'_eq : PEt * p = ∏ q ∈ E, q := hPE' ▸ listProd_eq_finset_prod pref' hnodup_pref'
    have hPhi'_eq : PhiEt * (p - 1) = ∏ q ∈ E, (q - 1) :=
      hPhi' ▸ listPhi_eq_finset_prod pref' hnodup_pref'
    have hPE'_pos : 0 < PEt * p := hPE'_eq ▸ Finset.prod_pos hE_pos
    have hPhi'_pos : 0 < PhiEt * (p - 1) := hPhi'_eq ▸ Finset.prod_pos fun q hq => by
      have hq' : q ∈ ps := happ' ▸ List.mem_append_left _ (List.mem_toFinset.mp hq)
      have := (hmem q hq').1.two_le; omega
    have htheta_eq : theta E = ((PhiEt * (p - 1) : ℕ) : ℝ) / ((PEt * p : ℕ) : ℝ) := by
      rw [theta_eq_div E hE_pos, hPE'_eq, hPhi'_eq]
    have hE_card : E.card = t + 1 := by rw [List.toFinset_card_of_nodup hnodup_pref', ← ht']
    set leNum := (2 ^ (t + 1) - 1) * sq16 + 16
    have hupperL_le : upperL n E ≤ (leNum : ℝ) / 16 := by
      unfold upperL; rw [hE_card]; have hpow : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
      have h1 : ((2 : ℝ) ^ (t + 1) - 1) * Real.sqrt (n + 1 : ℝ) + 1 ≤
          ((2 : ℝ) ^ (t + 1) - 1) * ((sq16 : ℝ) / 16) + 1 := by
        gcongr
        have : (1 : ℝ) ≤ 2 ^ (t + 1) := by exact_mod_cast hpow
        linarith
      refine le_trans h1 ?_; push_cast [leNum]; rw [Nat.cast_sub hpow, Nat.cast_one]; push_cast
      ring_nf; exact le_rfl
    have h9 := (hcond.2.2.2.2.2.2.2 E hE_sub).1; rw [htheta_eq] at h9
    set num := (phi - 1) * (PEt * p) * n * 16; set den := (PhiEt * (p - 1)) * (16 * n + leNum)
    set ceilVal := (num + den - 1) / den
    have hden_pos : 0 < den := Nat.mul_pos hPhi'_pos (by omega)
    have hα_le_n : α ≤ n := hcond.2.2.2.2.1
    have h9_nat : num ≤ (n - α) * den := by
      have h9' : ((phi - 1 : ℕ) : ℝ) * (n : ℝ) ≤
          ((PhiEt * (p - 1) : ℕ) : ℝ) / ((PEt * p : ℕ) : ℝ) *
          ((n - α : ℕ) : ℝ) * ((n : ℝ) + (leNum : ℝ) / 16) := by
        rw [Nat.cast_sub hα_le_n]
        by_cases h0 : phi = 0
        · rw [hphi] at h0
          have hn_pos : 0 < n := by linarith [hcond.1, hcond.2.1, hcond.2.2.1]
          have : 0 < Nat.totient n := Nat.totient_pos.mpr hn_pos; omega
        · rw [← hphi] at h9
          have hsub : ((phi - 1 : ℕ) : ℝ) = (phi : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0), Nat.cast_one]
          rw [hsub]
          have h1 : ((PhiEt * (p - 1) : ℕ) : ℝ) / ((PEt * p : ℕ) : ℝ) *
              ((n : ℝ) - (α : ℝ)) * ((n : ℝ) + upperL n E) ≤
              ((PhiEt * (p - 1) : ℕ) : ℝ) / ((PEt * p : ℕ) : ℝ) *
              ((n : ℝ) - (α : ℝ)) * ((n : ℝ) + (leNum : ℝ) / 16) := by
            gcongr
            exact mul_nonneg (by positivity)
              (sub_nonneg.mpr (by exact_mod_cast hα_le_n))
          exact le_trans h9 h1
      have hPE_r : (0 : ℝ) < (PEt * p : ℕ) := by exact_mod_cast hPE'_pos
      have h9'' : (num : ℝ) ≤ ((n - α : ℕ) : ℝ) * (den : ℝ) := by
        field_simp at h9'
        have hnum_r : (num : ℝ) = ↑(phi - 1) * ↑n * ↑(PEt * p) * 16 := by push_cast [num]; ring
        have hden_r : ((n - α : ℕ) : ℝ) * (den : ℝ) =
            ↑(PhiEt * (p - 1)) * ↑(n - α) * (↑n * 16 + ↑leNum) := by
          push_cast [den]; ring
        linarith
      exact_mod_cast h9''
    have hceil_le : ceilVal ≤ n - α := by
      have h1 : num ≤ (n - α) * den := h9_nat
      have h2 : num + den - 1 < (n - α + 1) * den := by rw [add_mul, one_mul]; omega
      have h3 : (num + den - 1) / den < n - α + 1 := (Nat.div_lt_iff_lt_mul hden_pos).mpr h2
      omega
    have hα_le_up : α ≤ n - ceilVal := by omega
    apply ih (t + 1) (PEt * p) (PhiEt * (p - 1)) (min bestA (n - ceilVal))
      ((PEt * p, PhiEt * (p - 1), leNum) :: acc) pref' happ' ht' hPE' hPhi'
      (le_min hbest hα_le_up)
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨E, hE_sub, hPE'_pos, hPhi'_pos, htheta_eq, hupperL_le⟩
    · exact hacc x hx
private theorem findACut_prop (fuel n kMax bestLn bestLd a0 hi : ℕ) :
    let c := findACut fuel n kMax bestLn bestLd a0 hi
    c = n / 2 + 1 ∨
    (c ≤ hi ∧ bestLn ^ 2 * (c + kMax) * (n - c) <
      n ^ 2 * bestLd ^ 2 * c * (n - kMax - c)) := by
  induction fuel generalizing a0 with
  | zero => left; rfl
  | succ fuel ih =>
    unfold findACut
    split_ifs with hle hlt
    · right; exact ⟨hle, hlt⟩
    · exact ih (a0 + 1)
    · left; rfl
private theorem findACut_sound_aux (n α k a b kMax bestLn bestLd aCut : ℕ)
    (hcond : AnalyticConds n α k a b)
    (hLd_pos : 0 < bestLd)
    (hL_bound : ∃ E S : Finset ℕ, Disjoint E S ∧ E ∪ S = n.primeFactors ∧ 0 < deltaS S ∧
      sieveL n E S ≤ (bestLn : ℝ) / (bestLd : ℝ))
    (hk_max : k ≤ kMax) (hLn_lt : bestLn < n * bestLd)
    (hprop : aCut = n / 2 + 1 ∨
      (aCut ≤ (n - kMax) / 2 ∧ bestLn ^ 2 * (aCut + kMax) * (n - aCut) <
        n ^ 2 * bestLd ^ 2 * aCut * (n - kMax - aCut))) :
    a < aCut := by
  have ha_le_b : a ≤ b := hcond.2.1; have habk : a + b + k = n := hcond.2.2.1
  rcases hprop with hc | ⟨hc_le, hc_lt⟩
  · rw [hc]; omega
  · by_contra hna
    have hca : aCut ≤ a := by omega
    have hcb : aCut ≤ b := le_trans hca ha_le_b
    rcases hL_bound with ⟨E, S, hdisj, hunion, hdelta, hL_le⟩
    have h8 := (hcond.2.2.2.2.2.2.1 E S hdisj hunion hdelta).2
    have hL_nonneg : 0 ≤ sieveL n E S := by
      unfold sieveL sieveK
      split_ifs with hS
      · have : (1 : ℝ) ≤ (2 : ℝ) ^ E.card := by exact_mod_cast Nat.one_le_two_pow
        have : 0 ≤ ((2 : ℝ) ^ E.card - 1) * Real.sqrt (n + 1 : ℝ) := by positivity
        linarith
      · have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        have h1 : (0 : ℝ) ≤ (S.card : ℝ) - 1 := by
          have : (1 : ℝ) ≤ S.card := by exact_mod_cast hS_pos
          linarith
        have h2 : (2 : ℝ) ≤ ((S.card : ℝ) - 1) / deltaS S + 2 := by
          have : 0 ≤ ((S.card : ℝ) - 1) / deltaS S := by positivity
          linarith
        have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ E.card := by exact_mod_cast Nat.one_le_two_pow
        have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ E.card * (((S.card : ℝ) - 1) / deltaS S + 2) - 1 := by
          nlinarith
        have h5 : 0 ≤ ((2 : ℝ) ^ E.card * (((S.card : ℝ) - 1) / deltaS S + 2) - 1) *
            Real.sqrt (n + 1 : ℝ) := by positivity
        linarith
    have hL2 : (sieveL n E S) ^ 2 ≤ ((bestLn : ℝ) / (bestLd : ℝ)) ^ 2 := by
      have : 0 ≤ (bestLn : ℝ) / (bestLd : ℝ) := by positivity
      nlinarith
    have h8_rat : (n : ℝ) ^ 2 * a * b ≤
        ((bestLn : ℝ) / (bestLd : ℝ)) ^ 2 * ((a : ℝ) + k) * ((b : ℝ) + k) := by
      have hk_nonneg : (0 : ℝ) ≤ ((a : ℝ) + k) * ((b : ℝ) + k) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hL2 hk_nonneg; linarith
    have h8_nat : n ^ 2 * bestLd ^ 2 * (a * b) ≤ bestLn ^ 2 * ((a + k) * (b + k)) := by
      have hLd_r : (0 : ℝ) < bestLd := by exact_mod_cast hLd_pos
      have hreal : ((n : ℝ) ^ 2 * bestLd ^ 2 * (a * b)) ≤
          ((bestLn : ℝ) ^ 2 * ((a + k) * (b + k))) := by
        field_simp at h8_rat
        nlinarith
      exact_mod_cast hreal
    have hab_id : (a + k) * (b + k) = a * b + k * n := by
      have : a + b + k = n := habk
      nlinarith
    have h_ab_ge : aCut * (n - kMax - aCut) ≤ a * b := by
      have h2 : n - kMax - aCut ≤ n - k - aCut := by omega
      have h3 : a * b = aCut * (n - k - aCut) + (a - aCut) * (b - aCut) := by
        zify [hca, hcb, show k ≤ n by omega, show aCut ≤ n - k by omega]
        have hsum : (a : ℤ) + b + k = n := by exact_mod_cast habk
        nlinarith only [hsum]
      have h4 : aCut * (n - kMax - aCut) ≤ aCut * (n - k - aCut) := Nat.mul_le_mul_left aCut h2
      omega
    have hle_sq : bestLn ^ 2 ≤ n ^ 2 * bestLd ^ 2 := by nlinarith only [hLn_lt]
    have h13 : (n ^ 2 * bestLd ^ 2 - bestLn ^ 2) * (aCut * (n - kMax - aCut)) ≤
        bestLn ^ 2 * (kMax * n) := by
      have h_lhs : (n ^ 2 * bestLd ^ 2 - bestLn ^ 2) * (aCut * (n - kMax - aCut)) ≤
          (n ^ 2 * bestLd ^ 2 - bestLn ^ 2) * (a * b) := Nat.mul_le_mul_left _ h_ab_ge
      have h_mid : (n ^ 2 * bestLd ^ 2 - bestLn ^ 2) * (a * b) ≤ bestLn ^ 2 * (k * n) := by
        rw [hab_id] at h8_nat
        zify [hle_sq] at h8_nat ⊢
        linarith only [h8_nat]
      have h_rhs : bestLn ^ 2 * (k * n) ≤ bestLn ^ 2 * (kMax * n) := by gcongr
      exact le_trans h_lhs (le_trans h_mid h_rhs)
    have hc_id : (aCut + kMax) * (n - aCut) = aCut * (n - kMax - aCut) + kMax * n := by
      have h_rhs_pos : 0 < n ^ 2 * bestLd ^ 2 * aCut * (n - kMax - aCut) :=
        Nat.zero_lt_of_lt hc_lt
      have h_sub_pos : 0 < n - kMax - aCut := Nat.pos_of_mul_pos_left h_rhs_pos
      have h1 : aCut + kMax ≤ n := by omega
      have h2 : kMax + aCut ≤ n := by omega
      zify [hc_le, h1, h2, show aCut ≤ n by omega, show kMax ≤ n by omega,
        show aCut ≤ n - kMax by omega]
      ring
    have h14 : n ^ 2 * bestLd ^ 2 * aCut * (n - kMax - aCut) ≤
        bestLn ^ 2 * (aCut + kMax) * (n - aCut) := by
      have h13z : ((n : ℤ) ^ 2 * bestLd ^ 2 - bestLn ^ 2) *
          ((aCut : ℤ) * ((n - kMax - aCut : ℕ) : ℤ)) ≤
          (bestLn : ℤ) ^ 2 * ((kMax : ℤ) * n) := by
        zify [hle_sq] at h13
        exact h13
      have hcidz : ((aCut + kMax : ℕ) : ℤ) * ((n - aCut : ℕ) : ℤ) =
          ((aCut : ℤ) * ((n - kMax - aCut : ℕ) : ℤ)) + (kMax : ℤ) * n := by
        exact_mod_cast hc_id
      have h1 : ((n : ℤ) ^ 2 * bestLd ^ 2 - bestLn ^ 2) *
          ((aCut : ℤ) * ((n - kMax - aCut : ℕ) : ℤ)) =
          (n : ℤ) ^ 2 * bestLd ^ 2 * aCut * ((n - kMax - aCut : ℕ) : ℤ) -
          (bestLn : ℤ) ^ 2 * ((aCut : ℤ) * ((n - kMax - aCut : ℕ) : ℤ)) := by ring
      have h2 : (bestLn : ℤ) ^ 2 * ((aCut + kMax : ℕ) : ℤ) * ((n - aCut : ℕ) : ℤ) =
          (bestLn : ℤ) ^ 2 * ((aCut : ℤ) * ((n - kMax - aCut : ℕ) : ℤ)) +
          (bestLn : ℤ) ^ 2 * ((kMax : ℤ) * n) := by
        rw [mul_assoc, hcidz]; ring
      have hres : (n : ℤ) ^ 2 * bestLd ^ 2 * aCut * ((n - kMax - aCut : ℕ) : ℤ) ≤
          (bestLn : ℤ) ^ 2 * ((aCut + kMax : ℕ) : ℤ) * ((n - aCut : ℕ) : ℤ) := by
        linarith only [h13z, h1, h2]
      exact_mod_cast hres
    omega
private theorem findACut_sound (n α k a b kMax bestLn bestLd aLo : ℕ)
    (hcond : AnalyticConds n α k a b)
    (hLd_pos : 0 < bestLd)
    (hL_bound : ∃ E S : Finset ℕ, Disjoint E S ∧ E ∪ S = n.primeFactors ∧ 0 < deltaS S ∧
      sieveL n E S ≤ (bestLn : ℝ) / (bestLd : ℝ))
    (hk_max : k ≤ kMax) (hLn_lt : bestLn < n * bestLd) :
    let aCut := findACut ((n - kMax) / 2 + 1 - aLo) n kMax bestLn bestLd aLo ((n - kMax) / 2)
    a < aCut :=
  findACut_sound_aux n α k a b kMax bestLn bestLd _ hcond hLd_pos hL_bound hk_max hLn_lt
    (findACut_prop ((n - kMax) / 2 + 1 - aLo) n kMax bestLn bestLd aLo ((n - kMax) / 2))
private theorem checkSmallARange_sound (n α k a b phi kMax : ℕ)
    (prefixes : List (ℕ × ℕ × ℕ)) (aLo aCut : ℕ)
    (hcond : AnalyticConds n α k a b)
    (hphi : phi = Nat.totient n)
    (hk_max : k ≤ kMax)
    (ha_lo : aLo ≤ a) (ha_cut : a < aCut)
    (hpref : ∀ PEt PhiEt leNum, (PEt, PhiEt, leNum) ∈ prefixes →
      ∃ E : Finset ℕ, E ⊆ n.primeFactors ∧
        0 < PEt ∧ 0 < PhiEt ∧
        theta E = (PhiEt : ℝ) / (PEt : ℝ) ∧
        upperL n E ≤ (leNum : ℝ) / 16)
    (hchk : checkSmallARange (aCut - aLo) n phi kMax prefixes aLo aCut = true) :
    False := by
  suffices h : ∀ (fuel a0 : ℕ), aCut - a0 ≤ fuel → a0 ≤ a → a < aCut →
      checkSmallARange fuel n phi kMax prefixes a0 aCut = true → False from
    h (aCut - aLo) aLo le_rfl ha_lo ha_cut hchk
  intro fuel
  induction fuel with
  | zero => intro a0 hfuel ha0 ha1 _; omega
  | succ fuel ih =>
    intro a0 hfuel ha0 ha1 hchk0; unfold checkSmallARange at hchk0
    rw [ite_eq_left (by omega)] at hchk0
    dsimp only at hchk0
    split_ifs at hchk0 with hkilled
    · by_cases heq : a0 = a
      · subst a0
        rw [List.any_eq_true] at hkilled
        rcases hkilled with ⟨⟨PEt, PhiEt, leNum⟩, hmem, hcond_p⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond_p
        rcases hcond_p with ⟨hlhs_gt, hgt⟩
        rcases hpref PEt PhiEt leNum hmem with
          ⟨E, hE_sub, hPE_pos, hPhi_pos, htheta_eq, hLE_le⟩
        have h10 := (hcond.2.2.2.2.2.2.2 E hE_sub).2; rw [htheta_eq] at h10
        have ha_pos : 0 < a := hcond.1; have habk : a + b + k = n := hcond.2.2.1
        have hphi_le : phi ≤ a + k := hphi ▸ hcond.2.2.2.2.2.1
        have hphi_pos : 0 < phi := by rw [hphi]; exact Nat.totient_pos.mpr (by omega)
        have h10_1 : (a : ℝ) * ((phi : ℝ) - 1) * n ≤
            ((PhiEt : ℝ) / (PEt : ℝ)) * a * (a + k) * n +
            ((PhiEt : ℝ) / (PEt : ℝ)) * ((leNum : ℝ) / 16) *
            Real.sqrt (a * b * (a + k) * (b + k)) := by
          rw [← hphi] at h10
          have hsqrt_nn : 0 ≤ Real.sqrt ((a : ℝ) * b * (a + k) * (b + k)) := Real.sqrt_nonneg _
          have htheta_nn : 0 ≤ (PhiEt : ℝ) / (PEt : ℝ) := by positivity
          have hmul : ((PhiEt : ℝ) / (PEt : ℝ)) * upperL n E *
              Real.sqrt ((a : ℝ) * b * (a + k) * (b + k)) ≤
              ((PhiEt : ℝ) / (PEt : ℝ)) * ((leNum : ℝ) / 16) *
              Real.sqrt ((a : ℝ) * b * (a + k) * (b + k)) := by
            gcongr
          linarith
        have hPE_r : (0 : ℝ) < PEt := by exact_mod_cast hPE_pos
        set lhs0 := n * PEt * (phi - 1); set M := a + kMax; set rhs0 := n * PhiEt * M
        have hM_ge : a + k ≤ M := by omega
        have h10_2 : (a : ℝ) * (16 * ((lhs0 : ℝ) - (rhs0 : ℝ))) ≤
            (PhiEt : ℝ) * leNum * Real.sqrt ((a : ℝ) * b * (a + k) * (b + k)) := by
          have hphi1 : ((phi - 1 : ℕ) : ℝ) = (phi : ℝ) - 1 := by
            rw [Nat.cast_sub hphi_pos, Nat.cast_one]
          have h1 : (a : ℝ) * 16 * ((n : ℝ) * PEt * ((phi : ℝ) - 1) -
              (n : ℝ) * PhiEt * ((a : ℝ) + k)) ≤
              (PhiEt : ℝ) * leNum * Real.sqrt ((a : ℝ) * b * (a + k) * (b + k)) := by
            have hrad_eq : (a : ℝ) * b * (a + k) * (b + k) =
                (a : ℝ) * (a + k) * b * (b + k) := by ring
            field_simp at h10_1; rw [hrad_eq]
            nlinarith
          have h2 : (rhs0 : ℝ) ≥ (n : ℝ) * PhiEt * ((a : ℝ) + k) := by
            push_cast [rhs0, M]
            have : (a : ℝ) + k ≤ (a : ℝ) + kMax := by exact_mod_cast hM_ge
            have hle : (n : ℝ) * PhiEt * ((a : ℝ) + k) ≤ (n : ℝ) * PhiEt * ((a : ℝ) + kMax) := by
              gcongr
            linarith
          have h3 : (lhs0 : ℝ) = (n : ℝ) * PEt * ((phi : ℝ) - 1) := by
            push_cast [lhs0]; rw [hphi1]
          nlinarith
        have h_diff_pos : (0 : ℝ) ≤ (a : ℝ) * (16 * ((lhs0 : ℝ) - (rhs0 : ℝ))) := by
          have : (rhs0 : ℝ) < lhs0 := by exact_mod_cast hlhs_gt
          positivity
        have hsq_le : ((a : ℝ) * (16 * ((lhs0 : ℝ) - (rhs0 : ℝ)))) ^ 2 ≤
            ((PhiEt : ℝ) * leNum * Real.sqrt ((a : ℝ) * b * (a + k) * (b + k))) ^ 2 :=
          sq_le_sq' (by linarith) h10_2
        have hrad_nn : 0 ≤ (a : ℝ) * b * (a + k) * (b + k) := by positivity
        simp only [mul_pow, Real.sq_sqrt hrad_nn] at hsq_le
        have h_nat_sq : a ^ 2 * (16 * (lhs0 - rhs0)) ^ 2 ≤
            (PhiEt * leNum) ^ 2 * (a * b * (a + k) * (b + k)) := by
          have hsub : ((lhs0 - rhs0 : ℕ) : ℝ) = (lhs0 : ℝ) - (rhs0 : ℝ) := by
            rw [Nat.cast_sub (le_of_lt hlhs_gt)]
          have hreal : ((a : ℝ) ^ 2 * (16 * ((lhs0 - rhs0 : ℕ) : ℝ)) ^ 2) ≤
              ((PhiEt : ℝ) * leNum) ^ 2 * ((a : ℝ) * b * (a + k) * (b + k)) := by
            rw [hsub]; nlinarith
          exact_mod_cast hreal
        have h_div_a : a * (16 * (lhs0 - rhs0)) ^ 2 ≤
            (PhiEt * leNum) ^ 2 * (b * (a + k) * (b + k)) := by
          have h1 : a * (a * (16 * (lhs0 - rhs0)) ^ 2) ≤
              a * ((PhiEt * leNum) ^ 2 * (b * (a + k) * (b + k))) := by
            calc a * (a * (16 * (lhs0 - rhs0)) ^ 2)
                = a ^ 2 * (16 * (lhs0 - rhs0)) ^ 2 := by ring
              _ ≤ (PhiEt * leNum) ^ 2 * (a * b * (a + k) * (b + k)) := h_nat_sq
              _ = a * ((PhiEt * leNum) ^ 2 * (b * (a + k) * (b + k))) := by ring
          exact Nat.le_of_mul_le_mul_left h1 ha_pos
        have hb_le : b ≤ n - phi := by omega
        have hbk_eq : b + k = n - a := by omega
        have h_mono : (PhiEt * leNum) ^ 2 * (b * (a + k) * (b + k)) ≤
            (PhiEt * leNum) ^ 2 * ((n - phi) * M * (n - a)) := by
          rw [hbk_eq]
          gcongr
        have h_contra : (16 * (lhs0 - rhs0)) ^ 2 * a ≤
            (PhiEt * leNum) ^ 2 * (n - phi) * M * (n - a) := by
          calc (16 * (lhs0 - rhs0)) ^ 2 * a
              = a * (16 * (lhs0 - rhs0)) ^ 2 := by ring
            _ ≤ (PhiEt * leNum) ^ 2 * (b * (a + k) * (b + k)) := h_div_a
            _ ≤ (PhiEt * leNum) ^ 2 * ((n - phi) * M * (n - a)) := h_mono
            _ = (PhiEt * leNum) ^ 2 * (n - phi) * M * (n - a) := by ring
        omega
      · exact ih (a0 + 1) (by omega) (by omega) ha1 hchk0
theorem checkAnalyticQ_sound (q : ℕ) (hq7 : 7 < q) (hpp : IsPrimePowerNat q)
    (hne : q ∉ except44) (hchk : checkAnalyticQ q = true) :
    ∀ α k a b, ¬ AnalyticConds (q - 1) α k a b := by
  intro α k a b hcond; unfold checkAnalyticQ at hchk; rw [ite_eq_right (by omega)] at hchk
  have hne_b : except44.contains q = false := by
    rw [Bool.eq_false_iff]; intro h; exact hne (List.contains_iff_mem.mp h)
  rw [hne_b, ite_eq_right (by simp)] at hchk
  have hpp_b : isPrimePowerBool q = true := by
    by_contra h
    simp only [Bool.not_eq_true] at h; exact isPrimePowerBool_false_sound q h hpp
  rw [hpp_b] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  set n := q - 1
  have hn_pos : 0 < n := by omega
  have hq_eq : n + 1 = q := by omega
  set ps := factorAux n n 2; set r := ps.length
  set phi := ps.foldl (fun acc p => (acc / p) * (p - 1)) n; set sq16 := Nat.sqrt (256 * q - 1) + 1
  have hphi : phi = Nat.totient n := foldl_totient_eq n hn_pos
  have hsq : Real.sqrt (n + 1 : ℝ) ≤ (sq16 : ℝ) / 16 := by
    have hq_r : (n : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hq_eq
    rw [hq_r]; exact sq16_bound q hq7
  have hspec := factorAux_spec n n 2 hn_pos (by omega) (by omega) (fun j hj1 hj2 => by omega)
  rcases hspec with ⟨hpw, hmem, hrec⟩
  have hfin : ps.toFinset = n.primeFactors := by
    ext p; simp only [List.mem_toFinset, Nat.mem_primeFactors, ne_eq]; constructor
    · intro hp
      rcases hmem p hp with ⟨_, hp_prime, hp_dvd⟩
      exact ⟨hp_prime, hp_dvd, hn_pos.ne'⟩
    · rintro ⟨hp_prime, hp_dvd, _⟩
      exact hrec p hp_prime hp_dvd
  have hmem' : ∀ p ∈ ps, p.Prime ∧ p ∣ n := fun p hp => (hmem p hp).2
  set lowState :=
    (List.range (r + 1)).foldl (fun st s => lowerSieveStep n sq16 ps s st) (n + 1, 0, 0)
  have hlow_inv : ∀ (l : List ℕ) (st : ℕ × ℕ × ℕ),
      (∀ s ∈ l, s ≤ r) →
      (α ≤ st.1 ∧ (st.2.2 = 0 ∨ (0 < st.2.2 ∧ ∃ E S : Finset ℕ,
        Disjoint E S ∧ E ∪ S = n.primeFactors ∧ 0 < deltaS S ∧
        sieveL n E S ≤ (st.2.1 : ℝ) / (st.2.2 : ℝ)))) →
      let st' := l.foldl (fun st s => lowerSieveStep n sq16 ps s st) st
      α ≤ st'.1 ∧ (st'.2.2 = 0 ∨ (0 < st'.2.2 ∧ ∃ E S : Finset ℕ,
        Disjoint E S ∧ E ∪ S = n.primeFactors ∧ 0 < deltaS S ∧
        sieveL n E S ≤ (st'.2.1 : ℝ) / (st'.2.2 : ℝ))) := by
    intro l
    induction l with
    | nil => intro st _ hst; exact hst
    | cons s rest ih =>
      intro st hl hst; simp only [List.foldl_cons]; apply ih
      · intro s' hs'; exact hl s' (by simp [hs'])
      · exact lowerSieveStep_sound n α k a b sq16 ps hcond hn_pos hsq hpw hmem' hfin
          s (hl s (by simp)) st hst
  have hlow := hlow_inv (List.range (r + 1)) (n + 1, 0, 0)
    (fun s hs => by rw [List.mem_range] at hs; omega)
    ⟨le_trans hcond.2.2.2.2.1 (Nat.le_succ n), Or.inl rfl⟩
  have hup := buildPrefixes_sound n α k a b phi sq16 ps hcond hphi hsq hpw hmem' hfin
  set bestA := min lowState.1 (buildPrefixes n phi sq16 ps).1
  have hα_le_bestA : α ≤ bestA := le_min hlow.1 hup.1
  by_cases hbest0 : bestA = 0
  · have hk_lt : k < α := hcond.2.2.2.1
    omega
  · rw [ite_eq_right hbest0] at hchk
    by_cases hdirac : (2 * phi > n + (bestA - 1) || max 1 (phi - (bestA - 1)) > n / 2) = true
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hdirac
      set kMax := bestA - 1
      have hk_max : k ≤ kMax := by have := hcond.2.2.2.1; omega
      have ha_le_b : a ≤ b := hcond.2.1; have habk : a + b + k = n := hcond.2.2.1
      have hphi_le : phi ≤ a + k := hphi ▸ hcond.2.2.2.2.2.1
      rcases hdirac with h1 | h2
      · omega
      · have ha_lo : max 1 (phi - kMax) ≤ a := max_le hcond.1 (by omega)
        omega
    · have hdirac_f : (2 * phi > n + (bestA - 1) || max 1 (phi - (bestA - 1)) > n / 2) = false :=
        Bool.eq_false_iff.mpr hdirac
      rw [hdirac_f, ite_eq_right (by simp)] at hchk
      by_cases hld0 : lowState.2.2 = 0
      · rw [ite_eq_left hld0] at hchk
        exact absurd hchk (by decide)
      · rw [ite_eq_right hld0] at hchk
        set kMax := bestA - 1
        have hk_max : k ≤ kMax := by have := hcond.2.2.2.1; omega
        have hphi_le : phi ≤ a + k := hphi ▸ hcond.2.2.2.2.2.1
        have ha_lo : max 1 (phi - kMax) ≤ a := max_le hcond.1 (by omega)
        have hLd_pos : 0 < lowState.2.2 := Nat.pos_of_ne_zero hld0
        rcases hlow.2 with h0 | ⟨_, hL_bound⟩
        · exact hld0 h0
        · set aCut := if lowState.2.1 < n * lowState.2.2 then
              findACut ((n - kMax) / 2 + 1 - max 1 (phi - kMax)) n kMax
                lowState.2.1 lowState.2.2 (max 1 (phi - kMax)) ((n - kMax) / 2)
              else n / 2 + 1
          have ha_cut : a < aCut := by
            dsimp only [aCut]
            split_ifs with hlt
            · exact findACut_sound n α k a b kMax lowState.2.1 lowState.2.2 (max 1 (phi - kMax))
                hcond hLd_pos hL_bound hk_max hlt
            · have : a ≤ b := hcond.2.1
              have : a + b + k = n := hcond.2.2.1; omega
          exact checkSmallARange_sound n α k a b phi kMax (buildPrefixes n phi sq16 ps).2
            (max 1 (phi - kMax)) aCut hcond hphi hk_max ha_lo ha_cut hup.2 hchk
private theorem checkAllLoop_sound (fuel q0 : ℕ)
    (h : checkAllLoop fuel q0 = true) :
    ∀ q, q0 ≤ q → q < q0 + fuel → checkAnalyticQ q = true := by
  induction fuel generalizing q0 with
  | zero => intro q h1 h2; omega
  | succ fuel ih =>
    intro q h1 h2; unfold checkAllLoop at h
    split_ifs at h with hq0
    by_cases heq : q = q0
    · subst heq; exact hq0
    · exact ih (q0 + 1) h q (by omega) (by omega)
theorem checkAllBelow8100_sound (h : checkAllBelow8100 = true) :
    ∀ q, 7 < q → q < 8100 → IsPrimePowerNat q → q ∉ except44 →
      ∀ α k a b, ¬ AnalyticConds (q - 1) α k a b := by
  intro q hq7 hq8100 hpp hne α k a b
  have hchk : checkAnalyticQ q = true :=
    checkAllLoop_sound (8100 - 8) 8 h q (by omega) (by omega)
  exact checkAnalyticQ_sound q hq7 hpp hne hchk α k a b
theorem below8100_ok : checkAllBelow8100 = true := by decide +kernel
theorem below8100_elim (q : ℕ) (hq7 : 7 < q) (hq8100 : q < 8100)
    (hpp : IsPrimePowerNat q) (hne : q ∉ except44) :
    ∀ α k a b, ¬ AnalyticConds (q - 1) α k a b :=
  checkAllBelow8100_sound below8100_ok q hq7 hq8100 hpp hne
end WS36C

private theorem exists_circ_perm_all {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F > 7) (s : Bool) :
    let a0 : F := if s then 1 else -1
    let m := Fintype.card F - 1
    ∃ c : Fin m ≃ Fˣ,
      ∀ i : Fin m, IsPrimitiveRoot
        ((c i : F) * (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : F) + a0) m := by
  classical
  intro a0 m
  by_cases h8100 : 8100 ≤ Fintype.card F
  · let u0 : Fˣ := if s then 1 else -1
    have hu0_val : (u0 : F) = a0 := by cases s <;> simp [u0, a0]
    have hnonprim : ¬ IsPrimitiveRoot (u0 : F) (Fintype.card F - 1) := by
      intro hpr
      have hsq : (u0 : F) ^ 2 = 1 := by
        rw [hu0_val]; cases s <;> simp [a0]
      have hdvd : Fintype.card F - 1 ∣ 2 := hpr.dvd_of_pow_eq_one 2 hsq
      have hle : Fintype.card F - 1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd; omega
    simpa [hu0_val, m] using WS36A.analytic_ge_8100 h8100 u0 hnonprim
  · by_cases hmem : Fintype.card F ∈ WS36B.except44
    · have hex := WS36B.exists_circ_perm_of_mem_except44 hmem
      cases s
      · simpa [a0, m, WS36B.ExistsCircPerm, WS36B.ValidCircPerm] using hex.1
      · simpa [a0, m, WS36B.ExistsCircPerm, WS36B.ValidCircPerm] using hex.2
    · have hlt8100 : Fintype.card F < 8100 := by omega
      have hneC : Fintype.card F ∉ WS36C.except44 := by
        simpa [WS36C.except44, WS36B.except44] using hmem
      obtain ⟨p, _⟩ := CharP.exists F; obtain ⟨k, hp_prime, hcard_pk⟩ := FiniteField.card F p
      have hpp : WS36C.IsPrimePowerNat (Fintype.card F) :=
        ⟨p, k, hp_prime, k.pos, hcard_pk⟩
      have helim := WS36C.below8100_elim (Fintype.card F) hF hlt8100 hpp hneC
      let u0 : Fˣ := if s then 1 else -1
      have hu0_val : (u0 : F) = a0 := by cases s <;> simp [u0, a0]
      have hnonprim : ¬ IsPrimitiveRoot (u0 : F) (Fintype.card F - 1) := by
        intro hpr
        have hsq : (u0 : F) ^ 2 = 1 := by
          rw [hu0_val]; cases s <;> simp [a0]
        have hdvd : Fintype.card F - 1 ∣ 2 := hpr.dvd_of_pow_eq_one 2 hsq
        have hle : Fintype.card F - 1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd; omega
      have hno : ¬ ∃ (α k a b : ℕ),
          (1 ≤ a ∧ a ≤ b ∧ a + b + k = Fintype.card F - 1 ∧
            k < α ∧ α ≤ Fintype.card F - 1 ∧ Nat.totient (Fintype.card F - 1) ≤ a + k) ∧
          (∀ E S : Finset ℕ, Disjoint E S → E ∪ S = (Fintype.card F - 1).primeFactors →
            0 < WS36A.sieveDelta S →
            (α : ℝ) * (((Fintype.card F - 1 : ℕ) : ℝ) + WS36A.L_CHT F E S) ≤
              ((Fintype.card F - 1 : ℕ) : ℝ) *
                (WS36A.L_CHT F E S + 1 / (WS36A.theta E * WS36A.sieveDelta S)) ∧
            ((Fintype.card F - 1 : ℕ) : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) ≤
              (WS36A.L_CHT F E S) ^ 2 * ((a : ℝ) + (k : ℝ)) * ((b : ℝ) + (k : ℝ))) ∧
          (∀ E : Finset ℕ, E ⊆ (Fintype.card F - 1).primeFactors →
            ((Nat.totient (Fintype.card F - 1) : ℝ) - 1) * ((Fintype.card F - 1 : ℕ) : ℝ) ≤
              WS36A.theta E * (((Fintype.card F - 1 : ℕ) : ℝ) - (α : ℝ)) *
                (((Fintype.card F - 1 : ℕ) : ℝ) + WS36A.L_E F E) ∧
            (a : ℝ) * ((Nat.totient (Fintype.card F - 1) : ℝ) - 1) *
                ((Fintype.card F - 1 : ℕ) : ℝ) ≤
              WS36A.theta E * (a : ℝ) * ((a : ℝ) + (k : ℝ)) * ((Fintype.card F - 1 : ℕ) : ℝ) +
              WS36A.theta E * WS36A.L_E F E * Real.sqrt ((a : ℝ) * (b : ℝ) *
                ((a : ℝ) + (k : ℝ)) * ((b : ℝ) + (k : ℝ)))) := by
        rintro ⟨α, k, a, b, h6, h78, h910⟩; apply helim α k a b
        have hq_cast : ((Fintype.card F : ℕ) : ℝ) = ((Fintype.card F - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show Fintype.card F = Fintype.card F - 1 + 1 by omega)
        have hth : ∀ E, WS36C.theta E = WS36A.theta E := fun E => rfl
        have hdel : ∀ S, WS36C.deltaS S = WS36A.sieveDelta S := fun S => rfl
        have hL : ∀ E S, WS36C.sieveL (Fintype.card F - 1) E S = WS36A.L_CHT F E S := by
          intro E S
          simp only [WS36C.sieveL, WS36A.L_CHT, WS36C.sieveK, WS36A.K_CHT, hdel, hq_cast]
        have hLE : ∀ E, WS36C.upperL (Fintype.card F - 1) E = WS36A.L_E F E := by
          intro E; simp only [WS36C.upperL, WS36A.L_E, hq_cast]
        refine ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2, ?_, ?_⟩
        · intro E S hdisj hun hΔ
          rw [hdel] at hΔ; have h := h78 E S hdisj hun hΔ; rw [hth, hdel, hL]; exact h
        · intro E hE
          have h := h910 E hE; rw [hth, hLE]; exact h
      simpa [hu0_val, m] using WS36A.MasterAnalyticCriterion hF u0 hnonprim hno

end OeisA229232Helpers

@[expose] public section

namespace OeisA229232

/--
Conjecture: Let $F$ be a finite field with $q > 7$ elements. Then, there is a circular
permutation $a_1, \dots, a_{q-1}$ of the $q-1$ nonzero elements of $F$ such that all the $q-1$
elements $a_1 a_2 - 1, a_2 a_3 - 1, \dots, a_{q-2} a_{q-1} - 1, a_{q-1} a_1 - 1$ are
primitive elements of the field $F$ (i.e., generators of the multiplicative group
$F \setminus \{0\}$).
- _Zhi-Wei Sun_
-/
theorem conjecture_4_proof (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F > 7) :
    let m := Fintype.card F - 1
    ∃ a : Fin m ≃ Fˣ,
      ∀ i : Fin m, IsPrimitiveRoot
        ((a i : F) * (a ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : F) - 1) m := by
  simpa [sub_eq_add_neg] using exists_circ_perm_all hF false

/--
Conjecture: Let $F$ be a finite field with $q > 7$ elements. There is a circular permutation
$b_1, \dots, b_{q-1}$ of the $q-1$ nonzero elements of $F$ such that all the $q-1$ elements
$b_1 b_2 + 1, b_2 b_3 + 1, \dots, b_{q-2} b_{q-1} + 1, b_{q-1} b_1 + 1$ are primitive elements
of the field $F$ (i.e., generators of the multiplicative group $F \setminus \{0\}$).
- _Zhi-Wei Sun_
-/
theorem conjecture_5_proof (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F > 7) :
    let m := Fintype.card F - 1
    ∃ b : Fin m ≃ Fˣ,
      ∀ i : Fin m, IsPrimitiveRoot
        ((b i : F) * (b ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : F) + 1) m := by
  simpa using exists_circ_perm_all hF true

end OeisA229232
