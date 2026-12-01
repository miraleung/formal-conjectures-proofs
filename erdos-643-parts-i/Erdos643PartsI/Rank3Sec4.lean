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
public import Erdos643PartsI.Case12
public import Erdos643PartsI.Rank3
public import Erdos643PartsI.Rank3Sec3
public import Mathlib

/-!
# Rank t = 3 Hypergraph Bridge, Discharging, and Asymptotic Formula
-/

@[expose] public section

namespace Erdos643

open Filter Asymptotics

/- === Module: Rank3Sec4 === -/
section Mod_Rank3Sec4
set_option maxHeartbeats 400000

namespace Erdos643Rank3

open scoped BigOperators
open Finset

/-- The two Section 3 theorems on exact tagged tripartite graphs needed by Section 4. -/
structure Sec3Hypotheses (V : Type*) [DecidableEq V] : Prop where
  h_deficient : ∀ {K : TriGraph V}, K.IsExact →
    (23 / 12 : ℚ) < K.Phi ∧
    (K.Phi < 2 →
      K.NoIsolates ∧
      ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        K.isActive i j ∧ ¬ K.isActive i k ∧ ¬ K.isActive j k ∧
        (K.switches i).card = 1 ∧ K.switches j = ∅ ∧ K.switches k = ∅ ∧
        ∃ s v : V,
          K.switches i = {s} ∧
          K.isSwitchTarget i s v ∧
          K.parts k = {v} ∧
          v ∈ K.ordClass j i ∧
          2 ≤ (K.parts j).card ∧
          2 ≤ (K.parts i).card ∧
          6 ≤ K.deg (j, v) ∧
          2 - K.Phi < 1 / 12 - 1 / (2 * ((K.deg (j, v) : ℚ) + 1)))
  h_isolate_surplus : ∀ {K : TriGraph V}, K.IsExact →
    (∀ i : Fin 3, 2 ≤ (K.parts i).card) →
    (2 : ℚ) + ((∑ i : Fin 3, (K.isolates i).card : ℕ) : ℚ) / 6 ≤ K.Phi

section EnumHelpers

variable {V : Type*} [DecidableEq V]

/-- The 3-set enumerated by `e : Fin 3 ↪ V`. -/
def edgeOf (e : Fin 3 ↪ V) : Finset V :=
  Finset.univ.image e

/-- The pair of elements of `edgeOf e` other than `e i`. -/
def oppPair (e : Fin 3 ↪ V) (i : Fin 3) : Finset V :=
  (edgeOf e).erase (e i)

lemma card_edgeOf (e : Fin 3 ↪ V) : (edgeOf e).card = 3 := by
  rw [edgeOf, Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]

lemma mem_edgeOf (e : Fin 3 ↪ V) (i : Fin 3) : e i ∈ edgeOf e :=
  Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩

lemma card_oppPair (e : Fin 3 ↪ V) (i : Fin 3) : (oppPair e i).card = 2 := by
  rw [oppPair, Finset.card_erase_of_mem (mem_edgeOf e i), card_edgeOf]

lemma oppPair_eq_pair (e : Fin 3 ↪ V) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    oppPair e i = {e j, e k} := by
  ext v
  simp only [oppPair, edgeOf, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, m, rfl⟩
    rcases fin3_trichotomy i j k hjk hij hik m with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨fun h => hij (e.injective h).symm, j, rfl⟩
    · exact ⟨fun h => hik (e.injective h).symm, k, rfl⟩

lemma insert_oppPair (e : Fin 3 ↪ V) (i : Fin 3) :
    insert (e i) (oppPair e i) = edgeOf e :=
  Finset.insert_erase (mem_edgeOf e i)

lemma mkEnum3 {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : Fin 3 ↪ V, e 0 = a ∧ e 1 = b ∧ e 2 = c ∧ edgeOf e = {a, b, c} := by
  let f : Fin 3 → V := ![a, b, c]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f]
  refine ⟨⟨f, hf⟩, rfl, rfl, rfl, ?_⟩
  ext x
  simp only [edgeOf, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [f]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

lemma exists_enum_of_card_three {E : Finset V} (hE : E.card = 3) :
    ∃ e : Fin 3 ↪ V, edgeOf e = E := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hE
  obtain ⟨e, _, _, _, he⟩ := mkEnum3 hab hac hbc
  exact ⟨e, he⟩

lemma powersetCard_two_biUnion {T : Finset V} (hT : 2 ≤ T.card) :
    (T.powersetCard 2).biUnion id = T := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_powersetCard, id_eq]
  constructor
  · rintro ⟨p, ⟨hsub, _⟩, hxp⟩
    exact hsub hxp
  · intro hx
    have hpos : 0 < (T.erase x).card := by
      rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_erase] at hy
    refine ⟨{x, y}, ⟨?_, Finset.card_pair hy.1.symm⟩, by simp⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy.2

lemma triple_comm_12 {a b c : V} : ({a, b, c} : Finset V) = {b, a, c} := Finset.insert_comm a b {c}
lemma triple_comm_23 {a b c : V} : ({a, b, c} : Finset V) = {a, c, b} := by rw [Finset.pair_comm b c]
lemma triple_rot_left {a b c : V} : ({a, b, c} : Finset V) = {b, c, a} := by rw [Finset.insert_comm, Finset.pair_comm]
lemma triple_rot_right {a b c : V} : ({a, b, c} : Finset V) = {c, a, b} := by rw [Finset.pair_comm, Finset.insert_comm]
lemma triple_rev {a b c : V} : ({a, b, c} : Finset V) = {c, b, a} := by rw [Finset.insert_comm, Finset.pair_comm, Finset.insert_comm]

end EnumHelpers

section RationalHelpers

lemma typeA_Phi_ge (k0 k1 k2 : ℕ) :
    (13 / 6 : ℚ) ≤
      1 / (((k0 + k1 + k2 + 1 : ℕ) : ℚ) + 1) + 1 / 2 + 1 / 2 +
      (1 / 2 : ℚ) * (1 / 3 + (k0 : ℚ) + (k1 : ℚ) / 2 + (k2 : ℚ) / 2 +
        1 / ((k1 : ℚ) + 2) + 1 / ((k2 : ℚ) + 2)) := by
  have h1 : ∀ k : ℕ, (1 / 4 : ℚ) + (k : ℚ) / 6 ≤ (k : ℚ) / 4 + 1 / (2 * ((k : ℚ) + 2)) := by
    intro k
    have hnn : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) := by
      have h : (0 : ℤ) ≤ ((k : ℤ) - 1) * (((k : ℤ) - 1) + 1) := int_mul_succ_nonneg _
      have h' : (0 : ℤ) ≤ (k : ℤ) * ((k : ℤ) - 1) := by linarith
      exact_mod_cast h'
    have heq : (k : ℚ) / 4 + 1 / (2 * ((k : ℚ) + 2)) - (1 / 4 + (k : ℚ) / 6) =
        (k : ℚ) * ((k : ℚ) - 1) / (12 * ((k : ℚ) + 2)) := by
      field_simp; ring
    have hdiv : 0 ≤ (k : ℚ) * ((k : ℚ) - 1) / (12 * ((k : ℚ) + 2)) :=
      div_nonneg hnn (by positivity)
    linarith
  have h2 : ∀ s : ℕ, (1 / 2 : ℚ) ≤ 1 / ((s : ℚ) + 2) + (s : ℚ) / 6 := by
    intro s
    have hnn : (0 : ℚ) ≤ (s : ℚ) * ((s : ℚ) - 1) := by
      have h : (0 : ℤ) ≤ ((s : ℤ) - 1) * (((s : ℤ) - 1) + 1) := int_mul_succ_nonneg _
      have h' : (0 : ℤ) ≤ (s : ℤ) * ((s : ℤ) - 1) := by linarith
      exact_mod_cast h'
    have heq : 1 / ((s : ℚ) + 2) + (s : ℚ) / 6 - 1 / 2 =
        (s : ℚ) * ((s : ℚ) - 1) / (6 * ((s : ℚ) + 2)) := by
      field_simp; ring
    have hdiv : 0 ≤ (s : ℚ) * ((s : ℚ) - 1) / (6 * ((s : ℚ) + 2)) :=
      div_nonneg hnn (by positivity)
    linarith
  have h3 : ∀ a s : ℕ, 1 / ((s : ℚ) + 2) ≤ 1 / ((a : ℚ) + s + 2) + (a : ℚ) / 2 := by
    intro a s
    have heq : 1 / ((a : ℚ) + s + 2) + (a : ℚ) / 2 - 1 / ((s : ℚ) + 2) =
        (a : ℚ) * (((s : ℚ) + 2) * ((a : ℚ) + s + 2) - 2) /
          (2 * ((s : ℚ) + 2) * ((a : ℚ) + s + 2)) := by
      field_simp; ring
    have hpos : (2 : ℚ) ≤ ((s : ℚ) + 2) * ((a : ℚ) + s + 2) := by nlinarith
    have hdiv : 0 ≤ (a : ℚ) * (((s : ℚ) + 2) * ((a : ℚ) + s + 2) - 2) /
        (2 * ((s : ℚ) + 2) * ((a : ℚ) + s + 2)) :=
      div_nonneg (by nlinarith) (by positivity)
    linarith
  have hk1 := h1 k1
  have hk2 := h1 k2
  have hs := h2 (k1 + k2)
  have ha := h3 k0 (k1 + k2)
  have hrew : (1 / 2 : ℚ) * (1 / ((k1 : ℚ) + 2)) = 1 / (2 * ((k1 : ℚ) + 2)) := by field_simp
  have hrew2 : (1 / 2 : ℚ) * (1 / ((k2 : ℚ) + 2)) = 1 / (2 * ((k2 : ℚ) + 2)) := by field_simp
  push_cast at hs ha ⊢
  have hcomb :
      1 / ((k0 : ℚ) + k1 + k2 + 1 + 1) = 1 / ((k0 : ℚ) + (k1 + k2) + 2) := by ring_nf
  rw [hcomb]
  linarith

lemma typeB_target_charged {h d : ℕ} {δ : ℚ} (hd : 6 ≤ d) (hdh : d ≤ h)
    (hδ : δ < 1 / 12 - 1 / (2 * ((d : ℚ) + 1))) :
    1 / (2 * (d : ℚ) * ((d : ℚ) + 1)) + δ ≤
      1 / 12 + ((if d = 1 then (1 : ℕ) else 0) : ℚ) / 6 - 1 / ((h : ℚ) * ((h : ℚ) + 1)) := by
  have hd_ne : d ≠ 1 := by omega
  simp only [hd_ne, ↓reduceIte, zero_div, add_zero]
  have hd' : (6 : ℚ) ≤ d := by exact_mod_cast hd
  have hdh' : (d : ℚ) ≤ h := by exact_mod_cast hdh
  have hh' : (6 : ℚ) ≤ h := by linarith
  have h1 : 1 / ((d : ℚ) * ((d : ℚ) + 1)) ≤ ((d : ℚ) - 1) / (2 * (d : ℚ) * ((d : ℚ) + 1)) := by
    rw [show (1 : ℚ) / ((d : ℚ) * ((d : ℚ) + 1)) = 2 / (2 * (d : ℚ) * ((d : ℚ) + 1)) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2 : 1 / ((h : ℚ) * ((h : ℚ) + 1)) ≤ 1 / ((d : ℚ) * ((d : ℚ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 : 1 / (2 * (d : ℚ) * ((d : ℚ) + 1)) - 1 / (2 * ((d : ℚ) + 1)) =
      -(((d : ℚ) - 1) / (2 * (d : ℚ) * ((d : ℚ) + 1))) := by
    field_simp; ring
  linarith

lemma typeB_target_uncharged {d : ℕ} (hd : 1 ≤ d) :
    1 / (2 * (d : ℚ) * ((d : ℚ) + 1)) ≤
      1 / 12 + ((if d = 1 then (1 : ℕ) else 0) : ℚ) / 6 := by
  by_cases hd1 : d = 1
  · subst hd1; norm_num
  · simp only [hd1, ↓reduceIte, zero_div, add_zero]
    have hd2 : (2 : ℚ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

lemma typeB_source_ineq {h d1 d2 : ℕ} {δ1 δ2 : ℚ}
    (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (h1 : δ1 = 0 ∨ (6 ≤ d1 ∧ d1 ≤ h ∧ δ1 < 1 / 12 - 1 / (2 * ((d1 : ℚ) + 1))))
    (h2 : δ2 = 0 ∨ (6 ≤ d2 ∧ d2 ≤ h ∧ δ2 < 1 / 12 - 1 / (2 * ((d2 : ℚ) + 1))))
    (hchg : (6 ≤ d1 ∧ d1 ≤ h ∧ δ1 < 1 / 12 - 1 / (2 * ((d1 : ℚ) + 1))) ∨
            (6 ≤ d2 ∧ d2 ≤ h ∧ δ2 < 1 / 12 - 1 / (2 * ((d2 : ℚ) + 1)))) :
    δ1 + δ2 - (((if d1 = 1 then (1 : ℕ) else 0) + (if d2 = 1 then (1 : ℕ) else 0) : ℕ) : ℚ) / 6 ≤
      1 / 6 - 1 / ((h : ℚ) * ((h : ℚ) + 1)) -
        1 / (2 * (d1 : ℚ) * ((d1 : ℚ) + 1)) -
        1 / (2 * (d2 : ℚ) * ((d2 : ℚ) + 1)) := by
  have hgen : ∀ {d : ℕ} {δ : ℚ}, 1 ≤ d →
      (δ = 0 ∨ (6 ≤ d ∧ d ≤ h ∧ δ < 1 / 12 - 1 / (2 * ((d : ℚ) + 1)))) →
      1 / (2 * (d : ℚ) * ((d : ℚ) + 1)) + δ ≤
        1 / 12 + ((if d = 1 then (1 : ℕ) else 0) : ℚ) / 6 := by
    intro d δ hd hc
    rcases hc with rfl | ⟨hd6, hdh, hδ⟩
    · simpa using typeB_target_uncharged hd
    · have := typeB_target_charged hd6 hdh hδ
      have hpos : (0 : ℚ) ≤ 1 / ((h : ℚ) * ((h : ℚ) + 1)) := by positivity
      linarith
  push_cast
  rcases hchg with ⟨hd6, hdh, hδ⟩ | ⟨hd6, hdh, hδ⟩
  · have hb1 := typeB_target_charged hd6 hdh hδ
    have hb2 := hgen hd2 h2
    linarith
  · have hb1 := hgen hd1 h1
    have hb2 := typeB_target_charged hd6 hdh hδ
    linarith

end RationalHelpers

section HypergraphBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices completing a pair `p` to an edge of `H`. -/
def linkNbrs (H : Finset (Finset V)) (p : Finset V) : Finset V :=
  Finset.univ.filter fun v => v ∉ p ∧ insert v p ∈ H

@[simp]
lemma mem_linkNbrs {H : Finset (Finset V)} {p : Finset V} {v : V} :
    v ∈ linkNbrs H p ↔ v ∉ p ∧ insert v p ∈ H := by
  simp [linkNbrs]

/-- Codegree of a pair `p` in `H`. -/
def codeg (H : Finset (Finset V)) (p : Finset V) : ℕ :=
  (linkNbrs H p).card

/-- Shadow `∂H` of a 3-uniform hypergraph `H`. -/
def shadow (H : Finset (Finset V)) : Finset (Finset V) :=
  (Finset.univ.powersetCard 2).filter fun p => 0 < codeg H p

/-- Common link `CN(q)` of a pair `q` in `H`. -/
def CN (H : Finset (Finset V)) (q : Finset V) : Finset (Finset V) :=
  (Finset.univ.powersetCard 2).filter fun e =>
    Disjoint e q ∧ ∀ x ∈ q, insert x e ∈ H

lemma mem_CN {H : Finset (Finset V)} {q e : Finset V} :
    e ∈ CN H q ↔ e.card = 2 ∧ Disjoint e q ∧ ∀ x ∈ q, insert x e ∈ H := by
  simp [CN, Finset.mem_powersetCard]

/-- The set `D(H)` of pairs with nonempty common link. -/
def Dset (H : Finset (Finset V)) : Finset (Finset V) :=
  (Finset.univ.powersetCard 2).filter fun q => (CN H q).Nonempty

lemma mem_Dset {H : Finset (Finset V)} {q : Finset V} :
    q ∈ Dset H ↔ q.card = 2 ∧ (CN H q).Nonempty := by
  simp [Dset, Finset.mem_powersetCard]

/-- `E` is a wing of root `q`. -/
def isWing (H : Finset (Finset V)) (E q : Finset V) : Prop :=
  E ∈ H ∧ q.card = 2 ∧ ∃ x ∈ q, ∃ e ∈ CN H q, E = insert x e

instance (H : Finset (Finset V)) (E q : Finset V) : Decidable (isWing H E q) :=
  inferInstanceAs (Decidable (E ∈ H ∧ q.card = 2 ∧ ∃ x ∈ q, ∃ e ∈ CN H q, E = insert x e))

/-- All wings of a root `q`. -/
def wings (H : Finset (Finset V)) (q : Finset V) : Finset (Finset V) :=
  H.filter fun E => isWing H E q

/-- All roots `q` for which `E` is a wing. -/
def rootsOf (H : Finset (Finset V)) (E : Finset V) : Finset (Finset V) :=
  (Finset.univ.powersetCard 2).filter fun q => isWing H E q

/-- Local charge `C(E)` of an edge `E`. -/
def charge (H : Finset (Finset V)) (E : Finset V) : ℚ :=
  (∑ p ∈ E.powersetCard 2, (1 : ℚ) / codeg H p) +
  (∑ q ∈ rootsOf H E, (1 : ℚ) / (2 * (CN H q).card))

lemma card_shadow_le (H : Finset (Finset V)) :
    (shadow H).card ≤ (Fintype.card V).choose 2 := by
  calc (shadow H).card
      ≤ (Finset.univ.powersetCard 2 : Finset (Finset V)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = (Fintype.card V).choose 2 := by simp [Finset.card_powersetCard]

lemma card_Dset_le (H : Finset (Finset V)) :
    (Dset H).card ≤ (Fintype.card V).choose 2 := by
  calc (Dset H).card
      ≤ (Finset.univ.powersetCard 2 : Finset (Finset V)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = (Fintype.card V).choose 2 := by simp [Finset.card_powersetCard]

lemma codeg_eq_card_filter {H : Finset (Finset V)} (hH : H.IsUniform 3)
    {p : Finset V} (hp : p.card = 2) :
    codeg H p = (H.filter fun E => p ⊆ E).card := by
  unfold codeg
  refine Finset.card_bij (fun v _ => insert v p) ?_ ?_ ?_
  · intro v hv
    rw [mem_linkNbrs] at hv
    exact Finset.mem_filter.2 ⟨hv.2, Finset.subset_insert v p⟩
  · intro v1 hv1 v2 hv2 heq
    rw [mem_linkNbrs] at hv1 hv2
    have h1 : v1 ∈ insert v2 p := heq ▸ Finset.mem_insert_self v1 p
    rcases Finset.mem_insert.1 h1 with rfl | hmem
    · rfl
    · exact absurd hmem hv1.1
  · intro E hE
    rw [Finset.mem_filter] at hE
    have hcard : (E \ p).card = 1 := by
      rw [Finset.card_sdiff_of_subset hE.2, hH E hE.1, hp]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hcard
    have hv_mem : v ∈ E \ p := by rw [hv]; exact Finset.mem_singleton_self v
    rw [Finset.mem_sdiff] at hv_mem
    have hinsert : insert v p = E := by
      ext x
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hx)
        · exact hv_mem.1
        · exact hE.2 hx
      · intro hx
        by_cases hxp : x ∈ p
        · exact Or.inr hxp
        · have : x ∈ E \ p := Finset.mem_sdiff.2 ⟨hx, hxp⟩
          rw [hv, Finset.mem_singleton] at this
          exact Or.inl this
    exact ⟨v, mem_linkNbrs.2 ⟨hv_mem.2, hinsert.symm ▸ hE.1⟩, hinsert⟩

lemma mem_shadow_iff {H : Finset (Finset V)} (hH : H.IsUniform 3) {p : Finset V} :
    p ∈ shadow H ↔ p.card = 2 ∧ ∃ E ∈ H, p ⊆ E := by
  simp only [shadow, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hp, hpos⟩
    rw [codeg_eq_card_filter hH hp, Finset.card_pos] at hpos
    obtain ⟨E, hE⟩ := hpos
    rw [Finset.mem_filter] at hE
    exact ⟨hp, E, hE.1, hE.2⟩
  · rintro ⟨hp, E, hE, hsub⟩
    refine ⟨hp, ?_⟩
    rw [codeg_eq_card_filter hH hp, Finset.card_pos]
    exact ⟨E, Finset.mem_filter.2 ⟨hE, hsub⟩⟩

lemma card_wings_eq {H : Finset (Finset V)} {q : Finset V} (hq : q.card = 2) :
    (wings H q).card = 2 * (CN H q).card := by
  have hprod : (q ×ˢ CN H q).card = 2 * (CN H q).card := by
    rw [Finset.card_product, hq]
  rw [← hprod]
  symm
  refine Finset.card_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_
  · intro ⟨x, e⟩ hp
    rw [Finset.mem_product] at hp
    have he := mem_CN.1 hp.2
    exact Finset.mem_filter.2 ⟨he.2.2 x hp.1, he.2.2 x hp.1, hq, x, hp.1, e, hp.2, rfl⟩
  · intro ⟨x1, e1⟩ hp1 ⟨x2, e2⟩ hp2 heq
    rw [Finset.mem_product] at hp1 hp2
    have hdisj1 := (mem_CN.1 hp1.2).2.1
    have hdisj2 := (mem_CN.1 hp2.2).2.1
    have hx : x1 = x2 := by
      have hmem : x1 ∈ insert x2 e2 := heq ▸ Finset.mem_insert_self x1 e1
      rcases Finset.mem_insert.1 hmem with rfl | h1
      · rfl
      · exact absurd h1 (Finset.disjoint_right.1 hdisj2 hp1.1)
    subst hx
    have he : e1 = e2 := by
      ext y
      have h1 : y ∈ insert x1 e1 ↔ y ∈ insert x1 e2 := by rw [heq]
      have hy1 : x1 ∉ e1 := Finset.disjoint_right.1 hdisj1 hp1.1
      have hy2 : x1 ∉ e2 := Finset.disjoint_right.1 hdisj2 hp2.1
      simp only [Finset.mem_insert] at h1
      constructor
      · intro hy
        have hne : y ≠ x1 := fun h => hy1 (h ▸ hy)
        exact (h1.1 (Or.inr hy)).resolve_left hne
      · intro hy
        have hne : y ≠ x1 := fun h => hy2 (h ▸ hy)
        exact (h1.2 (Or.inr hy)).resolve_left hne
    exact Prod.ext rfl he
  · intro E hE
    rw [wings, Finset.mem_filter] at hE
    obtain ⟨_, _, x, hx, e, he, rfl⟩ := hE.2
    exact ⟨(x, e), Finset.mem_product.2 ⟨hx, he⟩, rfl⟩

/-- Every common link of a `C_4^3`-free 3-uniform hypergraph is intersecting. -/
lemma CN_intersecting {H : Finset (Finset V)} (hfree : ¬ H.HasRepeatedDisjointUnion)
    {q e1 e2 : Finset V} (hq : q.card = 2) (h1 : e1 ∈ CN H q) (h2 : e2 ∈ CN H q) :
    ¬ Disjoint e1 e2 := by
  intro hdisj
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hq
  have he1 := mem_CN.1 h1
  have he2 := mem_CN.1 h2
  have hx1 : x ∉ e1 := Finset.disjoint_right.1 he1.2.1 (by simp)
  have hy1 : y ∉ e1 := Finset.disjoint_right.1 he1.2.1 (by simp)
  have hx2 : x ∉ e2 := Finset.disjoint_right.1 he2.2.1 (by simp)
  have hy2 : y ∉ e2 := Finset.disjoint_right.1 he2.2.1 (by simp)
  have hA : insert x e1 ∈ H := he1.2.2 x (by simp)
  have hB : insert y e2 ∈ H := he2.2.2 y (by simp)
  have hC : insert x e2 ∈ H := he2.2.2 x (by simp)
  have hD : insert y e1 ∈ H := he1.2.2 y (by simp)
  have hAB : Disjoint (insert x e1) (insert y e2) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_insert.1 hv1 with rfl | hv1
    · rcases Finset.mem_insert.1 hv2 with h | h
      · exact hxy h
      · exact hx2 h
    · rcases Finset.mem_insert.1 hv2 with rfl | h
      · exact hy1 hv1
      · exact Finset.disjoint_left.1 hdisj hv1 h
  have hCD : Disjoint (insert x e2) (insert y e1) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_insert.1 hv1 with rfl | hv1
    · rcases Finset.mem_insert.1 hv2 with h | h
      · exact hxy h
      · exact hx1 h
    · rcases Finset.mem_insert.1 hv2 with rfl | h
      · exact hy2 hv1
      · exact Finset.disjoint_left.1 hdisj h hv1
  have hunion : insert x e1 ∪ insert y e2 = insert x e2 ∪ insert y e1 := by
    ext v; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (by omega : 0 < e1.card)
  have hu2 : u ∉ e2 := Finset.disjoint_left.1 hdisj hu
  have hux : u ≠ x := fun h => hx1 (h ▸ hu)
  have huy : u ≠ y := fun h => hy1 (h ▸ hu)
  have hneAB : insert x e1 ≠ insert y e2 := fun h => by
    have : x ∈ insert y e2 := h ▸ Finset.mem_insert_self x e1
    rcases Finset.mem_insert.1 this with h' | h'
    · exact hxy h'
    · exact hx2 h'
  have hneCD : insert x e2 ≠ insert y e1 := fun h => by
    have : x ∈ insert y e1 := h ▸ Finset.mem_insert_self x e2
    rcases Finset.mem_insert.1 this with h' | h'
    · exact hxy h'
    · exact hx1 h'
  have hneAC : insert x e1 ≠ insert x e2 := fun h => by
    have : u ∈ insert x e2 := h ▸ Finset.mem_insert_of_mem hu
    rcases Finset.mem_insert.1 this with h' | h'
    · exact hux h'
    · exact hu2 h'
  have hneAD : insert x e1 ≠ insert y e1 := fun h => by
    have : x ∈ insert y e1 := h ▸ Finset.mem_insert_self x e1
    rcases Finset.mem_insert.1 this with h' | h'
    · exact hxy h'
    · exact hx1 h'
  have hneBC : insert y e2 ≠ insert x e2 := fun h => by
    have : y ∈ insert x e2 := h ▸ Finset.mem_insert_self y e2
    rcases Finset.mem_insert.1 this with h' | h'
    · exact hxy h'.symm
    · exact hy2 h'
  have hneBD : insert y e2 ≠ insert y e1 := fun h => by
    have : u ∈ insert y e2 := h.symm ▸ Finset.mem_insert_of_mem hu
    rcases Finset.mem_insert.1 this with h' | h'
    · exact huy h'
    · exact hu2 h'
  exact hfree ⟨insert x e1, hA, insert y e2, hB, insert x e2, hC, insert y e1, hD,
    hAB, hCD, hunion, hneAB, hneCD, hneAC, hneAD, hneBC, hneBD⟩

/-- If `CN(q)` contains all three pairs of a 3-set `T`, then `CN(q) = T.powersetCard 2`. -/
lemma CN_eq_powersetCard_of_triangle {H : Finset (Finset V)} (hfree : ¬ H.HasRepeatedDisjointUnion)
    {q T : Finset V} (hq : q.card = 2) (hT : T.card = 3)
    (hsub : T.powersetCard 2 ⊆ CN H q) :
    CN H q = T.powersetCard 2 := by
  refine Finset.Subset.antisymm ?_ hsub
  intro p hp
  have hp_card : p.card = 2 := (mem_CN.1 hp).1
  rw [Finset.mem_powersetCard]
  refine ⟨?_, hp_card⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hT
  have h1 : ({a, b} : Finset V) ∈ CN H q := by
    apply hsub
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, Finset.card_pair hab⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> tauto
  have h2 : ({a, c} : Finset V) ∈ CN H q := by
    apply hsub
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, Finset.card_pair hac⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> tauto
  have h3 : ({b, c} : Finset V) ∈ CN H q := by
    apply hsub
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, Finset.card_pair hbc⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> tauto
  obtain ⟨x1, hx1p, hx1⟩ := Finset.not_disjoint_iff.1 (CN_intersecting hfree hq hp h1)
  obtain ⟨x2, hx2p, hx2⟩ := Finset.not_disjoint_iff.1 (CN_intersecting hfree hq hp h2)
  obtain ⟨x3, hx3p, hx3⟩ := Finset.not_disjoint_iff.1 (CN_intersecting hfree hq hp h3)
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hp_card
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1p hx2p hx3p hx1 hx2 hx3
  have hnot_all : ∀ z : V, ¬ ((z = a ∨ z = b) ∧ (z = a ∨ z = c) ∧ (z = b ∨ z = c)) := by
    intro z ⟨ha1, ha2, ha3⟩
    rcases ha1 with rfl | rfl
    · rcases ha3 with h | h
      · exact hab h
      · exact hac h
    · rcases ha2 with h | h
      · exact hab h.symm
      · exact hbc h
  have huv_in : (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c) := by
    rcases hx1p with h1p | h1p <;> rcases hx2p with h2p | h2p <;> rcases hx3p with h3p | h3p
    · exfalso; subst h1p; rw [h2p] at hx2; rw [h3p] at hx3
      exact hnot_all x1 ⟨hx1, hx2, hx3⟩
    · subst h1p; rw [h2p] at hx2; rw [h3p] at hx3
      exact ⟨by tauto, by tauto⟩
    · subst h1p; rw [h2p] at hx2; rw [h3p] at hx3
      exact ⟨by tauto, by tauto⟩
    · subst h1p; rw [h2p] at hx2; rw [h3p] at hx3
      exact ⟨by tauto, by tauto⟩
    · subst h1p; rw [h2p] at hx2; rw [h3p] at hx3
      exact ⟨by tauto, by tauto⟩
    · subst h1p; rw [h2p] at hx2; rw [h3p] at hx3
      exact ⟨by tauto, by tauto⟩
    · subst h1p; rw [h2p] at hx2; rw [h3p] at hx3
      exact ⟨by tauto, by tauto⟩
    · exfalso; subst h1p; rw [h2p] at hx2; rw [h3p] at hx3
      exact hnot_all x1 ⟨hx1, hx2, hx3⟩
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
  rcases hw with rfl | rfl
  · exact huv_in.1
  · exact huv_in.2

/-- Equation (2.1): total charge equals `|∂H| + |D(H)|`. -/
lemma sum_charge_eq {H : Finset (Finset V)} (hH : H.IsUniform 3) :
    ∑ E ∈ H, charge H E = (shadow H).card + (Dset H).card := by
  unfold charge
  rw [Finset.sum_add_distrib]
  congr 1
  · have h1 : ∑ E ∈ H, ∑ p ∈ E.powersetCard 2, (1 : ℚ) / codeg H p =
        ∑ p ∈ shadow H, ∑ _E ∈ H.filter (p ⊆ ·), (1 : ℚ) / codeg H p := by
      have hL : ∑ E ∈ H, ∑ p ∈ E.powersetCard 2, (1 : ℚ) / codeg H p =
          ∑ E ∈ H, ∑ p ∈ shadow H, if p ⊆ E then (1 : ℚ) / codeg H p else 0 := by
        refine Finset.sum_congr rfl fun E hE => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p
        simp only [Finset.mem_powersetCard, Finset.mem_filter, mem_shadow_iff hH]
        exact ⟨fun ⟨hsub, hcard⟩ => ⟨⟨hcard, E, hE, hsub⟩, hsub⟩,
          fun ⟨⟨hcard, _⟩, hsub⟩ => ⟨hsub, hcard⟩⟩
      rw [hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter]
    rw [h1]
    have hterm : ∀ p ∈ shadow H,
        ∑ _E ∈ H.filter (p ⊆ ·), (1 : ℚ) / codeg H p = 1 := by
      intro p hp
      have hp' := Finset.mem_filter.1 hp
      have hp2 : p.card = 2 := (Finset.mem_powersetCard.1 hp'.1).2
      have hpos : (0 : ℚ) < codeg H p := by exact_mod_cast hp'.2
      rw [Finset.sum_const, nsmul_eq_mul, ← codeg_eq_card_filter hH hp2]
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  · have h2 : ∑ E ∈ H, ∑ q ∈ rootsOf H E, (1 : ℚ) / (2 * (CN H q).card) =
        ∑ q ∈ Dset H, ∑ _E ∈ wings H q, (1 : ℚ) / (2 * (CN H q).card) := by
      have hL : ∑ E ∈ H, ∑ q ∈ rootsOf H E, (1 : ℚ) / (2 * (CN H q).card) =
          ∑ E ∈ H, ∑ q ∈ Dset H, if isWing H E q then (1 : ℚ) / (2 * (CN H q).card) else 0 := by
        refine Finset.sum_congr rfl fun E _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext q
        simp only [rootsOf, Finset.mem_filter, mem_Dset, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        constructor
        · rintro ⟨hq2, hw⟩
          have hw' := hw
          obtain ⟨_, _, _, _, e, he, _⟩ := hw'
          exact ⟨⟨hq2, ⟨e, he⟩⟩, hw⟩
        · rintro ⟨⟨hq2, _⟩, hw⟩
          exact ⟨hq2, hw⟩
      rw [hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_filter]
      rfl
    rw [h2]
    have hterm : ∀ q ∈ Dset H,
        ∑ _E ∈ wings H q, (1 : ℚ) / (2 * (CN H q).card) = 1 := by
      intro q hq
      have hq' := mem_Dset.1 hq
      have hpos : (0 : ℚ) < (CN H q).card := by
        exact_mod_cast Finset.card_pos.2 hq'.2
      rw [Finset.sum_const, nsmul_eq_mul, card_wings_eq hq'.1]
      push_cast
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

/- Construction of `K_E` from an enumerated 3-edge `e : Fin 3 ↪ V` -/

/-- The auxiliary exact tagged tripartite graph `K_E` associated with an enumerated edge `e`. -/
def K_E (H : Finset (Finset V)) (e : Fin 3 ↪ V) : TriGraph V where
  parts i := (linkNbrs H (oppPair e i)).erase (e i)
  adj u v :=
    u.1 ≠ v.1 ∧
    u.2 ∈ (linkNbrs H (oppPair e u.1)).erase (e u.1) ∧
    v.2 ∈ (linkNbrs H (oppPair e v.1)).erase (e v.1) ∧
    u.2 ≠ v.2 ∧
    ({e (otherIdx u.1 v.1), u.2, v.2} : Finset V) ∈ H
  decAdj u v := inferInstanceAs (Decidable _)
  adj_symm u v h := by
    refine ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.1.symm, ?_⟩
    rw [otherIdx_comm]
    have heq : ({e (otherIdx u.1 v.1), v.2, u.2} : Finset V) =
        ({e (otherIdx u.1 v.1), u.2, v.2} : Finset V) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [heq]
    exact h.2.2.2.2
  adj_mem u v h := ⟨h.2.1, h.2.2.1⟩
  adj_part_ne u v h := h.1

lemma mem_K_E_parts {H : Finset (Finset V)} {e : Fin 3 ↪ V} {i : Fin 3} {x : V} :
    x ∈ (K_E H e).parts i ↔ x ∉ edgeOf e ∧ insert x (oppPair e i) ∈ H := by
  simp only [K_E, Finset.mem_erase, mem_linkNbrs, oppPair]
  constructor
  · rintro ⟨hne, hno, hmem⟩
    exact ⟨fun hx => hno ⟨hne, hx⟩, hmem⟩
  · rintro ⟨hx, hmem⟩
    exact ⟨fun h => hx (h ▸ mem_edgeOf e i), fun h => hx h.2, hmem⟩

lemma card_K_E_parts_add_one {H : Finset (Finset V)} {e : Fin 3 ↪ V}
    (hE : edgeOf e ∈ H) (i : Fin 3) :
    ((K_E H e).parts i).card + 1 = codeg H (oppPair e i) := by
  unfold codeg K_E
  have hmem : e i ∈ linkNbrs H (oppPair e i) := by
    rw [mem_linkNbrs]
    exact ⟨Finset.notMem_erase _ _, by rwa [insert_oppPair]⟩
  exact Finset.card_erase_add_one hmem

lemma oppPair_mem_CN {H : Finset (Finset V)} {e : Fin 3 ↪ V} (hE : edgeOf e ∈ H)
    {i : Fin 3} {x : V} (hx : x ∈ (K_E H e).parts i) :
    oppPair e i ∈ CN H {e i, x} := by
  rw [mem_K_E_parts] at hx
  rw [mem_CN]
  refine ⟨card_oppPair e i, ?_, ?_⟩
  · rw [Finset.disjoint_right]
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.notMem_erase _ _
    · exact fun h => hx.1 (Finset.mem_of_mem_erase h)
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rwa [insert_oppPair]
    · exact hx.2

lemma nbr_pair_mem_CN {H : Finset (Finset V)} {e : Fin 3 ↪ V}
    {i k : Fin 3} {x y : V} (hadj : (K_E H e).adj (i, x) (k, y)) :
    ({e (otherIdx i k), y} : Finset V) ∈ CN H {e i, x} := by
  have hik : i ≠ k := hadj.1
  have hx := mem_K_E_parts.1 (show x ∈ (K_E H e).parts i from hadj.2.1)
  have hy := mem_K_E_parts.1 (show y ∈ (K_E H e).parts k from hadj.2.2.1)
  have hxy : x ≠ y := hadj.2.2.2.1
  have htri : ({e (otherIdx i k), x, y} : Finset V) ∈ H := hadj.2.2.2.2
  set j := otherIdx i k
  have hij : i ≠ j := (otherIdx_ne_left hik).symm
  have hkj : k ≠ j := (otherIdx_ne_right hik).symm
  rw [mem_CN]
  refine ⟨Finset.card_pair (fun h => hy.1 (h ▸ mem_edgeOf e j)), ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with rfl | rfl
    · rcases hv2 with h | h
      · exact hij (e.injective h).symm
      · exact hx.1 (h ▸ mem_edgeOf e j)
    · rcases hv2 with h | h
      · exact hy.1 (h ▸ mem_edgeOf e i)
      · exact hxy h.symm
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h
    · subst h
      have heq : insert (e i) ({e j, y} : Finset V) = insert y (oppPair e k) := by
        rw [oppPair_eq_pair e hik.symm hkj hij]
        ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [heq]; exact hy.2
    · rw [h]
      have heq : insert x ({e j, y} : Finset V) = ({e j, x, y} : Finset V) := triple_comm_12
      rw [heq]; exact htri

/-- `K_E H e` is an exact tagged graph whenever `H` is `C_4^3`-free. -/
lemma K_E_isExact {H : Finset (Finset V)} (hfree : ¬ H.HasRepeatedDisjointUnion)
    {e : Fin 3 ↪ V} :
    (K_E H e).IsExact where
  adj_label_ne _ _ h := h.2.2.2.1
  switch_targets := by
    intro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ hv hw hjk
    have hx := mem_K_E_parts.1 (show x ∈ (K_E H e).parts i from hv.2.1)
    have hy := mem_K_E_parts.1 (show y ∈ (K_E H e).parts j from hv.2.2.1)
    have hz := mem_K_E_parts.1 (show z ∈ (K_E H e).parts k from hw.2.2.1)
    have hij : i ≠ j := hv.1
    have hik : i ≠ k := hw.1
    have hq : ({e i, x} : Finset V).card = 2 :=
      Finset.card_pair (fun h => hx.1 (h ▸ mem_edgeOf e i))
    have hp1 : ({e k, y} : Finset V) ∈ CN H {e i, x} := by
      have := nbr_pair_mem_CN hv
      rwa [otherIdx_eq_of_ne hij hik hjk] at this
    have hp2 : ({e j, z} : Finset V) ∈ CN H {e i, x} := by
      have := nbr_pair_mem_CN hw
      rwa [otherIdx_eq_of_ne hik hij hjk.symm] at this
    have hyz : y = z := by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.1 (CN_intersecting hfree hq hp1 hp2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
      · exact absurd (e.injective h) hjk.symm
      · exact absurd (h ▸ mem_edgeOf e k) hz.1
      · exact absurd (h.symm ▸ mem_edgeOf e j) hy.1
      · exact h
    refine ⟨hyz, ?_⟩
    intro ⟨m, t⟩ hmt
    have him : i ≠ m := hmt.1
    have ht := mem_K_E_parts.1 (show t ∈ (K_E H e).parts m from hmt.2.2.1)
    rcases fin3_trichotomy i j k hjk hij hik m with hm | hm | hm
    · exact absurd hm.symm him
    · subst hm
      have hp3 : ({e k, t} : Finset V) ∈ CN H {e i, x} := by
        have := nbr_pair_mem_CN hmt
        rwa [otherIdx_eq_of_ne hij hik hjk] at this
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.1 (CN_intersecting hfree hq hp3 hp2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
      · exact absurd (e.injective h) hjk.symm
      · exact absurd (h ▸ mem_edgeOf e k) hz.1
      · exact absurd (h.symm ▸ mem_edgeOf e m) ht.1
      · exact h.trans hyz.symm
    · subst hm
      have hp3 : ({e j, t} : Finset V) ∈ CN H {e i, x} := by
        have := nbr_pair_mem_CN hmt
        rwa [otherIdx_eq_of_ne hik hij hjk.symm] at this
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.1 (CN_intersecting hfree hq hp3 hp1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
      · exact absurd (e.injective h) hjk
      · exact absurd (h ▸ mem_edgeOf e j) hy.1
      · exact absurd (h.symm ▸ mem_edgeOf e m) ht.1
      · exact h
  label_inter := by
    intro i j k x y z hij hik hjk h1 h2 hzj hzk
    have hx := mem_K_E_parts.1 (show x ∈ (K_E H e).parts i from h1.2.1)
    have hy := mem_K_E_parts.1 (show y ∈ (K_E H e).parts j from h1.2.2.1)
    have hzj' := mem_K_E_parts.1 hzj
    have hzk' := mem_K_E_parts.1 hzk
    have hxy : x ≠ y := h1.2.2.2.1
    have hq : ({e j, e k} : Finset V).card = 2 :=
      Finset.card_pair (fun h => hjk (e.injective h))
    have hp1 : ({x, y} : Finset V) ∈ CN H {e j, e k} := by
      rw [mem_CN]
      refine ⟨Finset.card_pair hxy, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
        · exact hx.1 (mem_edgeOf e j)
        · exact hx.1 (mem_edgeOf e k)
        · exact hy.1 (mem_edgeOf e j)
        · exact hy.1 (mem_edgeOf e k)
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · have htri : ({e (otherIdx i k), x, y} : Finset V) ∈ H := h2.2.2.2.2
          rwa [otherIdx_eq_of_ne hik hij hjk.symm] at htri
        · have htri : ({e (otherIdx i j), x, y} : Finset V) ∈ H := h1.2.2.2.2
          rwa [otherIdx_eq_of_ne hij hik hjk] at htri
    have hp2 : ({e i, z} : Finset V) ∈ CN H {e j, e k} := by
      rw [mem_CN]
      refine ⟨Finset.card_pair (fun h => hzj'.1 (h ▸ mem_edgeOf e i)), ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
        · exact hij (e.injective h)
        · exact hik (e.injective h)
        · exact hzj'.1 (h ▸ mem_edgeOf e j)
        · exact hzj'.1 (h ▸ mem_edgeOf e k)
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · have heq : insert (e j) ({e i, z} : Finset V) = insert z (oppPair e k) := by
            rw [oppPair_eq_pair e hik.symm hjk.symm hij]
            ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [heq]; exact hzk'.2
        · have heq : insert (e k) ({e i, z} : Finset V) = insert z (oppPair e j) := by
            rw [oppPair_eq_pair e hij.symm hjk hik]
            ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [heq]; exact hzj'.2
    obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.1 (CN_intersecting hfree hq hp1 hp2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
    · exact absurd (h ▸ mem_edgeOf e i) hx.1
    · exact Or.inl h.symm
    · exact absurd (h ▸ mem_edgeOf e i) hy.1
    · exact Or.inr h.symm
  cross_symm := by
    intro i j r s hri hsj hsi hrj
    simp only [K_E]
    constructor <;> rintro ⟨hij, _, _, hne, htri⟩
    · refine ⟨hij, hsi, hrj, hne.symm, ?_⟩
      have heq : ({e (otherIdx i j), s, r} : Finset V) = ({e (otherIdx i j), r, s} : Finset V) := by
        ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rwa [heq]
    · refine ⟨hij, hri, hsj, hne.symm, ?_⟩
      have heq : ({e (otherIdx i j), r, s} : Finset V) = ({e (otherIdx i j), s, r} : Finset V) := by
        ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rwa [heq]

/-- Degree of `(i, x)` in `K_E` is `|E(CN(e i, x))| - 1`. -/
lemma K_E_deg_add_one {H : Finset (Finset V)} (hfree : ¬ H.HasRepeatedDisjointUnion)
    {e : Fin 3 ↪ V} (hE : edgeOf e ∈ H)
    {i : Fin 3} {x : V} (hx : x ∈ (K_E H e).parts i) :
    (K_E H e).deg (i, x) + 1 = (CN H {e i, x}).card := by
  have hopp : oppPair e i ∈ CN H {e i, x} := oppPair_mem_CN hE hx
  rw [← Finset.card_erase_add_one hopp]
  congr 1
  unfold TriGraph.deg
  have hx' := mem_K_E_parts.1 hx
  refine Finset.card_bij (fun w _ => ({e (otherIdx i w.1), w.2} : Finset V)) ?_ ?_ ?_
  · intro ⟨k, y⟩ hw
    rw [TriGraph.mem_nbrs] at hw
    have hy := mem_K_E_parts.1 (show y ∈ (K_E H e).parts k from hw.2.2.1)
    refine Finset.mem_erase.2 ⟨?_, nbr_pair_mem_CN hw⟩
    intro heq
    have hy_in : y ∈ oppPair e i := heq ▸ (by simp)
    exact hy.1 (Finset.mem_of_mem_erase hy_in)
  · intro ⟨k1, y1⟩ hw1 ⟨k2, y2⟩ hw2 heq
    rw [TriGraph.mem_nbrs] at hw1 hw2
    have hy1 := mem_K_E_parts.1 (show y1 ∈ (K_E H e).parts k1 from hw1.2.2.1)
    have hy2 := mem_K_E_parts.1 (show y2 ∈ (K_E H e).parts k2 from hw2.2.2.1)
    have hj_eq : e (otherIdx i k1) = e (otherIdx i k2) := by
      have hmem : e (otherIdx i k1) ∈ ({e (otherIdx i k2), y2} : Finset V) := heq ▸ (by simp)
      rcases Finset.mem_insert.1 hmem with h | h
      · exact h
      · rw [Finset.mem_singleton] at h
        exact absurd (h ▸ mem_edgeOf e (otherIdx i k1)) hy2.1
    have hk_eq : k1 = k2 := by
      have ho : otherIdx i k1 = otherIdx i k2 := e.injective hj_eq
      have h1 : i ≠ k1 := hw1.1
      have h2 : i ≠ k2 := hw2.1
      revert h1 h2 ho; fin_cases i <;> fin_cases k1 <;> fin_cases k2 <;> decide
    subst hk_eq
    have hy_eq : y1 = y2 := by
      have hmem : y1 ∈ ({e (otherIdx i k1), y2} : Finset V) := heq ▸ (by simp)
      rcases Finset.mem_insert.1 hmem with h | h
      · exact absurd (h ▸ mem_edgeOf e (otherIdx i k1)) hy1.1
      · exact Finset.mem_singleton.1 h
    exact Prod.ext rfl hy_eq
  · intro p hp
    rw [Finset.mem_erase] at hp
    have hq : ({e i, x} : Finset V).card = 2 :=
      Finset.card_pair (fun h => hx'.1 (h ▸ mem_edgeOf e i))
    obtain ⟨v, hvp, hvopp⟩ := Finset.not_disjoint_iff.1 (CN_intersecting hfree hq hp.2 hopp)
    have hv_ed : v ∈ edgeOf e := Finset.mem_of_mem_erase hvopp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hv_ed
    have hij : i ≠ j := fun h => Finset.notMem_erase (e i) (edgeOf e) (h ▸ hvopp)
    have hp_card : p.card = 2 := (mem_CN.1 hp.2).1
    have hperase : (p.erase (e j)).card = 1 := by
      rw [Finset.card_erase_of_mem hvp, hp_card]
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.1 hperase
    have hy_mem : y ∈ p.erase (e j) := by rw [hy_eq]; exact Finset.mem_singleton_self y
    rw [Finset.mem_erase] at hy_mem
    have hp_eq : p = {e j, y} := by
      rw [← Finset.insert_erase hvp, hy_eq]
    set k := otherIdx i j
    have hik : i ≠ k := (otherIdx_ne_left hij).symm
    have hjk : j ≠ k := (otherIdx_ne_right hij).symm
    have hoik : otherIdx i k = j := otherIdx_eq_of_ne hik hij hjk.symm
    have hdisj : Disjoint p {e i, x} := (mem_CN.1 hp.2).2.1
    have hy_ne_i : y ≠ e i := fun h =>
      Finset.disjoint_left.1 hdisj hy_mem.2 (by simp [h])
    have hy_ne_x : y ≠ x := fun h =>
      Finset.disjoint_left.1 hdisj hy_mem.2 (by simp [h])
    have hy_ne_k : y ≠ e k := by
      intro h
      apply hp.1
      rw [hp_eq, h, oppPair_eq_pair e hij hik hjk]
    have hy_notE : y ∉ edgeOf e := by
      intro hm
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hm
      rcases fin3_trichotomy i j k hjk hij hik m with rfl | rfl | rfl
      · exact hy_ne_i rfl
      · exact hy_mem.1 rfl
      · exact hy_ne_k rfl
    have hy_part : y ∈ (K_E H e).parts k := by
      rw [mem_K_E_parts]
      refine ⟨hy_notE, ?_⟩
      have hmemH := (mem_CN.1 hp.2).2.2 (e i) (by simp)
      rw [hp_eq] at hmemH
      have heq : insert y (oppPair e k) = insert (e i) ({e j, y} : Finset V) := by
        rw [oppPair_eq_pair e hik.symm hjk.symm hij]
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rwa [heq]
    have htri : ({e j, x, y} : Finset V) ∈ H := by
      have hmemH := (mem_CN.1 hp.2).2.2 x (by simp)
      rw [hp_eq] at hmemH
      have heq : ({e j, x, y} : Finset V) = insert x ({e j, y} : Finset V) := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rwa [heq]
    refine ⟨(k, y), (TriGraph.mem_nbrs _ _ _).2 ?_, ?_⟩
    · refine ⟨hik, hx, hy_part, hy_ne_x.symm, ?_⟩
      rwa [hoik]
    · simp [hoik, hp_eq]

lemma root_inj_on_K_E_verts {H : Finset (Finset V)} {e : Fin 3 ↪ V}
    {u1 u2 : Fin 3 × V} (hu1 : u1 ∈ (K_E H e).verts) (hu2 : u2 ∈ (K_E H e).verts)
    (heq : ({e u1.1, u1.2} : Finset V) = {e u2.1, u2.2}) : u1 = u2 := by
  rcases u1 with ⟨i1, x1⟩
  rcases u2 with ⟨i2, x2⟩
  rw [TriGraph.mem_verts] at hu1 hu2
  have hx1 := mem_K_E_parts.1 hu1
  have hx2 := mem_K_E_parts.1 hu2
  have hi : i1 = i2 := by
    have hmem : e i1 ∈ ({e i2, x2} : Finset V) := heq ▸ (by simp)
    rcases Finset.mem_insert.1 hmem with h | h
    · exact e.injective h
    · rw [Finset.mem_singleton] at h
      exact absurd (h ▸ mem_edgeOf e i1) hx2.1
  subst hi
  have hx : x1 = x2 := by
    have hmem : x1 ∈ ({e i1, x2} : Finset V) := heq ▸ (by simp)
    rcases Finset.mem_insert.1 hmem with h | h
    · exact absurd (h ▸ mem_edgeOf e i1) hx1.1
    · exact Finset.mem_singleton.1 h
  exact Prod.ext rfl hx

lemma mem_rootsOf_iff_K_E {H : Finset (Finset V)} {e : Fin 3 ↪ V} (hE : edgeOf e ∈ H)
    {q : Finset V} :
    q ∈ rootsOf H (edgeOf e) ↔ ∃ u ∈ (K_E H e).verts, q = {e u.1, u.2} := by
  constructor
  · intro hq
    rw [rootsOf, Finset.mem_filter] at hq
    obtain ⟨_, hq2, a, haq, p, hpCN, hEeq⟩ := hq.2
    have haE : a ∈ edgeOf e := hEeq ▸ Finset.mem_insert_self a p
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 haE
    have hqerase : (q.erase (e i)).card = 1 := by
      rw [Finset.card_erase_of_mem haq, hq2]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.1 hqerase
    have hx_mem : x ∈ q.erase (e i) := by rw [hx_eq]; exact Finset.mem_singleton_self x
    rw [Finset.mem_erase] at hx_mem
    have hq_eq : q = {e i, x} := by rw [← Finset.insert_erase haq, hx_eq]
    have hdisj : Disjoint p q := (mem_CN.1 hpCN).2.1
    have hp_eq : p = oppPair e i := by
      rw [oppPair, hEeq, Finset.erase_insert (Finset.disjoint_right.1 hdisj haq)]
    have hx_notE : x ∉ edgeOf e := by
      rw [hEeq, Finset.mem_insert]
      push Not
      exact ⟨hx_mem.1, Finset.disjoint_right.1 hdisj hx_mem.2⟩
    have hx_part : x ∈ (K_E H e).parts i := by
      rw [mem_K_E_parts]
      refine ⟨hx_notE, ?_⟩
      rw [← hp_eq]
      exact (mem_CN.1 hpCN).2.2 x hx_mem.2
    exact ⟨(i, x), (TriGraph.mem_verts _ _).2 hx_part, hq_eq⟩
  · rintro ⟨⟨i, x⟩, hu, rfl⟩
    rw [TriGraph.mem_verts] at hu
    have hx := mem_K_E_parts.1 hu
    have hq2 : ({e i, x} : Finset V).card = 2 :=
      Finset.card_pair (fun h => hx.1 (h ▸ mem_edgeOf e i))
    exact Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hq2⟩,
      hE, hq2, e i, by simp, oppPair e i, oppPair_mem_CN hE hu, (insert_oppPair e i).symm⟩

/-- Equation (2.2): `C(E) = Φ(K_E)`. -/
lemma charge_eq_Phi {H : Finset (Finset V)} (hfree : ¬ H.HasRepeatedDisjointUnion)
    {e : Fin 3 ↪ V} (hE : edgeOf e ∈ H) :
    charge H (edgeOf e) = (K_E H e).Phi := by
  unfold charge TriGraph.Phi
  congr 1
  · symm
    refine Finset.sum_bij (fun (i : Fin 3) _ => oppPair e i) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_powersetCard.2 ⟨Finset.erase_subset _ _, card_oppPair e i⟩
    · intro i _ j _ hij
      by_contra hne
      have hmem : e i ∈ oppPair e j :=
        Finset.mem_erase.2 ⟨fun h => hne (e.injective h), mem_edgeOf e i⟩
      rw [← hij] at hmem
      exact Finset.notMem_erase _ _ hmem
    · intro p hp
      rw [Finset.mem_powersetCard] at hp
      have hdiff : (edgeOf e \ p).card = 1 := by
        rw [Finset.card_sdiff_of_subset hp.1, card_edgeOf, hp.2]
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hdiff
      have hv_mem : v ∈ edgeOf e \ p := by rw [hv]; exact Finset.mem_singleton_self v
      rw [Finset.mem_sdiff] at hv_mem
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv_mem.1
      refine ⟨i, Finset.mem_univ i, ?_⟩
      ext w
      simp only [oppPair, Finset.mem_erase]
      constructor
      · rintro ⟨hne, hwe⟩
        by_contra hwp
        have : w ∈ edgeOf e \ p := Finset.mem_sdiff.2 ⟨hwe, hwp⟩
        rw [hv, Finset.mem_singleton] at this
        exact hne this
      · intro hwp
        exact ⟨fun h => hv_mem.2 (h ▸ hwp), hp.1 hwp⟩
    · intro i _
      rw [← card_K_E_parts_add_one hE i]
      push_cast; rfl
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun (u : Fin 3 × V) _ => ({e u.1, u.2} : Finset V)) ?_ ?_ ?_ ?_
    · intro u hu
      exact (mem_rootsOf_iff_K_E hE).2 ⟨u, hu, rfl⟩
    · intro u1 hu1 u2 hu2 heq
      exact root_inj_on_K_E_verts hu1 hu2 heq
    · intro q hq
      obtain ⟨u, hu, rfl⟩ := (mem_rootsOf_iff_K_E hE).1 hq
      exact ⟨u, hu, rfl⟩
    · intro ⟨i, x⟩ hu
      rw [TriGraph.mem_verts] at hu
      rw [← K_E_deg_add_one hfree hE hu]
      push_cast
      have hpos : ((K_E H e).deg (i, x) : ℚ) + 1 ≠ 0 := by positivity
      field_simp

/- Triangular common links and bijection with switches -/

/-- `q` is a triangular common link (root). -/
def isTriRoot (H : Finset (Finset V)) (q : Finset V) : Prop :=
  q.card = 2 ∧ ∃ T : Finset V, T.card = 3 ∧ CN H q = T.powersetCard 2

noncomputable instance (H : Finset (Finset V)) (q : Finset V) : Decidable (isTriRoot H q) :=
  Classical.dec _

/-- The base `T` of a triangular common link `q` (union of all edges in `CN(q)`). -/
def triBase (H : Finset (Finset V)) (q : Finset V) : Finset V :=
  (CN H q).biUnion id

/-- All triangular common links for which `E` is a wing. -/
noncomputable def triRootsOf (H : Finset (Finset V)) (E : Finset V) : Finset (Finset V) :=
  (rootsOf H E).filter (isTriRoot H)

lemma triBase_spec {H : Finset (Finset V)} {q : Finset V} (htri : isTriRoot H q) :
    (triBase H q).card = 3 ∧ CN H q = (triBase H q).powersetCard 2 ∧
    Disjoint (triBase H q) q := by
  obtain ⟨_, T, hT3, hCN⟩ := htri
  have hbase : triBase H q = T := by
    unfold triBase
    rw [hCN, powersetCard_two_biUnion (by omega)]
  rw [hbase]
  refine ⟨hT3, hCN, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv hvq
  have hv' : v ∈ (T.powersetCard 2).biUnion id := by
    rwa [powersetCard_two_biUnion (by omega)]
  rw [Finset.mem_biUnion] at hv'
  obtain ⟨p, hp, hvp⟩ := hv'
  have hpCN : p ∈ CN H q := hCN ▸ hp
  exact Finset.disjoint_left.1 (mem_CN.1 hpCN).2.1 hvp hvq

lemma triRoot_mem_H {H : Finset (Finset V)} {q : Finset V} (htri : isTriRoot H q)
    {u a b : V} (hu : u ∈ q) (ha : a ∈ triBase H q) (hb : b ∈ triBase H q) (hab : a ≠ b) :
    ({u, a, b} : Finset V) ∈ H := by
  obtain ⟨_, hCN, _⟩ := triBase_spec htri
  have hp : ({a, b} : Finset V) ∈ CN H q := by
    rw [hCN, Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, Finset.card_pair hab⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  exact (mem_CN.1 hp).2.2 u hu

lemma mem_triRootsOf_of_wing {H : Finset (Finset V)} {q S : Finset V} {u : V}
    (htri : isTriRoot H q) (hu : u ∈ q) (hSsub : S ⊆ triBase H q) (hS2 : S.card = 2) :
    insert u S ∈ H ∧ q ∈ triRootsOf H (insert u S) ∧ (insert u S) ∩ q = {u} := by
  obtain ⟨_, hCN, hdisj⟩ := triBase_spec htri
  have hSCN : S ∈ CN H q := by
    rw [hCN, Finset.mem_powersetCard]; exact ⟨hSsub, hS2⟩
  have hmemH : insert u S ∈ H := (mem_CN.1 hSCN).2.2 u hu
  refine ⟨hmemH, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, htri.1⟩,
       hmemH, htri.1, u, hu, S, hSCN, rfl⟩, htri⟩
  · ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hwS, hwq⟩
      · rfl
      · exact absurd hwq (Finset.disjoint_left.1 hdisj (hSsub hwS))
    · rintro rfl
      exact ⟨Or.inl rfl, hu⟩

lemma isSwitchTarget_iff_triRoot {H : Finset (Finset V)} (hfree : ¬ H.HasRepeatedDisjointUnion)
    {e : Fin 3 ↪ V} (hE : edgeOf e ∈ H) {i : Fin 3} {x y : V} (hx : x ∈ (K_E H e).parts i) :
    (K_E H e).isSwitchTarget i x y ↔
      isTriRoot H {e i, x} ∧ triBase H {e i, x} = insert y (oppPair e i) := by
  have hx' := mem_K_E_parts.1 hx
  have hq2 : ({e i, x} : Finset V).card = 2 :=
    Finset.card_pair (fun h => hx'.1 (h ▸ mem_edgeOf e i))
  set j := i + 1
  set k := i + 2
  have hij : i ≠ j := by fin_cases i <;> decide
  have hik : i ≠ k := by fin_cases i <;> decide
  have hjk : j ≠ k := by fin_cases i <;> decide
  have hopp : oppPair e i = {e j, e k} := oppPair_eq_pair e hij hik hjk
  constructor
  · intro ht
    have hadj_j := ht.2 j hij.symm
    have hadj_k := ht.2 k hik.symm
    have hy := mem_K_E_parts.1 (show y ∈ (K_E H e).parts j from hadj_j.2.2.1)
    have hy_not_opp : y ∉ oppPair e i := fun h => hy.1 (Finset.mem_of_mem_erase h)
    have hT3 : (insert y (oppPair e i)).card = 3 := by
      rw [Finset.card_insert_of_notMem hy_not_opp, card_oppPair]
    have hsub : (insert y (oppPair e i)).powersetCard 2 ⊆ CN H {e i, x} := by
      intro p hp
      rw [Finset.mem_powersetCard] at hp
      have hp1 := oppPair_mem_CN hE hx
      have hp2 : ({e k, y} : Finset V) ∈ CN H {e i, x} := by
        have := nbr_pair_mem_CN hadj_j
        rwa [otherIdx_eq_of_ne hij hik hjk] at this
      have hp3 : ({e j, y} : Finset V) ∈ CN H {e i, x} := by
        have := nbr_pair_mem_CN hadj_k
        rwa [otherIdx_eq_of_ne hik hij hjk.symm] at this
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hp.2
      have ha : a ∈ insert y (oppPair e i) := hp.1 (by simp)
      have hb : b ∈ insert y (oppPair e i) := hp.1 (by simp)
      rw [hopp] at ha hb hp1
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · convert hp3 using 1; ext w; simp; tauto
      · convert hp2 using 1; ext w; simp; tauto
      · exact hp3
      · exact absurd rfl hab
      · exact hp1
      · exact hp2
      · convert hp1 using 1; ext w; simp; tauto
      · exact absurd rfl hab
    have hCN : CN H {e i, x} = (insert y (oppPair e i)).powersetCard 2 :=
      CN_eq_powersetCard_of_triangle hfree hq2 hT3 hsub
    refine ⟨⟨hq2, insert y (oppPair e i), hT3, hCN⟩, ?_⟩
    unfold triBase
    rw [hCN, powersetCard_two_biUnion (by omega)]
  · rintro ⟨htri, hbase⟩
    obtain ⟨hT3, hCN, hdisj⟩ := triBase_spec htri
    rw [hbase] at hT3 hCN hdisj
    have hy_not_opp : y ∉ oppPair e i := by
      intro h
      rw [Finset.insert_eq_of_mem h, card_oppPair] at hT3
      omega
    have hy_not_q : y ∉ ({e i, x} : Finset V) :=
      Finset.disjoint_left.1 hdisj (Finset.mem_insert_self y _)
    have hy_ne_i : y ≠ e i := fun h => hy_not_q (by simp [h])
    have hy_ne_x : y ≠ x := fun h => hy_not_q (by simp [h])
    have hy_notE : y ∉ edgeOf e := fun h =>
      hy_not_opp (Finset.mem_erase.2 ⟨hy_ne_i, h⟩)
    have hmem_CN : ∀ m : Fin 3, m ≠ i → ({e m, y} : Finset V) ∈ CN H {e i, x} := by
      intro m hm
      rw [hCN, Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (fun h => hy_notE (h ▸ mem_edgeOf e m))⟩
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_insert_of_mem
          (Finset.mem_erase.2 ⟨fun h => hm (e.injective h), mem_edgeOf e m⟩)
      · exact Finset.mem_insert_self w _
    refine ⟨hx, fun m hm => ?_⟩
    set p := otherIdx i m
    have hip : i ≠ p := (otherIdx_ne_left hm.symm).symm
    have hmp : m ≠ p := (otherIdx_ne_right hm.symm).symm
    have hpmCN := hmem_CN p hip.symm
    have hym : y ∈ (K_E H e).parts m := by
      rw [mem_K_E_parts]
      refine ⟨hy_notE, ?_⟩
      have h1 := (mem_CN.1 hpmCN).2.2 (e i) (by simp)
      have heq : insert y (oppPair e m) = insert (e i) ({e p, y} : Finset V) := by
        rw [oppPair_eq_pair e hm hmp hip]; exact triple_rot_left
      rwa [heq]
    have htriH : ({e p, x, y} : Finset V) ∈ H := by
      have h1 := (mem_CN.1 hpmCN).2.2 x (by simp)
      have heq : ({e p, x, y} : Finset V) = insert x ({e p, y} : Finset V) := triple_comm_12
      rwa [heq]
    exact ⟨hm.symm, hx, hym, hy_ne_x.symm, htriH⟩

lemma isSwitch_iff_isTriRoot {H : Finset (Finset V)} (hfree : ¬ H.HasRepeatedDisjointUnion)
    {e : Fin 3 ↪ V} (hE : edgeOf e ∈ H) {i : Fin 3} {x : V} (hx : x ∈ (K_E H e).parts i) :
    (K_E H e).isSwitch (i, x) ↔ isTriRoot H {e i, x} := by
  rw [TriGraph.isSwitch_iff_exists_target (K_E_isExact hfree)]
  constructor
  · rintro ⟨y, hy⟩
    exact ((isSwitchTarget_iff_triRoot hfree hE hx).1 hy).1
  · intro htri
    obtain ⟨hT3, hCN, _⟩ := triBase_spec htri
    have hopp : oppPair e i ∈ CN H {e i, x} := oppPair_mem_CN hE hx
    rw [hCN, Finset.mem_powersetCard] at hopp
    have hdiff : (triBase H {e i, x} \ oppPair e i).card = 1 := by
      rw [Finset.card_sdiff_of_subset hopp.1, hT3, card_oppPair]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hdiff
    have hym : y ∈ triBase H {e i, x} \ oppPair e i := by rw [hy]; exact Finset.mem_singleton_self y
    rw [Finset.mem_sdiff] at hym
    have hbase : triBase H {e i, x} = insert y (oppPair e i) := by
      ext w
      simp only [Finset.mem_insert]
      constructor
      · intro hw
        by_cases hwo : w ∈ oppPair e i
        · exact Or.inr hwo
        · have : w ∈ triBase H {e i, x} \ oppPair e i := Finset.mem_sdiff.2 ⟨hw, hwo⟩
          rw [hy, Finset.mem_singleton] at this
          exact Or.inl this
      · rintro (rfl | hwo)
        · exact hym.1
        · exact hopp.1 hwo
    exact ⟨y, (isSwitchTarget_iff_triRoot hfree hE hx).2 ⟨htri, hbase⟩⟩

lemma mem_triRootsOf_iff_switch {H : Finset (Finset V)} (hfree : ¬ H.HasRepeatedDisjointUnion)
    {e : Fin 3 ↪ V} (hE : edgeOf e ∈ H) {q : Finset V} :
    q ∈ triRootsOf H (edgeOf e) ↔
      ∃ i : Fin 3, ∃ x ∈ (K_E H e).switches i, q = {e i, x} := by
  simp only [triRootsOf, Finset.mem_filter, mem_rootsOf_iff_K_E hE]
  constructor
  · rintro ⟨⟨⟨i, x⟩, hu, rfl⟩, htri⟩
    rw [TriGraph.mem_verts] at hu
    exact ⟨i, x, Finset.mem_filter.2 ⟨hu, (isSwitch_iff_isTriRoot hfree hE hu).2 htri⟩, rfl⟩
  · rintro ⟨i, x, hxsw, rfl⟩
    have hx := (Finset.mem_filter.1 hxsw).1
    have hsw := (Finset.mem_filter.1 hxsw).2
    exact ⟨⟨(i, x), (TriGraph.mem_verts _ _).2 hx, rfl⟩,
      (isSwitch_iff_isTriRoot hfree hE hx).1 hsw⟩

end HypergraphBridge

/- Section 4: Discharging Proof -/

section Discharging

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Low spokes (`codeg = 2`) at apex `u` to base `T`. -/
def lowSpokes (H : Finset (Finset V)) (u : V) (T : Finset V) : Finset V :=
  T.filter fun t => codeg H {u, t} = 2

/-- High spokes (`codeg ≥ 3`) at apex `u` to base `T`. -/
def highSpokes (H : Finset (Finset V)) (u : V) (T : Finset V) : Finset V :=
  T.filter fun t => 3 ≤ codeg H {u, t}

lemma two_le_codeg_spoke {H : Finset (Finset V)} {q : Finset V} {u t : V}
    (htri : isTriRoot H q) (hu : u ∈ q) (ht : t ∈ triBase H q) :
    2 ≤ codeg H {u, t} := by
  obtain ⟨hT3, _, hdisj⟩ := triBase_spec htri
  have hsub : (triBase H q).erase t ⊆ linkNbrs H {u, t} := by
    intro w hw
    rw [Finset.mem_erase] at hw
    rw [mem_linkNbrs]
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => Finset.disjoint_left.1 hdisj hw.2 (h ▸ hu), hw.1⟩
    · have heq : insert w ({u, t} : Finset V) = ({u, t, w} : Finset V) := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [heq]
      exact triRoot_mem_H htri hu ht hw.2 hw.1.symm
  calc 2 = ((triBase H q).erase t).card := by rw [Finset.card_erase_of_mem ht, hT3]
    _ ≤ (linkNbrs H {u, t}).card := Finset.card_le_card hsub

lemma lowSpokes_union_highSpokes {H : Finset (Finset V)} {q : Finset V} {u : V}
    (htri : isTriRoot H q) (hu : u ∈ q) :
    lowSpokes H u (triBase H q) ∪ highSpokes H u (triBase H q) = triBase H q ∧
    Disjoint (lowSpokes H u (triBase H q)) (highSpokes H u (triBase H q)) := by
  constructor
  · ext t
    simp only [Finset.mem_union, lowSpokes, highSpokes, Finset.mem_filter]
    constructor
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    · intro ht
      have h2 := two_le_codeg_spoke htri hu ht
      by_cases hc : codeg H {u, t} = 2
      · exact Or.inl ⟨ht, hc⟩
      · exact Or.inr ⟨ht, by omega⟩
  · rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [lowSpokes, highSpokes, Finset.mem_filter] at h1 h2
    omega

lemma card_lowSpokes_add_highSpokes {H : Finset (Finset V)} {q : Finset V} {u : V}
    (htri : isTriRoot H q) (hu : u ∈ q) :
    (lowSpokes H u (triBase H q)).card + (highSpokes H u (triBase H q)).card = 3 := by
  obtain ⟨hu', hd⟩ := lowSpokes_union_highSpokes htri hu
  rw [← Finset.card_union_of_disjoint hd, hu', (triBase_spec htri).1]

/-- Type A assignment: deficient edge `E` assigned to the wing containing both low spokes. -/
def AssignsTypeA (H : Finset (Finset V)) (E F : Finset V) : Prop :=
  E ∈ H ∧ charge H E < 2 ∧
  ∃ q ∈ triRootsOf H E, ∃ u ∈ E ∩ q,
    (lowSpokes H u (triBase H q)).card = 2 ∧
    F = insert u (lowSpokes H u (triBase H q))

/-- Type B assignment: deficient edge `E` assigned to the wing containing both high spokes. -/
def AssignsTypeB (H : Finset (Finset V)) (E F : Finset V) : Prop :=
  E ∈ H ∧ charge H E < 2 ∧
  ∃ q ∈ triRootsOf H E, ∃ u ∈ E ∩ q,
    (lowSpokes H u (triBase H q)).card = 1 ∧
    F = insert u (highSpokes H u (triBase H q))

/-- Combined discharging assignment relation. -/
def AssignsTo (H : Finset (Finset V)) (E F : Finset V) : Prop :=
  AssignsTypeA H E F ∨ AssignsTypeB H E F

noncomputable instance (H : Finset (Finset V)) (E F : Finset V) : Decidable (AssignsTo H E F) :=
  Classical.dec _

/-- The set `R(F)` of deficient edges assigned to `F`. -/
noncomputable def recvSet (H : Finset (Finset V)) (F : Finset V) : Finset (Finset V) :=
  H.filter fun E => AssignsTo H E F

/-- Structural consequences of `Sec3Hypotheses.h_deficient` on a deficient edge `E`. -/
lemma deficient_edge_structure (hsec3 : Sec3Hypotheses V)
    {H : Finset (Finset V)} (hH : H.IsUniform 3) (hfree : ¬ H.HasRepeatedDisjointUnion)
    {E : Finset V} (hE : E ∈ H) (hdef : charge H E < 2) :
    (23 / 12 : ℚ) < charge H E ∧
    ∃ q : Finset V, triRootsOf H E = {q} ∧
      ∃ u : V, E ∩ q = {u} ∧
        (∃ tL ∈ E, tL ∈ lowSpokes H u (triBase H q)) ∧
        (∃ tH ∈ E, tH ∈ highSpokes H u (triBase H q)) ∧
        ((lowSpokes H u (triBase H q)).card = 1 ∨ (lowSpokes H u (triBase H q)).card = 2) := by
  obtain ⟨e, rfl⟩ := exists_enum_of_card_three (hH E hE)
  have hEx := K_E_isExact (H := H) (e := e) hfree
  have hPhi := charge_eq_Phi hfree hE
  obtain ⟨h23, hlt_imp⟩ := hsec3.h_deficient hEx
  rw [← hPhi] at h23 hlt_imp
  refine ⟨h23, ?_⟩
  obtain ⟨_, i, j, k, hij, hik, hjk, _, _, _, _, hswj, hswk, s, v,
    hswi, htsv, hpartsk, _, hpj2, _, _, _⟩ := hlt_imp hdef
  have hs_part : s ∈ (K_E H e).parts i := htsv.1
  have htri : isTriRoot H {e i, s} := ((isSwitchTarget_iff_triRoot hfree hE hs_part).1 htsv).1
  have hbase : triBase H {e i, s} = insert v (oppPair e i) :=
    ((isSwitchTarget_iff_triRoot hfree hE hs_part).1 htsv).2
  have htri_eq : triRootsOf H (edgeOf e) = {{e i, s}} := by
    ext q
    rw [mem_triRootsOf_iff_switch hfree hE, Finset.mem_singleton]
    constructor
    · rintro ⟨m, x, hxsw, rfl⟩
      rcases fin3_trichotomy i j k hjk hij hik m with rfl | rfl | rfl
      · rw [hswi, Finset.mem_singleton] at hxsw; rw [hxsw]
      · rw [hswj] at hxsw; exact absurd hxsw (Finset.notMem_empty _)
      · rw [hswk] at hxsw; exact absurd hxsw (Finset.notMem_empty _)
    · rintro rfl
      exact ⟨i, s, by rw [hswi]; exact Finset.mem_singleton_self s, rfl⟩
  have hinter : edgeOf e ∩ {e i, s} = {e i} := by
    have hs_notE : s ∉ edgeOf e := (mem_K_E_parts.1 hs_part).1
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hwE, rfl | rfl⟩
      · rfl
      · exact absurd hwE hs_notE
    · rintro rfl
      exact ⟨mem_edgeOf e i, Or.inl rfl⟩
  have hcodeg_k : codeg H {e i, e j} = 2 := by
    have heq : oppPair e k = {e i, e j} := oppPair_eq_pair e hik.symm hjk.symm hij
    have hc := card_K_E_parts_add_one hE k
    rw [heq, hpartsk, Finset.card_singleton] at hc
    omega
  have hcodeg_j : 3 ≤ codeg H {e i, e k} := by
    have heq : oppPair e j = {e i, e k} := oppPair_eq_pair e hij.symm hjk hik
    have hc := card_K_E_parts_add_one hE j
    rw [heq] at hc
    omega
  have hopp : oppPair e i = {e j, e k} := oppPair_eq_pair e hij hik hjk
  have hej_low : e j ∈ lowSpokes H (e i) (triBase H {e i, s}) := by
    rw [lowSpokes, Finset.mem_filter, hbase, hopp]
    exact ⟨by simp, hcodeg_k⟩
  have hek_high : e k ∈ highSpokes H (e i) (triBase H {e i, s}) := by
    rw [highSpokes, Finset.mem_filter, hbase, hopp]
    exact ⟨by simp, hcodeg_j⟩
  have hlow_pos : 1 ≤ (lowSpokes H (e i) (triBase H {e i, s})).card :=
    Finset.card_pos.2 ⟨e j, hej_low⟩
  have hhigh_pos : 1 ≤ (highSpokes H (e i) (triBase H {e i, s})).card :=
    Finset.card_pos.2 ⟨e k, hek_high⟩
  have hsum3 := card_lowSpokes_add_highSpokes htri (by simp : e i ∈ ({e i, s} : Finset V))
  refine ⟨{e i, s}, htri_eq, e i, hinter, ⟨e j, mem_edgeOf e j, hej_low⟩,
    ⟨e k, mem_edgeOf e k, hek_high⟩, by omega⟩

/-- Every deficient edge is assigned to a unique edge `F ∈ H` (and `F ≠ E`). -/
lemma existsUnique_assignsTo (hsec3 : Sec3Hypotheses V)
    {H : Finset (Finset V)} (hH : H.IsUniform 3) (hfree : ¬ H.HasRepeatedDisjointUnion)
    {E : Finset V} (hE : E ∈ H) (hdef : charge H E < 2) :
    ∃! F : Finset V, F ∈ H ∧ AssignsTo H E F := by
  obtain ⟨_, q, hq_eq, u, hu_eq, ⟨tL, htLE, htL_low⟩, ⟨tH, htHE, htH_high⟩, hcard⟩ :=
    deficient_edge_structure hsec3 hH hfree hE hdef
  have hq_mem : q ∈ triRootsOf H E := by rw [hq_eq]; exact Finset.mem_singleton_self q
  have htri : isTriRoot H q := (Finset.mem_filter.1 hq_mem).2
  have hu_mem : u ∈ E ∩ q := by rw [hu_eq]; exact Finset.mem_singleton_self u
  have hu_q : u ∈ q := (Finset.mem_inter.1 hu_mem).2
  have hsum3 := card_lowSpokes_add_highSpokes htri hu_q
  rcases hcard with hc1 | hc2
  · have hh2 : (highSpokes H u (triBase H q)).card = 2 := by omega
    set F := insert u (highSpokes H u (triBase H q))
    have hF_spec := mem_triRootsOf_of_wing htri hu_q (Finset.filter_subset _ _) hh2
    refine ⟨F, ⟨hF_spec.1, Or.inr ⟨hE, hdef, q, hq_mem, u, hu_mem, hc1, rfl⟩⟩, ?_⟩
    rintro F' ⟨_, hA | hB⟩
    · obtain ⟨_, _, q', hq', u', hu', hc2', _⟩ := hA
      rw [hq_eq, Finset.mem_singleton] at hq'; subst hq'
      rw [hu_eq, Finset.mem_singleton] at hu'; subst hu'
      omega
    · obtain ⟨_, _, q', hq', u', hu', _, rfl⟩ := hB
      rw [hq_eq, Finset.mem_singleton] at hq'; subst hq'
      rw [hu_eq, Finset.mem_singleton] at hu'; subst hu'
      rfl
  · set F := insert u (lowSpokes H u (triBase H q))
    have hF_spec := mem_triRootsOf_of_wing htri hu_q (Finset.filter_subset _ _) hc2
    refine ⟨F, ⟨hF_spec.1, Or.inl ⟨hE, hdef, q, hq_mem, u, hu_mem, hc2, rfl⟩⟩, ?_⟩
    rintro F' ⟨_, hA | hB⟩
    · obtain ⟨_, _, q', hq', u', hu', _, rfl⟩ := hA
      rw [hq_eq, Finset.mem_singleton] at hq'; subst hq'
      rw [hu_eq, Finset.mem_singleton] at hu'; subst hu'
      rfl
    · obtain ⟨_, _, q', hq', u', hu', hc1', _⟩ := hB
      rw [hq_eq, Finset.mem_singleton] at hq'; subst hq'
      rw [hu_eq, Finset.mem_singleton] at hu'; subst hu'
      omega

lemma assignsTo_ne (hsec3 : Sec3Hypotheses V)
    {H : Finset (Finset V)} (hH : H.IsUniform 3) (hfree : ¬ H.HasRepeatedDisjointUnion)
    {E F : Finset V} (hA : AssignsTo H E F) : F ≠ E := by
  have hE : E ∈ H := by rcases hA with h | h <;> exact h.1
  have hdef : charge H E < 2 := by rcases hA with h | h <;> exact h.2.1
  obtain ⟨_, q, hq_eq, u, hu_eq, ⟨tL, htLE, htL_low⟩, ⟨tH, htHE, htH_high⟩, _⟩ :=
    deficient_edge_structure hsec3 hH hfree hE hdef
  have hq_mem : q ∈ triRootsOf H E := by rw [hq_eq]; exact Finset.mem_singleton_self q
  have htri : isTriRoot H q := (Finset.mem_filter.1 hq_mem).2
  have hu_q : u ∈ q := (Finset.mem_inter.1 (by rw [hu_eq]; exact Finset.mem_singleton_self u)).2
  have hdisj_Tq := (triBase_spec htri).2.2
  have hdisj_lh := (lowSpokes_union_highSpokes htri hu_q).2
  intro heq
  subst heq
  rcases hA with ⟨_, _, q', hq', u', hu', _, hFeq⟩ | ⟨_, _, q', hq', u', hu', _, hFeq⟩
  · rw [hq_eq, Finset.mem_singleton] at hq'; subst hq'
    rw [hu_eq, Finset.mem_singleton] at hu'; subst hu'
    rw [hFeq, Finset.mem_insert] at htHE
    rcases htHE with rfl | htH_low
    · exact Finset.disjoint_left.1 hdisj_Tq (Finset.mem_filter.1 htH_high).1 hu_q
    · exact Finset.disjoint_left.1 hdisj_lh htH_low htH_high
  · rw [hq_eq, Finset.mem_singleton] at hq'; subst hq'
    rw [hu_eq, Finset.mem_singleton] at hu'; subst hu'
    rw [hFeq, Finset.mem_insert] at htLE
    rcases htLE with rfl | htL_high
    · exact Finset.disjoint_left.1 hdisj_Tq (Finset.mem_filter.1 htL_low).1 hu_q
    · exact Finset.disjoint_left.1 hdisj_lh htL_low htL_high

/- Type A Receiver Payment -/

lemma lem_receiver_payment_typeA (hsec3 : Sec3Hypotheses V)
    {H : Finset (Finset V)} (hH : H.IsUniform 3) (hfree : ¬ H.HasRepeatedDisjointUnion)
    {E0 F : Finset V} (hA0 : AssignsTypeA H E0 F) :
    ∑ E ∈ recvSet H F, (2 - charge H E) ≤ charge H F - 2 := by
  obtain ⟨hE0, hdef0, q, hq_E0, u, hu_E0, hlow2, rfl⟩ := hA0
  have htri : isTriRoot H q := (Finset.mem_filter.1 hq_E0).2
  obtain ⟨hT3, hCNq, hdisj_Tq⟩ := triBase_spec htri
  have hu_q : u ∈ q := (Finset.mem_inter.1 hu_E0).2
  have hF_spec := mem_triRootsOf_of_wing htri hu_q (Finset.filter_subset _ _) hlow2
  set F := insert u (lowSpokes H u (triBase H q))
  have hF : F ∈ H := hF_spec.1
  -- Decompose lowSpokes = {b, x}, triBase = {b, x, c}, q = {u, z}
  obtain ⟨b, x, hbx, hlow_eq⟩ := Finset.card_eq_two.1 hlow2
  have hsum3 := card_lowSpokes_add_highSpokes htri hu_q
  have hhigh1 : (highSpokes H u (triBase H q)).card = 1 := by omega
  obtain ⟨c, hhigh_eq⟩ := Finset.card_eq_one.1 hhigh1
  have hT_eq : triBase H q = {b, x, c} := by
    have hunion := (lowSpokes_union_highSpokes htri hu_q).1
    rw [hlow_eq, hhigh_eq] at hunion
    rw [← hunion]
    ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have hbc : b ≠ c := by
    have hd := (lowSpokes_union_highSpokes htri hu_q).2
    rw [hlow_eq, hhigh_eq] at hd
    intro h
    exact (Finset.disjoint_left.1 hd) (by simp : b ∈ ({b, x} : Finset V)) (by simp [h])
  have hxc : x ≠ c := by
    have hd := (lowSpokes_union_highSpokes htri hu_q).2
    rw [hlow_eq, hhigh_eq] at hd
    intro h
    exact (Finset.disjoint_left.1 hd) (by simp : x ∈ ({b, x} : Finset V)) (by simp [h])
  have hq_erase : (q.erase u).card = 1 := by rw [Finset.card_erase_of_mem hu_q, htri.1]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.1 hq_erase
  have hz_mem : z ∈ q.erase u := by rw [hz_eq]; exact Finset.mem_singleton_self z
  rw [Finset.mem_erase] at hz_mem
  have hq_eq : q = {u, z} := by rw [← Finset.insert_erase hu_q, hz_eq]
  have hub : u ≠ b := fun h => Finset.disjoint_left.1 hdisj_Tq (by rw [hT_eq]; simp) (h ▸ hu_q)
  have hux : u ≠ x := fun h => Finset.disjoint_left.1 hdisj_Tq (by rw [hT_eq]; simp) (h ▸ hu_q)
  have huc : u ≠ c := fun h => Finset.disjoint_left.1 hdisj_Tq (by rw [hT_eq]; simp) (h ▸ hu_q)
  have hzb : z ≠ b := fun h => Finset.disjoint_left.1 hdisj_Tq (by rw [hT_eq]; simp) (h ▸ hz_mem.2)
  have hzx : z ≠ x := fun h => Finset.disjoint_left.1 hdisj_Tq (by rw [hT_eq]; simp) (h ▸ hz_mem.2)
  have hzc : z ≠ c := fun h => Finset.disjoint_left.1 hdisj_Tq (by rw [hT_eq]; simp) (h ▸ hz_mem.2)
  -- Enumerate F = {u, b, x}
  obtain ⟨e, he0, he1, he2, hFe⟩ := mkEnum3 hub hux hbx
  have hFe_eq : edgeOf e = F := by rw [hFe]; simp [F, hlow_eq]
  have hE_e : edgeOf e ∈ H := hFe_eq.symm ▸ hF
  set K := K_E H e
  have hEx : K.IsExact := K_E_isExact hfree
  -- Parts 1 and 2 of K are both {c}
  have hcodeg_ux : codeg H {u, x} = 2 := by
    have : x ∈ lowSpokes H u (triBase H q) := by rw [hlow_eq]; simp
    exact (Finset.mem_filter.1 this).2
  have hcodeg_ub : codeg H {u, b} = 2 := by
    have : b ∈ lowSpokes H u (triBase H q) := by rw [hlow_eq]; simp
    exact (Finset.mem_filter.1 this).2
  have hpart1 : K.parts 1 = {c} := by
    have hc_mem : c ∈ K.parts 1 := by
      rw [mem_K_E_parts, hFe]
      refine ⟨by simp [huc.symm, hbc.symm, hxc.symm], ?_⟩
      rw [oppPair_eq_pair e (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
        (by decide : (0 : Fin 3) ≠ 2), he0, he2]
      have htriH := triRoot_mem_H htri hu_q (by rw [hT_eq]; simp : x ∈ triBase H q)
        (by rw [hT_eq]; simp : c ∈ triBase H q) hxc
      rwa [triple_rot_left]
    have hcard1 : (K.parts 1).card = 1 := by
      have h := card_K_E_parts_add_one hE_e 1
      rw [oppPair_eq_pair e (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
        (by decide : (0 : Fin 3) ≠ 2), he0, he2, hcodeg_ux] at h
      change (K.parts 1).card + 1 = 2 at h
      omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hcard1
    rw [hw, Finset.mem_singleton] at hc_mem
    rw [hw, hc_mem]
  have hpart2 : K.parts 2 = {c} := by
    have hc_mem : c ∈ K.parts 2 := by
      rw [mem_K_E_parts, hFe]
      refine ⟨by simp [huc.symm, hbc.symm, hxc.symm], ?_⟩
      rw [oppPair_eq_pair e (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)
        (by decide : (0 : Fin 3) ≠ 1), he0, he1]
      have htriH := triRoot_mem_H htri hu_q (by rw [hT_eq]; simp : b ∈ triBase H q)
        (by rw [hT_eq]; simp : c ∈ triBase H q) hbc
      rwa [triple_rot_left]
    have hcard2 : (K.parts 2).card = 1 := by
      have h := card_K_E_parts_add_one hE_e 2
      rw [oppPair_eq_pair e (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)
        (by decide : (0 : Fin 3) ≠ 1), he0, he1, hcodeg_ub] at h
      change (K.parts 2).card + 1 = 2 at h
      omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hcard2
    rw [hw, Finset.mem_singleton] at hc_mem
    rw [hw, hc_mem]
  -- z is a switch in part 0 with target c
  have hz_part0 : z ∈ K.parts 0 := by
    rw [mem_K_E_parts, hFe]
    refine ⟨by simp [hz_mem.1, hzb, hzx], ?_⟩
    rw [oppPair_eq_pair e (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2), he1, he2]
    exact triRoot_mem_H htri hz_mem.2 (by rw [hT_eq]; simp) (by rw [hT_eq]; simp) hbx
  have hz_target : K.isSwitchTarget 0 z c := by
    rw [isSwitchTarget_iff_triRoot hfree hE_e hz_part0, he0, ← hq_eq]
    refine ⟨htri, ?_⟩
    rw [oppPair_eq_pair e (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2), he1, he2, hT_eq]
    exact triple_rot_right
  -- No other r ∈ K.parts 0 is adjacent to both (1, c) and (2, c)
  have hunique_sw0 : ∀ r ∈ K.parts 0, r ≠ z → ¬ (K.adj (0, r) (1, c) ∧ K.adj (0, r) (2, c)) := by
    intro r hr hrz ⟨ha1, ha2⟩
    have hrt : K.isSwitchTarget 0 r c := by
      refine ⟨hr, fun m hm => ?_⟩
      fin_cases m
      · exact absurd rfl hm
      · exact ha1
      · exact ha2
    have htr := (isSwitchTarget_iff_triRoot hfree hE_e hr).1 hrt
    have hbase_r : triBase H {u, r} = triBase H q := by
      rw [← he0, htr.2, oppPair_eq_pair e (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
        (by decide : (1 : Fin 3) ≠ 2), he1, he2, hT_eq]
      exact triple_rot_left
    -- E0 is a wing of {u, r} as well!
    have hE0_wing : isWing H E0 q := (Finset.mem_filter.1 (Finset.mem_filter.1 hq_E0).1).2
    obtain ⟨_, _, a0, ha0q, p0, hp0CN, hE0eq⟩ := hE0_wing
    have ha0u : a0 = u := by
      have h2 : E0 ∩ q = {a0} := by
        ext w; simp only [Finset.mem_inter, hE0eq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hwp, hwq⟩
          · rfl
          · exact absurd hwq (Finset.disjoint_left.1 (mem_CN.1 hp0CN).2.1 hwp)
        · rintro rfl; exact ⟨Or.inl rfl, ha0q⟩
      rw [h2, Finset.mem_singleton] at hu_E0
      exact hu_E0.symm
    subst a0
    rw [hCNq, Finset.mem_powersetCard] at hp0CN
    have hspec_r := mem_triRootsOf_of_wing (he0 ▸ htr.1) (by simp : u ∈ ({u, r} : Finset V))
      (hbase_r.symm ▸ hp0CN.1) hp0CN.2
    rw [← hE0eq] at hspec_r
    obtain ⟨_, q1, hq1_eq, _⟩ := deficient_edge_structure hsec3 hH hfree hE0 hdef0
    have h1 : q = q1 := by rw [hq1_eq, Finset.mem_singleton] at hq_E0; exact hq_E0
    have h2 : ({u, r} : Finset V) = q1 := by
      have hm := hspec_r.2.1; rw [hq1_eq, Finset.mem_singleton] at hm; exact hm
    have hqr : ({u, r} : Finset V) = {u, z} := by rw [← hq_eq, h1, h2]
    have hrmem : r ∈ ({u, z} : Finset V) := hqr ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrmem
    rcases hrmem with rfl | rfl
    · exact (mem_K_E_parts.1 hr).1 (he0 ▸ mem_edgeOf e 0)
    · exact hrz rfl
  -- (1, c) and (2, c) are nonadjacent
  have h12_nonadj : ¬ K.adj (1, c) (2, c) := fun h => hEx.adj_label_ne _ _ h rfl
  -- Hence K has unique switch (0, z), so triRootsOf H F = {q}
  have hsw0 : K.switches 0 = {z} := by
    ext r
    simp only [TriGraph.mem_switches, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hsw⟩
      by_contra hrz
      obtain ⟨y, hty⟩ := (TriGraph.isSwitch_iff_exists_target hEx 0 r).1 hsw
      have hy1 : y ∈ K.parts 1 := (K.adj_mem _ _ (hty.2 1 (by decide))).2
      rw [hpart1, Finset.mem_singleton] at hy1
      subst hy1
      exact hunique_sw0 r hr hrz ⟨hty.2 1 (by decide), hty.2 2 (by decide)⟩
    · intro hr; rw [hr]
      exact ⟨hz_part0, (TriGraph.isSwitch_iff_exists_target hEx 0 z).2 ⟨c, hz_target⟩⟩
  have hsw1 : K.switches 1 = ∅ := by
    ext r
    simp only [TriGraph.mem_switches, Finset.notMem_empty, iff_false, not_and]
    intro hr hsw
    rw [hpart1, Finset.mem_singleton] at hr; subst r
    obtain ⟨y, hty⟩ := (TriGraph.isSwitch_iff_exists_target hEx 1 c).1 hsw
    have hy2 : y ∈ K.parts 2 := (K.adj_mem _ _ (hty.2 2 (by decide))).2
    rw [hpart2, Finset.mem_singleton] at hy2; subst y
    exact h12_nonadj (hty.2 2 (by decide))
  have hsw2 : K.switches 2 = ∅ := by
    ext r
    simp only [TriGraph.mem_switches, Finset.notMem_empty, iff_false, not_and]
    intro hr hsw
    rw [hpart2, Finset.mem_singleton] at hr; subst r
    obtain ⟨y, hty⟩ := (TriGraph.isSwitch_iff_exists_target hEx 2 c).1 hsw
    have hy1 : y ∈ K.parts 1 := (K.adj_mem _ _ (hty.2 1 (by decide))).2
    rw [hpart1, Finset.mem_singleton] at hy1; subst y
    exact h12_nonadj (K.adj_symm _ _ (hty.2 1 (by decide)))
  have htri_F : triRootsOf H F = {q} := by
    rw [← hFe_eq]
    ext q'
    rw [mem_triRootsOf_iff_switch hfree hE_e, Finset.mem_singleton]
    constructor
    · rintro ⟨m, r, hr, rfl⟩
      change r ∈ K.switches m at hr
      rcases fin3_trichotomy 0 1 2 (by decide) (by decide) (by decide) m with rfl | rfl | rfl
      · rw [hsw0, Finset.mem_singleton] at hr; subst r; rw [he0, hq_eq]
      · rw [hsw1] at hr; exact absurd hr (Finset.notMem_empty _)
      · rw [hsw2] at hr; exact absurd hr (Finset.notMem_empty _)
    · rintro rfl
      exact ⟨0, z, by change z ∈ K.switches 0; rw [hsw0]; exact Finset.mem_singleton_self z, by rw [he0, hq_eq]⟩
  -- Every E ∈ recvSet H F is in {{u, b, c}, {u, x, c}}, so (recvSet H F).card ≤ 2
  have hrecv_sub : recvSet H F ⊆ {{u, b, c}, {u, x, c}} := by
    intro E hE_recv
    rw [recvSet, Finset.mem_filter] at hE_recv
    have hE := hE_recv.1
    have hne_EF : F ≠ E := assignsTo_ne hsec3 hH hfree hE_recv.2
    have hq'_in : ∀ q' u', q' ∈ triRootsOf H E → u' ∈ E ∩ q' →
        (∃ S ⊆ triBase H q', S.card = 2 ∧ F = insert u' S) → q' = q ∧ u' = u := by
      intro q' u' hq' hu' ⟨S, hSsub, hS2, hF'⟩
      have htri' := (Finset.mem_filter.1 hq').2
      have hspec' := mem_triRootsOf_of_wing htri' (Finset.mem_inter.1 hu').2 hSsub hS2
      rw [← hF'] at hspec'
      have hq'F := hspec'.2.1
      rw [htri_F, Finset.mem_singleton] at hq'F
      subst q'
      have hu'F : u' ∈ F ∩ q := by rw [hspec'.2.2]; exact Finset.mem_singleton_self u'
      have hFq : F ∩ q = {u} := hF_spec.2.2
      rw [hFq, Finset.mem_singleton] at hu'F
      exact ⟨rfl, hu'F⟩
    have hq_E : q ∈ triRootsOf H E ∧ u ∈ E ∩ q := by
      rcases hE_recv.2 with ⟨_, _, q', hq', u', hu', hc2', hF'⟩ | ⟨_, _, q', hq', u', hu', hc1', hF'⟩
      · obtain ⟨rfl, rfl⟩ := hq'_in q' u' hq' hu' ⟨_, Finset.filter_subset _ _, hc2', hF'⟩
        exact ⟨hq', hu'⟩
      · have htri' := (Finset.mem_filter.1 hq').2
        have hh2' : (highSpokes H u' (triBase H q')).card = 2 := by
          have := card_lowSpokes_add_highSpokes htri' (Finset.mem_inter.1 hu').2; omega
        obtain ⟨rfl, rfl⟩ := hq'_in q' u' hq' hu' ⟨_, Finset.filter_subset _ _, hh2', hF'⟩
        omega
    have hEw : isWing H E q := (Finset.mem_filter.1 (Finset.mem_filter.1 hq_E.1).1).2
    obtain ⟨_, _, a0, ha0q, p0, hp0CN, hEeq⟩ := hEw
    have ha0u : a0 = u := by
      have h2 : E ∩ q = {a0} := by
        ext w; simp only [Finset.mem_inter, hEeq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hwp, hwq⟩
          · rfl
          · exact absurd hwq (Finset.disjoint_left.1 (mem_CN.1 hp0CN).2.1 hwp)
        · rintro rfl; exact ⟨Or.inl rfl, ha0q⟩
      have hu2 := hq_E.2
      rw [h2, Finset.mem_singleton] at hu2
      exact hu2.symm
    subst a0
    rw [hCNq, Finset.mem_powersetCard, hT_eq] at hp0CN
    obtain ⟨v1, v2, hv12, rfl⟩ := Finset.card_eq_two.1 hp0CN.2
    have hv1 : v1 ∈ ({b, x, c} : Finset V) := hp0CN.1 (by simp)
    have hv2 : v2 ∈ ({b, x, c} : Finset V) := hp0CN.1 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2 ⊢
    rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with rfl | rfl | rfl
    · exact absurd rfl hv12
    · exfalso; apply hne_EF; rw [hEeq]; simp [F, hlow_eq]
    · left; rw [hEeq]
    · exfalso; apply hne_EF; rw [hEeq]; simp only [F, hlow_eq]; exact triple_comm_23
    · exact absurd rfl hv12
    · right; rw [hEeq]
    · left; rw [hEeq]; exact triple_comm_23
    · right; rw [hEeq]; exact triple_comm_23
    · exact absurd rfl hv12
  have hrecv_card : (recvSet H F).card ≤ 2 :=
    le_trans (Finset.card_le_card hrecv_sub) (Finset.card_le_two)
  -- Now prove 13/6 ≤ K.Phi = charge H F
  have hPhi_ge : (13 / 6 : ℚ) ≤ K.Phi := by
    set R := (K.parts 0).erase z
    set S0 := R.filter fun r => ¬ K.adj (0, r) (1, c) ∧ ¬ K.adj (0, r) (2, c)
    set S1 := R.filter fun r => K.adj (0, r) (1, c)
    set S2 := R.filter fun r => K.adj (0, r) (2, c)
    have hdisj01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro r h0 h1
      exact (Finset.mem_filter.1 h0).2.1 (Finset.mem_filter.1 h1).2
    have hdisj02 : Disjoint S0 S2 := by
      rw [Finset.disjoint_left]; intro r h0 h2
      exact (Finset.mem_filter.1 h0).2.2 (Finset.mem_filter.1 h2).2
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro r h1 h2
      have hr := Finset.mem_erase.1 (Finset.mem_filter.1 h1).1
      exact hunique_sw0 r hr.2 hr.1 ⟨(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2⟩
    have hR_eq : R = S0 ∪ S1 ∪ S2 := by
      ext r
      simp only [Finset.mem_union, S0, S1, S2, Finset.mem_filter]
      by_cases h1 : K.adj (0, r) (1, c) <;> by_cases h2 : K.adj (0, r) (2, c) <;> simp [h1, h2]
    have hz_notR : z ∉ R := Finset.notMem_erase z (K.parts 0)
    have hp0_eq : K.parts 0 = insert z R := (Finset.insert_erase hz_part0).symm
    have hp0_card : (K.parts 0).card = S0.card + S1.card + S2.card + 1 := by
      rw [hp0_eq, Finset.card_insert_of_notMem hz_notR, hR_eq,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdisj02, hdisj12⟩),
        Finset.card_union_of_disjoint hdisj01]
    have hdeg_z : K.deg (0, z) = 2 :=
      TriGraph.switch_deg_eq_two hEx ((TriGraph.isSwitch_iff_exists_target hEx 0 z).2 ⟨c, hz_target⟩)
    have hnbrs_sub : ∀ r ∈ R, K.nbrs (0, r) ⊆ {(1, c), (2, c)} := by
      intro r _ w hw
      have hadj := (TriGraph.mem_nbrs K _ _).1 hw
      rcases w with ⟨m, y⟩
      have hw1 : m ≠ 0 := (K.adj_part_ne _ _ hadj).symm
      have hw2 : y ∈ K.parts m := (K.adj_mem _ _ hadj).2
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases fin3_trichotomy 0 1 2 (by decide) (by decide) (by decide) m with rfl | rfl | rfl
      · exact absurd rfl hw1
      · rw [hpart1, Finset.mem_singleton] at hw2; exact Or.inl ⟨rfl, hw2⟩
      · rw [hpart2, Finset.mem_singleton] at hw2; exact Or.inr ⟨rfl, hw2⟩
    have hdeg_S0 : ∀ r ∈ S0, K.deg (0, r) = 0 := by
      intro r hr
      unfold TriGraph.deg
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hsub := hnbrs_sub r (Finset.mem_filter.1 hr).1 hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with rfl | rfl
      · exact (Finset.mem_filter.1 hr).2.1 ((TriGraph.mem_nbrs K _ _).1 hw)
      · exact (Finset.mem_filter.1 hr).2.2 ((TriGraph.mem_nbrs K _ _).1 hw)
    have hdeg_S1 : ∀ r ∈ S1, K.deg (0, r) = 1 := by
      intro r hr
      have hr' := Finset.mem_erase.1 (Finset.mem_filter.1 hr).1
      have ha1 : K.adj (0, r) (1, c) := (Finset.mem_filter.1 hr).2
      have hna2 : ¬ K.adj (0, r) (2, c) := fun ha2 => hunique_sw0 r hr'.2 hr'.1 ⟨ha1, ha2⟩
      have hnbr : K.nbrs (0, r) = {(1, c)} := by
        ext w
        simp only [Finset.mem_singleton]
        constructor
        · intro hw
          have hsub := hnbrs_sub r (Finset.mem_filter.1 hr).1 hw
          rw [Finset.mem_insert, Finset.mem_singleton] at hsub
          rcases hsub with rfl | rfl
          · rfl
          · exact absurd ((TriGraph.mem_nbrs K _ _).1 hw) hna2
        · rintro rfl; exact (TriGraph.mem_nbrs K _ _).2 ha1
      unfold TriGraph.deg; rw [hnbr, Finset.card_singleton]
    have hdeg_S2 : ∀ r ∈ S2, K.deg (0, r) = 1 := by
      intro r hr
      have hr' := Finset.mem_erase.1 (Finset.mem_filter.1 hr).1
      have ha2 : K.adj (0, r) (2, c) := (Finset.mem_filter.1 hr).2
      have hna1 : ¬ K.adj (0, r) (1, c) := fun ha1 => hunique_sw0 r hr'.2 hr'.1 ⟨ha1, ha2⟩
      have hnbr : K.nbrs (0, r) = {(2, c)} := by
        ext w
        simp only [Finset.mem_singleton]
        constructor
        · intro hw
          have hsub := hnbrs_sub r (Finset.mem_filter.1 hr).1 hw
          rw [Finset.mem_insert, Finset.mem_singleton] at hsub
          rcases hsub with rfl | rfl
          · exact absurd ((TriGraph.mem_nbrs K _ _).1 hw) hna1
          · rfl
        · rintro rfl; exact (TriGraph.mem_nbrs K _ _).2 ha2
      unfold TriGraph.deg; rw [hnbr, Finset.card_singleton]
    have hdeg_1c : K.deg (1, c) = S1.card + 1 := by
      unfold TriGraph.deg
      have heq : K.nbrs (1, c) = (insert z S1).image (0, ·) := by
        ext ⟨m, r⟩
        simp only [TriGraph.mem_nbrs, Finset.mem_image, Finset.mem_insert, S1, R,
          Finset.mem_filter, Finset.mem_erase, Prod.mk.injEq]
        constructor
        · intro hadj
          have hm1 : m ≠ 1 := (K.adj_part_ne _ _ hadj).symm
          have hr : r ∈ K.parts m := (K.adj_mem _ _ hadj).2
          rcases fin3_trichotomy 0 1 2 (by decide) (by decide) (by decide) m with rfl | rfl | rfl
          · refine ⟨r, ?_, rfl, rfl⟩
            by_cases hrz : r = z
            · exact Or.inl hrz
            · exact Or.inr ⟨⟨hrz, hr⟩, K.adj_symm _ _ hadj⟩
          · exact absurd rfl hm1
          · rw [hpart2, Finset.mem_singleton] at hr; subst r
            exact absurd hadj h12_nonadj
        · rintro ⟨r', rfl | ⟨⟨_, _⟩, ha⟩, rfl, rfl⟩
          · exact K.adj_symm _ _ (hz_target.2 1 (by decide))
          · exact K.adj_symm _ _ ha
      rw [heq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
        Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.1 (Finset.mem_filter.1 h).1).1 rfl)]
    have hdeg_2c : K.deg (2, c) = S2.card + 1 := by
      unfold TriGraph.deg
      have heq : K.nbrs (2, c) = (insert z S2).image (0, ·) := by
        ext ⟨m, r⟩
        simp only [TriGraph.mem_nbrs, Finset.mem_image, Finset.mem_insert, S2, R,
          Finset.mem_filter, Finset.mem_erase, Prod.mk.injEq]
        constructor
        · intro hadj
          have hm2 : m ≠ 2 := (K.adj_part_ne _ _ hadj).symm
          have hr : r ∈ K.parts m := (K.adj_mem _ _ hadj).2
          rcases fin3_trichotomy 0 1 2 (by decide) (by decide) (by decide) m with rfl | rfl | rfl
          · refine ⟨r, ?_, rfl, rfl⟩
            by_cases hrz : r = z
            · exact Or.inl hrz
            · exact Or.inr ⟨⟨hrz, hr⟩, K.adj_symm _ _ hadj⟩
          · rw [hpart1, Finset.mem_singleton] at hr; subst r
            exact absurd (K.adj_symm _ _ hadj) h12_nonadj
          · exact absurd rfl hm2
        · rintro ⟨r', rfl | ⟨⟨_, _⟩, ha⟩, rfl, rfl⟩
          · exact K.adj_symm _ _ (hz_target.2 2 (by decide))
          · exact K.adj_symm _ _ ha
      rw [heq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
        Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.1 (Finset.mem_filter.1 h).1).1 rfl)]
    have hPhi_eq : K.Phi =
        1 / (((S0.card + S1.card + S2.card + 1 : ℕ) : ℚ) + 1) + 1 / 2 + 1 / 2 +
        (1 / 2 : ℚ) * (1 / 3 + (S0.card : ℚ) + (S1.card : ℚ) / 2 + (S2.card : ℚ) / 2 +
          1 / ((S1.card : ℚ) + 2) + 1 / ((S2.card : ℚ) + 2)) := by
      unfold TriGraph.Phi
      rw [Fin.sum_univ_three, TriGraph.sum_verts_eq_sum_parts, Fin.sum_univ_three]
      rw [hp0_card, hpart1, hpart2, Finset.card_singleton]
      rw [hp0_eq, Finset.sum_insert hz_notR, hR_eq,
        Finset.sum_union (Finset.disjoint_union_left.2 ⟨hdisj02, hdisj12⟩),
        Finset.sum_union hdisj01]
      rw [Finset.sum_singleton, Finset.sum_singleton, hdeg_z, hdeg_1c, hdeg_2c]
      have hsum0 : ∑ r ∈ S0, (1 : ℚ) / (K.deg (0, r) + 1) = (S0.card : ℚ) := by
        calc ∑ r ∈ S0, (1 : ℚ) / (K.deg (0, r) + 1)
            = ∑ _r ∈ S0, (1 : ℚ) := Finset.sum_congr rfl fun r hr => by rw [hdeg_S0 r hr]; norm_num
          _ = (S0.card : ℚ) := by simp
      have hsum1 : ∑ r ∈ S1, (1 : ℚ) / (K.deg (0, r) + 1) = (S1.card : ℚ) / 2 := by
        calc ∑ r ∈ S1, (1 : ℚ) / (K.deg (0, r) + 1)
            = ∑ _r ∈ S1, (1 / 2 : ℚ) := Finset.sum_congr rfl fun r hr => by rw [hdeg_S1 r hr]; norm_num
          _ = (S1.card : ℚ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hsum2 : ∑ r ∈ S2, (1 : ℚ) / (K.deg (0, r) + 1) = (S2.card : ℚ) / 2 := by
        calc ∑ r ∈ S2, (1 : ℚ) / (K.deg (0, r) + 1)
            = ∑ _r ∈ S2, (1 / 2 : ℚ) := Finset.sum_congr rfl fun r hr => by rw [hdeg_S2 r hr]; norm_num
          _ = (S2.card : ℚ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsum0, hsum1, hsum2]
      push_cast
      ring_nf
    rw [hPhi_eq]
    exact typeA_Phi_ge S0.card S1.card S2.card
  -- Combine with deficit < 1/12 per edge in recvSet H F
  have hsum_le : ∑ E ∈ recvSet H F, (2 - charge H E) ≤ ((recvSet H F).card : ℚ) * (1 / 12) := by
    calc ∑ E ∈ recvSet H F, (2 - charge H E)
        ≤ ∑ _E ∈ recvSet H F, (1 / 12 : ℚ) := by
          refine Finset.sum_le_sum fun E hE => ?_
          rw [recvSet, Finset.mem_filter] at hE
          have hdef : charge H E < 2 := by rcases hE.2 with h | h <;> exact h.2.1
          have h23 := (deficient_edge_structure hsec3 hH hfree hE.1 hdef).1
          linarith
      _ = ((recvSet H F).card : ℚ) * (1 / 12) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcardQ : ((recvSet H F).card : ℚ) ≤ 2 := by exact_mod_cast hrecv_card
  have hchargeF : charge H F = K.Phi := by rw [← hFe_eq, charge_eq_Phi hfree hE_e]
  linarith

/- Type B Receiver Payment -/

private lemma typeB_req_structure (hsec3 : Sec3Hypotheses V)
    {H : Finset (Finset V)} (hH : H.IsUniform 3) (hfree : ¬ H.HasRepeatedDisjointUnion)
    {e : Fin 3 ↪ V} (hG : edgeOf e ∈ H)
    {E : Finset V} (hB : AssignsTypeB H E (edgeOf e)) :
    let K := K_E H e
    ∃ i m : Fin 3, ∃ r u : V,
      i ≠ m ∧
      r ∈ K.switches i ∧
      {e i, r} ∈ triRootsOf H E ∧
      K.isSwitchTarget i r u ∧
      u ∈ K.ordClass m i ∧
      u ∈ K.ordClass (otherIdx i m) i ∧
      E = {e i, e (otherIdx i m), u} ∧
      2 ≤ (K.parts m).card ∧
      2 ≤ (K.parts (otherIdx i m)).card ∧
      6 ≤ K.deg (m, u) ∧
      K.deg (m, u) ≤ (K.parts i).card ∧
      2 - charge H E < 1 / 12 - 1 / (2 * ((K.deg (m, u) : ℚ) + 1)) := by
  intro K
  obtain ⟨hE, hdefE, q, hq_E, u_apex, hu_E, hlow1, hG_eq⟩ := hB
  have htri : isTriRoot H q := (Finset.mem_filter.1 hq_E).2
  obtain ⟨hT3, hCNq, hdisj_Tq⟩ := triBase_spec htri
  have hu_q : u_apex ∈ q := (Finset.mem_inter.1 hu_E).2
  have hsum3 := card_lowSpokes_add_highSpokes htri hu_q
  have hhigh2 : (highSpokes H u_apex (triBase H q)).card = 2 := by omega
  have hG_spec := mem_triRootsOf_of_wing htri hu_q
    (show highSpokes H u_apex (triBase H q) ⊆ triBase H q from Finset.filter_subset _ _) hhigh2
  rw [← hG_eq] at hG_spec
  have hu_G : u_apex ∈ edgeOf e := hG_eq ▸ Finset.mem_insert_self u_apex _
  obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.1 hu_G
  subst hi_eq
  -- Extract r from q = {e i, r} and u from lowSpokes = {u}
  have hq_erase : (q.erase (e i)).card = 1 := by rw [Finset.card_erase_of_mem hu_q, htri.1]
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.1 hq_erase
  have hr_mem : r ∈ q.erase (e i) := by rw [hr_eq]; exact Finset.mem_singleton_self r
  rw [Finset.mem_erase] at hr_mem
  have hq_pair : q = {e i, r} := by rw [← Finset.insert_erase hu_q, hr_eq]
  obtain ⟨u, hu_low_eq⟩ := Finset.card_eq_one.1 hlow1
  have hu_low : u ∈ lowSpokes H (e i) (triBase H q) := by
    rw [hu_low_eq]; exact Finset.mem_singleton_self u
  have hcodeg_u : codeg H {e i, u} = 2 := (Finset.mem_filter.1 hu_low).2
  have hu_T : u ∈ triBase H q := (Finset.mem_filter.1 hu_low).1
  -- highSpokes = oppPair e i
  have hhigh_eq : highSpokes H (e i) (triBase H q) = oppPair e i := by
    have h1 : e i ∉ highSpokes H (e i) (triBase H q) := fun h =>
      Finset.disjoint_left.1 hdisj_Tq (Finset.mem_filter.1 h).1 hu_q
    rw [oppPair, hG_eq, Finset.erase_insert h1]
  have hbase_eq : triBase H q = insert u (oppPair e i) := by
    have hunion := (lowSpokes_union_highSpokes htri hu_q).1
    rw [hu_low_eq, hhigh_eq] at hunion
    rw [← hunion]; simp
  -- q ∈ triRootsOf H (edgeOf e), so (i, r) is a switch of K with target u
  have hq_G : {e i, r} ∈ triRootsOf H (edgeOf e) := hq_pair ▸ hG_spec.2.1
  obtain ⟨i', r', hr'_sw, hq_eq'⟩ := (mem_triRootsOf_iff_switch hfree hG).1 hq_G
  have hr'_part : r' ∈ K.parts i' := (Finset.mem_filter.1 hr'_sw).1
  have hi_eq' : i' = i := by
    have hm : e i' ∈ ({e i, r} : Finset V) := hq_eq' ▸ (by simp)
    rcases Finset.mem_insert.1 hm with h | h
    · exact e.injective h
    · rw [Finset.mem_singleton] at h
      exfalso
      have hr_in_G : r ∈ edgeOf e := h ▸ mem_edgeOf e i'
      rw [hG_eq, Finset.mem_insert] at hr_in_G
      rcases hr_in_G with hr_ei | hr_hi
      · exact hr_mem.1 hr_ei
      · exact Finset.disjoint_left.1 hdisj_Tq (Finset.mem_filter.1 hr_hi).1 hr_mem.2
  subst i'
  have hr_eq' : r' = r := by
    have hm : r' ∈ ({e i, r} : Finset V) := hq_eq' ▸ (by simp)
    rcases Finset.mem_insert.1 hm with h | h
    · exact absurd (h ▸ mem_edgeOf e i) (mem_K_E_parts.1 hr'_part).1
    · exact Finset.mem_singleton.1 h
  subst r'
  have htarget : K.isSwitchTarget i r u :=
    (isSwitchTarget_iff_triRoot hfree hG hr'_part).2 ⟨hq_pair ▸ htri, hq_pair ▸ hbase_eq⟩
  -- Both other parts have size ≥ 2, and u ∈ ordClass l i for every l ≠ i
  have hpart_ge2 : ∀ l : Fin 3, l ≠ i → 2 ≤ (K.parts l).card := by
    intro l hli
    set p := otherIdx i l
    have hip : i ≠ p := (otherIdx_ne_left hli.symm).symm
    have hlp : l ≠ p := (otherIdx_ne_right hli.symm).symm
    have hep_hi : e p ∈ highSpokes H (e i) (triBase H q) := by
      rw [hhigh_eq, oppPair_eq_pair e hli.symm hip hlp]; simp
    have hcodeg_p : 3 ≤ codeg H {e i, e p} := (Finset.mem_filter.1 hep_hi).2
    have hc := card_K_E_parts_add_one hG l
    rw [oppPair_eq_pair e hli hlp hip] at hc
    change (K.parts l).card + 1 = codeg H {e i, e p} at hc
    omega
  have hu_ord : ∀ l : Fin 3, l ≠ i → u ∈ K.ordClass l i := by
    intro l hli
    have hadj : K.adj (i, r) (l, u) := htarget.2 l hli
    have hu_part : u ∈ K.parts l := (K.adj_mem _ _ hadj).2
    refine Finset.mem_filter.2 ⟨hu_part, hli, hu_part,
      ⟨(i, r), (TriGraph.mem_nbrs K _ _).2 (K.adj_symm _ _ hadj)⟩, ?_⟩
    intro ⟨w1, w2⟩ hw
    have hwa := (TriGraph.mem_nbrs K _ _).1 hw
    have hw1_ne : w1 ≠ l := (K.adj_part_ne _ _ hwa).symm
    by_contra hw1_i
    have hother : otherIdx l w1 = i := otherIdx_eq_of_ne hw1_ne.symm hli hw1_i
    have htriH : ({e i, u, w2} : Finset V) ∈ H := by
      have := hwa.2.2.2.2; rwa [hother] at this
    have hw2_notG : w2 ∉ edgeOf e := (mem_K_E_parts.1 hwa.2.2.1).1
    have hsub : insert w2 (oppPair e i) ⊆ linkNbrs H {e i, u} := by
      intro v hv
      rw [mem_linkNbrs]
      rcases Finset.mem_insert.1 hv with rfl | hv_opp
      · refine ⟨?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hw2_notG (h ▸ mem_edgeOf e i), hwa.2.2.2.1.symm⟩
        · rwa [triple_rot_left]
      · have hv_hi : v ∈ highSpokes H (e i) (triBase H q) := hhigh_eq.symm ▸ hv_opp
        have hv_T : v ∈ triBase H q := (Finset.mem_filter.1 hv_hi).1
        have hv_ne_u : v ≠ u := fun h =>
          Finset.disjoint_left.1 (lowSpokes_union_highSpokes htri hu_q).2
            (h ▸ hu_low) hv_hi
        refine ⟨?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => Finset.disjoint_left.1 hdisj_Tq hv_T (h ▸ hu_q), hv_ne_u⟩
        · have := triRoot_mem_H htri hu_q hu_T hv_T hv_ne_u.symm
          rwa [triple_rot_left]
    have hcard_ge3 : 3 ≤ codeg H {e i, u} := by
      unfold codeg
      have hw2_notOpp : w2 ∉ oppPair e i := fun h => hw2_notG (Finset.mem_of_mem_erase h)
      calc 3 = (insert w2 (oppPair e i)).card := by
            rw [Finset.card_insert_of_notMem hw2_notOpp, card_oppPair]
        _ ≤ (linkNbrs H {e i, u}).card := Finset.card_le_card hsub
    omega
  -- E is a wing of q at apex e i distinct from edgeOf e, so E = {e i, e p, u} for some p ≠ i
  have hE_ne_G : edgeOf e ≠ E := assignsTo_ne hsec3 hH hfree (Or.inr ⟨hE, hdefE, q, hq_E, e i, hu_E, hlow1, hG_eq⟩)
  have hEw : isWing H E q := (Finset.mem_filter.1 (Finset.mem_filter.1 hq_E).1).2
  obtain ⟨_, _, a0, ha0q, p0, hp0CN, hEeq⟩ := hEw
  have ha0_eq : a0 = e i := by
    have h2 : E ∩ q = {a0} := by
      ext w; simp only [Finset.mem_inter, hEeq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hwp, hwq⟩
        · rfl
        · exact absurd hwq (Finset.disjoint_left.1 (mem_CN.1 hp0CN).2.1 hwp)
      · rintro rfl; exact ⟨Or.inl rfl, ha0q⟩
    have hu2 := hu_E
    rw [h2, Finset.mem_singleton] at hu2
    exact hu2.symm
  subst a0
  rw [hCNq, Finset.mem_powersetCard, hbase_eq] at hp0CN
  have hu_in_p0 : u ∈ p0 := by
    by_contra hun
    have hsub_opp : p0 ⊆ oppPair e i := by
      intro w hw
      have := hp0CN.1 hw
      rcases Finset.mem_insert.1 this with rfl | h
      · exact absurd hw hun
      · exact h
    have hp0_eq : p0 = oppPair e i :=
      Finset.eq_of_subset_of_card_le hsub_opp (by rw [card_oppPair, hp0CN.2])
    apply hE_ne_G
    rw [hEeq, hp0_eq, insert_oppPair]
  have hp0_erase : (p0.erase u).card = 1 := by rw [Finset.card_erase_of_mem hu_in_p0, hp0CN.2]
  obtain ⟨ep, hep_eq⟩ := Finset.card_eq_one.1 hp0_erase
  have hep_mem : ep ∈ p0.erase u := by rw [hep_eq]; exact Finset.mem_singleton_self ep
  rw [Finset.mem_erase] at hep_mem
  have hep_opp : ep ∈ oppPair e i := by
    have := hp0CN.1 hep_mem.2
    rcases Finset.mem_insert.1 this with h | h
    · exact absurd h hep_mem.1
    · exact h
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hep_opp)
  have hip : i ≠ p := fun h => Finset.notMem_erase (e i) (edgeOf e) (h ▸ hep_opp)
  set m := otherIdx i p
  have him : i ≠ m := (otherIdx_ne_left hip).symm
  have hpm : p ≠ m := (otherIdx_ne_right hip).symm
  have hoim : otherIdx i m = p := otherIdx_eq_of_ne him hip hpm.symm
  have hE_eq_triple : E = {e i, e p, u} := by
    rw [hEeq, ← Finset.insert_erase hu_in_p0, hep_eq]
    exact triple_comm_23
  -- Build enumeration e' of E = {e i, e p, u} to compare degrees via h_deficient!
  have heip : e i ≠ e p := fun h => hip (e.injective h)
  have heiu : e i ≠ u := fun h => Finset.disjoint_left.1 hdisj_Tq hu_T (h ▸ hu_q)
  have hepu : e p ≠ u := hep_mem.1
  obtain ⟨e', he'0, he'1, he'2, hEe'⟩ := mkEnum3 heip heiu hepu
  have hEe'_eq : edgeOf e' = E := hEe'.trans hE_eq_triple.symm
  have hEe'_H : edgeOf e' ∈ H := hEe'_eq.symm ▸ hE
  set KE := K_E H e'
  have hExE : KE.IsExact := K_E_isExact hfree
  -- Apply h_deficient to KE
  have hPhiE : charge H E = KE.Phi := by rw [← hEe'_eq, charge_eq_Phi hfree hEe'_H]
  obtain ⟨_, iE, jE, kE, hijE, hikE, hjkE, _, _, _, _, hswjE, hswkE, sE, vE,
    hswiE, htsvE, hpartskE, hvE_ord, hpjE2, _, hdegE6, hdefE_lt⟩ :=
    (hsec3.h_deficient hExE).2 (hPhiE ▸ hdefE)
  -- Identify iE = 0, sE = r, kE = 1, jE = 2, vE = e m!
  have hr_notE : r ∉ edgeOf e' := by
    rw [hEe']
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hr_mem.1, ?_, ?_⟩
    · intro h; exact Finset.disjoint_left.1 hdisj_Tq
        (Finset.mem_filter.1 (hhigh_eq.symm ▸ hep_opp)).1 (h ▸ hr_mem.2)
    · intro h; exact Finset.disjoint_left.1 hdisj_Tq hu_T (h ▸ hr_mem.2)
  have hr_KE0 : r ∈ KE.parts 0 := by
    rw [mem_K_E_parts]
    refine ⟨hr_notE, ?_⟩
    rw [oppPair_eq_pair e' (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2), he'1, he'2]
    exact triRoot_mem_H htri hr_mem.2 (Finset.mem_filter.1 (hhigh_eq.symm ▸ hep_opp)).1 hu_T hepu
  have hr_sw_KE : r ∈ KE.switches 0 := by
    refine Finset.mem_filter.2 ⟨hr_KE0, (isSwitch_iff_isTriRoot hfree hEe'_H hr_KE0).2 ?_⟩
    rw [he'0, ← hq_pair]; exact htri
  have hiE_eq : iE = 0 := by
    by_contra h0
    rcases fin3_trichotomy iE jE kE hjkE hijE hikE 0 with h | h | h
    · exact h0 h.symm
    · rw [h, hswjE] at hr_sw_KE; exact absurd hr_sw_KE (Finset.notMem_empty _)
    · rw [h, hswkE] at hr_sw_KE; exact absurd hr_sw_KE (Finset.notMem_empty _)
  subst hiE_eq
  have hsE_eq : sE = r := by
    rw [hswiE, Finset.mem_singleton] at hr_sw_KE; exact hr_sw_KE.symm
  subst sE
  have hKE_p1 : (KE.parts 1).card = 1 := by
    have hc := card_K_E_parts_add_one hEe'_H 1
    rw [oppPair_eq_pair e' (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
      (by decide : (0 : Fin 3) ≠ 2), he'0, he'2, hcodeg_u] at hc
    change (KE.parts 1).card + 1 = 2 at hc
    omega
  have hkE_eq : kE = 1 := by
    have h1 : kE ≠ 0 := hikE.symm
    have h2 : jE ≠ 1 := fun hj1 => by rw [hj1, hKE_p1] at hpjE2; omega
    have h3 : jE ≠ 0 := hijE.symm
    revert h1 h2 h3 hjkE; fin_cases jE <;> fin_cases kE <;> decide
  subst hkE_eq
  have hjE_eq : jE = 2 := by
    revert hijE hjkE; fin_cases jE <;> decide
  subst hjE_eq
  have hem_KE1 : e m ∈ KE.parts 1 := by
    rw [mem_K_E_parts, hEe']
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => him (e.injective h).symm, fun h => hpm (e.injective h).symm, ?_⟩
      intro h; exact (mem_K_E_parts.1 (K.adj_mem _ _ (htarget.2 m him.symm)).2).1 (h ▸ mem_edgeOf e m)
    · rw [oppPair_eq_pair e' (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
        (by decide : (0 : Fin 3) ≠ 2), he'0, he'2]
      have hem_opp : e m ∈ oppPair e i := by rw [oppPair_eq_pair e hip him hpm]; simp
      have hem_T : e m ∈ triBase H q := (Finset.mem_filter.1 (hhigh_eq.symm ▸ hem_opp)).1
      have hemu : e m ≠ u := fun h =>
        (mem_K_E_parts.1 (K.adj_mem _ _ (htarget.2 m him.symm)).2).1 (h ▸ mem_edgeOf e m)
      have := triRoot_mem_H htri hu_q hem_T hu_T hemu
      rwa [triple_comm_12]
  have hvE_eq : vE = e m := by
    rw [hpartskE, Finset.mem_singleton] at hem_KE1; exact hem_KE1.symm
  subst hvE_eq
  -- Prove KE.deg (2, e m) = K.deg (m, u)!
  have hdeg_eq : KE.deg (2, e m) = K.deg (m, u) := by
    have hu_ord_m := hu_ord m him.symm
    unfold TriGraph.deg
    refine Finset.card_bij (fun w _ => (i, w.2)) ?_ ?_ ?_
    · intro ⟨w1, t⟩ hw
      have hw1_eq : w1 = 0 := (Finset.mem_filter.1 hvE_ord).2.2.2.2 (w1, t) hw
      subst hw1_eq
      have hwa := (TriGraph.mem_nbrs KE _ _).1 hw
      have ht0 := mem_K_E_parts.1 (show t ∈ KE.parts 0 from hwa.2.2.1)
      have htri1 : ({e p, t, e m} : Finset V) ∈ H := by
        have := hwa.2.2.2.2
        rw [show otherIdx 2 0 = 1 by decide, he'1] at this
        rwa [triple_comm_23]
      have htri2 : ({e p, u, t} : Finset V) ∈ H := by
        have := ht0.2
        rw [oppPair_eq_pair e' (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
          (by decide : (1 : Fin 3) ≠ 2), he'1, he'2] at this
        rwa [triple_rot_right]
      have ht_ne_em : t ≠ e m := hwa.2.2.2.1.symm
      have ht_notG : t ∉ edgeOf e := by
        intro hmem
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hmem
        rcases fin3_trichotomy i p m hpm hip him l with rfl | rfl | rfl
        · exact ht0.1 (he'0 ▸ mem_edgeOf e' 0)
        · exact ht0.1 (he'1 ▸ mem_edgeOf e' 1)
        · exact ht_ne_em rfl
      have ht_part_i : t ∈ K.parts i := by
        rw [mem_K_E_parts]
        refine ⟨ht_notG, ?_⟩
        rw [oppPair_eq_pair e hip him hpm]
        rwa [triple_comm_12]
      have ht_ne_u : t ≠ u := fun h => ht0.1 (h ▸ he'2 ▸ mem_edgeOf e' 2)
      rw [TriGraph.mem_nbrs]
      refine ⟨him.symm, (K.adj_mem _ _ (htarget.2 m him.symm)).2, ht_part_i, ht_ne_u.symm, ?_⟩
      rw [otherIdx_comm, hoim]
      exact htri2
    · intro ⟨w1, t1⟩ hw1 ⟨w2, t2⟩ hw2 heq
      have h1 : w1 = 0 := (Finset.mem_filter.1 hvE_ord).2.2.2.2 (w1, t1) hw1
      have h2 : w2 = 0 := (Finset.mem_filter.1 hvE_ord).2.2.2.2 (w2, t2) hw2
      exact Prod.ext (h1.trans h2.symm) (Prod.mk.inj heq).2
    · intro ⟨w1, t⟩ hw
      have hw1_eq : w1 = i := (Finset.mem_filter.1 hu_ord_m).2.2.2.2 (w1, t) hw
      subst w1
      have hwa := (TriGraph.mem_nbrs K _ _).1 hw
      have hti := mem_K_E_parts.1 (show t ∈ K.parts i from hwa.2.2.1)
      have htri1 : ({e p, t, e m} : Finset V) ∈ H := by
        have := hti.2
        rw [oppPair_eq_pair e hip him hpm] at this
        rwa [triple_comm_12]
      have htri2 : ({e p, u, t} : Finset V) ∈ H := by
        have := hwa.2.2.2.2
        rw [otherIdx_comm, hoim] at this
        exact this
      have ht_notE' : t ∉ edgeOf e' := by
        rw [hEe']
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hti.1 (h ▸ mem_edgeOf e i), fun h => hti.1 (h ▸ mem_edgeOf e p),
          hwa.2.2.2.1.symm⟩
      have ht_KE0 : t ∈ KE.parts 0 := by
        rw [mem_K_E_parts]
        refine ⟨ht_notE', ?_⟩
        rw [oppPair_eq_pair e' (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
          (by decide : (1 : Fin 3) ≠ 2), he'1, he'2]
        rwa [triple_rot_left]
      have hem_KE2 : e m ∈ KE.parts 2 := (Finset.mem_filter.1 hvE_ord).1
      have ht_ne_em : t ≠ e m := fun h => hti.1 (h ▸ mem_edgeOf e m)
      refine ⟨(0, t), (TriGraph.mem_nbrs KE _ _).2 ?_, rfl⟩
      refine ⟨show (2 : Fin 3) ≠ 0 by decide, hem_KE2, ht_KE0, ht_ne_em.symm, ?_⟩
      rw [show otherIdx 2 0 = 1 by decide, he'1]
      rwa [triple_comm_23]
  -- Degree ≤ (K.parts i).card since all neighbors of (m, u) are in part i
  have hdeg_le_part : K.deg (m, u) ≤ (K.parts i).card := by
    unfold TriGraph.deg
    have hsub : K.nbrs (m, u) ⊆ (K.parts i).image (i, ·) := by
      intro w hw
      have hw1 : w.1 = i := (Finset.mem_filter.1 (hu_ord m him.symm)).2.2.2.2 w hw
      have hw2 : w.2 ∈ K.parts i := by
        have := (K.adj_mem _ _ ((TriGraph.mem_nbrs K _ _).1 hw)).2
        rwa [hw1] at this
      exact Finset.mem_image.2 ⟨w.2, hw2, Prod.ext hw1.symm rfl⟩
    calc (K.nbrs (m, u)).card ≤ ((K.parts i).image (i, ·)).card := Finset.card_le_card hsub
      _ ≤ (K.parts i).card := Finset.card_image_le
  rw [hdeg_eq] at hdegE6 hdefE_lt
  rw [← hPhiE] at hdefE_lt
  refine ⟨i, m, r, u, him, hr'_sw, hq_pair ▸ hq_E, htarget,
    hu_ord m him.symm, hu_ord (otherIdx i m) (otherIdx_ne_left him),
    hoim ▸ hE_eq_triple, hpart_ge2 m him.symm, hpart_ge2 (otherIdx i m) (otherIdx_ne_left him),
    hdegE6, hdeg_le_part, hdefE_lt⟩

set_option maxHeartbeats 800000 in
lemma lem_receiver_payment_typeB (hsec3 : Sec3Hypotheses V)
    {H : Finset (Finset V)} (hH : H.IsUniform 3) (hfree : ¬ H.HasRepeatedDisjointUnion)
    {G : Finset V} (hG : G ∈ H) (hne : (recvSet H G).Nonempty)
    (hallB : ∀ E ∈ recvSet H G, AssignsTypeB H E G) :
    ∑ E ∈ recvSet H G, (2 - charge H E) ≤ charge H G - 2 := by
  classical
  obtain ⟨e, rfl⟩ := exists_enum_of_card_three (hH G hG)
  set K := K_E H e
  have hEx : K.IsExact := K_E_isExact hfree
  have hreq := fun E hE => typeB_req_structure hsec3 hH hfree hG (hallB E hE)
  -- Step 2: Define the set of sources
  let sources : Finset (Fin 3 × V) :=
    K.verts.filter fun w => K.isSwitch w ∧ ∃ E ∈ recvSet H (edgeOf e), {e w.1, w.2} ∈ triRootsOf H E
  have mem_sources : ∀ {w : Fin 3 × V}, w ∈ sources ↔
      w ∈ K.verts ∧ K.isSwitch w ∧ ∃ E ∈ recvSet H (edgeOf e), {e w.1, w.2} ∈ triRootsOf H E := by
    intro w; simp only [sources, Finset.mem_filter]
  -- Helper: every source has a unique target label, both targets ordinary, part sizes ≥ 2 (≥ 6 for source part), and is the ONLY switch in its part!
  have hsrc_info : ∀ s ∈ sources,
      ∃ u : V, K.isSwitchTarget s.1 s.2 u ∧
        (∀ l : Fin 3, l ≠ s.1 → u ∈ K.ordClass l s.1 ∧ 2 ≤ (K.parts l).card) ∧
        6 ≤ (K.parts s.1).card ∧
        K.switches s.1 = {s.2} := by
    intro ⟨i, r⟩ hs
    have hs' := mem_sources.1 hs
    have hr_part : r ∈ K.parts i := (TriGraph.mem_verts K (i, r)).1 hs'.1
    obtain ⟨E, hE_recv, hq_E⟩ := hs'.2.2
    obtain ⟨i', m', r', u, him', hr'_sw, hq'_E, htsv', hu_m, hu_o, hEeq, hp_m, hp_o, hdeg6, hdeg_le, _⟩ :=
      hreq E hE_recv
    -- Since triRootsOf H E has size 1, {e i, r} = {e i', r'}
    have hE_def : charge H E < 2 := (hallB E hE_recv).2.1
    have hE_H : E ∈ H := (hallB E hE_recv).1
    obtain ⟨_, q1, hq1_eq, _⟩ := deficient_edge_structure hsec3 hH hfree hE_H hE_def
    have h1 : ({e i, r} : Finset V) = q1 := by rw [hq1_eq, Finset.mem_singleton] at hq_E; exact hq_E
    have h2 : ({e i', r'} : Finset V) = q1 := by rw [hq1_eq, Finset.mem_singleton] at hq'_E; exact hq'_E
    have hu_eq : (i, r) = (i', r') :=
      root_inj_on_K_E_verts hs'.1 ((TriGraph.mem_verts K _).2 (Finset.mem_filter.1 hr'_sw).1) (h1.trans h2.symm)
    have hi_eq : i = i' := (Prod.mk.inj hu_eq).1
    have hr_eq : r = r' := (Prod.mk.inj hu_eq).2
    subst hi_eq; subst hr_eq
    have hpart_all : ∀ l : Fin 3, l ≠ i → u ∈ K.ordClass l i ∧ 2 ≤ (K.parts l).card := by
      intro l hli
      rcases fin3_eq_or_eq him' hli.symm with rfl | rfl
      · exact ⟨hu_m, hp_m⟩
      · exact ⟨hu_o, hp_o⟩
    -- Prove K.switches i = {r}
    have hsw_eq : K.switches i = {r} := by
      ext s
      rw [Finset.mem_singleton]
      constructor
      · intro hs_sw
        by_contra hsr
        have hs_part : s ∈ K.parts i := (Finset.mem_filter.1 hs_sw).1
        obtain ⟨v, htsv_s⟩ := (TriGraph.isSwitch_iff_exists_target hEx i s).1 (Finset.mem_filter.1 hs_sw).2
        by_cases huv : u = v
        · subst huv
          -- Both {e i, r} and {e i, s} are triangular roots with the same base insert u (oppPair e i)
          have htr_s := (isSwitchTarget_iff_triRoot hfree hG hs_part).1 htsv_s
          set p := otherIdx i m'
          have hip : i ≠ p := (otherIdx_ne_left him').symm
          have hmp : m' ≠ p := (otherIdx_ne_right him').symm
          have hsub : ({e p, u} : Finset V) ⊆ triBase H {e i, s} := by
            rw [htr_s.2, oppPair_eq_pair e him' hip hmp]
            intro w hw
            rcases Finset.mem_insert.1 hw with rfl | hw
            · simp
            · rw [Finset.mem_singleton] at hw; subst hw; simp
          have hepu : e p ≠ u := fun h =>
            (mem_K_E_parts.1 (K.adj_mem _ _ (htsv'.2 m' him'.symm)).2).1 (h ▸ mem_edgeOf e p)
          have hspec := mem_triRootsOf_of_wing htr_s.1 (by simp : e i ∈ ({e i, s} : Finset V))
            hsub (Finset.card_pair hepu)
          have hE_ins : insert (e i) ({e p, u} : Finset V) = E := hEeq.symm
          rw [hE_ins] at hspec
          have h3 := hspec.2.1
          rw [hq1_eq, Finset.mem_singleton] at h3
          have hsr_eq : (i, s) = (i, r) :=
            root_inj_on_K_E_verts ((TriGraph.mem_verts K _).2 hs_part) hs'.1 (h3.trans h1.symm)
          exact hsr (Prod.mk.inj hsr_eq).2
        · -- u ≠ v: by lem_labels_diff_targets, r = v and s = u!
          obtain ⟨hrv, hsu⟩ := TriGraph.lem_labels_diff_targets hEx htsv' htsv_s huv
          subst v; subst s
          -- Now oppPair e i = {e m', e p} is a triangular root with base {e i, r, u}!
          set p := otherIdx i m'
          have hip : i ≠ p := (otherIdx_ne_left him').symm
          have hmp : m' ≠ p := (otherIdx_ne_right him').symm
          have hru : r ≠ u := fun h => huv h.symm
          have hT'3 : ({e i, r, u} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hru]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => (mem_K_E_parts.1 hr_part).1 (h ▸ mem_edgeOf e i),
              fun h => (mem_K_E_parts.1 hs_part).1 (h ▸ mem_edgeOf e i)⟩
          have hopp2 : (oppPair e i).card = 2 := card_oppPair e i
          have hopp_eq : oppPair e i = {e m', e p} := oppPair_eq_pair e him' hip hmp
          have hr_notG : r ∉ edgeOf e := (mem_K_E_parts.1 hr_part).1
          have hu_notG : u ∉ edgeOf e := (mem_K_E_parts.1 hs_part).1
          have hsub : ({e i, r, u} : Finset V).powersetCard 2 ⊆ CN H (oppPair e i) := by
            intro w hw
            rw [Finset.mem_powersetCard] at hw
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hw.2
            have ha := hw.1 (by simp : a ∈ ({a, b} : Finset V))
            have hb := hw.1 (by simp : b ∈ ({a, b} : Finset V))
            have hpair_CN : ∀ x y : V, x ≠ y →
                ({x, y} : Finset V) = {e i, r} ∨ ({x, y} : Finset V) = {e i, u} ∨
                ({x, y} : Finset V) = {r, u} →
                ({x, y} : Finset V) ∈ CN H (oppPair e i) := by
              intro x y hxy hcase
              rw [mem_CN, hopp_eq]
              refine ⟨Finset.card_pair hxy, ?_, ?_⟩
              · rcases hcase with h | h | h <;> rw [h]
                · rw [Finset.disjoint_left]; intro z hz1 hz2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
                  rcases hz1 with rfl | rfl <;> rcases hz2 with h' | h'
                  · exact him' (e.injective h')
                  · exact hip (e.injective h')
                  · exact hr_notG (h' ▸ mem_edgeOf e m')
                  · exact hr_notG (h' ▸ mem_edgeOf e p)
                · rw [Finset.disjoint_left]; intro z hz1 hz2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
                  rcases hz1 with rfl | rfl <;> rcases hz2 with h' | h'
                  · exact him' (e.injective h')
                  · exact hip (e.injective h')
                  · exact hu_notG (h' ▸ mem_edgeOf e m')
                  · exact hu_notG (h' ▸ mem_edgeOf e p)
                · rw [Finset.disjoint_left]; intro z hz1 hz2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
                  rcases hz1 with rfl | rfl <;> rcases hz2 with h' | h'
                  · exact hr_notG (h' ▸ mem_edgeOf e m')
                  · exact hr_notG (h' ▸ mem_edgeOf e p)
                  · exact hu_notG (h' ▸ mem_edgeOf e m')
                  · exact hu_notG (h' ▸ mem_edgeOf e p)
              · intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hcase with h | h | h <;> rw [h] <;> rcases hz with rfl | rfl
                · have hrm := (mem_K_E_parts.1 (K.adj_mem _ _ (htsv_s.2 p hip.symm)).2).2
                  rw [oppPair_eq_pair e hip.symm hmp.symm him'] at hrm
                  rwa [triple_rev]
                · have hrp := (mem_K_E_parts.1 (K.adj_mem _ _ (htsv_s.2 m' him'.symm)).2).2
                  rw [oppPair_eq_pair e him'.symm hmp hip] at hrp
                  rwa [triple_rev]
                · have hum := (mem_K_E_parts.1 (K.adj_mem _ _ (htsv'.2 p hip.symm)).2).2
                  rw [oppPair_eq_pair e hip.symm hmp.symm him'] at hum
                  rwa [triple_rev]
                · have hup := (mem_K_E_parts.1 (K.adj_mem _ _ (htsv'.2 m' him'.symm)).2).2
                  rw [oppPair_eq_pair e him'.symm hmp hip] at hup
                  rwa [triple_rev]
                · have htr := (htsv'.2 p hip.symm).2.2.2.2
                  rw [otherIdx_eq_of_ne hip him' hmp.symm] at htr
                  exact htr
                · have htr := (htsv'.2 m' him'.symm).2.2.2.2
                  rw [otherIdx_eq_of_ne him' hip hmp] at htr
                  exact htr
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            apply hpair_CN a b hab
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            · exact absurd rfl hab
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (Finset.pair_comm _ _)
            · exact absurd rfl hab
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl (Finset.pair_comm _ _))
            · exact Or.inr (Or.inr (Finset.pair_comm _ _))
            · exact absurd rfl hab
          have hCN_opp : CN H (oppPair e i) = ({e i, r, u} : Finset V).powersetCard 2 :=
            CN_eq_powersetCard_of_triangle hfree hopp2 hT'3 hsub
          have htri_opp : isTriRoot H (oppPair e i) := ⟨hopp2, {e i, r, u}, hT'3, hCN_opp⟩
          have hbase_opp : triBase H (oppPair e i) = {e i, r, u} := by
            unfold triBase; rw [hCN_opp, powersetCard_two_biUnion (by omega)]
          have heiu : e i ≠ u := fun h => hu_notG (h ▸ mem_edgeOf e i)
          have hspec_opp := mem_triRootsOf_of_wing htri_opp
            (by rw [hopp_eq]; simp : e p ∈ oppPair e i)
            (by
              rw [hbase_opp]; intro z hz
              rcases Finset.mem_insert.1 hz with rfl | hz
              · simp
              · rw [Finset.mem_singleton] at hz; subst hz; simp)
            (Finset.card_pair heiu)
          have hE_eq' : insert (e p) ({e i, u} : Finset V) = E := by
            rw [hEeq]; exact triple_comm_12
          rw [hE_eq'] at hspec_opp
          have h3 := hspec_opp.2.1
          rw [hq1_eq, Finset.mem_singleton] at h3
          have heq_q : oppPair e i = {e i, r} := h3.trans h1.symm
          have hei_in : e i ∈ oppPair e i := heq_q ▸ (by simp)
          exact Finset.notMem_erase (e i) (edgeOf e) hei_in
      · rintro rfl; exact hr'_sw
    exact ⟨u, htsv', hpart_all, le_trans hdeg6 hdeg_le, hsw_eq⟩
  -- Step 3: Disjointness properties of sources and their targets (K.nbrs s)
  have hsrc_fst_inj : ∀ s1 ∈ sources, ∀ s2 ∈ sources, s1.1 = s2.1 → s1 = s2 := by
    intro ⟨i1, r1⟩ hs1 ⟨i2, r2⟩ hs2 hfst
    dsimp only at hfst; subst hfst
    obtain ⟨_, _, _, _, hsw_eq⟩ := hsrc_info (i1, r1) hs1
    have hr2_sw : r2 ∈ K.switches i1 :=
      Finset.mem_filter.2 ⟨(TriGraph.mem_verts K (i1, r2)).1 (mem_sources.1 hs2).1,
        (mem_sources.1 hs2).2.1⟩
    rw [hsw_eq, Finset.mem_singleton] at hr2_sw
    exact Prod.ext rfl hr2_sw.symm
  have hnbr_ord : ∀ s ∈ sources, ∀ t ∈ K.nbrs s, t.2 ∈ K.ordClass t.1 s.1 := by
    intro ⟨i, r⟩ hs ⟨l, y⟩ ht
    obtain ⟨u, htsv, hord, _, _⟩ := hsrc_info (i, r) hs
    have hadj := (TriGraph.mem_nbrs K _ _).1 ht
    have hli : l ≠ i := (K.adj_part_ne _ _ hadj).symm
    have hyu : y = u := TriGraph.switch_unique_nbr_in_part hEx (mem_sources.1 hs).2.1
      hadj (htsv.2 l hli)
    subst hyu
    exact (hord l hli).1
  have hnbrs_disj : (sources : Set (Fin 3 × V)).PairwiseDisjoint K.nbrs := by
    intro s1 hs1 s2 hs2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have hfst : s1.1 ≠ s2.1 := fun h => hne (hsrc_fst_inj s1 hs1 s2 hs2 h)
    exact Finset.disjoint_left.1 (TriGraph.disjoint_ordClass K t.1 s1.1 s2.1 hfst)
      (hnbr_ord s1 hs1 t ht1) (hnbr_ord s2 hs2 t ht2)
  set allTargets : Finset (Fin 3 × V) := sources.biUnion K.nbrs
  have hdisj_src_tgt : Disjoint sources allTargets := by
    rw [Finset.disjoint_left]
    intro s hs ht
    rw [Finset.mem_biUnion] at ht
    obtain ⟨s', hs', hts'⟩ := ht
    have hord := hnbr_ord s' hs' s hts'
    have hsw : s.2 ∈ K.switches s.1 :=
      Finset.mem_filter.2 ⟨(TriGraph.mem_verts K s).1 (mem_sources.1 hs).1,
        (mem_sources.1 hs).2.1⟩
    exact Finset.disjoint_left.1 (TriGraph.disjoint_switches_ordClass K s.1 s'.1) hsw hord
  -- Step 4: Delete sources from K -> K' is IsExact with all parts size ≥ 2
  set K' := K.delete sources
  have hEx' : K'.IsExact := TriGraph.delete_isExact hEx sources
  have hsrc_ne : sources.Nonempty := by
    obtain ⟨E0, hE0⟩ := hne
    obtain ⟨i, _, r, _, _, hr_sw, hq_E, _⟩ := hreq E0 hE0
    exact ⟨(i, r), mem_sources.2
      ⟨(TriGraph.mem_verts K (i, r)).2 (Finset.mem_filter.1 hr_sw).1,
       (Finset.mem_filter.1 hr_sw).2, E0, hE0, hq_E⟩⟩
  have hK'_parts_ge2 : ∀ i : Fin 3, 2 ≤ (K'.parts i).card := by
    intro i
    by_cases hsi : ∃ r, (i, r) ∈ sources
    · obtain ⟨r, hr⟩ := hsi
      obtain ⟨_, _, _, h6, _⟩ := hsrc_info (i, r) hr
      have hsub : K'.parts i = (K.parts i).erase r := by
        ext x
        simp only [K', TriGraph.delete, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hx, hns⟩; exact ⟨fun h => hns (h ▸ hr), hx⟩
        · rintro ⟨hne, hx⟩; exact ⟨hx, fun h => hne (Prod.mk.inj (hsrc_fst_inj (i, x) h (i, r) hr rfl)).2⟩
      have hr_in : r ∈ K.parts i := (TriGraph.mem_verts K (i, r)).1 (mem_sources.1 hr).1
      rw [hsub, Finset.card_erase_of_mem hr_in]
      dsimp only at h6
      omega
    · have heq : K'.parts i = K.parts i := by
        ext x
        simp only [K', TriGraph.delete, Finset.mem_filter]
        exact and_iff_left fun hs => hsi ⟨x, hs⟩
      rw [heq]
      obtain ⟨s0, hs0⟩ := hsrc_ne
      obtain ⟨_, _, hord, h6, _⟩ := hsrc_info s0 hs0
      by_cases hi0 : i = s0.1
      · subst hi0; omega
      · exact (hord i hi0).2
  have hK'_surplus := hsec3.h_isolate_surplus hEx' hK'_parts_ge2
  -- Step 5: Degrees in K' vs K
  have hK'_deg_target : ∀ s ∈ sources, ∀ t ∈ K.nbrs s, K'.deg t + 1 = K.deg t := by
    intro s hs t ht
    have ht_ns : t ∉ sources := fun h => Finset.disjoint_left.1 hdisj_src_tgt h
      (Finset.mem_biUnion.2 ⟨s, hs, ht⟩)
    have hnbr_eq : K'.nbrs t = (K.nbrs t).erase s := by
      ext w
      simp only [TriGraph.mem_nbrs, K', TriGraph.delete, Finset.mem_erase]
      constructor
      · rintro ⟨hadj, _, hw_ns⟩
        exact ⟨fun h => hw_ns (h ▸ hs), hadj⟩
      · rintro ⟨hws, hadj⟩
        refine ⟨hadj, ht_ns, ?_⟩
        intro hw_s
        have hord := hnbr_ord s hs t ht
        have hw1 : w.1 = s.1 := (Finset.mem_filter.1 hord).2.2.2.2 w ((TriGraph.mem_nbrs K _ _).2 hadj)
        exact hws (hsrc_fst_inj w hw_s s hs hw1)
    have hs_in : s ∈ K.nbrs t := (TriGraph.mem_nbrs K _ _).2 (K.adj_symm _ _ ((TriGraph.mem_nbrs K _ _).1 ht))
    unfold TriGraph.deg
    rw [hnbr_eq, Finset.card_erase_add_one hs_in]
  have hK'_deg_other : ∀ w ∈ K'.verts, w ∉ allTargets → K'.deg w = K.deg w := by
    intro w hw hw_nt
    have hw_ns : w ∉ sources := by
      rw [TriGraph.mem_verts] at hw; exact (Finset.mem_filter.1 hw).2
    unfold TriGraph.deg
    congr 1
    ext z
    simp only [TriGraph.mem_nbrs, K', TriGraph.delete]
    constructor
    · intro h; exact h.1
    · intro hadj
      refine ⟨hadj, hw_ns, ?_⟩
      intro hz_s
      exact hw_nt (Finset.mem_biUnion.2 ⟨z, hz_s, (TriGraph.mem_nbrs K _ _).2 (K.adj_symm _ _ hadj)⟩)
  -- Step 6: Degree-1 targets become isolates in K'
  set deg1Targets := allTargets.filter fun t => K.deg t = 1
  have hJ_le : deg1Targets.card ≤ ∑ i : Fin 3, (K'.isolates i).card := by
    have hcard_iso : (K'.allIsolates).card = ∑ i : Fin 3, (K'.isolates i).card := by
      have heq : K'.allIsolates = Finset.univ.biUnion fun i => (K'.isolates i).image (i, ·) := by
        ext ⟨i, x⟩; simp [TriGraph.allIsolates, TriGraph.isolates, TriGraph.mem_verts]
      rw [heq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ =>
          Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro u h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨_, _, h⟩ := Finset.mem_image.1 h2
        exact hij (Prod.mk.inj h).1.symm
    rw [← hcard_iso]
    refine Finset.card_le_card fun t ht => ?_
    rw [Finset.mem_filter] at ht
    obtain ⟨s, hs, hts⟩ := Finset.mem_biUnion.1 ht.1
    have ht_v : t ∈ K.verts := (TriGraph.mem_verts K t).2 (K.adj_mem _ _ ((TriGraph.mem_nbrs K _ _).1 hts)).2
    have ht_ns : t ∉ sources := fun h => Finset.disjoint_left.1 hdisj_src_tgt h ht.1
    have ht_v' : t ∈ K'.verts := (TriGraph.mem_verts K' t).2 (Finset.mem_filter.2 ⟨(TriGraph.mem_verts K t).1 ht_v, ht_ns⟩)
    have hdeg0 : K'.deg t = 0 := by have := hK'_deg_target s hs t hts; omega
    exact Finset.mem_filter.2 ⟨ht_v', hdeg0⟩
  -- Step 7: Exact formula for K.Phi - K'.Phi
  have hPhi_diff : K.Phi - K'.Phi =
      ∑ s ∈ sources,
        ((1 / 6 : ℚ) - 1 / (((K.parts s.1).card : ℚ) * ((K.parts s.1).card + 1)) -
          ∑ t ∈ K.nbrs s, (1 : ℚ) / (2 * (K.deg t : ℚ) * ((K.deg t : ℚ) + 1))) := by
    unfold TriGraph.Phi
    have hpart_diff : (∑ i : Fin 3, (1 : ℚ) / ((K.parts i).card + 1)) -
        (∑ i : Fin 3, (1 : ℚ) / ((K'.parts i).card + 1)) =
        ∑ s ∈ sources, -(1 : ℚ) / (((K.parts s.1).card : ℚ) * ((K.parts s.1).card + 1)) := by
      rw [← Finset.sum_sub_distrib]
      have hsub_img : sources.image Prod.fst ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub_img]
      · rw [Finset.sum_image (fun s1 hs1 s2 hs2 h => hsrc_fst_inj s1 hs1 s2 hs2 h)]
        refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨_, _, _, h6, _⟩ := hsrc_info s hs
        have hpart_er : K'.parts s.1 = (K.parts s.1).erase s.2 := by
          ext x; simp only [K', TriGraph.delete, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hx, hns⟩; exact ⟨fun h => hns (h ▸ hs), hx⟩
          · rintro ⟨hne, hx⟩; exact ⟨hx, fun h => hne (Prod.mk.inj (hsrc_fst_inj (s.1, x) h s hs rfl)).2⟩
        have hs_in : s.2 ∈ K.parts s.1 := (TriGraph.mem_verts K s).1 (mem_sources.1 hs).1
        have hc : (K'.parts s.1).card + 1 = (K.parts s.1).card := by
          rw [hpart_er, Finset.card_erase_add_one hs_in]
        have hpos : (0 : ℚ) < (K.parts s.1).card := by exact_mod_cast (by omega : 0 < (K.parts s.1).card)
        have hcast : ((K'.parts s.1).card : ℚ) + 1 = (K.parts s.1).card := by exact_mod_cast hc
        rw [hcast]
        field_simp; ring
      · intro i _ hi
        have hpart_eq : K'.parts i = K.parts i := by
          ext x; simp only [K', TriGraph.delete, Finset.mem_filter]
          exact and_iff_left fun hs => hi (Finset.mem_image.2 ⟨(i, x), hs, rfl⟩)
        rw [hpart_eq]; ring
    have hvert_diff :
        (1 / 2 : ℚ) * (∑ u ∈ K.verts, (1 : ℚ) / (K.deg u + 1)) -
        (1 / 2 : ℚ) * (∑ u ∈ K'.verts, (1 : ℚ) / (K'.deg u + 1)) =
        ∑ s ∈ sources,
          ((1 / 6 : ℚ) - ∑ t ∈ K.nbrs s, (1 : ℚ) / (2 * (K.deg t : ℚ) * ((K.deg t : ℚ) + 1))) := by
      have hv_split : K.verts = sources ∪ K'.verts ∧ Disjoint sources K'.verts := by
        constructor
        · ext w; simp only [Finset.mem_union, TriGraph.mem_verts, K', TriGraph.delete, Finset.mem_filter]
          constructor
          · intro hw
            by_cases hws : w ∈ sources
            · exact Or.inl hws
            · exact Or.inr ⟨hw, hws⟩
          · rintro (hws | ⟨hw, _⟩)
            · exact (TriGraph.mem_verts K w).1 (Finset.mem_filter.1 hws).1
            · exact hw
        · rw [Finset.disjoint_left]; intro w hws hw'
          rw [TriGraph.mem_verts] at hw'; exact (Finset.mem_filter.1 hw').2 hws
      have hsrc_sum : (1 / 2 : ℚ) * ∑ s ∈ sources, (1 : ℚ) / (K.deg s + 1) =
          ∑ _s ∈ sources, (1 / 6 : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [TriGraph.switch_deg_eq_two hEx (Finset.mem_filter.1 hs).2.1]
        norm_num
      have hK'_sub : allTargets ⊆ K'.verts := by
        intro t ht
        obtain ⟨s, hs, hts⟩ := Finset.mem_biUnion.1 ht
        have ht_v := (K.adj_mem _ _ ((TriGraph.mem_nbrs K _ _).1 hts)).2
        exact (TriGraph.mem_verts K' t).2 (Finset.mem_filter.2 ⟨ht_v, fun h =>
          Finset.disjoint_left.1 hdisj_src_tgt h ht⟩)
      have hK'_diff :
          (1 / 2 : ℚ) * ((∑ u ∈ K'.verts, (1 : ℚ) / (K.deg u + 1)) -
            (∑ u ∈ K'.verts, (1 : ℚ) / (K'.deg u + 1))) =
          ∑ s ∈ sources, -(∑ t ∈ K.nbrs s, (1 : ℚ) / (2 * (K.deg t : ℚ) * ((K.deg t : ℚ) + 1))) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_subset hK'_sub]
        · rw [Finset.sum_biUnion hnbrs_disj]
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hdeg := hK'_deg_target s hs t ht
          have hpos : (0 : ℚ) < K.deg t := by exact_mod_cast (by omega : 0 < K.deg t)
          have hcast : (K'.deg t : ℚ) + 1 = K.deg t := by exact_mod_cast hdeg
          rw [hcast]
          field_simp; ring
        · intro w hw hw_nt
          rw [hK'_deg_other w hw hw_nt]; ring
      rw [hv_split.1, Finset.sum_union hv_split.2]
      calc (1 / 2 : ℚ) * ((∑ s ∈ sources, (1 : ℚ) / (K.deg s + 1)) +
              ∑ u ∈ K'.verts, (1 : ℚ) / (K.deg u + 1)) -
            (1 / 2 : ℚ) * ∑ u ∈ K'.verts, (1 : ℚ) / (K'.deg u + 1)
          = (1 / 2 : ℚ) * (∑ s ∈ sources, (1 : ℚ) / (K.deg s + 1)) +
            (1 / 2 : ℚ) * ((∑ u ∈ K'.verts, (1 : ℚ) / (K.deg u + 1)) -
              ∑ u ∈ K'.verts, (1 : ℚ) / (K'.deg u + 1)) := by ring
        _ = (∑ _s ∈ sources, (1 / 6 : ℚ)) +
            ∑ s ∈ sources, -(∑ t ∈ K.nbrs s, (1 : ℚ) / (2 * (K.deg t : ℚ) * ((K.deg t : ℚ) + 1))) := by
            rw [hsrc_sum, hK'_diff]
        _ = ∑ s ∈ sources,
            ((1 / 6 : ℚ) - ∑ t ∈ K.nbrs s, (1 : ℚ) / (2 * (K.deg t : ℚ) * ((K.deg t : ℚ) + 1))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun _ _ => by ring
    calc ((∑ i : Fin 3, (1 : ℚ) / ((K.parts i).card + 1)) +
          (1 / 2 : ℚ) * ∑ u ∈ K.verts, (1 : ℚ) / (K.deg u + 1)) -
         ((∑ i : Fin 3, (1 : ℚ) / ((K'.parts i).card + 1)) +
          (1 / 2 : ℚ) * ∑ u ∈ K'.verts, (1 : ℚ) / (K'.deg u + 1))
        = ((∑ i : Fin 3, (1 : ℚ) / ((K.parts i).card + 1)) -
           (∑ i : Fin 3, (1 : ℚ) / ((K'.parts i).card + 1))) +
          ((1 / 2 : ℚ) * (∑ u ∈ K.verts, (1 : ℚ) / (K.deg u + 1)) -
           (1 / 2 : ℚ) * (∑ u ∈ K'.verts, (1 : ℚ) / (K'.deg u + 1))) := by ring
      _ = (∑ s ∈ sources, -(1 : ℚ) / (((K.parts s.1).card : ℚ) * ((K.parts s.1).card + 1))) +
          (∑ s ∈ sources,
            ((1 / 6 : ℚ) - ∑ t ∈ K.nbrs s, (1 : ℚ) / (2 * (K.deg t : ℚ) * ((K.deg t : ℚ) + 1)))) := by
          rw [hpart_diff, hvert_diff]
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun _ _ => by ring
  -- Step 8: Associate each request E ∈ recvSet H (edgeOf e) to its unique charged target t ∈ allTargets
  set reqOf : Fin 3 × V → Finset (Finset V) := fun t =>
    (recvSet H (edgeOf e)).filter fun E =>
      ∃ s ∈ sources, t ∈ K.nbrs s ∧ E = {e s.1, e (otherIdx s.1 t.1), t.2}
  have hreq_sum : ∑ E ∈ recvSet H (edgeOf e), (2 - charge H E) =
      ∑ s ∈ sources, ∑ t ∈ K.nbrs s, ∑ E ∈ reqOf t, (2 - charge H E) := by
    rw [← Finset.sum_biUnion hnbrs_disj]
    have hL : ∑ t ∈ allTargets, ∑ E ∈ reqOf t, (2 - charge H E) =
        ∑ E ∈ recvSet H (edgeOf e), ∑ t ∈ allTargets.filter (fun t => E ∈ reqOf t), (2 - charge H E) := by
      trans (∑ t ∈ allTargets, ∑ E ∈ recvSet H (edgeOf e),
        if E ∈ reqOf t then (2 - charge H E) else 0)
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext E; simp [reqOf]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun E _ => ?_
        rw [← Finset.sum_filter]
    rw [hL]
    symm
    refine Finset.sum_congr rfl fun E hE => ?_
    obtain ⟨i, m, r, u, him, hr_sw, hq_E, htsv, _, _, hEeq, _⟩ := hreq E hE
    have hs_mem : (i, r) ∈ sources := mem_sources.2
      ⟨(TriGraph.mem_verts K (i, r)).2 (Finset.mem_filter.1 hr_sw).1,
       (Finset.mem_filter.1 hr_sw).2, E, hE, hq_E⟩
    have ht_nbr : (m, u) ∈ K.nbrs (i, r) := (TriGraph.mem_nbrs K _ _).2 (htsv.2 m him.symm)
    have hfilt : allTargets.filter (fun t => E ∈ reqOf t) = {(m, u)} := by
      ext t
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hEt⟩
        rw [Finset.mem_filter] at hEt
        obtain ⟨s', hs', hts', hEeq'⟩ := hEt.2
        have ht_ord := hnbr_ord s' hs' t hts'
        have ht_notG : t.2 ∉ edgeOf e := (mem_K_E_parts.1 (Finset.mem_filter.1 ht_ord).1).1
        have hu_notG : u ∉ edgeOf e := (mem_K_E_parts.1 (K.adj_mem _ _ (htsv.2 m him.symm)).2).1
        -- t.2 is the unique element of E outside edgeOf e, so t.2 = u!
        have ht2_eq : t.2 = u := by
          have hm : t.2 ∈ ({e i, e (otherIdx i m), u} : Finset V) :=
            hEeq ▸ hEeq' ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact absurd (h ▸ mem_edgeOf e i) ht_notG
          · exact absurd (h ▸ mem_edgeOf e (otherIdx i m)) ht_notG
          · exact h
        -- t.1 is the unique index l such that e l ∉ E, so t.1 = m!
        have ht1_eq : t.1 = m := by
          have hst1 : s'.1 ≠ t.1 := K.adj_part_ne _ _ ((TriGraph.mem_nbrs K _ _).1 hts')
          have hot1 : otherIdx s'.1 t.1 ≠ t.1 := otherIdx_ne_right hst1
          have hnot_t1 : e t.1 ∉ E := by
            rw [hEeq']
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hst1 (e.injective h).symm, fun h => hot1 (e.injective h).symm,
              fun h => ht_notG (h ▸ mem_edgeOf e t.1)⟩
          have hm_in_or : t.1 = i ∨ t.1 = otherIdx i m ∨ t.1 = m :=
            fin3_trichotomy i (otherIdx i m) m (otherIdx_ne_right him) (otherIdx_ne_left him).symm him t.1
          rcases hm_in_or with h | h | h
          · exfalso; apply hnot_t1; rw [h, hEeq]; simp
          · exfalso; apply hnot_t1; rw [h, hEeq]; simp
          · exact h
        exact Prod.ext ht1_eq ht2_eq
      · rintro rfl
        exact ⟨Finset.mem_biUnion.2 ⟨(i, r), hs_mem, ht_nbr⟩,
          Finset.mem_filter.2 ⟨hE, (i, r), hs_mem, ht_nbr, hEeq⟩⟩
    rw [hfilt, Finset.sum_singleton]
  -- Step 9: Per-target bound for reqOf t
  have hreq_target_bound : ∀ s ∈ sources, ∀ t ∈ K.nbrs s,
      (∑ E ∈ reqOf t, (2 - charge H E)) = 0 ∨
      (6 ≤ K.deg t ∧ K.deg t ≤ (K.parts s.1).card ∧
        (∑ E ∈ reqOf t, (2 - charge H E)) < 1 / 12 - 1 / (2 * ((K.deg t : ℚ) + 1))) := by
    intro s hs t ht
    by_cases hemp : reqOf t = ∅
    · left; rw [hemp, Finset.sum_empty]
    · right
      obtain ⟨E, hE_in⟩ := Finset.nonempty_iff_ne_empty.2 hemp
      have hE_sing : reqOf t = {E} := by
        ext E'
        rw [Finset.mem_singleton]
        constructor
        · intro hE'
          obtain ⟨s1, hs1, hts1, hE1⟩ := (Finset.mem_filter.1 hE_in).2
          obtain ⟨s2, hs2, hts2, hE2⟩ := (Finset.mem_filter.1 hE').2
          have hs12 : s1 = s2 := by
            by_contra hne
            exact Finset.disjoint_left.1 (hnbrs_disj hs1 hs2 hne) hts1 hts2
          subst hs12
          rw [hE1, hE2]
        · rintro rfl; exact hE_in
      rw [hE_sing, Finset.sum_singleton]
      have hE_recv : E ∈ recvSet H (edgeOf e) := (Finset.mem_filter.1 hE_in).1
      obtain ⟨s1, hs1, hts1, hE1⟩ := (Finset.mem_filter.1 hE_in).2
      have hs1_eq : s1 = s := by
        by_contra hne
        exact Finset.disjoint_left.1 (hnbrs_disj hs1 hs hne) hts1 ht
      subst s1
      obtain ⟨i, m, r, u, him, hr_sw, hq_E, htsv, _, _, hEeq, _, _, hdeg6, hdeg_le, hdef_lt⟩ :=
        hreq E hE_recv
      have hs_mem : (i, r) ∈ sources := mem_sources.2
        ⟨(TriGraph.mem_verts K (i, r)).2 (Finset.mem_filter.1 hr_sw).1,
         (Finset.mem_filter.1 hr_sw).2, E, hE_recv, hq_E⟩
      have ht_nbr : (m, u) ∈ K.nbrs (i, r) := (TriGraph.mem_nbrs K _ _).2 (htsv.2 m him.symm)
      have ht_ord := hnbr_ord s hs t ht
      have ht_notG : t.2 ∉ edgeOf e := (mem_K_E_parts.1 (Finset.mem_filter.1 ht_ord).1).1
      have hu_notG : u ∉ edgeOf e := (mem_K_E_parts.1 (K.adj_mem _ _ (htsv.2 m him.symm)).2).1
      have ht2_eq : t.2 = u := by
        have hm : t.2 ∈ ({e i, e (otherIdx i m), u} : Finset V) := hEeq ▸ hE1 ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd (h ▸ mem_edgeOf e i) ht_notG
        · exact absurd (h ▸ mem_edgeOf e (otherIdx i m)) ht_notG
        · exact h
      have ht1_eq : t.1 = m := by
        have hst1 : s.1 ≠ t.1 := K.adj_part_ne _ _ ((TriGraph.mem_nbrs K _ _).1 ht)
        have hot1 : otherIdx s.1 t.1 ≠ t.1 := otherIdx_ne_right hst1
        have hnot_t1 : e t.1 ∉ E := by
          rw [hE1]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hst1 (e.injective h).symm, fun h => hot1 (e.injective h).symm,
            fun h => ht_notG (h ▸ mem_edgeOf e t.1)⟩
        rcases fin3_trichotomy i (otherIdx i m) m (otherIdx_ne_right him) (otherIdx_ne_left him).symm him t.1
          with h | h | h
        · exfalso; apply hnot_t1; rw [h, hEeq]; simp
        · exfalso; apply hnot_t1; rw [h, hEeq]; simp
        · exact h
      have ht_eq : t = (m, u) := Prod.ext ht1_eq ht2_eq
      have hs_eq : s = (i, r) := by
        by_contra hne
        exact Finset.disjoint_left.1 (hnbrs_disj hs hs_mem hne) ht (ht_eq ▸ ht_nbr)
      subst ht_eq; subst hs_eq
      exact ⟨hdeg6, hdeg_le, hdef_lt⟩
  -- Step 10: Every source s ∈ sources has at least one charged target t ∈ K.nbrs s
  have hsrc_charged : ∀ s ∈ sources, ∃ t ∈ K.nbrs s, (reqOf t).Nonempty := by
    intro s hs
    obtain ⟨E, hE_recv, hq_E⟩ := (mem_sources.1 hs).2.2
    obtain ⟨i, m, r, u, him, hr_sw, hq'_E, htsv, _, _, hEeq, _⟩ := hreq E hE_recv
    have hE_def : charge H E < 2 := (hallB E hE_recv).2.1
    have hE_H : E ∈ H := (hallB E hE_recv).1
    obtain ⟨_, q1, hq1_eq, _⟩ := deficient_edge_structure hsec3 hH hfree hE_H hE_def
    have h1 : ({e s.1, s.2} : Finset V) = q1 := by rw [hq1_eq, Finset.mem_singleton] at hq_E; exact hq_E
    have h2 : ({e i, r} : Finset V) = q1 := by rw [hq1_eq, Finset.mem_singleton] at hq'_E; exact hq'_E
    have hs_eq : s = (i, r) :=
      root_inj_on_K_E_verts (mem_sources.1 hs).1
        ((TriGraph.mem_verts K (i, r)).2 (Finset.mem_filter.1 hr_sw).1) (h1.trans h2.symm)
    subst hs_eq
    have ht_nbr : (m, u) ∈ K.nbrs (i, r) := (TriGraph.mem_nbrs K _ _).2 (htsv.2 m him.symm)
    exact ⟨(m, u), ht_nbr, E, Finset.mem_filter.2 ⟨hE_recv, (i, r), hs, ht_nbr, hEeq⟩⟩
  -- Step 11: Per-source inequality summing over sources
  have hJ_split : (deg1Targets.card : ℚ) =
      ∑ s ∈ sources, (((K.nbrs s).filter fun t => K.deg t = 1).card : ℚ) := by
    have h1 : deg1Targets = sources.biUnion fun s => (K.nbrs s).filter fun t => K.deg t = 1 := by
      ext t
      simp only [deg1Targets, allTargets, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨s, hs, hts⟩, hd⟩; exact ⟨s, hs, hts, hd⟩
      · rintro ⟨s, hs, hts, hd⟩; exact ⟨⟨s, hs, hts⟩, hd⟩
    rw [h1, Finset.card_biUnion, Nat.cast_sum]
    intro s1 hs1 s2 hs2 hne
    exact (hnbrs_disj hs1 hs2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hper_src : ∀ s ∈ sources,
      (∑ t ∈ K.nbrs s, ∑ E ∈ reqOf t, (2 - charge H E)) -
        (((K.nbrs s).filter fun t => K.deg t = 1).card : ℚ) / 6 ≤
      (1 / 6 : ℚ) - 1 / (((K.parts s.1).card : ℚ) * ((K.parts s.1).card + 1)) -
        ∑ t ∈ K.nbrs s, (1 : ℚ) / (2 * (K.deg t : ℚ) * ((K.deg t : ℚ) + 1)) := by
    intro ⟨si, sr⟩ hs
    obtain ⟨u, htsv, _, _, _⟩ := hsrc_info (si, sr) hs
    set j := si + 1
    set k := si + 2
    have hij : si ≠ j := by fin_cases si <;> decide
    have hik : si ≠ k := by fin_cases si <;> decide
    have hjk : j ≠ k := by fin_cases si <;> decide
    have hnbr_pair : K.nbrs (si, sr) = {(j, u), (k, u)} :=
      TriGraph.switchTarget_nbrs hEx hij hik hjk htsv
    have ht_ne : ((j, u) : Fin 3 × V) ≠ (k, u) := fun h => hjk (Prod.mk.inj h).1
    have ht1_in : (j, u) ∈ K.nbrs (si, sr) := by rw [hnbr_pair]; simp
    have ht2_in : (k, u) ∈ K.nbrs (si, sr) := by rw [hnbr_pair]; simp
    have hd1 : 1 ≤ K.deg (j, u) := by have := hK'_deg_target (si, sr) hs (j, u) ht1_in; omega
    have hd2 : 1 ≤ K.deg (k, u) := by have := hK'_deg_target (si, sr) hs (k, u) ht2_in; omega
    have hb1 := hreq_target_bound (si, sr) hs (j, u) ht1_in
    have hb2 := hreq_target_bound (si, sr) hs (k, u) ht2_in
    obtain ⟨t0, ht0_in, ht0_ne⟩ := hsrc_charged (si, sr) hs
    have hchg : (6 ≤ K.deg (j, u) ∧ K.deg (j, u) ≤ (K.parts si).card ∧
          (∑ E ∈ reqOf (j, u), (2 - charge H E)) < 1 / 12 - 1 / (2 * ((K.deg (j, u) : ℚ) + 1))) ∨
        (6 ≤ K.deg (k, u) ∧ K.deg (k, u) ≤ (K.parts si).card ∧
          (∑ E ∈ reqOf (k, u), (2 - charge H E)) < 1 / 12 - 1 / (2 * ((K.deg (k, u) : ℚ) + 1))) := by
      have hpos_req : ∀ t, (reqOf t).Nonempty → 0 < ∑ E ∈ reqOf t, (2 - charge H E) := by
        intro t htne
        refine Finset.sum_pos (fun E hE => ?_) htne
        have hdef := (hallB E (Finset.mem_filter.1 hE).1).2.1
        linarith
      rw [hnbr_pair, Finset.mem_insert, Finset.mem_singleton] at ht0_in
      rcases ht0_in with rfl | rfl
      · left
        have hpos := hpos_req (j, u) ht0_ne
        rcases hb1 with h0 | hok
        · linarith
        · exact hok
      · right
        have hpos := hpos_req (k, u) ht0_ne
        rcases hb2 with h0 | hok
        · linarith
        · exact hok
    have hineq := typeB_source_ineq hd1 hd2 hb1 hb2 hchg
    have hcard_filt : ((K.nbrs (si, sr)).filter fun t => K.deg t = 1).card =
        (if K.deg (j, u) = 1 then 1 else 0) + (if K.deg (k, u) = 1 then 1 else 0) := by
      rw [hnbr_pair, Finset.filter_insert, Finset.filter_singleton]
      by_cases h1 : K.deg (j, u) = 1 <;> by_cases h2 : K.deg (k, u) = 1 <;>
        simp [h1, h2, ht_ne]
    rw [hcard_filt, hnbr_pair, Finset.sum_pair ht_ne, Finset.sum_pair ht_ne]
    linarith
  -- Step 12: Sum over s ∈ sources and conclude!
  have hsum_src := Finset.sum_le_sum hper_src
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← hJ_split, ← hreq_sum, ← hPhi_diff] at hsum_src
  have hJ_leQ : (deg1Targets.card : ℚ) ≤ ((∑ i : Fin 3, (K'.isolates i).card : ℕ) : ℚ) := by
    exact_mod_cast hJ_le
  have hchargeG : charge H (edgeOf e) = K.Phi := charge_eq_Phi hfree hG
  linarith

/-- Lemma 4.1 (`lem:receiver-payment`): every receiving edge covers its assigned deficits. -/
lemma lem_receiver_payment (hsec3 : Sec3Hypotheses V)
    {H : Finset (Finset V)} (hH : H.IsUniform 3) (hfree : ¬ H.HasRepeatedDisjointUnion)
    {F : Finset V} (hF : F ∈ H) (hne : (recvSet H F).Nonempty) :
    ∑ E ∈ recvSet H F, (2 - charge H E) ≤ charge H F - 2 := by
  by_cases hA : ∃ E0 ∈ recvSet H F, AssignsTypeA H E0 F
  · obtain ⟨E0, _, hA0⟩ := hA
    exact lem_receiver_payment_typeA hsec3 hH hfree hA0
  · push Not at hA
    refine lem_receiver_payment_typeB hsec3 hH hfree hF hne fun E hE => ?_
    rcases (Finset.mem_filter.1 hE).2 with hAE | hBE
    · exact absurd hAE (hA E hE)
    · exact hBE

/-- Theorem 1.3 (`thm:main`): `2 |E(H)| ≤ |∂H| + |D(H)|` for every `C_4^3`-free 3-graph `H`. -/
theorem two_mul_card_le (hsec3 : Sec3Hypotheses V)
    {H : Finset (Finset V)} (hH : H.IsUniform 3) (hfree : ¬ H.HasRepeatedDisjointUnion) :
    2 * H.card ≤ (shadow H).card + (Dset H).card := by
  set Def := H.filter fun E => charge H E < 2
  set NonDef := H.filter fun E => 2 ≤ charge H E
  have hsplit : H = Def ∪ NonDef ∧ Disjoint Def NonDef := by
    constructor
    · ext E; simp only [Finset.mem_union, Def, NonDef, Finset.mem_filter]
      constructor
      · intro hE
        rcases lt_or_ge (charge H E) 2 with h | h
        · exact Or.inl ⟨hE, h⟩
        · exact Or.inr ⟨hE, h⟩
      · rintro (⟨hE, _⟩ | ⟨hE, _⟩) <;> exact hE
    · rw [Finset.disjoint_left]; intro E h1 h2
      simp only [Def, NonDef, Finset.mem_filter] at h1 h2
      linarith
  have hNonDef_le : ∀ F ∈ NonDef, ∑ E ∈ recvSet H F, (2 - charge H E) ≤ charge H F - 2 := by
    intro F hF
    have hF' := Finset.mem_filter.1 hF
    by_cases hne : (recvSet H F).Nonempty
    · exact lem_receiver_payment hsec3 hH hfree hF'.1 hne
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      linarith
  have hrecv_nondef : ∀ E ∈ Def, ∀ F ∈ H, AssignsTo H E F → F ∈ NonDef := by
    intro E hE F hF hAF
    have hE' := Finset.mem_filter.1 hE
    have hEin : E ∈ recvSet H F := Finset.mem_filter.2 ⟨hE'.1, hAF⟩
    have hpay := lem_receiver_payment hsec3 hH hfree hF ⟨E, hEin⟩
    have hpos : 0 < ∑ E' ∈ recvSet H F, (2 - charge H E') := by
      refine Finset.sum_pos (fun E' hE' => ?_) ⟨E, hEin⟩
      have hdef' : charge H E' < 2 := by
        rcases (Finset.mem_filter.1 hE').2 with h | h <;> exact h.2.1
      linarith
    exact Finset.mem_filter.2 ⟨hF, by linarith⟩
  have hsum_def_eq : ∑ F ∈ NonDef, ∑ E ∈ recvSet H F, (2 - charge H E) =
      ∑ E ∈ Def, (2 - charge H E) := by
    have h1 : ∑ F ∈ NonDef, ∑ E ∈ recvSet H F, (2 - charge H E) =
        ∑ F ∈ NonDef, ∑ E ∈ Def, if AssignsTo H E F then (2 - charge H E) else 0 := by
      refine Finset.sum_congr rfl fun F _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext E
      simp only [recvSet, Def, Finset.mem_filter]
      constructor
      · rintro ⟨hE, hA⟩
        have hdef : charge H E < 2 := by rcases hA with h | h <;> exact h.2.1
        exact ⟨⟨hE, hdef⟩, hA⟩
      · rintro ⟨⟨hE, _⟩, hA⟩
        exact ⟨hE, hA⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun E hE => ?_
    have hE' := Finset.mem_filter.1 hE
    obtain ⟨F0, ⟨hF0, hAF0⟩, huniq⟩ := existsUnique_assignsTo hsec3 hH hfree hE'.1 hE'.2
    have hF0_nd : F0 ∈ NonDef := hrecv_nondef E hE F0 hF0 hAF0
    rw [Finset.sum_eq_single F0]
    · simp [hAF0]
    · intro F hF hne
      have hnot : ¬ AssignsTo H E F := fun hA => hne (huniq F ⟨(Finset.mem_filter.1 hF).1, hA⟩)
      simp [hnot]
    · intro h; exact absurd hF0_nd h
  have hsum_ge : (0 : ℚ) ≤ ∑ E ∈ H, (charge H E - 2) := by
    have hle := Finset.sum_le_sum hNonDef_le
    rw [hsum_def_eq] at hle
    have hsplit_sum : ∑ E ∈ H, (charge H E - 2) =
        ∑ E ∈ Def, (charge H E - 2) + ∑ E ∈ NonDef, (charge H E - 2) := by
      have h := Finset.sum_union (f := fun E => charge H E - 2) hsplit.2
      rwa [← hsplit.1] at h
    rw [hsplit_sum]
    have hneg : ∑ E ∈ Def, (charge H E - 2) = -(∑ E ∈ Def, (2 - charge H E)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hsum_eval : ∑ E ∈ H, (charge H E - 2) =
      ((shadow H).card : ℚ) + (Dset H).card - 2 * H.card := by
    rw [Finset.sum_sub_distrib, sum_charge_eq hH, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_eval] at hsum_ge
  have hQ : (2 * H.card : ℚ) ≤ ((shadow H).card + (Dset H).card : ℕ) := by
    push_cast; linarith
  exact_mod_cast hQ

/-- Exact rank-3 upper bound parameterized by `Sec3Hypotheses (Fin n)`. -/
theorem rank3_card_le_of_sec3 (n : ℕ) (hsec3 : Sec3Hypotheses (Fin n))
    (H : Finset (Finset (Fin n))) (hH : H.IsUniform 3) (hfree : ¬ H.HasRepeatedDisjointUnion) :
    H.card ≤ n.choose 2 := by
  have h1 := two_mul_card_le hsec3 hH hfree
  have h2 := card_shadow_le H
  have h3 := card_Dset_le H
  simp only [Fintype.card_fin] at h2 h3
  omega

/-- Forcing threshold upper bound for rank 3 parameterized by `Sec3Hypotheses (Fin n)`. -/
theorem forcingThreshold_three_le_of_sec3 (n : ℕ) (hsec3 : Sec3Hypotheses (Fin n)) :
    Erdos643.forcingThreshold n 3 ≤ n.choose 2 + 1 := by
  rw [Erdos643.forcingThreshold_le_iff]
  intro H hH hcard
  by_contra hfree
  have hle := rank3_card_le_of_sec3 n hsec3 H hH hfree
  omega

end Discharging

theorem sec3Hypotheses (V : Type*) [DecidableEq V] : Sec3Hypotheses V where
  h_deficient := fun hK => TriGraph.lem_deficient hK
  h_isolate_surplus := fun hK h2 => TriGraph.lem_isolate_surplus hK h2

theorem rank3_card_le (n : ℕ) (H : Finset (Finset (Fin n)))
    (hH : H.IsUniform 3) (hfree : ¬ H.HasRepeatedDisjointUnion) :
    H.card ≤ n.choose 2 :=
  rank3_card_le_of_sec3 n (sec3Hypotheses (Fin n)) H hH hfree

theorem forcingThreshold_three_le (n : ℕ) :
    Erdos643.forcingThreshold n 3 ≤ n.choose 2 + 1 :=
  forcingThreshold_three_le_of_sec3 n (sec3Hypotheses (Fin n))

open Asymptotics in
theorem forcingThreshold_three_isEquivalent :
    (fun n : ℕ => (Erdos643.forcingThreshold n 3 : ℝ)) ~[Filter.atTop]
      (fun n : ℕ => (n.choose 2 : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h_lo_tend : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - (2 : ℝ) / (n : ℝ)) Filter.atTop
        (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have h_hi_tend : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + (2 : ℝ) / (n : ℝ)) Filter.atTop
        (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h_lo_tend
    rw [add_zero] at h_hi_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_tend h_hi_tend ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hc2_eq : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        have h := Erdos643Case12.two_mul_choose_two_real n
        linarith
      have hc2_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        nlinarith
      have hc2_prev : (2 : ℝ) * ((n - 1).choose 2 : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
        have h := Erdos643Case12.two_mul_choose_two_real (n - 1)
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [hsub] at h
        linarith
      have hlo_nat : (n - 1).choose 2 + 1 ≤ Erdos643.forcingThreshold n 3 :=
        Erdos643Case12.forcingThreshold_ge_three_lower 3 (by omega) n (by omega)
      have hlo_real : ((n - 1).choose 2 : ℝ) ≤ (Erdos643.forcingThreshold n 3 : ℝ) := by
        have h : ((n - 1).choose 2 : ℝ) + 1 ≤ (Erdos643.forcingThreshold n 3 : ℝ) := by
          exact_mod_cast hlo_nat
        linarith
      dsimp only [Pi.div_apply]
      rw [le_div_iff₀ hc2_pos]
      have hmul : (1 - 2 / (n : ℝ)) * (n.choose 2 : ℝ) = ((n - 1).choose 2 : ℝ) := by
        field_simp
        nlinarith
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hc2_eq : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        have h := Erdos643Case12.two_mul_choose_two_real n
        linarith
      have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hc2_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by nlinarith
      have hhi_nat := forcingThreshold_three_le n
      have hhi_real : (Erdos643.forcingThreshold n 3 : ℝ) ≤ (n.choose 2 : ℝ) + 1 := by
        exact_mod_cast hhi_nat
      dsimp only [Pi.div_apply]
      rw [div_le_iff₀ hc2_pos]
      have h1 : (n : ℝ) ≤ 2 * (n.choose 2 : ℝ) := by nlinarith
      have h2 : (1 : ℝ) ≤ (2 : ℝ) / (n : ℝ) * (n.choose 2 : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
        linarith
      linarith
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have h := Erdos643Case12.two_mul_choose_two_real n
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : (0 : ℝ) < (n.choose 2 : ℝ) := by nlinarith
    exact ne_of_gt hpos

end Erdos643Rank3
end Mod_Rank3Sec4

end Erdos643
