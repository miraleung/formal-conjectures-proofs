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

public import Erdos620.Defs
public import Erdos620.GraphConst
public import Erdos620.ProbBase

/-!
# Independent-Set / Triangle-Free Calculation for Erdős Problem 620 (Upper Bound)

This module formalizes Lemma 3.4 and Claim 4.2 of the simplified Morris–Sahasrabudhe–Verstraëte
[MSV26] $s = 3$ upper-bound construction for the Erdős–Rogers function $f(n)$:

1. **Active vertex sets** (`activeSets`) and their pullback identification with `vset`.
2. **Equivariant tie-breaking triangle selection** (`pickColor`, `liftPerm`, `triHits`),
   2-transitivity counting on `Equiv.Perm {x // x ∈ I₀}` (`card_perm_pair_mem`), and the
   single-step hitting probability bound (`sum_triHits_le`).
3. **Random-ordering witness and reverse Markov** (Claim 4.2: `prefixX`, `stepGood`,
   `exists_witness_of_mem_QA`, `card_perm_after_ge`, `card_perm_many_stepGood_ge`).
4. **Inductive chain-rule bound** (`sum_all_stepGood_le`, `sum_many_stepGood_le`) and the main
   exported probability bound `prob_closed_and_triangleFree_le`.
-/

@[expose] public section

namespace Erdos620.Upper

/-! ### 1. Active Sets and Pullback Identification -/

/-- The active vertex set of row `j` in a coloring matrix `c : Fin m → Fin N → Option (Fin 3)`. -/
def activeSets {m N : ℕ} (c : Fin m → Fin N → Option (Fin 3)) (j : Fin m) : Finset (Fin N) :=
  Finset.univ.filter (fun u => (c j u).isSome)

/-- Membership characterization for `activeSets`. -/
theorem mem_activeSets {m N : ℕ} {c : Fin m → Fin N → Option (Fin 3)} {j : Fin m} {u : Fin N} :
    u ∈ activeSets c j ↔ (c j u).isSome := by
  simp [activeSets]

/-- The pullback of `activeSets cA` along `φA` agrees with the $A$-side `vset`. -/
theorem pullSets_activeSets_inl {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (j : Fin m) :
    pullSets φA (activeSets cA) j = vset φA φB cA cB (Sum.inl j) := by
  ext x
  simp [mem_pullSets, mem_activeSets, mem_vset_inl]

/-- The pullback of `activeSets cB` along `φB` agrees with the $B$-side `vset`. -/
theorem pullSets_activeSets_inr {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (j : Fin m) :
    pullSets φB (activeSets cB) j = vset φA φB cA cB (Sum.inr j) := by
  ext x
  simp [mem_pullSets, mem_activeSets, mem_vset_inr]

/-! ### 2. Equivariant Tie-Breaking and Single-Step Hitting Bound -/

/-- For a row `c : Fin N → Option (Fin 3)` and tie-breaker permutation
`τ : Equiv.Perm {x : Fin n // x ∈ I₀}`, picks the vertex `x ∈ I₀` of color `a` minimizing
`(τ x).1` in `Fin n` (if color `a` appears on `I₀`). -/
def pickColor {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (c : Fin N → Option (Fin 3)) (τ : Equiv.Perm {x : Fin n // x ∈ I₀}) (a : Fin 3) :
    Option {x : Fin n // x ∈ I₀} :=
  let S : Finset (Fin n) :=
    (Finset.univ.filter (fun x : {x : Fin n // x ∈ I₀} => c (φA x.1) = some a)).image
      (fun x => (τ x).1)
  if h : S.Nonempty then
    have hu : S.min' h ∈ I₀ := by
      have hm := Finset.min'_mem S h
      rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
      rw [← hx]
      exact (τ x).2
    some (τ.symm ⟨S.min' h, hu⟩)
  else
    none

/-- If `hasTriOn c (I₀.image φA)`, then `pickColor` returns `some x` with `c (φA x.1) = some a`
for every color `a : Fin 3`. -/
theorem pickColor_spec_of_hasTriOn {n N : ℕ} {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    {c : Fin N → Option (Fin 3)} {τ : Equiv.Perm {x : Fin n // x ∈ I₀}}
    (htri : hasTriOn c (I₀.image φA)) (a : Fin 3) :
    ∃ x : {x : Fin n // x ∈ I₀},
      pickColor φA I₀ c τ a = some x ∧ c (φA x.1) = some a := by
  obtain ⟨u, huImg, hcu⟩ := htri a
  rcases Finset.mem_image.mp huImg with ⟨x₀, hx₀, rfl⟩
  let F : Finset {x : Fin n // x ∈ I₀} :=
    Finset.univ.filter (fun x : {x : Fin n // x ∈ I₀} => c (φA x.1) = some a)
  let S : Finset (Fin n) := F.image (fun x => (τ x).1)
  have hS : S.Nonempty := by
    refine ⟨(τ ⟨x₀, hx₀⟩).1, Finset.mem_image.mpr ⟨⟨x₀, hx₀⟩, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩
  have hm := Finset.min'_mem S hS
  rcases Finset.mem_image.mp hm with ⟨y, hyF, hyEq⟩
  have hycol : c (φA y.1) = some a := (Finset.mem_filter.mp hyF).2
  have hu : S.min' hS ∈ I₀ := by
    rw [← hyEq]
    exact (τ y).2
  have hsub : (⟨S.min' hS, hu⟩ : {x : Fin n // x ∈ I₀}) = τ y := Subtype.ext hyEq.symm
  refine ⟨τ.symm ⟨S.min' hS, hu⟩, ?_, ?_⟩
  · unfold pickColor
    exact dite_eq_left hS
  · rw [hsub, Equiv.symm_apply_apply]
    exact hycol

open scoped Classical in
/-- Lift a permutation `σ` of `{x // x ∈ I₀}` to `Fin N` via `φA` (acting as identity outside
`I₀.image φA`). -/
noncomputable def liftPermFun {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (σ : Equiv.Perm {x : Fin n // x ∈ I₀}) (u : Fin N) : Fin N :=
  if h : ∃ x : {x : Fin n // x ∈ I₀}, φA x.1 = u then
    φA (σ (Classical.choose h)).1
  else
    u

/-- On `φA x.1` for `x ∈ I₀`, `liftPermFun` acts as `φA (σ x).1` when `φA` is injective on `I₀`. -/
theorem liftPermFun_apply_of_mem {n N : ℕ} {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (x : {x : Fin n // x ∈ I₀}) :
    liftPermFun φA I₀ σ (φA x.1) = φA (σ x).1 := by
  classical
  unfold liftPermFun
  have h : ∃ y : {x : Fin n // x ∈ I₀}, φA y.1 = φA x.1 := ⟨x, rfl⟩
  rw [dite_eq_left h]
  have hch : Classical.choose h = x :=
    Subtype.ext (hinj (Classical.choose h).2 x.2 (Classical.choose_spec h))
  rw [hch]

/-- `liftPermFun` lifts `σ : Equiv.Perm {x // x ∈ I₀}` to an `Equiv.Perm (Fin N)`. -/
noncomputable def liftPerm {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀}) :
    Equiv.Perm (Fin N) where
  toFun := liftPermFun φA I₀ σ
  invFun := liftPermFun φA I₀ σ.symm
  left_inv u := by
    classical
    by_cases h : ∃ x : {x : Fin n // x ∈ I₀}, φA x.1 = u
    · obtain ⟨x, rfl⟩ := h
      rw [liftPermFun_apply_of_mem hinj σ x, liftPermFun_apply_of_mem hinj σ.symm (σ x),
        Equiv.symm_apply_apply]
    · have h1 : liftPermFun φA I₀ σ u = u := by unfold liftPermFun; rw [dite_eq_right h]
      have h2 : liftPermFun φA I₀ σ.symm u = u := by unfold liftPermFun; rw [dite_eq_right h]
      rw [h1, h2]
  right_inv u := by
    classical
    by_cases h : ∃ x : {x : Fin n // x ∈ I₀}, φA x.1 = u
    · obtain ⟨x, rfl⟩ := h
      rw [liftPermFun_apply_of_mem hinj σ.symm x, liftPermFun_apply_of_mem hinj σ (σ.symm x),
        Equiv.apply_symm_apply]
    · have h1 : liftPermFun φA I₀ σ.symm u = u := by unfold liftPermFun; rw [dite_eq_right h]
      have h2 : liftPermFun φA I₀ σ u = u := by unfold liftPermFun; rw [dite_eq_right h]
      rw [h1, h2]

/-- Action of `σ : Equiv.Perm {x // x ∈ I₀}` on a coloring row `c : Fin N → Option (Fin 3)`. -/
noncomputable def actRow {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (c : Fin N → Option (Fin 3)) : Fin N → Option (Fin 3) :=
  fun u => c ((liftPerm φA I₀ hinj σ).symm u)

/-- Evaluation of `actRow` on `φA x.1` for `x ∈ I₀`. -/
theorem actRow_apply_of_mem {n N : ℕ} {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (c : Fin N → Option (Fin 3)) (x : {x : Fin n // x ∈ I₀}) :
    actRow φA I₀ hinj σ c (φA x.1) = c (φA (σ.symm x).1) := by
  unfold actRow
  change c (liftPermFun φA I₀ σ.symm (φA x.1)) = c (φA (σ.symm x).1)
  rw [liftPermFun_apply_of_mem hinj σ.symm x]

/-- `actRow` is an equivalence on `Fin N → Option (Fin 3)`. -/
noncomputable def actRowEquiv {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀}) :
    Equiv.Perm (Fin N → Option (Fin 3)) where
  toFun := actRow φA I₀ hinj σ
  invFun c u := c (liftPerm φA I₀ hinj σ u)
  left_inv c := by
    funext u
    simp [actRow]
  right_inv c := by
    funext u
    simp [actRow]

/-- `rowWeight` is invariant under `actRow`. -/
theorem rowWeight_actRow {n N : ℕ} (p : ℝ) {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (c : Fin N → Option (Fin 3)) :
    rowWeight p (actRow φA I₀ hinj σ c) = rowWeight p c := by
  unfold rowWeight actRow
  exact Equiv.prod_comp (liftPerm φA I₀ hinj σ).symm (fun u => optWeight p (c u))

/-- `hasTriOn` on `I₀.image φA` is invariant under `actRow`. -/
theorem hasTriOn_actRow_iff {n N : ℕ} {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (c : Fin N → Option (Fin 3)) :
    hasTriOn (actRow φA I₀ hinj σ c) (I₀.image φA) ↔ hasTriOn c (I₀.image φA) := by
  unfold hasTriOn
  constructor <;> intro h a
  · obtain ⟨u, huImg, hcu⟩ := h a
    rcases Finset.mem_image.mp huImg with ⟨x, hx, rfl⟩
    rw [actRow_apply_of_mem hinj σ c ⟨x, hx⟩] at hcu
    exact ⟨φA (σ.symm ⟨x, hx⟩).1, Finset.mem_image_of_mem φA (σ.symm ⟨x, hx⟩).2, hcu⟩
  · obtain ⟨u, huImg, hcu⟩ := h a
    rcases Finset.mem_image.mp huImg with ⟨x, hx, rfl⟩
    refine ⟨φA (σ ⟨x, hx⟩).1, Finset.mem_image_of_mem φA (σ ⟨x, hx⟩).2, ?_⟩
    rw [actRow_apply_of_mem hinj σ c (σ ⟨x, hx⟩), Equiv.symm_apply_apply]
    exact hcu

/-- Equivariance of `pickColor` under simultaneous action `(actRow σ c, σ.symm.trans τ)`. -/
theorem pickColor_actRow {n N : ℕ} {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ τ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (c : Fin N → Option (Fin 3)) (a : Fin 3) :
    pickColor φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) a =
      (pickColor φA I₀ c τ a).map σ := by
  let S₁ : Finset (Fin n) :=
    (Finset.univ.filter (fun x : {x : Fin n // x ∈ I₀} =>
      actRow φA I₀ hinj σ c (φA x.1) = some a)).image (fun x => ((σ.symm.trans τ) x).1)
  let S₀ : Finset (Fin n) :=
    (Finset.univ.filter (fun x : {x : Fin n // x ∈ I₀} =>
      c (φA x.1) = some a)).image (fun x => (τ x).1)
  have hSeq : S₁ = S₀ := by
    ext u
    simp only [S₁, S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hcx, rfl⟩
      rw [actRow_apply_of_mem hinj σ c x] at hcx
      exact ⟨σ.symm x, hcx, rfl⟩
    · rintro ⟨y, hcy, rfl⟩
      refine ⟨σ y, ?_, ?_⟩
      · rw [actRow_apply_of_mem hinj σ c (σ y), Equiv.symm_apply_apply]
        exact hcy
      · simp
  unfold pickColor
  change (if h : S₁.Nonempty then
      some ((σ.symm.trans τ).symm ⟨S₁.min' h, _⟩)
    else none) =
    (if h : S₀.Nonempty then
      some (τ.symm ⟨S₀.min' h, _⟩)
    else none).map σ
  by_cases h0 : S₀.Nonempty
  · have h1 : S₁.Nonempty := hSeq.symm ▸ h0
    rw [dite_eq_left h1, dite_eq_left h0]
    simp only [Option.map_some, Option.some.injEq]
    have hmin : S₁.min' h1 = S₀.min' h0 := by
      congr 1
    have hsub : (⟨S₁.min' h1, (by
      have hm := Finset.min'_mem S₁ h1
      rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
      rw [← hx]
      exact ((σ.symm.trans τ) x).2)⟩ : {x : Fin n // x ∈ I₀}) =
      ⟨S₀.min' h0, (by
      have hm := Finset.min'_mem S₀ h0
      rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
      rw [← hx]
      exact (τ x).2)⟩ := Subtype.ext hmin
    rw [hsub]
    simp
  · have h1 : ¬ S₁.Nonempty := hSeq.symm ▸ h0
    rw [dite_eq_right h1, dite_eq_right h0]
    rfl

/-- Event that row `c` displays all three colors on `I₀.image φA` and the tie-broken triangle
picked by `pickColor` has at least one ordered pair in `X`. -/
def triHits {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (c : Fin N → Option (Fin 3)) (τ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (X : Finset (Fin n × Fin n)) : Prop :=
  hasTriOn c (I₀.image φA) ∧
    ∃ a b : Fin 3, ∃ x y : {x : Fin n // x ∈ I₀},
      pickColor φA I₀ c τ a = some x ∧
      pickColor φA I₀ c τ b = some y ∧
      (x.1, y.1) ∈ X

/-- Exact 2-transitivity counting identity for `Equiv.Perm {x // x ∈ I₀}`: for any distinct
`x, y ∈ I₀` and any `X ⊆ I₀.offDiag`, the fraction of permutations sending `(x, y)` into `X` is
`|X| / (k (k - 1))`. -/
theorem card_perm_pair_mem {n k : ℕ} {I₀ : Finset (Fin n)} (hI₀ : I₀.card = k)
    (x y : {x : Fin n // x ∈ I₀}) (hxy : x ≠ y)
    (X : Finset (Fin n × Fin n)) (hX : X ⊆ I₀.offDiag) :
    (Finset.univ.filter (fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
      ((σ x).1, (σ y).1) ∈ X)).card * (k * (k - 1)) =
      X.card * Fintype.card (Equiv.Perm {x : Fin n // x ∈ I₀}) := by
  let F : Fin n × Fin n → Finset (Equiv.Perm {x : Fin n // x ∈ I₀}) :=
    fun p => Finset.univ.filter (fun σ => ((σ x).1, (σ y).1) = p)
  have hfiber_eq : ∀ p ∈ I₀.offDiag, ∀ q ∈ I₀.offDiag, (F p).card = (F q).card := by
    intro p hp q hq
    rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hpne⟩
    rcases Finset.mem_offDiag.mp hq with ⟨hq1, hq2, hqne⟩
    let p₁ : {x : Fin n // x ∈ I₀} := ⟨p.1, hp1⟩
    let p₂ : {x : Fin n // x ∈ I₀} := ⟨p.2, hp2⟩
    let q₁ : {x : Fin n // x ∈ I₀} := ⟨q.1, hq1⟩
    let q₂ : {x : Fin n // x ∈ I₀} := ⟨q.2, hq2⟩
    have hp12 : p₁ ≠ p₂ := fun h => hpne (congrArg Subtype.val h)
    have hq12 : q₁ ≠ q₂ := fun h => hqne (congrArg Subtype.val h)
    let e₁ : Equiv.Perm {x : Fin n // x ∈ I₀} := Equiv.swap p₁ q₁
    let e₂ : Equiv.Perm {x : Fin n // x ∈ I₀} := Equiv.swap (e₁ p₂) q₂
    let e : Equiv.Perm {x : Fin n // x ∈ I₀} := e₁.trans e₂
    have he1 : e p₁ = q₁ := by
      dsimp only [e, e₂]
      have he1p1 : e₁ p₁ = q₁ := Equiv.swap_apply_left p₁ q₁
      rw [Equiv.trans_apply, he1p1]
      have hne1 : q₁ ≠ e₁ p₂ := by
        intro hEq
        apply hp12
        exact e₁.injective (he1p1.trans hEq)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hq12
    have he2 : e p₂ = q₂ := by
      dsimp only [e, e₂]
      rw [Equiv.trans_apply]
      exact Equiv.swap_apply_left (e₁ p₂) q₂
    refine Finset.card_nbij (fun σ => σ.trans e) ?_ ?_ ?_
    · intro σ hσ
      have hpair : ((σ x).1, (σ y).1) = p := (Finset.mem_filter.mp hσ).2
      have hσx : σ x = p₁ := Subtype.ext (congrArg Prod.fst hpair)
      have hσy : σ y = p₂ := Subtype.ext (congrArg Prod.snd hpair)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext <;> simp [hσx, hσy, he1, he2, q₁, q₂]
    · intro σ₁ _ σ₂ _ hEq
      apply Equiv.ext
      intro z
      apply e.injective
      exact congrArg (fun π => π z) hEq
    · intro σ hσ
      have hpair : ((σ x).1, (σ y).1) = q := (Finset.mem_filter.mp hσ).2
      have hσx : σ x = q₁ := Subtype.ext (congrArg Prod.fst hpair)
      have hσy : σ y = q₂ := Subtype.ext (congrArg Prod.snd hpair)
      refine ⟨σ.trans e.symm, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 : e.symm q₁ = p₁ := (Equiv.symm_apply_eq e).mpr he1.symm
        have h2 : e.symm q₂ = p₂ := (Equiv.symm_apply_eq e).mpr he2.symm
        ext <;> simp [hσx, hσy, h1, h2, p₁, p₂]
      · ext z
        simp
  let p₀ : Fin n × Fin n := (x.1, y.1)
  have hp₀ : p₀ ∈ I₀.offDiag :=
    Finset.mem_offDiag.mpr ⟨x.2, y.2, fun h => hxy (Subtype.ext h)⟩
  have hcount : ∀ S : Finset (Fin n × Fin n), S ⊆ I₀.offDiag →
      (Finset.univ.filter (fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
        ((σ x).1, (σ y).1) ∈ S)).card = S.card * (F p₀).card := by
    intro S hS
    rw [Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
        ((σ x).1, (σ y).1)) (t := S) (fun σ hσ => (Finset.mem_filter.mp hσ).2)]
    have hterm : ∀ p ∈ S,
        ∑ σ ∈ (Finset.univ.filter (fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
          ((σ x).1, (σ y).1) ∈ S)).filter (fun σ => ((σ x).1, (σ y).1) = p), 1 =
        (F p₀).card := by
      intro p hp
      have hfilt : (Finset.univ.filter (fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
          ((σ x).1, (σ y).1) ∈ S)).filter (fun σ => ((σ x).1, (σ y).1) = p) = F p := by
        ext σ
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h ▸ hp, h⟩
      rw [hfilt, ← Finset.card_eq_sum_ones]
      exact hfiber_eq p (hS hp) p₀ hp₀
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hXcount := hcount X hX
  have hallcount := hcount I₀.offDiag Finset.Subset.rfl
  have hall_univ : Finset.univ.filter (fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
      ((σ x).1, (σ y).1) ∈ I₀.offDiag) = Finset.univ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Finset.mem_offDiag]
    exact ⟨(σ x).2, (σ y).2, fun h => hxy (σ.injective (Subtype.ext h))⟩
  rw [hall_univ, Finset.card_univ] at hallcount
  have hoff_card : I₀.offDiag.card = k * (k - 1) := by
    rw [Finset.offDiag_card, hI₀, Nat.mul_sub_one]
  rw [hoff_card] at hallcount
  rw [hXcount, hallcount]
  ring

/-- Single-step hitting bound: for any fixed symmetric `X ⊆ I₀.offDiag` with `|X| ≤ β k²`,
the `rowWeight`-weighted average over `(τ, c)` of `triHits c τ X` is at most `6 β`. -/
theorem sum_triHits_le {n N k : ℕ} (hk : 2 ≤ k)
    {p β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {φA : Fin n → Fin N} {I₀ : Finset (Fin n)} (hI₀ : I₀.card = k)
    (hinj : Set.InjOn φA (I₀ : Set (Fin n)))
    {X : Finset (Fin n × Fin n)} (hX_sub : X ⊆ I₀.offDiag)
    (hX_symm : ∀ u v, (u, v) ∈ X → (v, u) ∈ X)
    (hX_card : (X.card : ℝ) ≤ β * (k : ℝ) ^ 2) :
    open scoped Classical in
    ∑ τ : Equiv.Perm {x : Fin n // x ∈ I₀},
      ∑ c : Fin N → Option (Fin 3),
        (if triHits φA I₀ c τ X then rowWeight p c else 0)
    ≤ (Fintype.card (Equiv.Perm {x : Fin n // x ∈ I₀}) : ℝ) * (6 * β) := by
  classical
  let G := Equiv.Perm {x : Fin n // x ∈ I₀}
  let g : ℕ := Fintype.card G
  have hg_pos : (0 : ℝ) < (g : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := G)
  have hk_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hk_cast : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hratio : 3 * (X.card : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 6 * β := by
    rw [div_le_iff₀ hk_pos]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsq : (k : ℝ) ^ 2 ≤ 2 * ((k : ℝ) * ((k : ℝ) - 1)) := by nlinarith
    have hβ0 : 0 ≤ β := by
      have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
      have hX0 : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    nlinarith
  -- Step 1: For each σ : G, reindex (τ, c) by (σ.symm.trans τ, actRow σ c).
  have hreindex : ∀ σ : G,
      ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
        (if triHits φA I₀ c τ X then rowWeight p c else 0) =
      ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
        (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X then rowWeight p c else 0) := by
    intro σ
    let eτ : Equiv.Perm G :=
      { toFun := fun τ => σ.symm.trans τ
        invFun := fun τ => σ.trans τ
        left_inv := fun τ => by ext z; simp
        right_inv := fun τ => by ext z; simp }
    rw [← Equiv.sum_comp eτ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Equiv.sum_comp (actRowEquiv φA I₀ hinj σ)]
    refine Finset.sum_congr rfl fun c _ => ?_
    change (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
        then rowWeight p (actRow φA I₀ hinj σ c) else 0) = _
    rw [rowWeight_actRow p hinj σ c]
  -- Step 2: Average over all σ : G and bound the inner σ-sum for each fixed (τ, c).
  have hmul_le :
      (g : ℝ) * (∑ τ : G, ∑ c : Fin N → Option (Fin 3),
        (if triHits φA I₀ c τ X then rowWeight p c else 0)) ≤
      (g : ℝ) * ((g : ℝ) * (6 * β)) := by
    have hlhs :
        (g : ℝ) * (∑ τ : G, ∑ c : Fin N → Option (Fin 3),
          (if triHits φA I₀ c τ X then rowWeight p c else 0)) =
        ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
          ∑ σ : G, (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
            then rowWeight p c else 0) := by
      calc
        (g : ℝ) * (∑ τ : G, ∑ c : Fin N → Option (Fin 3),
            (if triHits φA I₀ c τ X then rowWeight p c else 0))
          = ∑ _σ : G, ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
              (if triHits φA I₀ c τ X then rowWeight p c else 0) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ σ : G, ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
              (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
                then rowWeight p c else 0) :=
              Finset.sum_congr rfl fun σ _ => hreindex σ
        _ = ∑ τ : G, ∑ σ : G, ∑ c : Fin N → Option (Fin 3),
              (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
                then rowWeight p c else 0) := Finset.sum_comm
        _ = ∑ τ : G, ∑ c : Fin N → Option (Fin 3), ∑ σ : G,
              (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
                then rowWeight p c else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hlhs]
    have hinner : ∀ τ : G, ∀ c : Fin N → Option (Fin 3),
        ∑ σ : G, (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
            then rowWeight p c else 0) ≤
          rowWeight p c * ((g : ℝ) * (6 * β)) := by
      intro τ c
      have hrw : 0 ≤ rowWeight p c := rowWeight_nonneg hp0 hp1 c
      by_cases htri : hasTriOn c (I₀.image φA)
      · obtain ⟨v0, hv0, hc0⟩ := pickColor_spec_of_hasTriOn (τ := τ) htri 0
        obtain ⟨v1, hv1, hc1⟩ := pickColor_spec_of_hasTriOn (τ := τ) htri 1
        obtain ⟨v2, hv2, hc2⟩ := pickColor_spec_of_hasTriOn (τ := τ) htri 2
        have h01 : v0 ≠ v1 := by
          intro h; rw [h, hc1] at hc0; simp at hc0
        have h02 : v0 ≠ v2 := by
          intro h; rw [h, hc2] at hc0; simp at hc0
        have h12 : v1 ≠ v2 := by
          intro h; rw [h, hc2] at hc1; simp at hc1
        let A01 : Finset G := Finset.univ.filter fun σ : G => ((σ v0).1, (σ v1).1) ∈ X
        let A02 : Finset G := Finset.univ.filter fun σ : G => ((σ v0).1, (σ v2).1) ∈ X
        let A12 : Finset G := Finset.univ.filter fun σ : G => ((σ v1).1, (σ v2).1) ∈ X
        have hsub_hit : Finset.univ.filter (fun σ : G =>
            triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X) ⊆
            A01 ∪ A02 ∪ A12 := by
          intro σ hσ
          rcases (Finset.mem_filter.mp hσ).2 with ⟨_, a, b, x, y, hx, hy, hxyX⟩
          rw [pickColor_actRow hinj σ τ c a] at hx
          rw [pickColor_actRow hinj σ τ c b] at hy
          have hpick : ∀ d : Fin 3, ∀ z : {x : Fin n // x ∈ I₀},
              (pickColor φA I₀ c τ d).map σ = some z →
              z = σ (match d with | 0 => v0 | 1 => v1 | 2 => v2) := by
            intro d z hz
            match d with
            | ⟨0, _⟩ =>
              change (pickColor φA I₀ c τ 0).map σ = some z at hz
              rw [hv0] at hz; exact (Option.some.inj hz).symm
            | ⟨1, _⟩ =>
              change (pickColor φA I₀ c τ 1).map σ = some z at hz
              rw [hv1] at hz; exact (Option.some.inj hz).symm
            | ⟨2, _⟩ =>
              change (pickColor φA I₀ c τ 2).map σ = some z at hz
              rw [hv2] at hz; exact (Option.some.inj hz).symm
          have hx' := hpick a x hx
          have hy' := hpick b y hy
          have hne_xy : x.1 ≠ y.1 := (Finset.mem_offDiag.mp (hX_sub hxyX)).2.2
          rw [hx', hy'] at hxyX hne_xy
          fin_cases a <;> fin_cases b
          · exact absurd rfl hne_xy
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxyX⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxyX⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX_symm _ _ hxyX⟩))
          · exact absurd rfl hne_xy
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxyX⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX_symm _ _ hxyX⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX_symm _ _ hxyX⟩)
          · exact absurd rfl hne_xy
        have hcard_union :
            (Finset.univ.filter (fun σ : G =>
              triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X)).card ≤
            A01.card + A02.card + A12.card := by
          calc
            (Finset.univ.filter (fun σ : G =>
                triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X)).card
              ≤ (A01 ∪ A02 ∪ A12).card := Finset.card_le_card hsub_hit
            _ ≤ (A01 ∪ A02).card + A12.card := Finset.card_union_le _ _
            _ ≤ A01.card + A02.card + A12.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        have hA01 : (A01.card : ℝ) = (X.card : ℝ) * (g : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          have h := card_perm_pair_mem hI₀ v0 v1 h01 X hX_sub
          have hr : (A01.card : ℝ) * ((k * (k - 1) : ℕ) : ℝ) = (X.card : ℝ) * (g : ℝ) := by
            exact_mod_cast h
          rw [hk_cast] at hr
          exact eq_div_of_mul_eq (ne_of_gt hk_pos) hr
        have hA02 : (A02.card : ℝ) = (X.card : ℝ) * (g : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          have h := card_perm_pair_mem hI₀ v0 v2 h02 X hX_sub
          have hr : (A02.card : ℝ) * ((k * (k - 1) : ℕ) : ℝ) = (X.card : ℝ) * (g : ℝ) := by
            exact_mod_cast h
          rw [hk_cast] at hr
          exact eq_div_of_mul_eq (ne_of_gt hk_pos) hr
        have hA12 : (A12.card : ℝ) = (X.card : ℝ) * (g : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          have h := card_perm_pair_mem hI₀ v1 v2 h12 X hX_sub
          have hr : (A12.card : ℝ) * ((k * (k - 1) : ℕ) : ℝ) = (X.card : ℝ) * (g : ℝ) := by
            exact_mod_cast h
          rw [hk_cast] at hr
          exact eq_div_of_mul_eq (ne_of_gt hk_pos) hr
        have hsum_eq :
            ∑ σ : G, (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
              then rowWeight p c else 0) =
            ((Finset.univ.filter (fun σ : G =>
              triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X)).card : ℝ) *
              rowWeight p c := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_eq]
        have hcard_real :
            ((Finset.univ.filter (fun σ : G =>
              triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X)).card : ℝ) ≤
            (g : ℝ) * (6 * β) := by
          have hcast : ((Finset.univ.filter (fun σ : G =>
              triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X)).card : ℝ) ≤
              (A01.card : ℝ) + (A02.card : ℝ) + (A12.card : ℝ) := by
            exact_mod_cast hcard_union
          have h3eq : (A01.card : ℝ) + (A02.card : ℝ) + (A12.card : ℝ) =
              (g : ℝ) * (3 * (X.card : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) := by
            rw [hA01, hA02, hA12]
            ring
          have hmul : (g : ℝ) * (3 * (X.card : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ≤
              (g : ℝ) * (6 * β) :=
            mul_le_mul_of_nonneg_left hratio (le_of_lt hg_pos)
          linarith
        have := mul_le_mul_of_nonneg_right hcard_real hrw
        linarith
      · have hzero : ∀ σ : G,
            ¬ triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X := by
          intro σ hhit
          exact htri ((hasTriOn_actRow_iff hinj σ c).mp hhit.1)
        have hsum0 :
            ∑ σ : G, (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
              then rowWeight p c else 0) = 0 := by
          refine Finset.sum_eq_zero fun σ _ => ite_eq_right (hzero σ)
        rw [hsum0]
        have hβ0 : 0 ≤ β := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
          have hX0 : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
          nlinarith
        exact mul_nonneg hrw (mul_nonneg (le_of_lt hg_pos) (by linarith))
    calc
      ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
          ∑ σ : G, (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
            then rowWeight p c else 0)
        ≤ ∑ τ : G, ∑ c : Fin N → Option (Fin 3), rowWeight p c * ((g : ℝ) * (6 * β)) := by
            refine Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun c _ => hinner τ c
      _ = ∑ _τ : G, (∑ c : Fin N → Option (Fin 3), rowWeight p c) * ((g : ℝ) * (6 * β)) := by
            refine Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
      _ = (g : ℝ) * ((g : ℝ) * (6 * β)) := by
            simp_rw [sum_rowWeight p N, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rfl
  exact le_of_mul_le_mul_left hmul_le hg_pos

/-! ### 3. Random Ordering Witness & Reverse Markov (Claim 4.2) -/

open scoped Classical in
/-- The closed off-diagonal pairs in `I₀` generated by all $B$-blocks together with the $A$-blocks
appearing strictly before position `t` in the ordering `π : Equiv.Perm (Fin m)`. -/
noncomputable def prefixX {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n))
    (cA : Fin m → Fin N → Option (Fin 3)) (π : Equiv.Perm (Fin m)) (t : Fin m) :
    Finset (Fin n × Fin n) :=
  closedOffDiag (pullSets φB (activeSets cB)) I₀ ∪
  closedOffDiag (fun s : {s : Fin m // s < t} => pullSets φA (activeSets cA) (π s.1)) I₀

/-- `prefixX` is always a subset of `I₀.offDiag`. -/
theorem prefixX_subset_offDiag {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n))
    (cA : Fin m → Fin N → Option (Fin 3)) (π : Equiv.Perm (Fin m)) (t : Fin m) :
    prefixX φA φB cB I₀ cA π t ⊆ I₀.offDiag := by
  intro p hp
  unfold prefixX at hp
  rcases Finset.mem_union.mp hp with h1 | h2
  · rw [mem_closedOffDiag] at h1
    exact Finset.mem_offDiag.mpr ⟨h1.1, h1.2.1, h1.2.2.1⟩
  · rw [mem_closedOffDiag] at h2
    exact Finset.mem_offDiag.mpr ⟨h2.1, h2.2.1, h2.2.2.1⟩

/-- `prefixX` is symmetric. -/
theorem prefixX_symm {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n))
    (cA : Fin m → Fin N → Option (Fin 3)) (π : Equiv.Perm (Fin m)) (t : Fin m)
    {u v : Fin n} (h : (u, v) ∈ prefixX φA φB cB I₀ cA π t) :
    (v, u) ∈ prefixX φA φB cB I₀ cA π t := by
  unfold prefixX at h ⊢
  rcases Finset.mem_union.mp h with h1 | h2
  · exact Finset.mem_union_left _ (closedOffDiag_symm h1)
  · exact Finset.mem_union_right _ (closedOffDiag_symm h2)

/-- `prefixX` is contained in the full union of $A$- and $B$-closed pairs. -/
theorem prefixX_subset_all {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n))
    (cA : Fin m → Fin N → Option (Fin 3)) (π : Equiv.Perm (Fin m)) (t : Fin m) :
    prefixX φA φB cB I₀ cA π t ⊆
      closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
      closedOffDiag (pullSets φB (activeSets cB)) I₀ := by
  unfold prefixX
  refine Finset.union_subset Finset.subset_union_right ?_
  refine Finset.Subset.trans ?_ Finset.subset_union_left
  exact closedOffDiag_mono_sets fun s => ⟨π s.1, Finset.Subset.rfl⟩

/-- `prefixX ... t` depends only on the rows `cA (π s)` with `s < t`. -/
theorem prefixX_congr {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n))
    {cA₁ cA₂ : Fin m → Fin N → Option (Fin 3)} (π : Equiv.Perm (Fin m)) (t : Fin m)
    (heq : ∀ s : Fin m, s < t → cA₁ (π s) = cA₂ (π s)) :
    prefixX φA φB cB I₀ cA₁ π t = prefixX φA φB cB I₀ cA₂ π t := by
  unfold prefixX
  congr 1
  have hfun : (fun s : {s : Fin m // s < t} => pullSets φA (activeSets cA₁) (π s.1)) =
      (fun s : {s : Fin m // s < t} => pullSets φA (activeSets cA₂) (π s.1)) := by
    funext s
    ext x
    simp [pullSets, activeSets, heq s.1 s.2]
  rw [hfun]

/-- Step-`t` hitting event along ordering `π`: the prefix closed set has size at most `β k²` and
the triangle chosen in row `π t` hits `prefixX ... t`. -/
def stepGood {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n)) (β : ℝ) (k : ℕ)
    (cA : Fin m → Fin N → Option (Fin 3))
    (τ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀})
    (π : Equiv.Perm (Fin m)) (t : Fin m) : Prop :=
  ((prefixX φA φB cB I₀ cA π t).card : ℝ) ≤ β * (k : ℝ) ^ 2 ∧
    triHits φA I₀ (cA (π t)) (τ (π t)) (prefixX φA φB cB I₀ cA π t)

/-- `stepGood ... t` depends only on `(cA (π s), τ (π s))` for `s ≤ t`. -/
theorem stepGood_congr {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n)) (β : ℝ) (k : ℕ)
    {cA₁ cA₂ : Fin m → Fin N → Option (Fin 3)}
    {τ₁ τ₂ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀}}
    (π : Equiv.Perm (Fin m)) (t : Fin m)
    (heqC : ∀ s : Fin m, s ≤ t → cA₁ (π s) = cA₂ (π s))
    (heqT : τ₁ (π t) = τ₂ (π t)) :
    stepGood φA φB cB I₀ β k cA₁ τ₁ π t ↔ stepGood φA φB cB I₀ β k cA₂ τ₂ π t := by
  unfold stepGood
  have hp : prefixX φA φB cB I₀ cA₁ π t = prefixX φA φB cB I₀ cA₂ π t :=
    prefixX_congr φA φB cB I₀ π t (fun s hs => heqC s (le_of_lt hs))
  rw [hp, heqC t le_rfl, heqT]

/-- Deterministic witness per active triangle row `j ∈ QA cA (I₀.image φA)`: if `I₀` is
triangle-free in `msvGraph` and has at most `β k²` total closed pairs, then there exists a witness
set `W ⊆ Fin m` of size at most 2 not containing `j` such that whenever `j` appears after all of `W`
in `π`, `stepGood` holds at position `π.symm j`. -/
theorem exists_witness_of_mem_QA {n N m k : ℕ}
    {φA φB : Fin n → Fin N} {cA cB : Fin m → Fin N → Option (Fin 3)}
    {I₀ : Finset (Fin n)} {β : ℝ}
    (hcf : (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3)
    (hclosed : ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
      closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2)
    (τ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀})
    {j : Fin m} (hj : j ∈ QA cA (I₀.image φA)) :
    ∃ W : Finset (Fin m), j ∉ W ∧ W.card ≤ 2 ∧
      ∀ π : Equiv.Perm (Fin m),
        (∀ w ∈ W, π.symm w < π.symm j) →
        stepGood φA φB cB I₀ β k cA τ π (π.symm j) := by
  have htri : hasTriOn (cA j) (I₀.image φA) := (Finset.mem_filter.mp hj).2
  obtain ⟨v0, hv0, hc0⟩ := pickColor_spec_of_hasTriOn (τ := τ j) htri 0
  obtain ⟨v1, hv1, hc1⟩ := pickColor_spec_of_hasTriOn (τ := τ j) htri 1
  obtain ⟨v2, hv2, hc2⟩ := pickColor_spec_of_hasTriOn (τ := τ j) htri 2
  have h01 : v0.1 ≠ v1.1 := by
    intro h; rw [h, hc1] at hc0; simp at hc0
  have h02 : v0.1 ≠ v2.1 := by
    intro h; rw [h, hc2] at hc0; simp at hc0
  have h12 : v1.1 ≠ v2.1 := by
    intro h; rw [h, hc2] at hc1; simp at hc1
  let S3 : Finset (Fin n) := {v0.1, v1.1, v2.1}
  have hS3_sub : (S3 : Set (Fin n)) ⊆ (I₀ : Set (Fin n)) := by
    intro u hu
    simp only [S3, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact v0.2
    · exact v1.2
    · exact v2.2
  have hS3_card : S3.card = 3 := by
    dsimp only [S3]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hnot_clique : ¬ (msvGraph φA φB cA cB).IsNClique 3 S3 := hcf hS3_sub
  -- At least one pair among {v0, v1, v2} is non-adjacent in msvGraph.
  have hmissing :
      ∃ a b : Fin 3, ∃ x y : {x : Fin n // x ∈ I₀},
        pickColor φA I₀ (cA j) (τ j) a = some x ∧
        pickColor φA I₀ (cA j) (τ j) b = some y ∧
        jAdj φA φB cA cB (Sum.inl j) x.1 y.1 ∧
        ¬ (msvGraph φA φB cA cB).Adj x.1 y.1 := by
    by_contra hall
    push Not at hall
    apply hnot_clique
    refine ⟨?_, hS3_card⟩
    intro u hu v hv huv
    have h01_adj : (msvGraph φA φB cA cB).Adj v0.1 v1.1 :=
      hall 0 1 v0 v1 hv0 hv1 ⟨0, 1, hc0, hc1, by decide⟩
    have h02_adj : (msvGraph φA φB cA cB).Adj v0.1 v2.1 :=
      hall 0 2 v0 v2 hv0 hv2 ⟨0, 2, hc0, hc2, by decide⟩
    have h12_adj : (msvGraph φA φB cA cB).Adj v1.1 v2.1 :=
      hall 1 2 v1 v2 hv1 hv2 ⟨1, 2, hc1, hc2, by decide⟩
    simp only [S3, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact h01_adj
    · exact h02_adj
    · exact (msvGraph φA φB cA cB).symm.symm _ _ h01_adj
    · exact absurd rfl huv
    · exact h12_adj
    · exact (msvGraph φA φB cA cB).symm.symm _ _ h02_adj
    · exact (msvGraph φA φB cA cB).symm.symm _ _ h12_adj
    · exact absurd rfl huv
  obtain ⟨a, b, x, y, hx, hy, hjAdj, hdel⟩ := hmissing
  have hne : x.1 ≠ y.1 := jAdj_ne hjAdj
  have hprefix_card : ∀ π : Equiv.Perm (Fin m),
      ((prefixX φA φB cB I₀ cA π (π.symm j)).card : ℝ) ≤ β * (k : ℝ) ^ 2 := by
    intro π
    have hle : (prefixX φA φB cB I₀ cA π (π.symm j)).card ≤
        (closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
          closedOffDiag (pullSets φB (activeSets cB)) I₀).card :=
      Finset.card_le_card (prefixX_subset_all φA φB cB I₀ cA π (π.symm j))
    exact le_trans (by exact_mod_cast hle) hclosed
  have hmem_to_step : ∀ π : Equiv.Perm (Fin m),
      (x.1, y.1) ∈ prefixX φA φB cB I₀ cA π (π.symm j) →
      stepGood φA φB cB I₀ β k cA τ π (π.symm j) := by
    intro π hxyP
    refine ⟨hprefix_card π, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact ⟨htri, a, b, x, y, hx, hy, hxyP⟩
  rcases deleted_A_edge_witness hjAdj hdel with
    ⟨l, hxl, hyl⟩ |
    ⟨j', hj'ne, hxj', hyj'⟩ |
    ⟨l1, l2, z, hxl1, hzl1, hzl2, hyl2⟩ |
    ⟨j1, j2, hj1ne, hj2ne, _, z, hxj1, hzj1, hzj2, hyj2⟩
  · -- Case 1: covered by a single B-block l.
    refine ⟨∅, by simp, by simp, fun π _ => hmem_to_step π ?_⟩
    rw [← pullSets_activeSets_inr φA φB cA cB l] at hxl hyl
    exact Finset.mem_union_left _ (mem_closedOffDiag_of_mem_same x.2 y.2 hne hxl hyl)
  · -- Case 2: covered by another A-block j' ≠ j.
    refine ⟨{j'}, by simp [hj'ne.symm], by simp, fun π hord => hmem_to_step π ?_⟩
    have hj'lt : π.symm j' < π.symm j := hord j' (Finset.mem_singleton_self j')
    rw [← pullSets_activeSets_inl φA φB cA cB j'] at hxj' hyj'
    refine Finset.mem_union_right _
      (mem_closedOffDiag_of_mem_same (α := ⟨π.symm j', hj'lt⟩) x.2 y.2 hne ?_ ?_)
    · simpa [Equiv.apply_symm_apply] using hxj'
    · simpa [Equiv.apply_symm_apply] using hyj'
  · -- Case 3: 2-step walk through B-blocks l1, l2.
    refine ⟨∅, by simp, by simp, fun π _ => hmem_to_step π ?_⟩
    rw [← pullSets_activeSets_inr φA φB cA cB l1] at hxl1 hzl1
    rw [← pullSets_activeSets_inr φA φB cA cB l2] at hzl2 hyl2
    exact Finset.mem_union_left _ (mem_closedOffDiag_of_two_step x.2 y.2 hne hxl1 hzl1 hzl2 hyl2)
  · -- Case 4: 2-step walk through A-blocks j1, j2 ≠ j.
    refine ⟨{j1, j2}, ?_, ?_, fun π hord => hmem_to_step π ?_⟩
    · simp [hj1ne.symm, hj2ne.symm]
    · exact le_trans (Finset.card_insert_le _ _) (by simp)
    · have hj1lt : π.symm j1 < π.symm j := hord j1 (by simp)
      have hj2lt : π.symm j2 < π.symm j := hord j2 (by simp)
      rw [← pullSets_activeSets_inl φA φB cA cB j1] at hxj1 hzj1
      rw [← pullSets_activeSets_inl φA φB cA cB j2] at hzj2 hyj2
      refine Finset.mem_union_right _
        (mem_closedOffDiag_of_two_step (z := z) (α := ⟨π.symm j1, hj1lt⟩) (β := ⟨π.symm j2, hj2lt⟩)
          x.2 y.2 hne ?_ ?_ ?_ ?_)
      · simpa [Equiv.apply_symm_apply] using hxj1
      · simpa [Equiv.apply_symm_apply] using hzj1
      · simpa [Equiv.apply_symm_apply] using hzj2
      · simpa [Equiv.apply_symm_apply] using hyj2

/-- At least a `1/3` fraction of permutations `π : Equiv.Perm (Fin m)` place `j` after every
element of a set `W` of size at most `2` not containing `j`. -/
theorem card_perm_after_ge {m : ℕ} (j : Fin m) (W : Finset (Fin m))
    (hjW : j ∉ W) (hW : W.card ≤ 2) :
    Fintype.card (Equiv.Perm (Fin m)) ≤
      3 * (Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
        ∀ w ∈ W, π.symm w < π.symm j)).card := by
  let U : Finset (Fin m) := insert j W
  have hU_card : U.card ≤ 3 := by
    rw [Finset.card_insert_of_notMem hjW]
    omega
  let A : Fin m → Finset (Equiv.Perm (Fin m)) := fun u =>
    Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ w ∈ U, w ≠ u → π.symm w < π.symm u)
  have hAj : A j = Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
      ∀ w ∈ W, π.symm w < π.symm j) := by
    ext π
    simp only [A, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h w hw
      have hne : w ≠ j := fun hEq => hjW (hEq ▸ hw)
      exact h w (Or.inr hw) hne
    · intro h w hw hne
      rcases hw with rfl | hw
      · exact absurd rfl hne
      · exact h w hw
  have hcover : (Finset.univ : Finset (Equiv.Perm (Fin m))) ⊆ U.biUnion A := by
    intro π _
    have hUne : (U.image π.symm).Nonempty :=
      ⟨π.symm j, Finset.mem_image_of_mem π.symm (Finset.mem_insert_self j W)⟩
    have hM_mem := Finset.max'_mem (U.image π.symm) hUne
    rcases Finset.mem_image.mp hM_mem with ⟨u, huU, huEq⟩
    refine Finset.mem_biUnion.mpr ⟨u, huU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro w hwU hwu
    have hle : π.symm w ≤ (U.image π.symm).max' hUne :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem π.symm hwU)
    rw [← huEq] at hle
    exact lt_of_le_of_ne hle (fun hEq => hwu (π.symm.injective hEq))
  have hcard_eq : ∀ u ∈ U, (A u).card = (A j).card := by
    intro u huU
    let sw : Equiv.Perm (Fin m) := Equiv.swap j u
    have hswU : ∀ w ∈ U, sw w ∈ U := by
      intro w hw
      by_cases hwj : w = j
      · subst hwj; dsimp only [sw]; rw [Equiv.swap_apply_left]; exact huU
      · by_cases hwu : w = u
        · subst hwu; dsimp only [sw]; rw [Equiv.swap_apply_right]; exact Finset.mem_insert_self j W
        · rw [Equiv.swap_apply_of_ne_of_ne hwj hwu]; exact hw
    refine Finset.card_nbij (fun π => π.trans sw) ?_ ?_ ?_
    · intro π hπ
      have hπ' := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hwU hwj => ?_⟩
      have hsw_ne : sw w ≠ u := by
        intro hEq
        apply hwj
        have : sw w = sw j := hEq.trans (Equiv.swap_apply_left j u).symm
        exact sw.injective this
      have hlt := hπ' (sw w) (hswU w hwU) hsw_ne
      simpa [sw, Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_left] using hlt
    · intro π₁ _ π₂ _ hEq
      apply Equiv.ext
      intro z
      apply sw.injective
      exact congrArg (fun e => e z) hEq
    · intro π hπ
      have hπ' := (Finset.mem_filter.mp hπ).2
      refine ⟨π.trans sw, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hwU hwu => ?_⟩
        have hsw_ne : sw w ≠ j := by
          intro hEq
          apply hwu
          have : sw w = sw u := hEq.trans (Equiv.swap_apply_right j u).symm
          exact sw.injective this
        have hlt := hπ' (sw w) (hswU w hwU) hsw_ne
        simpa [sw, Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_right] using hlt
      · ext z
        simp [sw]
  calc
    Fintype.card (Equiv.Perm (Fin m))
      = (Finset.univ : Finset (Equiv.Perm (Fin m))).card := (Finset.card_univ).symm
    _ ≤ (U.biUnion A).card := Finset.card_le_card hcover
    _ ≤ ∑ u ∈ U, (A u).card := Finset.card_biUnion_le
    _ = ∑ _u ∈ U, (A j).card := Finset.sum_congr rfl hcard_eq
    _ = U.card * (A j).card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 3 * (A j).card := Nat.mul_le_mul_right _ hU_card
    _ = 3 * (Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
          ∀ w ∈ W, π.symm w < π.symm j)).card := by rw [hAj]

/-- Reverse Markov bound on random orderings `π : Equiv.Perm (Fin m)`: on any `cA` where `I₀` is
triangle-free in `msvGraph`, has at most `β k²` closed pairs, and has more than `m / 2` active
triangle rows, at least a `1/12` fraction of orderings `π` achieve at least `m / 12` `stepGood`
steps. -/
theorem card_perm_many_stepGood_ge {n N m k : ℕ} (hm : 12 ≤ m)
    {φA φB : Fin n → Fin N} {cA cB : Fin m → Fin N → Option (Fin 3)}
    {I₀ : Finset (Fin n)} {β : ℝ}
    (hcf : (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3)
    (hclosed : ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
      closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2)
    (hQA : m / 2 < (QA cA (I₀.image φA)).card)
    (τ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀}) :
    open scoped Classical in
    Fintype.card (Equiv.Perm (Fin m)) ≤
      12 * (Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
        m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
          stepGood φA φB cB I₀ β k cA τ π t)).card)).card := by
  classical
  let Y : Equiv.Perm (Fin m) → ℕ := fun π =>
    (Finset.univ.filter (fun t : Fin m => stepGood φA φB cB I₀ β k cA τ π t)).card
  let P : ℕ := Fintype.card (Equiv.Perm (Fin m))
  let K : ℕ := (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => m / 12 ≤ Y π)).card
  -- Lower bound on 3 * ∑ π, Y π via double counting over j ∈ QA.
  have hsum_ge : (QA cA (I₀.image φA)).card * P ≤ 3 * ∑ π : Equiv.Perm (Fin m), Y π := by
    have hY_sum : ∑ π : Equiv.Perm (Fin m), Y π =
        ∑ j : Fin m, ∑ π : Equiv.Perm (Fin m),
          (if stepGood φA φB cB I₀ β k cA τ π (π.symm j) then 1 else 0) := by
      have h1 : ∀ π : Equiv.Perm (Fin m),
          Y π = ∑ j : Fin m, (if stepGood φA φB cB I₀ β k cA τ π (π.symm j) then 1 else 0) := by
        intro π
        dsimp only [Y]
        rw [Finset.card_filter]
        exact (Equiv.sum_comp π.symm (fun t =>
          if stepGood φA φB cB I₀ β k cA τ π t then 1 else 0)).symm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hY_sum, Finset.mul_sum]
    have hQA_le : ∑ j ∈ QA cA (I₀.image φA), P ≤
        ∑ j ∈ QA cA (I₀.image φA),
          3 * ∑ π : Equiv.Perm (Fin m),
            (if stepGood φA φB cB I₀ β k cA τ π (π.symm j) then 1 else 0) := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨W, hjW, hW, hgood⟩ := exists_witness_of_mem_QA hcf hclosed τ hj
      have hperm := card_perm_after_ge j W hjW hW
      have hsub : Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
          ∀ w ∈ W, π.symm w < π.symm j) ⊆
          Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
            stepGood φA φB cB I₀ β k cA τ π (π.symm j)) := by
        intro π hπ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood π (Finset.mem_filter.mp hπ).2⟩
      have hcard_le := Finset.card_le_card hsub
      conv_rhs at hcard_le => rw [Finset.card_filter]
      exact le_trans hperm (Nat.mul_le_mul_left 3 hcard_le)
    have hsub_all : ∑ j ∈ QA cA (I₀.image φA),
          3 * ∑ π : Equiv.Perm (Fin m),
            (if stepGood φA φB cB I₀ β k cA τ π (π.symm j) then 1 else 0) ≤
        ∑ j : Fin m,
          3 * ∑ π : Equiv.Perm (Fin m),
            (if stepGood φA φB cB I₀ β k cA τ π (π.symm j) then 1 else 0) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    calc
      (QA cA (I₀.image φA)).card * P
        = ∑ _j ∈ QA cA (I₀.image φA), P := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := le_trans hQA_le hsub_all
  -- Upper bound on 12 * ∑ π, Y π via reverse Markov split at m / 12.
  have hsum_le : 12 * ∑ π : Equiv.Perm (Fin m), Y π ≤ P * m + K * (12 * m) := by
    rw [Finset.mul_sum]
    have hpt : ∀ π : Equiv.Perm (Fin m),
        12 * Y π ≤ m + (if m / 12 ≤ Y π then 12 * m else 0) := by
      intro π
      have hYle : Y π ≤ m := by
        simpa [Y] using Finset.card_le_univ (Finset.univ.filter (fun t : Fin m =>
          stepGood φA φB cB I₀ β k cA τ π t))
      split_ifs with h
      · omega
      · omega
    calc
      ∑ π : Equiv.Perm (Fin m), 12 * Y π
        ≤ ∑ π : Equiv.Perm (Fin m), (m + (if m / 12 ≤ Y π then 12 * m else 0)) :=
          Finset.sum_le_sum fun π _ => hpt π
      _ = (∑ _π : Equiv.Perm (Fin m), m) +
          (∑ π : Equiv.Perm (Fin m), if m / 12 ≤ Y π then 12 * m else 0) :=
          Finset.sum_add_distrib
      _ = P * m + K * (12 * m) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have h2m : 2 * m ≤ 4 * (QA cA (I₀.image φA)).card := by omega
  have h12 : 2 * m * P ≤ P * m + K * (12 * m) := by
    calc
      2 * m * P
        ≤ 4 * (QA cA (I₀.image φA)).card * P := Nat.mul_le_mul_right P h2m
      _ = 4 * ((QA cA (I₀.image φA)).card * P) := by ring
      _ ≤ 4 * (3 * ∑ π : Equiv.Perm (Fin m), Y π) := Nat.mul_le_mul_left 4 hsum_ge
      _ = 12 * ∑ π : Equiv.Perm (Fin m), Y π := by ring
      _ ≤ P * m + K * (12 * m) := hsum_le
  have hm_pos : 0 < m := by omega
  have hcancel : m * P ≤ m * (12 * K) := by nlinarith
  exact Nat.le_of_mul_le_mul_left hcancel hm_pos

/-! ### 4. Inductive Chain-Rule Bound and Main Theorem (Lemma 3.4) -/

/-- Explicit equivalence splitting `Fin m → α` into coordinate `j₀` and the remaining coordinates. -/
def splitAt {m : ℕ} {α : Type*} (j₀ : Fin m) :
    (Fin m → α) ≃ α × ({i : Fin m // i ≠ j₀} → α) where
  toFun f := (f j₀, fun i => f i.1)
  invFun p i := if h : i = j₀ then p.1 else p.2 ⟨i, h⟩
  left_inv f := by
    funext i
    by_cases h : i = j₀
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨x, g⟩
    ext
    · simp
    · rename_i i
      simp [i.2]

/-- Chain-rule bound for a fixed ordering `π : Equiv.Perm (Fin m)` and a fixed subset `R ⊆ Fin m`
contained in `{0, ..., s - 1}`. -/
theorem sum_all_stepGood_le {n N m k : ℕ} (hk : 2 ≤ k)
    {p β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β)
    (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3))
    (I₀ : Finset (Fin n)) (hI₀ : I₀.card = k)
    (hinj : Set.InjOn φA (I₀ : Set (Fin n)))
    (π : Equiv.Perm (Fin m)) :
    ∀ s : ℕ, s ≤ m →
      ∀ R : Finset (Fin m), (∀ t ∈ R, t.val < s) →
        open scoped Classical in
        ∑ cA : Fin m → Fin N → Option (Fin 3),
          ∑ τ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀},
            (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0)
        ≤ (Fintype.card (Equiv.Perm {x : Fin n // x ∈ I₀}) : ℝ) ^ m * (6 * β) ^ R.card := by
  classical
  let G := Equiv.Perm {x : Fin n // x ∈ I₀}
  let g : ℕ := Fintype.card G
  intro s
  induction s with
  | zero =>
    intro _ R hR
    have hR0 : R = ∅ := by
      ext t
      simp only [Finset.notMem_empty, iff_false]
      intro ht
      exact Nat.not_lt_zero t.val (hR t ht)
    subst hR0
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte,
      Finset.card_empty, pow_zero, mul_one]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_matWeight p m N, mul_one]
    push_cast
    exact le_rfl
  | succ s ih =>
    intro hsm R hR
    let t₀ : Fin m := ⟨s, by omega⟩
    by_cases ht₀ : t₀ ∈ R
    · let R' : Finset (Fin m) := R.erase t₀
      have hR'_lt : ∀ t ∈ R', t.val < s := by
        intro t ht
        have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
        have hlt : t.val < s + 1 := hR t (Finset.mem_of_mem_erase ht)
        have hval_ne : t.val ≠ s := fun h => hne (Fin.ext h)
        omega
      have hR_card : R.card = R'.card + 1 := (Finset.card_erase_add_one ht₀).symm
      let j₀ : Fin m := π t₀
      let defaultRow : Fin N → Option (Fin 3) := fun _ => none
      let defaultPerm : G := Equiv.refl _
      -- Split both cA and τ at coordinate j₀.
      have hsplit_lhs :
          ∑ cA : Fin m → Fin N → Option (Fin 3),
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) =
          ∑ cRest : {i : Fin m // i ≠ j₀} → (Fin N → Option (Fin 3)),
            ∑ τRest : {i : Fin m // i ≠ j₀} → G,
              ∑ r : Fin N → Option (Fin 3),
                ∑ τ₀ : G,
                  (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                      ((splitAt j₀).symm (r, cRest))
                      ((splitAt j₀).symm (τ₀, τRest)) π t
                    then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
        rw [← Equiv.sum_comp (splitAt j₀).symm, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun cRest _ => ?_
        have hinner : ∀ r : Fin N → Option (Fin 3),
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k ((splitAt j₀).symm (r, cRest)) τ π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
            ∑ τRest : {i : Fin m // i ≠ j₀} → G, ∑ τ₀ : G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
          intro r
          rw [← Equiv.sum_comp (splitAt j₀).symm, Fintype.sum_prod_type_right]
        simp_rw [hinner]
        exact Finset.sum_comm
      have hsplit_rhs :
          ∑ cA : Fin m → Fin N → Option (Fin 3),
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) =
          ∑ cRest : {i : Fin m // i ≠ j₀} → (Fin N → Option (Fin 3)),
            ∑ τRest : {i : Fin m // i ≠ j₀} → G,
              ∑ r : Fin N → Option (Fin 3),
                ∑ τ₀ : G,
                  (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                      ((splitAt j₀).symm (r, cRest))
                      ((splitAt j₀).symm (τ₀, τRest)) π t
                    then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
        rw [← Equiv.sum_comp (splitAt j₀).symm, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun cRest _ => ?_
        have hinner : ∀ r : Fin N → Option (Fin 3),
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k ((splitAt j₀).symm (r, cRest)) τ π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
            ∑ τRest : {i : Fin m // i ≠ j₀} → G, ∑ τ₀ : G,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
          intro r
          rw [← Equiv.sum_comp (splitAt j₀).symm, Fintype.sum_prod_type_right]
        simp_rw [hinner]
        exact Finset.sum_comm
      -- Bound the inner (r, τ₀)-sum for each fixed (cRest, τRest).
      have hinner_le :
          ∀ cRest : {i : Fin m // i ≠ j₀} → (Fin N → Option (Fin 3)),
          ∀ τRest : {i : Fin m // i ≠ j₀} → G,
          ∑ r : Fin N → Option (Fin 3),
            ∑ τ₀ : G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0)
          ≤ (6 * β) *
            ∑ r : Fin N → Option (Fin 3),
              ∑ τ₀ : G,
                (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                    ((splitAt j₀).symm (r, cRest))
                    ((splitAt j₀).symm (τ₀, τRest)) π t
                  then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
        intro cRest τRest
        let cRef := (splitAt j₀).symm (defaultRow, cRest)
        let τRef := (splitAt j₀).symm (defaultPerm, τRest)
        let X₀ : Finset (Fin n × Fin n) := prefixX φA φB cB I₀ cRef π t₀
        let restW : ℝ := ∏ i ∈ Finset.univ.erase j₀, rowWeight p (cRef i)
        have hrestW_nn : 0 ≤ restW :=
          Finset.prod_nonneg fun i _ => rowWeight_nonneg hp0 hp1 (cRef i)
        have hmat_factor : ∀ r : Fin N → Option (Fin 3),
            matWeight p ((splitAt j₀).symm (r, cRest)) = rowWeight p r * restW := by
          intro r
          unfold matWeight
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
          have hj0 : (splitAt j₀).symm (r, cRest) j₀ = r := by simp [splitAt]
          rw [hj0]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
          simp [cRef, splitAt, hne]
        have hprefix_indep : ∀ r : Fin N → Option (Fin 3),
            prefixX φA φB cB I₀ ((splitAt j₀).symm (r, cRest)) π t₀ = X₀ := by
          intro r
          refine prefixX_congr φA φB cB I₀ π t₀ fun u hu => ?_
          have hne : π u ≠ j₀ := fun hEq => ne_of_lt hu (π.injective hEq)
          simp [cRef, splitAt, hne]
        have hR'_indep : ∀ r : Fin N → Option (Fin 3), ∀ τ₀ : G,
            (∀ t ∈ R', stepGood φA φB cB I₀ β k
              ((splitAt j₀).symm (r, cRest)) ((splitAt j₀).symm (τ₀, τRest)) π t) ↔
            (∀ t ∈ R', stepGood φA φB cB I₀ β k cRef τRef π t) := by
          intro r τ₀
          refine forall₂_congr fun t ht => ?_
          have ht_lt : t < t₀ := Fin.mk_lt_mk.mpr (hR'_lt t ht)
          refine stepGood_congr φA φB cB I₀ β k π t (fun u hu => ?_) ?_
          · have hult : u < t₀ := lt_of_le_of_lt hu ht_lt
            have hne : π u ≠ j₀ := fun hEq => ne_of_lt hult (π.injective hEq)
            simp [cRef, splitAt, hne]
          · have hne : π t ≠ j₀ := fun hEq => ne_of_lt ht_lt (π.injective hEq)
            simp [τRef, splitAt, hne]
        have hR_iff : ∀ r : Fin N → Option (Fin 3), ∀ τ₀ : G,
            (∀ t ∈ R, stepGood φA φB cB I₀ β k
              ((splitAt j₀).symm (r, cRest)) ((splitAt j₀).symm (τ₀, τRest)) π t) ↔
            ((∀ t ∈ R', stepGood φA φB cB I₀ β k cRef τRef π t) ∧
              ((X₀.card : ℝ) ≤ β * (k : ℝ) ^ 2 ∧ triHits φA I₀ r τ₀ X₀)) := by
          intro r τ₀
          have hmem_R : ∀ t : Fin m, t ∈ R ↔ t = t₀ ∨ t ∈ R' := by
            intro t
            simp only [R', Finset.mem_erase]
            constructor
            · intro ht; by_cases h : t = t₀ <;> simp [h, ht]
            · rintro (rfl | ⟨_, ht⟩); exact ht₀; exact ht
          have hsplit_all :
              (∀ t ∈ R, stepGood φA φB cB I₀ β k
                ((splitAt j₀).symm (r, cRest)) ((splitAt j₀).symm (τ₀, τRest)) π t) ↔
              (∀ t ∈ R', stepGood φA φB cB I₀ β k
                ((splitAt j₀).symm (r, cRest)) ((splitAt j₀).symm (τ₀, τRest)) π t) ∧
              stepGood φA φB cB I₀ β k
                ((splitAt j₀).symm (r, cRest)) ((splitAt j₀).symm (τ₀, τRest)) π t₀ := by
            constructor
            · intro h
              exact ⟨fun t ht => h t (Finset.mem_of_mem_erase ht), h t₀ ht₀⟩
            · rintro ⟨h1, h2⟩ t ht
              rcases (hmem_R t).mp ht with rfl | ht'
              · exact h2
              · exact h1 t ht'
          rw [hsplit_all, hR'_indep r τ₀]
          unfold stepGood
          have hr0 : (splitAt j₀).symm (r, cRest) (π t₀) = r := by
            change (splitAt j₀).symm (r, cRest) j₀ = r; simp [splitAt]
          have hτ0 : (splitAt j₀).symm (τ₀, τRest) (π t₀) = τ₀ := by
            change (splitAt j₀).symm (τ₀, τRest) j₀ = τ₀; simp [splitAt]
          rw [hprefix_indep r, hr0, hτ0]
        by_cases hPrest : ∀ t ∈ R', stepGood φA φB cB I₀ β k cRef τRef π t
        · -- Evaluate the RHS sum when P_rest holds.
          have hrhs_eq :
              ∑ r : Fin N → Option (Fin 3), ∑ τ₀ : G,
                (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                    ((splitAt j₀).symm (r, cRest))
                    ((splitAt j₀).symm (τ₀, τRest)) π t
                  then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
              restW * (g : ℝ) := by
            have hterm : ∀ r : Fin N → Option (Fin 3), ∀ τ₀ : G,
                (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                    ((splitAt j₀).symm (r, cRest))
                    ((splitAt j₀).symm (τ₀, τRest)) π t
                  then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
                rowWeight p r * restW := by
              intro r τ₀
              rw [ite_eq_left ((hR'_indep r τ₀).mpr hPrest), hmat_factor r]
            simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum, ← Finset.sum_mul, sum_rowWeight p N, one_mul]
            ring
          rw [hrhs_eq]
          by_cases hXcard : (X₀.card : ℝ) ≤ β * (k : ℝ) ^ 2
          · have hlhs_eq :
                ∑ r : Fin N → Option (Fin 3), ∑ τ₀ : G,
                  (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                      ((splitAt j₀).symm (r, cRest))
                      ((splitAt j₀).symm (τ₀, τRest)) π t
                    then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
                restW * ∑ τ₀ : G, ∑ r : Fin N → Option (Fin 3),
                  (if triHits φA I₀ r τ₀ X₀ then rowWeight p r else 0) := by
              have hterm : ∀ r : Fin N → Option (Fin 3), ∀ τ₀ : G,
                  (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                      ((splitAt j₀).symm (r, cRest))
                      ((splitAt j₀).symm (τ₀, τRest)) π t
                    then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
                  restW * (if triHits φA I₀ r τ₀ X₀ then rowWeight p r else 0) := by
                intro r τ₀
                simp only [hR_iff r τ₀]
                rw [hmat_factor r]
                by_cases hhit : triHits φA I₀ r τ₀ X₀
                · rw [ite_eq_left ⟨hPrest, hXcard, hhit⟩, ite_eq_left hhit]
                  ring
                · rw [ite_eq_right (fun h => hhit h.2.2), ite_eq_right hhit, mul_zero]
              simp_rw [hterm]
              rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum]
            rw [hlhs_eq]
            have hstep := sum_triHits_le hk hp0 hp1 hI₀ hinj
              (prefixX_subset_offDiag φA φB cB I₀ cRef π t₀)
              (fun _ _ h => prefixX_symm φA φB cB I₀ cRef π t₀ h) hXcard
            have hmul := mul_le_mul_of_nonneg_left hstep hrestW_nn
            linarith
          · have hlhs_zero :
                ∑ r : Fin N → Option (Fin 3), ∑ τ₀ : G,
                  (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                      ((splitAt j₀).symm (r, cRest))
                      ((splitAt j₀).symm (τ₀, τRest)) π t
                    then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) = 0 := by
              refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun τ₀ _ => ?_
              simp only [hR_iff r τ₀, hXcard, false_and, and_false, ↓reduceIte]
            rw [hlhs_zero]
            exact mul_nonneg (by linarith) (mul_nonneg hrestW_nn (Nat.cast_nonneg g))
        · have hlhs_zero :
              ∑ r : Fin N → Option (Fin 3), ∑ τ₀ : G,
                (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                    ((splitAt j₀).symm (r, cRest))
                    ((splitAt j₀).symm (τ₀, τRest)) π t
                  then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) = 0 := by
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun τ₀ _ => ?_
            simp only [hR_iff r τ₀, hPrest, false_and, ↓reduceIte]
          have hrhs_zero :
              ∑ r : Fin N → Option (Fin 3), ∑ τ₀ : G,
                (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                    ((splitAt j₀).symm (r, cRest))
                    ((splitAt j₀).symm (τ₀, τRest)) π t
                  then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) = 0 := by
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun τ₀ _ => ?_
            rw [ite_eq_right (mt (hR'_indep r τ₀).mp hPrest)]
          rw [hlhs_zero, hrhs_zero, mul_zero]
      -- Assemble via IH on R'.
      have hih := ih (by omega) R' hR'_lt
      calc
        ∑ cA : Fin m → Fin N → Option (Fin 3),
          ∑ τ : Fin m → G,
            (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0)
          = ∑ cRest, ∑ τRest, ∑ r, ∑ τ₀,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := hsplit_lhs
        _ ≤ ∑ cRest, ∑ τRest, (6 * β) * ∑ r, ∑ τ₀,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) :=
              Finset.sum_le_sum fun cRest _ => Finset.sum_le_sum fun τRest _ =>
                hinner_le cRest τRest
        _ = (6 * β) * ∑ cRest, ∑ τRest, ∑ r, ∑ τ₀,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun cRest _ => (Finset.mul_sum _ _ _).symm
        _ = (6 * β) * ∑ cA : Fin m → Fin N → Option (Fin 3),
              ∑ τ : Fin m → G,
                (if ∀ t ∈ R', stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) := by
              rw [hsplit_rhs]
        _ ≤ (6 * β) * ((g : ℝ) ^ m * (6 * β) ^ R'.card) :=
              mul_le_mul_of_nonneg_left hih (by linarith)
        _ = (g : ℝ) ^ m * (6 * β) ^ R.card := by
              rw [hR_card, pow_succ]
              ring
    · refine ih (by omega) R fun t ht => ?_
      have hlt : t.val < s + 1 := hR t ht
      have hne : t ≠ t₀ := fun h => ht₀ (h ▸ ht)
      have hval_ne : t.val ≠ s := fun h => hne (Fin.ext h)
      omega

/-- Union bound over `m / 12`-subsets for a fixed ordering `π : Equiv.Perm (Fin m)`. -/
theorem sum_many_stepGood_le {n N m k : ℕ} (hk : 2 ≤ k) (hm : 12 ≤ m)
    {p β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β)
    (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3))
    (I₀ : Finset (Fin n)) (hI₀ : I₀.card = k)
    (hinj : Set.InjOn φA (I₀ : Set (Fin n)))
    (π : Equiv.Perm (Fin m)) :
    open scoped Classical in
    ∑ cA : Fin m → Fin N → Option (Fin 3),
      ∑ τ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀},
        (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
            stepGood φA φB cB I₀ β k cA τ π t)).card
          then matWeight p cA else 0)
    ≤ (Fintype.card (Equiv.Perm {x : Fin n // x ∈ I₀}) : ℝ) ^ m *
        (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12) := by
  classical
  let G := Equiv.Perm {x : Fin n // x ∈ I₀}
  let g : ℕ := Fintype.card G
  let r : ℕ := m / 12
  have hr1 : 1 ≤ r := by omega
  have hpoint : ∀ cA : Fin m → Fin N → Option (Fin 3), ∀ τ : Fin m → G,
      (if r ≤ (Finset.univ.filter (fun t : Fin m =>
          stepGood φA φB cB I₀ β k cA τ π t)).card
        then matWeight p cA else 0) ≤
      ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) := by
    intro cA τ
    have hnn : 0 ≤ matWeight p cA := matWeight_nonneg hp0 hp1 cA
    split_ifs with hcard
    · obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hcard
      have hRmem : R ∈ (Finset.univ : Finset (Fin m)).powersetCard r :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hRcard⟩
      have hRall : ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t :=
        fun t ht => (Finset.mem_filter.mp (hRsub ht)).2
      calc
        matWeight p cA
          = (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) :=
            (ite_eq_left hRall).symm
        _ ≤ ∑ R' ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) :=
            Finset.single_le_sum
              (f := fun R' => if ∀ t ∈ R', stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0)
              (fun _ _ => by split_ifs <;> linarith) hRmem
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
  have hchoose := choose_le_mul_div_pow m r hr1
  calc
    ∑ cA : Fin m → Fin N → Option (Fin 3),
      ∑ τ : Fin m → G,
        (if r ≤ (Finset.univ.filter (fun t : Fin m =>
            stepGood φA φB cB I₀ β k cA τ π t)).card
          then matWeight p cA else 0)
      ≤ ∑ cA : Fin m → Fin N → Option (Fin 3),
          ∑ τ : Fin m → G,
            ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) :=
        Finset.sum_le_sum fun cA _ => Finset.sum_le_sum fun τ _ => hpoint cA τ
    _ = ∑ cA : Fin m → Fin N → Option (Fin 3),
          ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          ∑ cA : Fin m → Fin N → Option (Fin 3),
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) :=
        Finset.sum_comm
    _ ≤ ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          (g : ℝ) ^ m * (6 * β) ^ r := by
        refine Finset.sum_le_sum fun R hR => ?_
        have hRcard : R.card = r := (Finset.mem_powersetCard.mp hR).2
        rw [← hRcard]
        exact sum_all_stepGood_le hk hp0 hp1 hβ φA φB cB I₀ hI₀ hinj π m le_rfl R
          (fun t _ => t.isLt)
    _ = (m.choose r : ℝ) * ((g : ℝ) ^ m * (6 * β) ^ r) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ (Real.exp 1 * (m : ℝ) / (r : ℝ)) ^ r * ((g : ℝ) ^ m * (6 * β) ^ r) :=
        mul_le_mul_of_nonneg_right hchoose
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg g) m) (pow_nonneg (by linarith) r))
    _ = (g : ℝ) ^ m * (Real.exp 1 * (m : ℝ) / (r : ℝ) * (6 * β)) ^ r := by
        rw [mul_pow]
        ring

/-- Main theorem (Lemma 3.4 + Claim 4.2): probability bound on the joint event that `I₀` is
triangle-free in `msvGraph` and has at most `β k²` closed off-diagonal pairs. -/
theorem prob_closed_and_triangleFree_le
    {n N m k : ℕ} (hk : 2 ≤ k) (hm : 12 ≤ m)
    {p q β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hβ : 0 ≤ β)
    (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3))
    (I₀ : Finset (Fin n)) (hI₀ : I₀.card = k)
    (hinj : Set.InjOn φA (I₀ : Set (Fin n)))
    (hmiss : 3 * (1 - p / 3) ^ k ≤ q)
    (hq_exp : 4 * q ≤ Real.exp (-2)) :
    open scoped Classical in
    ∑ cA : Fin m → Fin N → Option (Fin 3),
      (if (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
          ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
            closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
        then matWeight p cA else 0)
    ≤ Real.exp (-(m : ℝ)) +
      12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12) := by
  classical
  let T : Finset (Fin N) := I₀.image φA
  have hT_card : T.card = k := by
    rw [Finset.card_image_of_injOn hinj, hI₀]
  let Good : (Fin m → Fin N → Option (Fin 3)) → Prop := fun cA =>
    (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
    ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
      closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2 ∧
    m / 2 < (QA cA T).card
  -- Step 1: Split into `(QA cA T).card ≤ m / 2` and `Good cA`.
  have hsplit :
      ∑ cA : Fin m → Fin N → Option (Fin 3),
        (if (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
            ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
              closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
          then matWeight p cA else 0)
      ≤ (∑ cA : Fin m → Fin N → Option (Fin 3),
            (if (QA cA T).card ≤ m / 2 then matWeight p cA else 0)) +
        (∑ cA : Fin m → Fin N → Option (Fin 3),
            (if Good cA then matWeight p cA else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun cA _ => ?_
    have hnn : 0 ≤ matWeight p cA := matWeight_nonneg hp0 hp1 cA
    by_cases hqa : (QA cA T).card ≤ m / 2
    · by_cases hmain : (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
          ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
            closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
      · have hnotG : ¬ Good cA := fun hG => not_lt_of_ge hqa hG.2.2
        simp [hmain, hqa, hnotG]
      · simp only [hmain, ↓reduceIte, hqa]
        split_ifs <;> linarith
    · have hgt : m / 2 < (QA cA T).card := lt_of_not_ge hqa
      by_cases hmain : (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
          ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
            closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
      · have hG : Good cA := ⟨hmain.1, hmain.2, hgt⟩
        simp [hmain, hqa, hG]
      · have hnotG : ¬ Good cA := fun hG => hmain ⟨hG.1, hG.2.1⟩
        simp [hmain, hqa, hnotG]
  -- Step 2: Bound the small-QA part via Lemma 4.1 (`prob_QA_small_le`).
  have hpart1 :
      ∑ cA : Fin m → Fin N → Option (Fin 3),
        (if (QA cA T).card ≤ m / 2 then matWeight p cA else 0) ≤ Real.exp (-(m : ℝ)) := by
    refine prob_QA_small_le hp0 hp1 hq0 hq1 T ?_ hq_exp
    rwa [hT_card]
  -- Step 3: Bound the Good part by averaging over τ and π.
  have hpart2 :
      ∑ cA : Fin m → Fin N → Option (Fin 3), (if Good cA then matWeight p cA else 0) ≤
        12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12) := by
    let G := Equiv.Perm {x : Fin n // x ∈ I₀}
    let g : ℕ := Fintype.card G
    let P : ℕ := Fintype.card (Equiv.Perm (Fin m))
    have hgmP_pos : (0 : ℝ) < (g : ℝ) ^ m * (P : ℝ) := by
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
      have hP_pos : (0 : ℝ) < (P : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin m))
      exact mul_pos (pow_pos hg_pos m) hP_pos
    have hmul :
        ((g : ℝ) ^ m * (P : ℝ)) *
          (∑ cA : Fin m → Fin N → Option (Fin 3), (if Good cA then matWeight p cA else 0)) ≤
        ((g : ℝ) ^ m * (P : ℝ)) *
          (12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12)) := by
      calc
        ((g : ℝ) ^ m * (P : ℝ)) *
            (∑ cA : Fin m → Fin N → Option (Fin 3), (if Good cA then matWeight p cA else 0))
          = ∑ cA : Fin m → Fin N → Option (Fin 3),
              ∑ _τ : Fin m → G, (if Good cA then (P : ℝ) * matWeight p cA else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun cA _ => ?_
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul]
              split_ifs <;> push_cast <;> ring
        _ ≤ ∑ cA : Fin m → Fin N → Option (Fin 3),
              ∑ τ : Fin m → G,
                12 * ∑ π : Equiv.Perm (Fin m),
                  (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                      stepGood φA φB cB I₀ β k cA τ π t)).card
                    then matWeight p cA else 0) := by
              refine Finset.sum_le_sum fun cA _ => Finset.sum_le_sum fun τ _ => ?_
              have hnn : 0 ≤ matWeight p cA := matWeight_nonneg hp0 hp1 cA
              split_ifs with hG
              · have hrm := card_perm_many_stepGood_ge hm hG.1 hG.2.1 hG.2.2 τ
                have hrmR : (P : ℝ) ≤
                    12 * ((Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
                      m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                        stepGood φA φB cB I₀ β k cA τ π t)).card)).card : ℝ) := by
                  exact_mod_cast hrm
                have hsum_eq :
                    ∑ π : Equiv.Perm (Fin m),
                      (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                          stepGood φA φB cB I₀ β k cA τ π t)).card
                        then matWeight p cA else 0) =
                    ((Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
                      m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                        stepGood φA φB cB I₀ β k cA τ π t)).card)).card : ℝ) *
                      matWeight p cA := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                rw [hsum_eq]
                have := mul_le_mul_of_nonneg_right hrmR hnn
                linarith
              · exact mul_nonneg (by norm_num)
                  (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)
        _ = 12 * ∑ π : Equiv.Perm (Fin m),
              ∑ cA : Fin m → Fin N → Option (Fin 3),
                ∑ τ : Fin m → G,
                  (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                      stepGood φA φB cB I₀ β k cA τ π t)).card
                    then matWeight p cA else 0) := by
              have h1 : ∀ cA : Fin m → Fin N → Option (Fin 3),
                  ∑ τ : Fin m → G,
                    12 * ∑ π : Equiv.Perm (Fin m),
                      (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                          stepGood φA φB cB I₀ β k cA τ π t)).card
                        then matWeight p cA else 0) =
                  12 * ∑ π : Equiv.Perm (Fin m),
                    ∑ τ : Fin m → G,
                      (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                          stepGood φA φB cB I₀ β k cA τ π t)).card
                        then matWeight p cA else 0) := by
                intro cA
                rw [← Finset.mul_sum, Finset.sum_comm]
              simp_rw [h1]
              rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ 12 * ∑ _π : Equiv.Perm (Fin m),
              (g : ℝ) ^ m *
                (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => ?_) (by norm_num)
              exact sum_many_stepGood_le hk hm hp0 hp1 hβ φA φB cB I₀ hI₀ hinj π
        _ = ((g : ℝ) ^ m * (P : ℝ)) *
              (12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
    exact le_of_mul_le_mul_left hmul hgmP_pos
  linarith

end Erdos620.Upper
