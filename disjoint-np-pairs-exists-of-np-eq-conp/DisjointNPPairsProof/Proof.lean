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
public import DisjointNPPairsProof.Defs

/-!
# Existence of a Complete Disjoint NP Pair Assuming NP = coNP

Clean-room Lean 4 proof of
`DisjointNPPairs.no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP`:
if `NP = coNP`, then a complete disjoint NP pair exists.
-/

@[expose] public section

namespace DisjointNPPairs

open ComplexityTheory

/-- Every pair reduces to itself. -/
lemma pairReducible_refl (A B : DecisionProblem) : PairReducible A B A B :=
  ⟨id, isPolyTime_id, fun _ h => h, fun _ h => h⟩

/-- Disjointness of NP pairs is symmetric. -/
lemma IsDisjointNPPair.symm {A B : DecisionProblem} (h : IsDisjointNPPair A B) :
    IsDisjointNPPair B A :=
  ⟨h.memB, h.memA, fun x hx => h.disjoint x ⟨hx.2, hx.1⟩⟩

/-- Disjointness of coNP pairs is symmetric. -/
lemma IsDisjointCoNPPair.symm {A B : DecisionProblem} (h : IsDisjointCoNPPair A B) :
    IsDisjointCoNPPair B A :=
  ⟨h.memB, h.memA, fun x hx => h.disjoint x ⟨hx.2, hx.1⟩⟩

/-- A P-separable pair is disjoint. -/
lemma IsPSeparable.disjoint {A B : DecisionProblem} (h : IsPSeparable A B) (x : List Bool) :
    ¬(A x = true ∧ B x = true) := by
  obtain ⟨S, -, hA, hB⟩ := h
  rintro ⟨ha, hb⟩
  have h1 := hA x ha
  have h2 := hB x hb
  rw [h1] at h2
  cases h2


namespace Part1

open ComplexityTheory Turing BitstringEncoding StateTransition

/- Section 1: Polynomial monotonicity and TM2 step helpers -/

theorem polynomial_eval_mono {p : Polynomial ℕ} {m n : ℕ} (h : m ≤ n) :
    p.eval m ≤ p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h k)

theorem cfg_eq {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {l₁ l₂ : Option Λ} {v₁ v₂ : σ} {S₁ S₂ : ∀ k, List (Γ k)}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hS : ∀ k, S₁ k = S₂ k) :
    TM2.Cfg.mk l₁ v₁ S₁ = TM2.Cfg.mk l₂ v₂ S₂ := by
  subst hl; subst hv; exact congrArg _ (funext hS)

theorem flip_bind_iter_succ {α : Type*} (f : α → Option α) (n : ℕ) (a : α) :
    (flip bind f)^[n + 1] (some a) = (flip bind f)^[n] (f a) :=
  Function.iterate_succ_apply (flip bind f) n (some a)

theorem iter_bind_none {α : Type*} (f : α → Option α) :
    ∀ m, (flip bind f)^[m] none = none
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply]
    exact iter_bind_none f m

/-- Weaken the time bound in `EvalsToInTime`. -/
def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) :
    EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

/-- Prepend a single step to `EvalsToInTime`. -/
def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) :=
  ⟨⟨hrest.steps + 1, by
      rw [flip_bind_iter_succ, hstep]
      exact hrest.evals_in_steps⟩,
    Nat.add_le_add_right hrest.steps_le_m 1⟩

/-- A single-step `EvalsToInTime`. -/
def evalsToInTime_one {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    (hstep : f a = b) : EvalsToInTime f a b 1 :=
  ⟨⟨1, by simpa [flip] using hstep⟩, le_rfl⟩

/-- Maximum number of stack `push` operations executed by a single `TM2.Stmt`. -/
def stmtPushCount {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushCount q
  | .peek _ _ q => stmtPushCount q
  | .pop _ _ q => stmtPushCount q
  | .load _ q => stmtPushCount q
  | .branch _ q₁ q₂ => max (stmtPushCount q₁) (stmtPushCount q₂)
  | .goto _ => 0
  | .halt => 0

private theorem length_stepAux_stk_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushCount q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushCount]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushCount]
    exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushCount]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_tail] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load f q ih =>
    simp only [TM2.stepAux, stmtPushCount]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushCount]
    cases f v
    · simp only [Bool.cond_false]
      exact le_trans (ih₂ v S) (Nat.add_le_add_left (le_max_right _ _) _)
    · simp only [Bool.cond_true]
      exact le_trans (ih₁ v S) (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
    simp [TM2.stepAux, stmtPushCount]
  | halt =>
    simp [TM2.stepAux, stmtPushCount]

/-- Uniform upper bound on the number of `push`es per step of a `FinTM2`. -/
def maxPushPerStep (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => stmtPushCount (tm.m l))

private theorem length_iter_step_stk_le (tm : FinTM2) :
    ∀ (n : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[n] (some c) = some c' →
      ∀ k : tm.K, (c'.stk k).length ≤ (c.stk k).length + maxPushPerStep tm * n := by
  intro n
  induction n with
  | zero =>
    intro c c' h k
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    intro c c' h k
    rw [flip_bind_iter_succ] at h
    cases hc : tm.step c with
    | none =>
      rw [hc, iter_bind_none] at h
      cases h
    | some c₁ =>
      rw [hc] at h
      have hrest := ih c₁ c' h k
      cases c with
      | mk l v S =>
        cases l with
        | none =>
          simp [FinTM2.step, TM2.step] at hc
        | some lab =>
          simp only [FinTM2.step, TM2.step] at hc
          have hc1 : c₁ = TM2.stepAux (tm.m lab) v S := (Option.some.inj hc).symm
          rw [hc1] at hrest
          have h1 := length_stepAux_stk_le (tm.m lab) v S k
          have hsup : stmtPushCount (tm.m lab) ≤ maxPushPerStep tm := by
            let _ := tm.ΛFin
            exact Finset.le_sup (f := fun l : tm.Λ => stmtPushCount (tm.m l)) (Finset.mem_univ lab)
          have hmul : maxPushPerStep tm * (n + 1) = maxPushPerStep tm * n + maxPushPerStep tm :=
            Nat.mul_succ _ _
          dsimp only
          omega

theorem length_output_le_of_TM2OutputsInTime {tm : FinTM2} {l : List (tm.Γ tm.k₀)}
    {l' : List (tm.Γ tm.k₁)} {m : ℕ} (h : TM2OutputsInTime tm l (some l') m) :
    l'.length ≤ l.length + maxPushPerStep tm * m := by
  have hlen := length_iter_step_stk_le tm h.steps (initList tm l) (haltList tm l')
    h.evals_in_steps tm.k₁
  have hhalt : ((haltList tm l').stk tm.k₁).length = l'.length := by
    simp [haltList]
  have hinit : ((initList tm l).stk tm.k₁).length ≤ l.length := by
    let _ := tm.kDecidableEq
    unfold initList
    dsimp only
    split_ifs with hk
    · have hlen_cast : ∀ {k : tm.K} (h : k = tm.k₀),
          (by rw [h]; exact l : List (tm.Γ k)).length = l.length := by
        intro k h; subst h; rfl
      exact (hlen_cast hk).le
    · simp
  rw [hhalt] at hlen
  have hmul : maxPushPerStep tm * h.steps ≤ maxPushPerStep tm * m :=
    Nat.mul_le_mul_left _ h.steps_le_m
  omega

/- Section 2: Composition of polynomial-time Turing machines (`IsPolyTime.comp`) -/

section CompTM

variable (tm₁ tm₂ : FinTM2) (tr : tm₁.Γ tm₁.k₁ ≃ tm₂.Γ tm₂.k₀) (d : tm₂.Γ tm₂.k₀)

/-- Stack index type for sequential composition `tm₁ ; tm₂`, with a reverse buffer stack. -/
private abbrev CompK (tm₁ tm₂ : FinTM2) : Type := tm₁.K ⊕ tm₂.K ⊕ Unit

/-- Label type for sequential composition `tm₁ ; tm₂`, with two linear transfer loops. -/
private abbrev CompΛ (tm₁ tm₂ : FinTM2) : Type := tm₁.Λ ⊕ tm₂.Λ ⊕ Fin 2

/-- Internal state type for sequential composition `tm₁ ; tm₂`. -/
private abbrev Compσ (tm₁ tm₂ : FinTM2) : Type := tm₁.σ × tm₂.σ × Option (tm₂.Γ tm₂.k₀)

private abbrev compΓ : CompK tm₁ tm₂ → Type
  | .inl k => tm₁.Γ k
  | .inr (.inl k) => tm₂.Γ k
  | .inr (.inr ()) => tm₂.Γ tm₂.k₀

private def compKDecEq : DecidableEq (CompK tm₁ tm₂) :=
  letI := tm₁.kDecidableEq
  letI := tm₂.kDecidableEq
  inferInstance

/-- Embed a `tm₁` statement into the composed machine, jumping to transfer phase 0 on `halt`. -/
private def liftStmt₁ : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ →
    TM2.Stmt (compΓ tm₁ tm₂) (CompΛ tm₁ tm₂) (Compσ tm₁ tm₂)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftStmt₁ q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftStmt₁ q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftStmt₁ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftStmt₁ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt₁ q₁) (liftStmt₁ q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr (.inr 0))

/-- Embed a `tm₂` statement into the composed machine. -/
private def liftStmt₂ : TM2.Stmt tm₂.Γ tm₂.Λ tm₂.σ →
    TM2.Stmt (compΓ tm₁ tm₂) (CompΛ tm₁ tm₂) (Compσ tm₁ tm₂)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (liftStmt₂ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt₂ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (liftStmt₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (liftStmt₂ q₁) (liftStmt₂ q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .halt

/-- Sequential composition of two `FinTM2` machines via an output-to-input alphabet equivalence. -/
private def compFinTM2 : FinTM2 where
  K := CompK tm₁ tm₂
  kDecidableEq := compKDecEq tm₁ tm₂
  kFin := by
    letI := tm₁.kFin
    letI := tm₂.kFin
    infer_instance
  k₀ := .inl tm₁.k₀
  k₁ := .inr (.inl tm₂.k₁)
  Γ := compΓ tm₁ tm₂
  Λ := CompΛ tm₁ tm₂
  main := .inl tm₁.main
  ΛFin := by
    letI := tm₁.ΛFin
    letI := tm₂.ΛFin
    infer_instance
  σ := Compσ tm₁ tm₂
  initialState := (tm₁.initialState, tm₂.initialState, none)
  σFin := by
    letI := tm₁.σFin
    letI := tm₂.σFin
    letI := tm₂.Γk₀Fin
    infer_instance
  Γk₀Fin := tm₁.Γk₀Fin
  m := fun
    | .inl l => liftStmt₁ tm₁ tm₂ (tm₁.m l)
    | .inr (.inl l) => liftStmt₂ tm₁ tm₂ (tm₂.m l)
    | .inr (.inr ⟨0, _⟩) =>
      .pop (.inl tm₁.k₁) (fun s o => (s.1, s.2.1, o.map tr))
        (.branch (fun s => s.2.2.isSome)
          (.push (.inr (.inr ())) (fun s => s.2.2.getD d)
            (.goto (fun _ => .inr (.inr 0))))
          (.goto (fun _ => .inr (.inr 1))))
    | .inr (.inr ⟨1, _⟩) =>
      .pop (.inr (.inr ())) (fun s o => (s.1, s.2.1, o))
        (.branch (fun s => s.2.2.isSome)
          (.push (.inr (.inl tm₂.k₀)) (fun s => s.2.2.getD d)
            (.goto (fun _ => .inr (.inr 1))))
          (.load (fun _ => (tm₁.initialState, tm₂.initialState, none))
            (.goto (fun _ => .inr (.inl tm₂.main)))))

private def mkCompStk (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (rev : List (tm₂.Γ tm₂.k₀)) : ∀ k : CompK tm₁ tm₂, List (compΓ tm₁ tm₂ k)
  | .inl k => S₁ k
  | .inr (.inl k) => S₂ k
  | .inr (.inr ()) => rev

private def liftCfg₁ (c : tm₁.Cfg) : (compFinTM2 tm₁ tm₂ tr d).Cfg where
  l := match c.l with
    | some l => some (.inl l)
    | none => some (.inr (.inr 0))
  var := (c.var, tm₂.initialState, none)
  stk := mkCompStk tm₁ tm₂ c.stk (fun _ => []) []

private def liftCfg₂ (c : tm₂.Cfg) : (compFinTM2 tm₁ tm₂ tr d).Cfg where
  l := c.l.map (fun l => .inr (.inl l))
  var := (tm₁.initialState, c.var, none)
  stk := mkCompStk tm₁ tm₂ (fun _ => []) c.stk []

private theorem mkCompStk_update_inl (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (rev : List (tm₂.Γ tm₂.k₀)) (k : tm₁.K) (val : List (tm₁.Γ k)) :
    @Function.update (CompK tm₁ tm₂) (fun x => List (compΓ tm₁ tm₂ x)) (compKDecEq tm₁ tm₂)
      (mkCompStk tm₁ tm₂ S₁ S₂ rev) (.inl k) val =
      mkCompStk tm₁ tm₂ (@Function.update _ _ tm₁.kDecidableEq S₁ k val) S₂ rev := by
  let _ := tm₁.kDecidableEq
  let _ := tm₂.kDecidableEq
  funext x
  cases x with
  | inl k' =>
    by_cases hk : k' = k
    · subst hk; simp [Function.update, mkCompStk]
    · have hne : (Sum.inl k' : CompK tm₁ tm₂) ≠ .inl k := fun h => hk (Sum.inl.inj h)
      simp [Function.update, hk, hne, mkCompStk]
  | inr x' =>
    cases x' with
    | inl k' =>
      have hne : (Sum.inr (.inl k') : CompK tm₁ tm₂) ≠ .inl k := fun h => by cases h
      simp [Function.update, hne, mkCompStk]
    | inr u =>
      cases u
      have hne : (Sum.inr (.inr ()) : CompK tm₁ tm₂) ≠ .inl k := fun h => by cases h
      simp [Function.update, hne, mkCompStk]

private theorem mkCompStk_update_inr_inl (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (rev : List (tm₂.Γ tm₂.k₀)) (k : tm₂.K) (val : List (tm₂.Γ k)) :
    @Function.update (CompK tm₁ tm₂) (fun x => List (compΓ tm₁ tm₂ x)) (compKDecEq tm₁ tm₂)
      (mkCompStk tm₁ tm₂ S₁ S₂ rev) (.inr (.inl k)) val =
      mkCompStk tm₁ tm₂ S₁ (@Function.update _ _ tm₂.kDecidableEq S₂ k val) rev := by
  let _ := tm₁.kDecidableEq
  let _ := tm₂.kDecidableEq
  funext x
  cases x with
  | inl k' =>
    have hne : (Sum.inl k' : CompK tm₁ tm₂) ≠ .inr (.inl k) := fun h => by cases h
    simp [Function.update, hne, mkCompStk]
  | inr x' =>
    cases x' with
    | inl k' =>
      by_cases hk : k' = k
      · subst hk; simp [Function.update, mkCompStk]
      · have hne : (Sum.inr (.inl k') : CompK tm₁ tm₂) ≠ .inr (.inl k) :=
          fun h => hk (Sum.inl.inj (Sum.inr.inj h))
        simp [Function.update, hk, hne, mkCompStk]
    | inr u =>
      cases u
      have hne : (Sum.inr (.inr ()) : CompK tm₁ tm₂) ≠ .inr (.inl k) := fun h => by cases h
      simp [Function.update, hne, mkCompStk]

private theorem mkCompStk_update_rev (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (rev val : List (tm₂.Γ tm₂.k₀)) :
    @Function.update (CompK tm₁ tm₂) (fun x => List (compΓ tm₁ tm₂ x)) (compKDecEq tm₁ tm₂)
      (mkCompStk tm₁ tm₂ S₁ S₂ rev) (.inr (.inr ())) val =
      mkCompStk tm₁ tm₂ S₁ S₂ val := by
  let _ := tm₁.kDecidableEq
  let _ := tm₂.kDecidableEq
  funext x
  cases x with
  | inl k' =>
    have hne : (Sum.inl k' : CompK tm₁ tm₂) ≠ .inr (.inr ()) := fun h => by cases h
    simp [Function.update, hne, mkCompStk]
  | inr x' =>
    cases x' with
    | inl k' =>
      have hne : (Sum.inr (.inl k') : CompK tm₁ tm₂) ≠ .inr (.inr ()) := fun h => by cases h
      simp [Function.update, hne, mkCompStk]
    | inr u =>
      cases u
      simp [Function.update, mkCompStk]

private theorem stepAux_liftStmt₁ (q : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ) (v : tm₁.σ)
    (S₁ : ∀ k, List (tm₁.Γ k)) :
    @TM2.stepAux (CompK tm₁ tm₂) (compΓ tm₁ tm₂) (CompΛ tm₁ tm₂) (Compσ tm₁ tm₂)
      (compKDecEq tm₁ tm₂) (liftStmt₁ tm₁ tm₂ q) (v, tm₂.initialState, none)
      (mkCompStk tm₁ tm₂ S₁ (fun _ => []) []) =
      liftCfg₁ tm₁ tm₂ tr d (@TM2.stepAux tm₁.K tm₁.Γ tm₁.Λ tm₁.σ tm₁.kDecidableEq q v S₁) := by
  induction q generalizing v S₁ with
  | push k f q ih =>
    simp only [liftStmt₁, TM2.stepAux, mkCompStk]
    rw [mkCompStk_update_inl]
    exact ih v _
  | peek k f q ih =>
    simp only [liftStmt₁, TM2.stepAux, mkCompStk]
    exact ih (f v (S₁ k).head?) S₁
  | pop k f q ih =>
    simp only [liftStmt₁, TM2.stepAux, mkCompStk]
    rw [mkCompStk_update_inl]
    exact ih (f v (S₁ k).head?) _
  | load f q ih =>
    simp only [liftStmt₁, TM2.stepAux]
    exact ih (f v) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt₁, TM2.stepAux]
    cases f v
    · simp only [Bool.cond_false]; exact ih₂ v S₁
    · simp only [Bool.cond_true]; exact ih₁ v S₁
  | goto f => rfl
  | halt => rfl

private theorem stepAux_liftStmt₂ (q : TM2.Stmt tm₂.Γ tm₂.Λ tm₂.σ) (v : tm₂.σ)
    (S₂ : ∀ k, List (tm₂.Γ k)) :
    @TM2.stepAux (CompK tm₁ tm₂) (compΓ tm₁ tm₂) (CompΛ tm₁ tm₂) (Compσ tm₁ tm₂)
      (compKDecEq tm₁ tm₂) (liftStmt₂ tm₁ tm₂ q) (tm₁.initialState, v, none)
      (mkCompStk tm₁ tm₂ (fun _ => []) S₂ []) =
      liftCfg₂ tm₁ tm₂ tr d (@TM2.stepAux tm₂.K tm₂.Γ tm₂.Λ tm₂.σ tm₂.kDecidableEq q v S₂) := by
  induction q generalizing v S₂ with
  | push k f q ih =>
    simp only [liftStmt₂, TM2.stepAux, mkCompStk]
    rw [mkCompStk_update_inr_inl]
    exact ih v _
  | peek k f q ih =>
    simp only [liftStmt₂, TM2.stepAux, mkCompStk]
    exact ih (f v (S₂ k).head?) S₂
  | pop k f q ih =>
    simp only [liftStmt₂, TM2.stepAux, mkCompStk]
    rw [mkCompStk_update_inr_inl]
    exact ih (f v (S₂ k).head?) _
  | load f q ih =>
    simp only [liftStmt₂, TM2.stepAux]
    exact ih (f v) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt₂, TM2.stepAux]
    cases f v
    · simp only [Bool.cond_false]; exact ih₂ v S₂
    · simp only [Bool.cond_true]; exact ih₁ v S₂
  | goto f => rfl
  | halt => rfl

private theorem comp_phase1 (n : ℕ) (c c' : tm₁.Cfg)
    (h : (flip bind tm₁.step)^[n] (some c) = some c') :
    (flip bind (compFinTM2 tm₁ tm₂ tr d).step)^[n] (some (liftCfg₁ tm₁ tm₂ tr d c)) =
      some (liftCfg₁ tm₁ tm₂ tr d c') := by
  induction n generalizing c with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    exact congrArg _ h
  | succ n ih =>
    rw [flip_bind_iter_succ] at h ⊢
    cases hc : tm₁.step c with
    | none =>
      rw [hc, iter_bind_none] at h
      cases h
    | some c₁ =>
      rw [hc] at h
      cases c with
      | mk l v S =>
        cases l with
        | none => simp [FinTM2.step, TM2.step] at hc
        | some lab =>
          simp only [FinTM2.step, TM2.step] at hc
          have hc1 : c₁ = @TM2.stepAux tm₁.K tm₁.Γ tm₁.Λ tm₁.σ tm₁.kDecidableEq (tm₁.m lab) v S :=
            (Option.some.inj hc).symm
          rw [hc1] at h
          have hstep : (compFinTM2 tm₁ tm₂ tr d).step
              (liftCfg₁ tm₁ tm₂ tr d ⟨some lab, v, S⟩) =
              some (liftCfg₁ tm₁ tm₂ tr d
                (@TM2.stepAux tm₁.K tm₁.Γ tm₁.Λ tm₁.σ tm₁.kDecidableEq (tm₁.m lab) v S)) := by
            simp only [FinTM2.step, TM2.step, liftCfg₁, compFinTM2]
            exact congrArg some (stepAux_liftStmt₁ tm₁ tm₂ tr d (tm₁.m lab) v S)
          rw [hstep]
          exact ih _ h

private theorem comp_phase2 (n : ℕ) (c c' : tm₂.Cfg)
    (h : (flip bind tm₂.step)^[n] (some c) = some c') :
    (flip bind (compFinTM2 tm₁ tm₂ tr d).step)^[n] (some (liftCfg₂ tm₁ tm₂ tr d c)) =
      some (liftCfg₂ tm₁ tm₂ tr d c') := by
  induction n generalizing c with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    exact congrArg _ h
  | succ n ih =>
    rw [flip_bind_iter_succ] at h ⊢
    cases hc : tm₂.step c with
    | none =>
      rw [hc, iter_bind_none] at h
      cases h
    | some c₁ =>
      rw [hc] at h
      cases c with
      | mk l v S =>
        cases l with
        | none => simp [FinTM2.step, TM2.step] at hc
        | some lab =>
          simp only [FinTM2.step, TM2.step] at hc
          have hc1 : c₁ = @TM2.stepAux tm₂.K tm₂.Γ tm₂.Λ tm₂.σ tm₂.kDecidableEq (tm₂.m lab) v S :=
            (Option.some.inj hc).symm
          rw [hc1] at h
          have hstep : (compFinTM2 tm₁ tm₂ tr d).step
              (liftCfg₂ tm₁ tm₂ tr d ⟨some lab, v, S⟩) =
              some (liftCfg₂ tm₁ tm₂ tr d
                (@TM2.stepAux tm₂.K tm₂.Γ tm₂.Λ tm₂.σ tm₂.kDecidableEq (tm₂.m lab) v S)) := by
            simp only [FinTM2.step, TM2.step, liftCfg₂, compFinTM2, Option.map_some]
            exact congrArg some (stepAux_liftStmt₂ tm₁ tm₂ tr d (tm₂.m lab) v S)
          rw [hstep]
          exact ih _ h

private def comp_transfer1 (xs : List (tm₁.Γ tm₁.k₁)) (rev : List (tm₂.Γ tm₂.k₀))
    (o : Option (tm₂.Γ tm₂.k₀)) :
    EvalsToInTime (compFinTM2 tm₁ tm₂ tr d).step
      ⟨some (.inr (.inr 0)), (tm₁.initialState, tm₂.initialState, o),
        mkCompStk tm₁ tm₂ (@Function.update _ _ tm₁.kDecidableEq (fun _ => []) tm₁.k₁ xs)
          (fun _ => []) rev⟩
      (some ⟨some (.inr (.inr 1)), (tm₁.initialState, tm₂.initialState, none),
        mkCompStk tm₁ tm₂ (fun _ => []) (fun _ => []) (xs.reverse.map tr ++ rev)⟩)
      (xs.length + 1) := by
  letI := tm₁.kDecidableEq
  induction xs generalizing rev o with
  | nil =>
    have hupd : Function.update (fun k : tm₁.K => ([] : List (tm₁.Γ k))) tm₁.k₁ [] =
        fun _ => [] := by
      funext k
      by_cases hk : k = tm₁.k₁
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    refine evalsToInTime_one ?_
    change some (@TM2.stepAux _ _ _ _ (compKDecEq tm₁ tm₂)
      ((compFinTM2 tm₁ tm₂ tr d).m (.inr (.inr 0))) _ _) = _
    dsimp only [compFinTM2]
    simp only [TM2.stepAux, mkCompStk, hupd, List.head?_nil, Option.map_none,
      Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.map_nil, List.nil_append]
    rw [mkCompStk_update_inl, hupd]
    rfl
  | cons a xs ih =>
    have hstep : (compFinTM2 tm₁ tm₂ tr d).step
        ⟨some (.inr (.inr 0)), (tm₁.initialState, tm₂.initialState, o),
          mkCompStk tm₁ tm₂ (Function.update (fun _ => []) tm₁.k₁ (a :: xs)) (fun _ => []) rev⟩ =
        some ⟨some (.inr (.inr 0)), (tm₁.initialState, tm₂.initialState, some (tr a)),
          mkCompStk tm₁ tm₂ (Function.update (fun _ => []) tm₁.k₁ xs) (fun _ => [])
            (tr a :: rev)⟩ := by
      change some (@TM2.stepAux _ _ _ _ (compKDecEq tm₁ tm₂)
        ((compFinTM2 tm₁ tm₂ tr d).m (.inr (.inr 0))) _ _) = _
      dsimp only [compFinTM2]
      simp only [TM2.stepAux, mkCompStk, Function.update_self, List.head?_cons,
        Option.map_some, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
      rw [mkCompStk_update_inl, Function.update_idem, mkCompStk_update_rev]
      rfl
    have hrest := ih (tr a :: rev) (some (tr a))
    simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append] at hrest ⊢
    exact evalsToInTime_step hstep hrest

private def comp_transfer2 (rev dst : List (tm₂.Γ tm₂.k₀)) (o : Option (tm₂.Γ tm₂.k₀)) :
    EvalsToInTime (compFinTM2 tm₁ tm₂ tr d).step
      ⟨some (.inr (.inr 1)), (tm₁.initialState, tm₂.initialState, o),
        mkCompStk tm₁ tm₂ (fun _ => [])
          (@Function.update _ _ tm₂.kDecidableEq (fun _ => []) tm₂.k₀ dst) rev⟩
      (some ⟨some (.inr (.inl tm₂.main)), (tm₁.initialState, tm₂.initialState, none),
        mkCompStk tm₁ tm₂ (fun _ => [])
          (@Function.update _ _ tm₂.kDecidableEq (fun _ => []) tm₂.k₀ (rev.reverse ++ dst)) []⟩)
      (rev.length + 1) := by
  letI := tm₂.kDecidableEq
  induction rev generalizing dst o with
  | nil =>
    refine evalsToInTime_one ?_
    change some (@TM2.stepAux _ _ _ _ (compKDecEq tm₁ tm₂)
      ((compFinTM2 tm₁ tm₂ tr d).m (.inr (.inr 1))) _ _) = _
    dsimp only [compFinTM2]
    simp only [TM2.stepAux, mkCompStk, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append]
    rw [mkCompStk_update_rev]
    rfl
  | cons a rev ih =>
    have hstep : (compFinTM2 tm₁ tm₂ tr d).step
        ⟨some (.inr (.inr 1)), (tm₁.initialState, tm₂.initialState, o),
          mkCompStk tm₁ tm₂ (fun _ => [])
            (Function.update (fun _ => []) tm₂.k₀ dst) (a :: rev)⟩ =
        some ⟨some (.inr (.inr 1)), (tm₁.initialState, tm₂.initialState, some a),
          mkCompStk tm₁ tm₂ (fun _ => [])
            (Function.update (fun _ => []) tm₂.k₀ (a :: dst)) rev⟩ := by
      change some (@TM2.stepAux _ _ _ _ (compKDecEq tm₁ tm₂)
        ((compFinTM2 tm₁ tm₂ tr d).m (.inr (.inr 1))) _ _) = _
      dsimp only [compFinTM2]
      simp only [TM2.stepAux, mkCompStk, List.head?_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, List.tail_cons]
      rw [mkCompStk_update_rev, mkCompStk_update_inr_inl]
      simp only [mkCompStk, Function.update_self, Function.update_idem]
      rfl
    have hrest := ih (a :: dst) (some a)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
    exact evalsToInTime_step hstep hrest

private theorem comp_initList_eq (l : List (tm₁.Γ tm₁.k₀)) :
    initList (compFinTM2 tm₁ tm₂ tr d) l = liftCfg₁ tm₁ tm₂ tr d (initList tm₁ l) := by
  refine cfg_eq rfl rfl (fun k => ?_)
  cases k with
  | inl k' =>
    dsimp only [initList, liftCfg₁, mkCompStk, compFinTM2]
    by_cases hk : k' = tm₁.k₀
    · subst hk; simp only [↓reduceDIte]
    · have hne : (Sum.inl k' : CompK tm₁ tm₂) ≠ .inl tm₁.k₀ := fun h => hk (Sum.inl.inj h)
      simp [hk, hne]
  | inr x' =>
    cases x' with
    | inl k' =>
      dsimp only [initList, liftCfg₁, mkCompStk, compFinTM2]
      have hne : (Sum.inr (.inl k') : CompK tm₁ tm₂) ≠ .inl tm₁.k₀ := fun h => by cases h
      simp [hne]
    | inr u =>
      cases u
      dsimp only [initList, liftCfg₁, mkCompStk, compFinTM2]
      have hne : (Sum.inr (.inr ()) : CompK tm₁ tm₂) ≠ .inl tm₁.k₀ := fun h => by cases h
      simp [hne]

private theorem comp_haltList_eq (l : List (tm₂.Γ tm₂.k₁)) :
    liftCfg₂ tm₁ tm₂ tr d (haltList tm₂ l) = haltList (compFinTM2 tm₁ tm₂ tr d) l := by
  refine cfg_eq rfl rfl (fun k => ?_)
  cases k with
  | inl k' =>
    dsimp only [haltList, liftCfg₂, mkCompStk, compFinTM2]
    have hne : (Sum.inl k' : CompK tm₁ tm₂) ≠ .inr (.inl tm₂.k₁) := fun h => by cases h
    simp [hne]
  | inr x' =>
    cases x' with
    | inl k' =>
      dsimp only [haltList, liftCfg₂, mkCompStk, compFinTM2]
      by_cases hk : k' = tm₂.k₁
      · subst hk; simp only [↓reduceDIte]
      · have hne : (Sum.inr (.inl k') : CompK tm₁ tm₂) ≠ .inr (.inl tm₂.k₁) :=
          fun h => hk (Sum.inl.inj (Sum.inr.inj h))
        simp [hk, hne]
    | inr u =>
      cases u
      dsimp only [haltList, liftCfg₂, mkCompStk, compFinTM2]
      have hne : (Sum.inr (.inr ()) : CompK tm₁ tm₂) ≠ .inr (.inl tm₂.k₁) := fun h => by cases h
      simp [hne]

private theorem haltList_stk_eq_update (tm : FinTM2) (l : List (tm.Γ tm.k₁)) :
    (haltList tm l).stk = @Function.update _ _ tm.kDecidableEq (fun _ => []) tm.k₁ l := by
  let _ := tm.kDecidableEq
  funext k
  unfold haltList
  dsimp only
  by_cases hk : k = tm.k₁
  · subst hk; simp
  · simp [hk]

private theorem initList_stk_eq_update (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    (initList tm l).stk = @Function.update _ _ tm.kDecidableEq (fun _ => []) tm.k₀ l := by
  let _ := tm.kDecidableEq
  funext k
  unfold initList
  dsimp only
  by_cases hk : k = tm.k₀
  · subst hk; simp
  · simp [hk]

end CompTM

/-- Polynomial-time computability is closed under function composition (with explicit encodings). -/
theorem isPolyTimeWithEncoding_comp {α β γ Γα Γβ Γγ : Type} [Inhabited Γβ]
    {ea : Computability.Encoding α Γα} {eb : Computability.Encoding β Γβ}
    {ec : Computability.Encoding γ Γγ}
    {f : α → β} {g : β → γ}
    (hf : IsPolyTimeWithEncoding ea eb f) (hg : IsPolyTimeWithEncoding eb ec g) :
    IsPolyTimeWithEncoding ea ec (g ∘ f) := by
  obtain ⟨M₁⟩ := hf
  obtain ⟨M₂⟩ := hg
  let tr : M₁.tm.Γ M₁.tm.k₁ ≃ M₂.tm.Γ M₂.tm.k₀ :=
    M₁.outputAlphabet.trans M₂.inputAlphabet.symm
  let d : M₂.tm.Γ M₂.tm.k₀ := M₂.inputAlphabet.symm default
  let tm := compFinTM2 M₁.tm M₂.tm tr d
  let B : Polynomial ℕ := Polynomial.X + Polynomial.C (maxPushPerStep M₁.tm) * M₁.time
  let T : Polynomial ℕ := M₁.time + Polynomial.C 2 * (B + 1) + M₂.time.comp B
  refine ⟨⟨⟨tm, M₁.inputAlphabet, M₂.outputAlphabet⟩, T, ?_⟩⟩
  intro a
  have h1 := M₁.outputsFun a
  have h2 := M₂.outputsFun (f a)
  have hlen_raw := length_output_le_of_TM2OutputsInTime h1
  simp only [List.length_map] at hlen_raw
  have hlen : (eb.encode (f a)).length ≤ B.eval (ea.encode a).length := by
    simp only [B, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    exact hlen_raw
  have hp1 : EvalsToInTime tm.step (initList tm (List.map M₁.inputAlphabet.invFun (ea.encode a)))
      (some (liftCfg₁ M₁.tm M₂.tm tr d
        (haltList M₁.tm (List.map M₁.outputAlphabet.invFun (eb.encode (f a))))))
      (M₁.time.eval (ea.encode a).length) := by
    have hinit : initList tm (List.map M₁.inputAlphabet.invFun (ea.encode a)) =
        liftCfg₁ M₁.tm M₂.tm tr d
          (initList M₁.tm (List.map M₁.inputAlphabet.invFun (ea.encode a))) :=
      comp_initList_eq M₁.tm M₂.tm tr d (List.map M₁.inputAlphabet.invFun (ea.encode a))
    exact hinit.symm ▸
      ⟨⟨h1.steps, comp_phase1 M₁.tm M₂.tm tr d h1.steps _ _ h1.evals_in_steps⟩, h1.steps_le_m⟩
  have ht1 := comp_transfer1 M₁.tm M₂.tm tr d
    (List.map M₁.outputAlphabet.invFun (eb.encode (f a))) [] none
  have hcfg1_eq : liftCfg₁ M₁.tm M₂.tm tr d
      (haltList M₁.tm (List.map M₁.outputAlphabet.invFun (eb.encode (f a)))) =
      ⟨some (.inr (.inr 0)), (M₁.tm.initialState, M₂.tm.initialState, none),
        mkCompStk M₁.tm M₂.tm
          (@Function.update _ _ M₁.tm.kDecidableEq (fun _ => []) M₁.tm.k₁
            (List.map M₁.outputAlphabet.invFun (eb.encode (f a))))
          (fun _ => []) []⟩ := by
    refine cfg_eq rfl rfl (fun k => ?_)
    have hs := haltList_stk_eq_update M₁.tm (List.map M₁.outputAlphabet.invFun (eb.encode (f a)))
    cases k with
    | inl k' => exact congrFun hs k'
    | inr x' =>
      cases x' with
      | inl k' => rfl
      | inr u => cases u; rfl
  rw [← hcfg1_eq] at ht1
  have ht2 := comp_transfer2 M₁.tm M₂.tm tr d
    ((List.map M₁.outputAlphabet.invFun (eb.encode (f a))).reverse.map tr) [] none
  have hupd_nil : @Function.update _ _ M₂.tm.kDecidableEq
      (fun k : M₂.tm.K => ([] : List (M₂.tm.Γ k))) M₂.tm.k₀ [] = fun _ => [] := by
    let _ := M₂.tm.kDecidableEq
    funext k
    by_cases hk : k = M₂.tm.k₀
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  rw [hupd_nil] at ht2
  simp only [List.append_nil] at ht1 ht2
  have hrev_map : ((List.map M₁.outputAlphabet.invFun (eb.encode (f a))).reverse.map tr).reverse =
      List.map M₂.inputAlphabet.invFun (eb.encode (f a)) := by
    rw [List.map_reverse, List.reverse_reverse, List.map_map]
    congr 1
    funext b
    simp [tr, Equiv.invFun_as_coe]
  rw [hrev_map] at ht2
  have hcfg2_eq : (⟨some (.inr (.inl M₂.tm.main)), (M₁.tm.initialState, M₂.tm.initialState, none),
      mkCompStk M₁.tm M₂.tm (fun _ => [])
        (@Function.update _ _ M₂.tm.kDecidableEq (fun _ => []) M₂.tm.k₀
          (List.map M₂.inputAlphabet.invFun (eb.encode (f a)))) []⟩ : tm.Cfg) =
      liftCfg₂ M₁.tm M₂.tm tr d
        (initList M₂.tm (List.map M₂.inputAlphabet.invFun (eb.encode (f a)))) := by
    refine cfg_eq rfl rfl (fun k => ?_)
    have hs := initList_stk_eq_update M₂.tm (List.map M₂.inputAlphabet.invFun (eb.encode (f a)))
    cases k with
    | inl k' => rfl
    | inr x' =>
      cases x' with
      | inl k' => exact (congrFun hs k').symm
      | inr u => cases u; rfl
  rw [hcfg2_eq] at ht2
  have hp2 : EvalsToInTime tm.step
      (liftCfg₂ M₁.tm M₂.tm tr d
        (initList M₂.tm (List.map M₂.inputAlphabet.invFun (eb.encode (f a)))))
      (some (haltList tm (List.map M₂.outputAlphabet.invFun (ec.encode (g (f a))))))
      (M₂.time.eval (eb.encode (f a)).length) := by
    have hhalt : liftCfg₂ M₁.tm M₂.tm tr d
        (haltList M₂.tm (List.map M₂.outputAlphabet.invFun (ec.encode (g (f a))))) =
        haltList tm (List.map M₂.outputAlphabet.invFun (ec.encode (g (f a)))) :=
      comp_haltList_eq M₁.tm M₂.tm tr d (List.map M₂.outputAlphabet.invFun (ec.encode (g (f a))))
    exact hhalt ▸
      ⟨⟨h2.steps, comp_phase2 M₁.tm M₂.tm tr d h2.steps _ _ h2.evals_in_steps⟩, h2.steps_le_m⟩
  have h12 := EvalsToInTime.trans tm.step _ _ _ _ _ hp1 ht1
  have h123 := EvalsToInTime.trans tm.step _ _ _ _ _ h12 ht2
  have h1234 := EvalsToInTime.trans tm.step _ _ _ _ _ h123 hp2
  refine evalsToInTime_mono h1234 ?_
  have hM2_le : M₂.time.eval (eb.encode (f a)).length ≤
      (M₂.time.comp B).eval (ea.encode a).length := by
    rw [Polynomial.eval_comp]
    exact polynomial_eval_mono hlen
  simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
    List.length_map, List.length_reverse]
  omega

/-- Polynomial-time computability is closed under composition (`BitstringEncoding` version). -/
theorem isPolyTime_comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (g ∘ f) :=
  isPolyTimeWithEncoding_comp hf hg

/- Section 3: Elementary poly-time functions (`const`, `of_bool`, `not`, `fst`, `beq_const`) -/

/-- Helper statement pushing a fixed list `ys` (tail first so `ys` ends on top) onto stack `k`. -/
def pushListStmt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], cont => cont
  | y :: ys, cont => pushListStmt k ys (.push k (fun _ => y) cont)

theorem stepAux_pushListStmt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (ys : List (Γ k)) (cont : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushListStmt k ys cont) v S =
      TM2.stepAux cont v (Function.update S k (ys ++ S k)) := by
  induction ys generalizing cont S with
  | nil =>
    simp [pushListStmt]
  | cons y ys ih =>
    simp only [pushListStmt]
    rw [ih]
    simp only [TM2.stepAux, Function.update_self, Function.update_idem, List.cons_append]

/-- Every constant function between `BitstringEncoding` types is computable in polynomial time. -/
theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (b : β) :
    IsPolyTime (fun _ : α => b) := by
  let tm : FinTM2 := {
    K := Unit
    k₀ := ()
    k₁ := ()
    Γ := fun _ => Bool
    Λ := Unit
    main := ()
    σ := Option Bool
    initialState := none
    m := fun _ =>
      .pop () (fun _ o => o)
        (.branch Option.isSome
          (.goto (fun _ => ()))
          (pushListStmt () (bitEncode b) (.load (fun _ => none) .halt)))
  }
  refine ⟨⟨⟨tm, Equiv.refl _, Equiv.refl _⟩, Polynomial.X + 1, ?_⟩⟩
  intro a
  suffices hloop : ∀ (l : List Bool) (o : Option Bool),
      EvalsToInTime tm.step
        ⟨some (), o, fun _ => l⟩
        (some (haltList tm (bitEncode b)))
        (l.length + 1) by
    have h0 := hloop (bitEncode a) none
    have hinit : initList tm (bitEncode a) = ⟨some (), none, fun _ => bitEncode a⟩ :=
      cfg_eq rfl rfl (fun k => by cases k; rfl)
    change EvalsToInTime tm.step
      (initList tm (List.map id (bitEncode a)))
      (some (haltList tm (List.map id (bitEncode b))))
      ((Polynomial.X + 1).eval (bitEncode a).length)
    simp only [List.map_id, hinit, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact h0
  intro l
  induction l with
  | nil =>
    intro o
    refine evalsToInTime_one ?_
    simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil]
    rw [stepAux_pushListStmt]
    simp only [TM2.stepAux]
    exact congrArg some (cfg_eq rfl rfl (fun k => by cases k; dsimp only [haltList, tm]; simp))
  | cons x xs ih =>
    intro o
    have hstep : tm.step ⟨some (), o, fun _ => x :: xs⟩ =
        some ⟨some (), some x, fun _ => xs⟩ := by
      simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons]
      exact congrArg some (cfg_eq rfl rfl (fun k => by cases k; simp))
    exact evalsToInTime_step hstep (ih (some x))

/-- Any function `f : Bool → β` is computable in polynomial time. -/
theorem isPolyTime_of_bool {β : Type} [BitstringEncoding β] (f : Bool → β) :
    IsPolyTime f := by
  let tm : FinTM2 := {
    K := Unit
    k₀ := ()
    k₁ := ()
    Γ := fun _ => Bool
    Λ := Unit
    main := ()
    σ := Option Bool
    initialState := none
    m := fun _ =>
      .pop () (fun _ o => o)
        (.branch (fun o => o == some true)
          (pushListStmt () (bitEncode (f true)) (.load (fun _ => none) .halt))
          (pushListStmt () (bitEncode (f false)) (.load (fun _ => none) .halt)))
  }
  refine ⟨⟨⟨tm, Equiv.refl _, Equiv.refl _⟩, 1, ?_⟩⟩
  intro b
  change EvalsToInTime tm.step
    (initList tm (List.map id [b]))
    (some (haltList tm (List.map id (bitEncode (f b)))))
    ((1 : Polynomial ℕ).eval ([b]).length)
  simp only [List.map_id, Polynomial.eval_one]
  refine evalsToInTime_one ?_
  have hinit : initList tm [b] = ⟨some (), none, fun _ => [b]⟩ :=
    cfg_eq rfl rfl (fun k => by cases k; rfl)
  rw [hinit]
  cases b
  · change some (TM2.stepAux
      (pushListStmt () (bitEncode (f false)) (.load (fun _ => none) .halt))
      (some false) (Function.update (fun _ : Unit => [false]) () [])) = _
    rw [stepAux_pushListStmt]
    simp only [TM2.stepAux]
    exact congrArg some (cfg_eq rfl rfl (fun k => by cases k; dsimp only [haltList, tm]; simp))
  · change some (TM2.stepAux
      (pushListStmt () (bitEncode (f true)) (.load (fun _ => none) .halt))
      (some true) (Function.update (fun _ : Unit => [true]) () [])) = _
    rw [stepAux_pushListStmt]
    simp only [TM2.stepAux]
    exact congrArg some (cfg_eq rfl rfl (fun k => by cases k; dsimp only [haltList, tm]; simp))

/-- Boolean negation is computable in polynomial time. -/
theorem isPolyTime_bool_not : IsPolyTime (fun b : Bool => !b) :=
  isPolyTime_of_bool (fun b => !b)

/-- First projection `Prod.fst : List Bool × List Bool → List Bool` is polynomial-time. -/
theorem isPolyTime_fst_bitstring :
    IsPolyTime (Prod.fst : List Bool × List Bool → List Bool) := by
  let tm : FinTM2 := {
    K := Fin 2
    k₀ := 0
    k₁ := 0
    Γ := fun _ => Bool
    Λ := Fin 3
    main := 0
    σ := Option Bool
    initialState := none
    m := fun
      | ⟨0, _⟩ =>
        .pop 0 (fun _ o => o)
          (.branch (fun o => o == some true)
            (.pop 0 (fun _ o => o)
              (.push 1 (fun o => o.getD false)
                (.goto (fun _ => 0))))
            (.goto (fun _ => 1)))
      | ⟨1, _⟩ =>
        .pop 0 (fun _ o => o)
          (.branch Option.isSome
            (.goto (fun _ => 1))
            (.goto (fun _ => 2)))
      | ⟨2, _⟩ =>
        .pop 1 (fun _ o => o)
          (.branch Option.isSome
            (.push 0 (fun o => o.getD false)
              (.goto (fun _ => 2)))
            (.load (fun _ => none) .halt))
  }
  let mkS (s0 s1 : List Bool) : ∀ _ : Fin 2, List Bool
    | ⟨0, _⟩ => s0
    | ⟨1, _⟩ => s1
  have hmk0 : ∀ s0 s1 val, Function.update (mkS s0 s1) 0 val = mkS val s1 := by
    intro s0 s1 val; funext k; fin_cases k <;> rfl
  have hmk1 : ∀ s0 s1 val, Function.update (mkS s0 s1) 1 val = mkS s0 val := by
    intro s0 s1 val; funext k; fin_cases k <;> rfl
  have hph0 : ∀ (l rest rev : List Bool) (o : Option Bool),
      EvalsToInTime tm.step
        ⟨some 0, o, mkS (delimit l ++ rest) rev⟩
        (some ⟨some 1, some false, mkS rest (l.reverse ++ rev)⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
      intro rest rev o
      refine evalsToInTime_one ?_
      dsimp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.singleton_append, mkS]
      exact congrArg some (cfg_eq rfl rfl (fun k => by fin_cases k <;> rfl))
    | cons b l ih =>
      intro rest rev o
      have hstep : tm.step ⟨some 0, o, mkS (delimit (b :: l) ++ rest) rev⟩ =
          some ⟨some 0, some b, mkS (delimit l ++ rest) (b :: rev)⟩ := by
        change some (TM2.stepAux
          (.pop 0 (fun _ o => o) (.push 1 (fun o => o.getD false) (.goto (fun _ => 0))))
          (some true) (Function.update (mkS (true :: b :: delimit l ++ rest) rev) 0
            (b :: delimit l ++ rest))) = _
        rw [hmk0]
        dsimp only [TM2.stepAux, mkS]
        exact congrArg some (cfg_eq rfl rfl (fun k => by fin_cases k <;> rfl))
      have hrest := ih rest (b :: rev) (some b)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
      exact evalsToInTime_step hstep hrest
  have hph1 : ∀ (rest rev : List Bool) (o : Option Bool),
      EvalsToInTime tm.step
        ⟨some 1, o, mkS rest rev⟩
        (some ⟨some 2, none, mkS [] rev⟩)
        (rest.length + 1) := by
    intro rest
    induction rest with
    | nil =>
      intro rev o
      refine evalsToInTime_one ?_
      simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil]
      exact congrArg some (cfg_eq rfl rfl (fun k => by fin_cases k <;> rfl))
    | cons b rest ih =>
      intro rev o
      have hstep : tm.step ⟨some 1, o, mkS (b :: rest) rev⟩ =
          some ⟨some 1, some b, mkS rest rev⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
          Option.isSome_some, Bool.cond_true, List.tail_cons]
        exact congrArg some (cfg_eq rfl rfl (fun k => by fin_cases k <;> rfl))
      exact evalsToInTime_step hstep (ih rev (some b))
  have hph2 : ∀ (rev dst : List Bool) (o : Option Bool),
      EvalsToInTime tm.step
        ⟨some 2, o, mkS dst rev⟩
        (some (haltList tm (rev.reverse ++ dst)))
        (rev.length + 1) := by
    intro rev
    induction rev with
    | nil =>
      intro dst o
      refine evalsToInTime_one ?_
      simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append]
      exact congrArg some (cfg_eq rfl rfl (fun k => by fin_cases k <;> rfl))
    | cons b rev ih =>
      intro dst o
      have hstep : tm.step ⟨some 2, o, mkS dst (b :: rev)⟩ =
          some ⟨some 2, some b, mkS (b :: dst) rev⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
          Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some]
        exact congrArg some (cfg_eq rfl rfl (fun k => by fin_cases k <;> rfl))
      have hrest := ih (b :: dst) (some b)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
      exact evalsToInTime_step hstep hrest
  refine ⟨⟨⟨tm, Equiv.refl _, Equiv.refl _⟩, Polynomial.X + 3, ?_⟩⟩
  intro ⟨x, w⟩
  change EvalsToInTime tm.step
    (initList tm (List.map id (bitEncode (x, w))))
    (some (haltList tm (List.map id (bitEncode x))))
    ((Polynomial.X + 3).eval (bitEncode (x, w)).length)
  simp only [List.map_id]
  have hinit : initList tm (bitEncode (x, w)) =
      ⟨some 0, none, mkS (delimit (bitEncode x) ++ bitEncode w) []⟩ :=
    cfg_eq rfl rfl (fun k => by fin_cases k <;> rfl)
  rw [hinit]
  have hp0 := hph0 (bitEncode x) (bitEncode w) [] none
  have hp1 := hph1 (bitEncode w) (bitEncode x).reverse (some false)
  have hp2 := hph2 (bitEncode x).reverse [] none
  simp only [List.append_nil, List.reverse_reverse] at hp0 hp1 hp2
  have h01 := EvalsToInTime.trans tm.step _ _ _ _ _ hp0 hp1
  have h012 := EvalsToInTime.trans tm.step _ _ _ _ _ h01 hp2
  refine evalsToInTime_mono h012 ?_
  have hlen : (bitEncode (x, w)).length = 2 * (bitEncode x).length + 1 + (bitEncode w).length := by
    change (delimit (bitEncode x) ++ bitEncode w).length = _
    rw [List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, List.length_reverse]
  omega

/-- Deciding equality with a fixed bitstring `c` is in `P`. -/
theorem isPolyTime_beq_const (c : List Bool) :
    IsPolyTime (fun x : List Bool => decide (x = c)) := by
  let target := bitEncode c
  let n := target.length
  let tm : FinTM2 := {
    K := Unit
    k₀ := ()
    k₁ := ()
    Γ := fun _ => Bool
    Λ := Fin (n + 2)
    main := ⟨0, by omega⟩
    σ := Option Bool
    initialState := none
    m := fun ⟨i, _⟩ =>
      if hlt : i < n then
        .pop () (fun _ o => o)
          (.branch (fun o => o == some (target[i]'hlt))
            (.goto (fun _ => ⟨i + 1, by omega⟩))
            (.goto (fun _ => ⟨n + 1, by omega⟩)))
      else if i = n then
        .pop () (fun _ o => o)
          (.branch Option.isSome
            (.goto (fun _ => ⟨n + 1, by omega⟩))
            (.push () (fun _ => true) (.load (fun _ => none) .halt)))
      else
        .pop () (fun _ o => o)
          (.branch Option.isSome
            (.goto (fun _ => ⟨n + 1, by omega⟩))
            (.push () (fun _ => false) (.load (fun _ => none) .halt)))
  }
  have hdrain : ∀ (l : List Bool) (o : Option Bool),
      EvalsToInTime tm.step
        ⟨some ⟨n + 1, by omega⟩, o, fun _ => l⟩
        (some (haltList tm [false]))
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
      intro o
      refine evalsToInTime_one ?_
      have h1 : ¬ (n + 1 < n) := by omega
      have h2 : ¬ (n + 1 = n) := by omega
      simp only [FinTM2.step, TM2.step, tm, h1, h2, ↓reduceDIte, ↓reduceIte, TM2.stepAux,
        List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
      exact congrArg some (cfg_eq rfl rfl (fun k => by cases k; simp))
    | cons b l ih =>
      intro o
      have h1 : ¬ (n + 1 < n) := by omega
      have h2 : ¬ (n + 1 = n) := by omega
      have hstep : tm.step ⟨some ⟨n + 1, by omega⟩, o, fun _ => b :: l⟩ =
          some ⟨some ⟨n + 1, by omega⟩, some b, fun _ => l⟩ := by
        simp only [FinTM2.step, TM2.step, tm, h1, h2, ↓reduceDIte, ↓reduceIte, TM2.stepAux,
          List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
        exact congrArg some (cfg_eq rfl rfl (fun k => by cases k; simp))
      exact evalsToInTime_step hstep (ih (some b))
  have hcmp : ∀ (k : ℕ) (hk : k ≤ n) (l : List Bool) (o : Option Bool),
      EvalsToInTime tm.step
        ⟨some ⟨n - k, by omega⟩, o, fun _ => l⟩
        (some (haltList tm [decide (l = target.drop (n - k))]))
        (l.length + 2) := by
    intro k
    induction k with
    | zero =>
      intro _ l o
      have hsub : n - 0 = n := Nat.sub_zero n
      have hdrop : target.drop n = [] := List.drop_eq_nil_of_le le_rfl
      have hfin : (⟨n - 0, by omega⟩ : Fin (n + 2)) = ⟨n, by omega⟩ := Fin.ext hsub
      rw [hfin, hsub, hdrop]
      cases l with
      | nil =>
        refine evalsToInTime_mono (evalsToInTime_one ?_) (by omega)
        have h1 : ¬ (n < n) := by omega
        simp only [FinTM2.step, TM2.step, tm, h1, ↓reduceDIte, ↓reduceIte, TM2.stepAux,
          List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, decide_true]
        exact congrArg some (cfg_eq rfl rfl (fun u => by cases u; simp))
      | cons b rest =>
        have h1 : ¬ (n < n) := by omega
        have hstep : tm.step ⟨some ⟨n, by omega⟩, o, fun _ => b :: rest⟩ =
            some ⟨some ⟨n + 1, by omega⟩, some b, fun _ => rest⟩ := by
          simp only [FinTM2.step, TM2.step, tm, h1, ↓reduceDIte, ↓reduceIte, TM2.stepAux,
            List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
          exact congrArg some (cfg_eq rfl rfl (fun u => by cases u; simp))
        have hd := hdrain rest (some b)
        exact evalsToInTime_mono (evalsToInTime_step hstep hd) (by simp)
    | succ k ih =>
      intro hk l o
      have hlt : n - (k + 1) < n := by omega
      have hnext : n - (k + 1) + 1 = n - k := by omega
      have hdrop :
          target.drop (n - (k + 1)) = (target[n - (k + 1)]'hlt) :: target.drop (n - k) := by
        rw [← List.cons_getElem_drop_succ (h := hlt), hnext]
      rw [hdrop]
      cases l with
      | nil =>
        have hstep : tm.step ⟨some ⟨n - (k + 1), by omega⟩, o, fun _ => []⟩ =
            some ⟨some ⟨n + 1, by omega⟩, none, fun _ => []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, hlt, ↓reduceDIte, TM2.stepAux,
            List.head?_nil, List.tail_nil]
          have hbeq : (none == some (target[n - (k + 1)]'hlt)) = false := rfl
          rw [hbeq, Bool.cond_false]
          exact congrArg some (cfg_eq rfl rfl (fun u => by cases u; simp))
        have hd := hdrain [] none
        exact evalsToInTime_mono (evalsToInTime_step hstep hd) (by simp)
      | cons b rest =>
        by_cases hb : b = target[n - (k + 1)]'hlt
        · have hstep : tm.step ⟨some ⟨n - (k + 1), by omega⟩, o, fun _ => b :: rest⟩ =
              some ⟨some ⟨n - k, by omega⟩, some b, fun _ => rest⟩ := by
            simp only [FinTM2.step, TM2.step, tm, hlt, ↓reduceDIte, TM2.stepAux,
              List.head?_cons, hb, beq_self_eq_true, Bool.cond_true, List.tail_cons]
            exact congrArg some (cfg_eq (congrArg some (Fin.ext hnext)) rfl
              (fun u => by cases u; simp))
          have hrest := ih (by omega) rest (some b)
          have hdec : decide (b :: rest = (target[n - (k + 1)]'hlt) :: target.drop (n - k)) =
              decide (rest = target.drop (n - k)) := by
            simp [hb]
          rw [hdec]
          exact evalsToInTime_step hstep hrest
        · have hstep : tm.step ⟨some ⟨n - (k + 1), by omega⟩, o, fun _ => b :: rest⟩ =
              some ⟨some ⟨n + 1, by omega⟩, some b, fun _ => rest⟩ := by
            simp only [FinTM2.step, TM2.step, tm, hlt, ↓reduceDIte, TM2.stepAux,
              List.head?_cons, List.tail_cons]
            have hbeq : (some b == some (target[n - (k + 1)]'hlt)) = false := by
              simp [hb]
            rw [hbeq, Bool.cond_false]
            exact congrArg some (cfg_eq rfl rfl (fun u => by cases u; simp))
          have hd := hdrain rest (some b)
          have hdec : decide (b :: rest = (target[n - (k + 1)]'hlt) :: target.drop (n - k)) =
              false := by
            simp [hb]
          rw [hdec]
          exact evalsToInTime_mono (evalsToInTime_step hstep hd) (by simp)
  refine ⟨⟨⟨tm, Equiv.refl _, Equiv.refl _⟩, Polynomial.X + 2, ?_⟩⟩
  intro x
  change EvalsToInTime tm.step
    (initList tm (List.map id (bitEncode x)))
    (some (haltList tm (List.map id [decide (x = c)])))
    ((Polynomial.X + 2).eval (bitEncode x).length)
  simp only [List.map_id, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
  have h0 := hcmp n le_rfl (bitEncode x) none
  have hsub : n - n = 0 := Nat.sub_self n
  have hfin : (⟨n - n, by omega⟩ : Fin (n + 2)) = ⟨0, by omega⟩ := Fin.ext hsub
  rw [hfin, hsub, List.drop_zero] at h0
  have hinit : initList tm (bitEncode x) = ⟨some ⟨0, by omega⟩, none, fun _ => bitEncode x⟩ :=
    cfg_eq rfl rfl (fun u => by cases u; rfl)
  have heq_iff : decide (bitEncode x = bitEncode c) = decide (x = c) := by
    simp [bitEncode_injective.eq_iff]
  rw [hinit, ← heq_iff]
  exact h0

/- Section 4: Basic complexity class inclusions (`coP = P`, `P ⊆ NP`, `P ⊆ coNP`) -/

theorem compl_mem_P_iff {L : DecisionProblem} : Lᶜ ∈ P ↔ L ∈ P := by
  constructor
  · intro h
    have hcomp : IsPolyTime ((fun b : Bool => !b) ∘ Lᶜ) :=
      isPolyTime_comp (f := Lᶜ) h isPolyTime_bool_not
    have heq : ((fun b : Bool => !b) ∘ Lᶜ) = L := by
      funext x
      simp [Function.comp]
    rwa [heq] at hcomp
  · intro h
    show IsPolyTime Lᶜ
    exact isPolyTime_comp (f := L) h isPolyTime_bool_not

theorem P_subset_NP_aux : P ⊆ NP := by
  intro L hL
  refine ⟨0, fun p : List Bool × List Bool => L p.1,
    isPolyTime_comp (f := Prod.fst) isPolyTime_fst_bitstring hL, ?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨[], by simp, hx⟩
  · rintro ⟨_, _, hx⟩
    exact hx

theorem P_subset_coNP_aux : P ⊆ coNP := by
  intro L hL
  exact P_subset_NP_aux (compl_mem_P_iff.mpr hL)

/- Section 5: Structural theory of Disjoint NP and coNP Pairs -/

/-- Polynomial-time many-one reduction between decision problems. -/
def ManyOneRed (A B : DecisionProblem) : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, A x = B (f x)

/-- `L` is complete for a complexity class `C` under polynomial-time many-one reductions. -/
def IsClassComplete (C : DecisionComplexityClass) (L : DecisionProblem) : Prop :=
  L ∈ C ∧ ∀ L' ∈ C, ManyOneRed L' L

/-- Pair reducibility is transitive (`PairReducible` forms a preorder). -/
theorem pairReducible_trans {A₁ B₁ A₂ B₂ A₃ B₃ : DecisionProblem}
    (h₁ : PairReducible A₁ B₁ A₂ B₂) (h₂ : PairReducible A₂ B₂ A₃ B₃) :
    PairReducible A₁ B₁ A₃ B₃ := by
  obtain ⟨f, hf, hfA, hfB⟩ := h₁
  obtain ⟨g, hg, hgA, hgB⟩ := h₂
  exact ⟨g ∘ f, isPolyTime_comp hf hg, fun x hx => hgA _ (hfA x hx), fun x hx => hgB _ (hfB x hx)⟩

/-- Pair reducibility respects swapping both sides. -/
theorem pairReducible_swap {A B A' B' : DecisionProblem}
    (h : PairReducible A B A' B') : PairReducible B A B' A' := by
  obtain ⟨f, hf, hA, hB⟩ := h
  exact ⟨f, hf, hB, hA⟩

/-- P-separability is symmetric in the two components. -/
theorem isPSeparable_symm {A B : DecisionProblem} (h : IsPSeparable A B) :
    IsPSeparable B A := by
  obtain ⟨S, hS, hA, hB⟩ := h
  refine ⟨Sᶜ, compl_mem_P_iff.mpr hS, ?_, ?_⟩
  · intro x hx
    simp [hB x hx]
  · intro x hx
    simp [hA x hx]

/-- P-separability is downward closed under `PairReducible`. -/
theorem isPSeparable_of_pairReducible {A B A' B' : DecisionProblem}
    (hred : PairReducible A B A' B') (hsep : IsPSeparable A' B') :
    IsPSeparable A B := by
  obtain ⟨f, hf, hfA, hfB⟩ := hred
  obtain ⟨S, hS, hSA, hSB⟩ := hsep
  exact ⟨S ∘ f, isPolyTime_comp hf hS, fun x hx => hSA _ (hfA x hx), fun x hx => hSB _ (hfB x hx)⟩

/-- Every P-separable pair reduces to any pair `(A', B')` with witnesses in `A'` and `B'`. -/
theorem pairReducible_of_isPSeparable {A B A' B' : DecisionProblem}
    (hsep : IsPSeparable A B) {a₀ b₀ : List Bool} (ha₀ : A' a₀ = true) (hb₀ : B' b₀ = true) :
    PairReducible A B A' B' := by
  obtain ⟨S, hS, hSA, hSB⟩ := hsep
  let pick : Bool → List Bool := fun b => if b then a₀ else b₀
  refine ⟨pick ∘ S, isPolyTime_comp hS (isPolyTime_of_bool pick), ?_, ?_⟩
  · intro x hx
    simp [pick, hSA x hx, ha₀]
  · intro x hx
    simp [pick, hSB x hx, hb₀]

/-- Completeness of a disjoint NP pair is symmetric. -/
theorem isCompleteNPPair_symm {A B : DecisionProblem} (h : IsCompleteNPPair A B) :
    IsCompleteNPPair B A :=
  ⟨h.1.symm, fun A' B' h' => pairReducible_swap (h.2 B' A' h'.symm)⟩

/-- Completeness of a disjoint coNP pair is symmetric. -/
theorem isCompleteCoNPPair_symm {A B : DecisionProblem} (h : IsCompleteCoNPPair A B) :
    IsCompleteCoNPPair B A :=
  ⟨h.1.symm, fun A' B' h' => pairReducible_swap (h.2 B' A' h'.symm)⟩

/-- Any disjoint NP pair to which a complete disjoint NP pair reduces is itself complete. -/
theorem isCompleteNPPair_of_pairReducible {A B A' B' : DecisionProblem}
    (hcomp : IsCompleteNPPair A B) (hdisj : IsDisjointNPPair A' B')
    (hred : PairReducible A B A' B') : IsCompleteNPPair A' B' :=
  ⟨hdisj, fun C D hCD => pairReducible_trans (hcomp.2 C D hCD) hred⟩

/-- Any disjoint coNP pair to which a complete disjoint coNP pair reduces is itself complete. -/
theorem isCompleteCoNPPair_of_pairReducible {A B A' B' : DecisionProblem}
    (hcomp : IsCompleteCoNPPair A B) (hdisj : IsDisjointCoNPPair A' B')
    (hred : PairReducible A B A' B') : IsCompleteCoNPPair A' B' :=
  ⟨hdisj, fun C D hCD => pairReducible_trans (hcomp.2 C D hCD) hred⟩

/-- A canonical nontrivial disjoint P pair: `({[true]}, {[false]})`. -/
def canonicalTruePairA : DecisionProblem := fun x => decide (x = [true])

/-- Second component of the canonical nontrivial disjoint P pair. -/
def canonicalTruePairB : DecisionProblem := fun x => decide (x = [false])

theorem canonicalTruePair_isDisjointNPPair :
    IsDisjointNPPair canonicalTruePairA canonicalTruePairB where
  memA := P_subset_NP_aux (isPolyTime_beq_const [true])
  memB := P_subset_NP_aux (isPolyTime_beq_const [false])
  disjoint x := by
    simp only [canonicalTruePairA, canonicalTruePairB, decide_eq_true_eq]
    rintro ⟨h1, h2⟩
    rw [h1] at h2
    cases h2

theorem canonicalTruePair_isDisjointCoNPPair :
    IsDisjointCoNPPair canonicalTruePairA canonicalTruePairB where
  memA := P_subset_coNP_aux (isPolyTime_beq_const [true])
  memB := P_subset_coNP_aux (isPolyTime_beq_const [false])
  disjoint := canonicalTruePair_isDisjointNPPair.disjoint

/-- If every disjoint NP pair is P-separable, then a P-separable complete pair exists. -/
theorem exists_complete_pSeparable_iff_all_pSeparable :
    (∃ A B : DecisionProblem, IsCompleteNPPair A B ∧ IsPSeparable A B) ↔
      (∀ A B : DecisionProblem, IsDisjointNPPair A B → IsPSeparable A B) := by
  constructor
  · rintro ⟨A, B, hcomp, hsep⟩ A' B' hdisj
    exact isPSeparable_of_pairReducible (hcomp.2 A' B' hdisj) hsep
  · intro hall
    refine ⟨canonicalTruePairA, canonicalTruePairB, ?_, hall _ _ canonicalTruePair_isDisjointNPPair⟩
    refine ⟨canonicalTruePair_isDisjointNPPair, fun A' B' hdisj => ?_⟩
    exact pairReducible_of_isPSeparable (hall A' B' hdisj) (a₀ := [true]) (b₀ := [false]) rfl rfl

/-- If `P = NP`, then a complete disjoint NP pair exists directly via the canonical P pair. -/
theorem exists_complete_NP_pair_of_P_eq_NP (h : P = NP) :
    ∃ A B : DecisionProblem, IsCompleteNPPair A B := by
  have hall : ∀ A B : DecisionProblem, IsDisjointNPPair A B → IsPSeparable A B := by
    intro A B hAB
    refine ⟨A, by rw [h]; exact hAB.memA, fun _ hx => hx, fun x hx => ?_⟩
    cases hA : A x
    · rfl
    · exact absurd ⟨hA, hx⟩ (hAB.disjoint x)
  obtain ⟨A, B, hcomp, -⟩ := exists_complete_pSeparable_iff_all_pSeparable.mpr hall
  exact ⟨A, B, hcomp⟩

/-- The non-existence of a complete disjoint NP pair implies `P ≠ NP`. -/
theorem P_ne_NP_of_no_complete_disjoint_NP_pair
    (h : ¬∃ A B : DecisionProblem, IsCompleteNPPair A B) : P ≠ NP :=
  fun heq => h (exists_complete_NP_pair_of_P_eq_NP heq)

/-- If `P = NP`, then `NP = coNP`. -/
theorem NP_eq_coNP_of_P_eq_NP (h : P = NP) : NP = coNP := by
  ext L
  simp only [coNP, Set.mem_ofPred_eq, ← h]
  exact compl_mem_P_iff.symm

/-- If `P = NP`, then a complete disjoint coNP pair also exists. -/
theorem exists_complete_coNP_pair_of_P_eq_NP (h : P = NP) :
    ∃ A B : DecisionProblem, IsCompleteCoNPPair A B := by
  have hco : P = coNP := h.trans (NP_eq_coNP_of_P_eq_NP h)
  refine ⟨canonicalTruePairA, canonicalTruePairB, canonicalTruePair_isDisjointCoNPPair, ?_⟩
  intro A' B' hAB
  have hsep : IsPSeparable A' B' := by
    refine ⟨A', by rw [hco]; exact hAB.memA, fun _ hx => hx, fun x hx => ?_⟩
    have := hAB.disjoint x
    cases hA : A' x
    · rfl
    · exact absurd ⟨hA, hx⟩ this
  exact pairReducible_of_isPSeparable hsep (a₀ := [true]) (b₀ := [false]) rfl rfl

/-- The non-existence of a complete disjoint coNP pair implies `P ≠ NP`. -/
theorem P_ne_NP_of_no_complete_disjoint_coNP_pair
    (h : ¬∃ A B : DecisionProblem, IsCompleteCoNPPair A B) : P ≠ NP :=
  fun heq => h (exists_complete_coNP_pair_of_P_eq_NP heq)

/-- Even–Selman–Yacobi (1984): if every disjoint NP pair is P-separable, then `NP ∩ coNP = P`. -/
theorem NP_inter_coNP_eq_P_of_all_pSeparable
    (hall : ∀ A B : DecisionProblem, IsDisjointNPPair A B → IsPSeparable A B) :
    NP ∩ coNP = P := by
  ext L
  constructor
  · rintro ⟨hNP, hcoNP⟩
    have hdisj : IsDisjointNPPair L Lᶜ :=
      ⟨hNP, hcoNP, fun x ⟨h1, h2⟩ => by simp [h1] at h2⟩
    obtain ⟨S, hS, hSL, hSLc⟩ := hall L Lᶜ hdisj
    have heq : S = L := by
      funext x
      cases hLx : L x
      · exact hSLc x (by simp [hLx])
      · exact hSL x hLx
    rwa [← heq]
  · intro hP
    exact ⟨P_subset_NP_aux hP, P_subset_coNP_aux hP⟩

/-- For any NP-complete language `U`, if `NP = coNP`, then `(U, Uᶜ)` is a complete NP pair. -/
theorem isCompleteNPPair_compl_of_isClassComplete (h : NP = coNP) {U : DecisionProblem}
    (hU : IsClassComplete NP U) : IsCompleteNPPair U Uᶜ := by
  have hUc : Uᶜ ∈ NP := by
    have : U ∈ coNP := h ▸ hU.1
    exact this
  refine ⟨⟨hU.1, hUc, fun x ⟨h1, h2⟩ => by simp [h1] at h2⟩, ?_⟩
  intro A B hAB
  obtain ⟨f, hf, hred⟩ := hU.2 A hAB.memA
  refine ⟨f, hf, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← hred x]; exact hx
  · have hA : A x = false := by
      cases hAx : A x
      · rfl
      · exact absurd ⟨hAx, hx⟩ (hAB.disjoint x)
    have hUfx : U (f x) = false := by rw [← hred x]; exact hA
    simp [hUfx]

/-- Under `NP = coNP`, disjoint NP pairs and disjoint coNP pairs coincide. -/
theorem isDisjointNPPair_iff_coNP_of_eq (h : NP = coNP) (A B : DecisionProblem) :
    IsDisjointNPPair A B ↔ IsDisjointCoNPPair A B := by
  constructor
  · intro hAB; exact ⟨h ▸ hAB.memA, h ▸ hAB.memB, hAB.disjoint⟩
  · intro hAB; exact ⟨h.symm ▸ hAB.memA, h.symm ▸ hAB.memB, hAB.disjoint⟩

/-- Under `NP = coNP`, complete disjoint NP pairs and complete disjoint coNP pairs coincide. -/
theorem isCompleteNPPair_iff_coNP_of_eq (h : NP = coNP) (A B : DecisionProblem) :
    IsCompleteNPPair A B ↔ IsCompleteCoNPPair A B := by
  simp only [IsCompleteNPPair, IsCompleteCoNPPair, isDisjointNPPair_iff_coNP_of_eq h]

end Part1

namespace FlatSMPart

open ComplexityTheory Turing BitstringEncoding

inductive FlatInstr where
  | push (k : ℕ) (b : Bool) (next : ℕ)
  | pop (k : ℕ) (onNone onFalse onTrue : ℕ)
  | jmp (next : ℕ)
  | halt (accept : Bool)
  deriving DecidableEq

def pushStackAt? : ℕ → Bool → List (List Bool) → Option (List (List Bool))
  | _, _, [] => none
  | 0, b, s :: rest => some ((b :: s) :: rest)
  | k + 1, b, s :: rest => (pushStackAt? k b rest).map (s :: ·)

def popStackAt? : ℕ → List (List Bool) → Option (Option Bool × List (List Bool))
  | _, [] => none
  | 0, s :: rest =>
    match s with
    | [] => some (none, [] :: rest)
    | b :: bs => some (some b, bs :: rest)
  | k + 1, s :: rest =>
    (popStackAt? k rest).map fun p => (p.1, s :: p.2)

def flatRunAux (prog : List FlatInstr) : ℕ → ℕ → List (List Bool) → Bool
  | 0, _, _ => false
  | fuel + 1, st, stks =>
    match prog[st]? with
    | none => false
    | some (.halt b) => b
    | some (.jmp next) => flatRunAux prog fuel next stks
    | some (.push k b next) =>
      match pushStackAt? k b stks with
      | none => false
      | some stks' => flatRunAux prog fuel next stks'
    | some (.pop k onNone onFalse onTrue) =>
      match popStackAt? k stks with
      | none => false
      | some (none, stks') => flatRunAux prog fuel onNone stks'
      | some (some false, stks') => flatRunAux prog fuel onFalse stks'
      | some (some true, stks') => flatRunAux prog fuel onTrue stks'

def flatRun (numStacks : ℕ) (prog : List FlatInstr) (steps : ℕ) (input : List Bool) : Bool :=
  flatRunAux prog steps 0 (input :: List.replicate (numStacks - 1) [])

/- ## Layer 1: Abstract Stack Machine and Flattening -/

private inductive AbsInstr (K S : Type) where
  | push (k : K) (b : Bool) (next : S)
  | pop (k : K) (onNone onFalse onTrue : S)
  | jmp (next : S)
  | halt (accept : Bool)

private def absRun {K S : Type} [DecidableEq K] (code : S → AbsInstr K S) :
    ℕ → S → (K → List Bool) → Bool
  | 0, _, _ => false
  | fuel + 1, s, stk =>
    match code s with
    | .halt b => b
    | .jmp next => absRun code fuel next stk
    | .push k b next => absRun code fuel next (Function.update stk k (b :: stk k))
    | .pop k onNone onFalse onTrue =>
      match stk k with
      | [] => absRun code fuel onNone stk
      | false :: bs => absRun code fuel onFalse (Function.update stk k bs)
      | true :: bs => absRun code fuel onTrue (Function.update stk k bs)

private lemma pushStackAt?_ofFn :
    ∀ {n : ℕ} (f : Fin n → List Bool) (i : Fin n) (b : Bool),
      pushStackAt? i.val b (List.ofFn f) =
        some (List.ofFn (Function.update f i (b :: f i)))
  | 0, _, i, _ => Fin.elim0 i
  | _ + 1, f, i, b => by
    refine Fin.cases ?_ ?_ i
    · simp [List.ofFn_succ, pushStackAt?, Function.update_self]
    · intro j
      rw [List.ofFn_succ, Fin.val_succ, pushStackAt?, pushStackAt?_ofFn]
      simp only [Option.map_some, List.ofFn_succ]
      congr 1
      rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
      congr 2
      funext r
      by_cases h : r = j
      · subst h; simp [Function.update_self]
      · simp [Function.update_of_ne h, Function.update_of_ne (Fin.succ_inj.ne.mpr h)]

private lemma popStackAt?_ofFn :
    ∀ {n : ℕ} (f : Fin n → List Bool) (i : Fin n),
      popStackAt? i.val (List.ofFn f) =
        some ((f i).head?, List.ofFn (Function.update f i (f i).tail))
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i => by
    refine Fin.cases ?_ ?_ i
    · cases h0 : f 0 with
      | nil =>
        simp [List.ofFn_succ, popStackAt?, h0, Function.update_self]
      | cons b bs =>
        simp [List.ofFn_succ, popStackAt?, h0, Function.update_self]
    · intro j
      rw [List.ofFn_succ, Fin.val_succ, popStackAt?, popStackAt?_ofFn]
      simp only [Option.map_some, List.ofFn_succ]
      congr 2
      rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
      congr 2
      funext r
      by_cases h : r = j
      · subst h; simp [Function.update_self]
      · simp [Function.update_of_ne h, Function.update_of_ne (Fin.succ_inj.ne.mpr h)]

private lemma update_comp_symm {K α : Type} [DecidableEq K] {n : ℕ} (e : K ≃ Fin n)
    (stk : K → α) (k : K) (v : α) :
    Function.update (stk ∘ e.symm) (e k) v = Function.update stk k v ∘ e.symm := by
  funext i
  by_cases h : i = e k
  · subst h; simp [Function.update_self]
  · have h' : e.symm i ≠ k := fun heq => h (by rw [← heq, Equiv.apply_symm_apply])
    simp [Function.update_of_ne h, Function.update_of_ne h']

private lemma flatten_absRun {K S : Type} [DecidableEq K] [Fintype K] [Fintype S]
    (k₀ : K) (s₀ : S) (code : S → AbsInstr K S) :
    ∃ (numStacks : ℕ) (prog : List FlatInstr),
      1 ≤ numStacks ∧
      ∀ (fuel : ℕ) (input : List Bool),
        flatRun numStacks prog fuel input =
          absRun code fuel s₀ (fun k => if k = k₀ then input else []) := by
  classical
  have hKpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨k₀⟩
  have hSpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨s₀⟩
  let eK0 : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let eK : K ≃ Fin (Fintype.card K) := eK0.trans (Equiv.swap (eK0 k₀) ⟨0, hKpos⟩)
  let eS0 : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let eS : S ≃ Fin (Fintype.card S) := eS0.trans (Equiv.swap (eS0 s₀) ⟨0, hSpos⟩)
  have heK0 : eK k₀ = ⟨0, hKpos⟩ := by simp [eK]
  have heS0 : eS s₀ = ⟨0, hSpos⟩ := by simp [eS]
  let compileInstr : AbsInstr K S → FlatInstr
    | .push k b next => .push (eK k).val b (eS next).val
    | .pop k n f t => .pop (eK k).val (eS n).val (eS f).val (eS t).val
    | .jmp next => .jmp (eS next).val
    | .halt b => .halt b
  let prog : List FlatInstr :=
    List.ofFn fun i : Fin (Fintype.card S) => compileInstr (code (eS.symm i))
  have hsim : ∀ (fuel : ℕ) (s : S) (stk : K → List Bool),
      flatRunAux prog fuel (eS s).val (List.ofFn (stk ∘ eK.symm)) =
        absRun code fuel s stk := by
    intro fuel
    induction fuel with
    | zero => intro s stk; rfl
    | succ fuel ih =>
      intro s stk
      have hget : prog[(eS s).val]? = some (compileInstr (code s)) := by
        simp [prog]
      simp only [flatRunAux, hget, absRun]
      cases hcs : code s with
      | halt b => rfl
      | jmp next =>
        exact ih next stk
      | push k b next =>
        dsimp only [compileInstr]
        rw [pushStackAt?_ofFn]
        have hcomp : (stk ∘ eK.symm) (eK k) = stk k := by simp
        rw [hcomp, update_comp_symm]
        exact ih next _
      | pop k onNone onFalse onTrue =>
        dsimp only [compileInstr]
        rw [popStackAt?_ofFn]
        have hcomp : (stk ∘ eK.symm) (eK k) = stk k := by simp
        rw [hcomp]
        cases hstk : stk k with
        | nil =>
          simp only [List.head?_nil, List.tail_nil]
          have hupd : Function.update (stk ∘ eK.symm) (eK k) [] = stk ∘ eK.symm := by
            rw [← hstk, ← hcomp, Function.update_eq_self]
          rw [hupd]
          exact ih onNone stk
        | cons b bs =>
          cases b with
          | false =>
            simp only [List.head?_cons, List.tail_cons]
            rw [update_comp_symm]
            exact ih onFalse _
          | true =>
            simp only [List.head?_cons, List.tail_cons]
            rw [update_comp_symm]
            exact ih onTrue _
  refine ⟨Fintype.card K, prog, hKpos, fun fuel input => ?_⟩
  unfold flatRun
  have h0val : (eS s₀).val = 0 := congrArg Fin.val heS0
  rw [← h0val]
  have hinit :
      input :: List.replicate (Fintype.card K - 1) [] =
        List.ofFn ((fun k => if k = k₀ then input else []) ∘ eK.symm) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      have hiK : i < Fintype.card K := by simpa using hi2
      cases i with
      | zero =>
        have : eK.symm ⟨0, hiK⟩ = k₀ := by
          rw [← heK0, Equiv.symm_apply_apply]
        simp [this]
      | succ j =>
        have hne : eK.symm ⟨j + 1, hiK⟩ ≠ k₀ := by
          intro heq
          have := congrArg eK heq
          rw [Equiv.apply_symm_apply, heK0] at this
          exact Nat.succ_ne_zero j (congrArg Fin.val this)
        simp [hne]
  rw [hinit]
  exact hsim fuel s₀ _

/- ## Layer 2: Fixed-Width Bit Encoding and `FinTM2` Simulation -/

private abbrev SmallBits (W : ℕ) : Type := {l : List Bool // l.length ≤ W}

private noncomputable instance instFintypeSmallBits (W : ℕ) : Fintype (SmallBits W) := by
  classical
  let g : ((n : Fin (W + 1)) × (Fin n.val → Bool)) → SmallBits W :=
    fun p => ⟨List.ofFn p.2, by simp; omega⟩
  refine Fintype.ofSurjective g fun ⟨l, hl⟩ => ?_
  refine ⟨⟨⟨l.length, Nat.lt_succ_of_le hl⟩, fun i => l[i.val]⟩, ?_⟩
  exact Subtype.ext List.ofFn_getElem

private def encBits (B i : ℕ) : List Bool :=
  List.ofFn fun r : Fin B => i.testBit r.val

private lemma encBits_length (B i : ℕ) : (encBits B i).length = B := by
  simp [encBits]

private lemma encBits_inj {B i j : ℕ} (hi : i < 2 ^ B) (hj : j < 2 ^ B)
    (h : encBits B i = encBits B j) : i = j := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < B
  · have hget := congrArg (fun l => l[r]?) h
    simpa [encBits, hr] using hget
  · have hle : 2 ^ B ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hi hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hj hle)]

private noncomputable def pushSyms {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} [Fintype σ] (k : K) : TM2.Stmt Γ Λ σ → Finset (Γ k) := by
  classical
  intro q
  induction q with
  | push k' f _ ih =>
    exact (if h : k' = k then Finset.univ.image (fun v => h ▸ f v) else ∅) ∪ ih
  | peek _ _ _ ih => exact ih
  | pop _ _ _ ih => exact ih
  | load _ _ ih => exact ih
  | branch _ _ _ ih1 ih2 => exact ih1 ∪ ih2
  | goto _ => exact ∅
  | halt => exact ∅

private lemma pushSyms_subset_of_mem_stmts₁ {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} [Fintype σ] (k : K) {q₁ q₂ : TM2.Stmt Γ Λ σ}
    (h : q₁ ∈ TM2.stmts₁ q₂) : pushSyms k q₁ ⊆ pushSyms k q₂ := by
  classical
  induction q₂ with
  | push k' f q ih =>
    rw [TM2.stmts₁.eq_1, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact Finset.Subset.refl _
    · exact (ih hmem).trans Finset.subset_union_right
  | peek _ _ q ih =>
    rw [TM2.stmts₁.eq_2, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact Finset.Subset.refl _
    · exact ih hmem
  | pop _ _ q ih =>
    rw [TM2.stmts₁.eq_3, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact Finset.Subset.refl _
    · exact ih hmem
  | load _ q ih =>
    rw [TM2.stmts₁.eq_4, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact Finset.Subset.refl _
    · exact ih hmem
  | branch _ q₁' q₂' ih1 ih2 =>
    rw [TM2.stmts₁.eq_5, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hmem | hmem
    · exact Finset.Subset.refl _
    · exact (ih1 hmem).trans Finset.subset_union_left
    · exact (ih2 hmem).trans Finset.subset_union_right
  | goto _ =>
    rw [TM2.stmts₁.eq_6, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.refl _
  | halt =>
    rw [TM2.stmts₁.eq_7, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.refl _

private lemma mem_pushSyms_push {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} [Fintype σ] (k : K) (f : σ → Γ k) (q : TM2.Stmt Γ Λ σ) (v : σ) :
    f v ∈ pushSyms k (.push k f q) := by
  classical
  simp only [pushSyms, dite_true, Finset.mem_union, Finset.mem_image]
  exact Or.inl ⟨v, Finset.mem_univ v, rfl⟩

section Compiler

variable {R : List Bool × List Bool → Bool}
variable (M : Turing.TM2ComputableInPolyTime
  (BitstringEncoding.bitEncode : List Bool × List Bool → List Bool)
  (BitstringEncoding.bitEncode : Bool → List Bool) R)

private instance : DecidableEq M.tm.K := M.tm.kDecidableEq
private instance : Fintype M.tm.K := M.tm.kFin
private instance : Fintype M.tm.Λ := M.tm.ΛFin
private instance : Fintype M.tm.σ := M.tm.σFin
private instance : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin

private noncomputable def allStmts :
    Finset (TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) := by
  classical
  exact Finset.univ.biUnion fun l : M.tm.Λ => TM2.stmts₁ (M.tm.m l)

private abbrev SubStmt : Type := {q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ // q ∈ allStmts M}

private noncomputable instance : Fintype (SubStmt M) := by
  classical
  exact Finset.fintypeCoeSort (allStmts M)

private lemma mem_allStmts (l : M.tm.Λ) : M.tm.m l ∈ allStmts M := by
  classical
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, TM2.stmts₁_self⟩

private lemma sub_mem_allStmts {q₁ q₂ : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ}
    (hq₂ : q₂ ∈ allStmts M) (h : q₁ ∈ TM2.stmts₁ q₂) : q₁ ∈ allStmts M := by
  classical
  rcases Finset.mem_biUnion.mp hq₂ with ⟨l, _, hl⟩
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, TM2.stmts₁_trans hl h⟩

private noncomputable def reachSet (k : M.tm.K) : Finset (M.tm.Γ k) := by
  classical
  exact
    Finset.univ.biUnion (fun l : M.tm.Λ => pushSyms k (M.tm.m l)) ∪
    (if h : M.tm.k₀ = k then Finset.univ.image (fun x : M.tm.Γ M.tm.k₀ => h ▸ x) else ∅) ∪
    (if h : M.tm.k₁ = k then
      {h ▸ M.outputAlphabet.invFun false, h ▸ M.outputAlphabet.invFun true}
    else ∅)

private lemma mem_reachSet_k₀ (x : M.tm.Γ M.tm.k₀) : x ∈ reachSet M M.tm.k₀ := by
  classical
  simp only [reachSet, dite_true, Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inr ⟨x, Finset.mem_univ x, rfl⟩)

private lemma mem_reachSet_output (b : Bool) :
    M.outputAlphabet.invFun b ∈ reachSet M M.tm.k₁ := by
  classical
  simp only [reachSet, dite_true, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  cases b
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma pushSyms_subset_reachSet (k : M.tm.K) {q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ}
    (hq : q ∈ allStmts M) : pushSyms k q ⊆ reachSet M k := by
  classical
  rcases Finset.mem_biUnion.mp hq with ⟨l, _, hl⟩
  have h1 := pushSyms_subset_of_mem_stmts₁ k hl
  have h2 : pushSyms k (M.tm.m l) ⊆
      Finset.univ.biUnion (fun l' : M.tm.Λ => pushSyms k (M.tm.m l')) :=
    Finset.subset_biUnion_of_mem (fun l' : M.tm.Λ => pushSyms k (M.tm.m l')) (Finset.mem_univ l)
  exact h1.trans (h2.trans (Finset.subset_union_left.trans Finset.subset_union_left))

private noncomputable def width (k : M.tm.K) : ℕ :=
  if k = M.tm.k₀ then 1 else (reachSet M k).card + 1

private lemma width_pos (k : M.tm.K) : 1 ≤ width M k := by
  unfold width
  split_ifs <;> omega

private noncomputable def maxWidth : ℕ :=
  Finset.univ.sup (width M)

private lemma width_le_maxWidth (k : M.tm.K) : width M k ≤ maxWidth M :=
  Finset.le_sup (Finset.mem_univ k)

private noncomputable def eReach (k : M.tm.K) :
    {x : M.tm.Γ k // x ∈ reachSet M k} ≃ Fin (reachSet M k).card := by
  classical
  exact (Fintype.equivFin _).trans (finCongr (Fintype.card_coe (reachSet M k)))

private noncomputable def encSym (k : M.tm.K) (x : M.tm.Γ k) : List Bool := by
  classical
  exact
    if h : k = M.tm.k₀ then [M.inputAlphabet (h ▸ x)]
    else if hx : x ∈ reachSet M k then encBits (width M k) (eReach M k ⟨x, hx⟩).val
    else List.replicate (width M k) false

private lemma encSym_length (k : M.tm.K) (x : M.tm.Γ k) :
    (encSym M k x).length = width M k := by
  classical
  unfold encSym width
  split_ifs with h hx
  · rfl
  · simp [encBits_length]
  · simp

private lemma encSym_inj {k : M.tm.K} {x y : M.tm.Γ k}
    (hx : x ∈ reachSet M k) (hy : y ∈ reachSet M k)
    (h : encSym M k x = encSym M k y) : x = y := by
  classical
  unfold encSym at h
  by_cases hk : k = M.tm.k₀
  · subst hk
    simp only [dite_true, List.cons.injEq, and_true] at h
    exact M.inputAlphabet.injective h
  · simp only [hk, dite_false, hx, hy, dite_true] at h
    have hlt1 : (eReach M k ⟨x, hx⟩).val < 2 ^ width M k := by
      have hc := (eReach M k ⟨x, hx⟩).isLt
      have hw : width M k = (reachSet M k).card + 1 := by simp [width, hk]
      rw [hw]
      exact lt_trans (lt_trans hc (Nat.lt_succ_self _)) Nat.lt_two_pow_self
    have hlt2 : (eReach M k ⟨y, hy⟩).val < 2 ^ width M k := by
      have hc := (eReach M k ⟨y, hy⟩).isLt
      have hw : width M k = (reachSet M k).card + 1 := by simp [width, hk]
      rw [hw]
      exact lt_trans (lt_trans hc (Nat.lt_succ_self _)) Nat.lt_two_pow_self
    have heq := encBits_inj hlt1 hlt2 h
    have hfin : eReach M k ⟨x, hx⟩ = eReach M k ⟨y, hy⟩ := Fin.ext heq
    exact congrArg Subtype.val ((eReach M k).injective hfin)

private noncomputable def decBits (k : M.tm.K) (bs : List Bool) : Option (M.tm.Γ k) := by
  classical
  exact if h : ∃ x ∈ reachSet M k, encSym M k x = bs then some h.choose else none

private lemma decBits_encSym {k : M.tm.K} {x : M.tm.Γ k} (hx : x ∈ reachSet M k) :
    decBits M k (encSym M k x) = some x := by
  classical
  have hex : ∃ y ∈ reachSet M k, encSym M k y = encSym M k x := ⟨x, hx, rfl⟩
  simp only [decBits, hex, dite_true]
  congr 1
  exact encSym_inj M hex.choose_spec.1 hx hex.choose_spec.2

private noncomputable def encStack (k : M.tm.K) : List (M.tm.Γ k) → List Bool
  | [] => []
  | x :: xs => encSym M k x ++ encStack k xs

private noncomputable def encStacks (S : (k : M.tm.K) → List (M.tm.Γ k)) :
    M.tm.K → List Bool :=
  fun k => encStack M k (S k)

private def AllReachable (S : (k : M.tm.K) → List (M.tm.Γ k)) : Prop :=
  ∀ k x, x ∈ S k → x ∈ reachSet M k

private lemma encStack_k₀_map (bs : List Bool) :
    encStack M M.tm.k₀ (List.map M.inputAlphabet.invFun bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, encStack, ih]
    have hsym : encSym M M.tm.k₀ (M.inputAlphabet.invFun b) = [b] := by
      simp [encSym]
    rw [hsym]
    rfl

private inductive State where
  | exec (q : SubStmt M) (v : M.tm.σ)
  | pushBits (k : M.tm.K) (bits : SmallBits (maxWidth M)) (next : SubStmt M) (v : M.tm.σ)
  | popBits (q : SubStmt M) (v : M.tm.σ) (acc : SmallBits (maxWidth M))
  | checkOut (acc : SmallBits (maxWidth M))
  | haltState (b : Bool)

private noncomputable instance : Fintype (State M) := by
  classical
  let SumT :=
    (SubStmt M × M.tm.σ) ⊕
    (M.tm.K × SmallBits (maxWidth M) × SubStmt M × M.tm.σ) ⊕
    (SubStmt M × M.tm.σ × SmallBits (maxWidth M)) ⊕
    SmallBits (maxWidth M) ⊕
    Bool
  let fromSum : SumT → State M
    | .inl (q, v) => .exec q v
    | .inr (.inl (k, bits, next, v)) => .pushBits k bits next v
    | .inr (.inr (.inl (q, v, acc))) => .popBits q v acc
    | .inr (.inr (.inr (.inl acc))) => .checkOut acc
    | .inr (.inr (.inr (.inr b))) => .haltState b
  refine Fintype.ofSurjective fromSum fun s => ?_
  cases s with
  | exec q v => exact ⟨.inl (q, v), rfl⟩
  | pushBits k bits next v => exact ⟨.inr (.inl (k, bits, next, v)), rfl⟩
  | popBits q v acc => exact ⟨.inr (.inr (.inl (q, v, acc))), rfl⟩
  | checkOut acc => exact ⟨.inr (.inr (.inr (.inl acc))), rfl⟩
  | haltState b => exact ⟨.inr (.inr (.inr (.inr b))), rfl⟩

private lemma push_sub_mem {k : M.tm.K} {f : M.tm.σ → M.tm.Γ k}
    {q' : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ}
    (hq : TM2.Stmt.push k f q' ∈ allStmts M) : q' ∈ allStmts M := by
  classical
  exact sub_mem_allStmts M hq
    (by rw [TM2.stmts₁.eq_1]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)

private lemma peek_sub_mem {k : M.tm.K} {f : M.tm.σ → Option (M.tm.Γ k) → M.tm.σ}
    {q' : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ}
    (hq : TM2.Stmt.peek k f q' ∈ allStmts M) : q' ∈ allStmts M := by
  classical
  exact sub_mem_allStmts M hq
    (by rw [TM2.stmts₁.eq_2]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)

private lemma pop_sub_mem {k : M.tm.K} {f : M.tm.σ → Option (M.tm.Γ k) → M.tm.σ}
    {q' : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ}
    (hq : TM2.Stmt.pop k f q' ∈ allStmts M) : q' ∈ allStmts M := by
  classical
  exact sub_mem_allStmts M hq
    (by rw [TM2.stmts₁.eq_3]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)

private lemma load_sub_mem {f : M.tm.σ → M.tm.σ}
    {q' : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ}
    (hq : TM2.Stmt.load f q' ∈ allStmts M) : q' ∈ allStmts M := by
  classical
  exact sub_mem_allStmts M hq
    (by rw [TM2.stmts₁.eq_4]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)

private lemma branch_left_sub_mem {f : M.tm.σ → Bool}
    {q₁ q₂ : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ}
    (hq : TM2.Stmt.branch f q₁ q₂ ∈ allStmts M) : q₁ ∈ allStmts M := by
  classical
  exact sub_mem_allStmts M hq (by
    rw [TM2.stmts₁.eq_5]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ TM2.stmts₁_self))

private lemma branch_right_sub_mem {f : M.tm.σ → Bool}
    {q₁ q₂ : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ}
    (hq : TM2.Stmt.branch f q₁ q₂ ∈ allStmts M) : q₂ ∈ allStmts M := by
  classical
  exact sub_mem_allStmts M hq (by
    rw [TM2.stmts₁.eq_5]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ TM2.stmts₁_self))

private noncomputable def code : State M → AbsInstr M.tm.K (State M)
  | .haltState b => .halt b
  | .pushBits k ⟨[], _⟩ next v => .jmp (.exec next v)
  | .pushBits k ⟨b :: bs, hlen⟩ next v =>
    .push k b (.pushBits k ⟨bs, by simp at hlen; omega⟩ next v)
  | .exec ⟨q, hq⟩ v =>
    match q, hq with
    | .push k f q', hq =>
      have hlen : (encSym M k (f v)).reverse.length ≤ maxWidth M := by
        rw [List.length_reverse, encSym_length]
        exact width_le_maxWidth M k
      .jmp (.pushBits k ⟨(encSym M k (f v)).reverse, hlen⟩ ⟨q', push_sub_mem M hq⟩ v)
    | .peek k f q', hq =>
      .jmp (.popBits ⟨.peek k f q', hq⟩ v ⟨[], Nat.zero_le _⟩)
    | .pop k f q', hq =>
      .jmp (.popBits ⟨.pop k f q', hq⟩ v ⟨[], Nat.zero_le _⟩)
    | .load f q', hq =>
      .jmp (.exec ⟨q', load_sub_mem M hq⟩ (f v))
    | .branch f q₁ q₂, hq =>
      if f v then .jmp (.exec ⟨q₁, branch_left_sub_mem M hq⟩ v)
      else .jmp (.exec ⟨q₂, branch_right_sub_mem M hq⟩ v)
    | .goto f, _ =>
      .jmp (.exec ⟨M.tm.m (f v), mem_allStmts M (f v)⟩ v)
    | .halt, _ =>
      .jmp (.checkOut ⟨[], Nat.zero_le _⟩)
  | .popBits ⟨q, hq⟩ v ⟨acc, hacc⟩ =>
    match q, hq with
    | .pop k f q', hq =>
      if hlt : acc.length < width M k then
        have hlen : (false :: acc).length ≤ maxWidth M := by
          have := width_le_maxWidth M k; simp; omega
        have hlen' : (true :: acc).length ≤ maxWidth M := by
          have := width_le_maxWidth M k; simp; omega
        .pop k
          (if acc = [] then .exec ⟨q', pop_sub_mem M hq⟩ (f v none) else .haltState false)
          (.popBits ⟨.pop k f q', hq⟩ v ⟨false :: acc, hlen⟩)
          (.popBits ⟨.pop k f q', hq⟩ v ⟨true :: acc, hlen'⟩)
      else
        .jmp (.exec ⟨q', pop_sub_mem M hq⟩ (f v (decBits M k acc.reverse)))
    | .peek k f q', hq =>
      if hlt : acc.length < width M k then
        have hlen : (false :: acc).length ≤ maxWidth M := by
          have := width_le_maxWidth M k; simp; omega
        have hlen' : (true :: acc).length ≤ maxWidth M := by
          have := width_le_maxWidth M k; simp; omega
        .pop k
          (if acc = [] then .exec ⟨q', peek_sub_mem M hq⟩ (f v none) else .haltState false)
          (.popBits ⟨.peek k f q', hq⟩ v ⟨false :: acc, hlen⟩)
          (.popBits ⟨.peek k f q', hq⟩ v ⟨true :: acc, hlen'⟩)
      else
        .jmp (.pushBits k ⟨acc, hacc⟩ ⟨q', peek_sub_mem M hq⟩ (f v (decBits M k acc.reverse)))
    | .push _ _ _, _ => .halt false
    | .load _ _, _ => .halt false
    | .branch _ _ _, _ => .halt false
    | .goto _, _ => .halt false
    | .halt, _ => .halt false
  | .checkOut ⟨acc, _⟩ =>
    if hlt : acc.length < width M M.tm.k₁ then
      have hlen : (false :: acc).length ≤ maxWidth M := by
        have := width_le_maxWidth M M.tm.k₁; simp; omega
      have hlen' : (true :: acc).length ≤ maxWidth M := by
        have := width_le_maxWidth M M.tm.k₁; simp; omega
      .pop M.tm.k₁
        (.haltState false)
        (.checkOut ⟨false :: acc, hlen⟩)
        (.checkOut ⟨true :: acc, hlen'⟩)
    else
      .halt (decide (acc.reverse = encSym M M.tm.k₁ (M.outputAlphabet.invFun true)))

private noncomputable def cfgState (cfg : M.tm.Cfg) : State M :=
  match cfg.l with
  | some l => .exec ⟨M.tm.m l, mem_allStmts M l⟩ cfg.var
  | none => .checkOut ⟨[], Nat.zero_le _⟩

private noncomputable def stmtCost : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → ℕ
  | .push k _ q' => width M k + 2 + stmtCost q'
  | .peek k _ q' => 2 * width M k + 3 + stmtCost q'
  | .pop k _ q' => width M k + 2 + stmtCost q'
  | .load _ q' => 1 + stmtCost q'
  | .branch _ q₁ q₂ => 1 + max (stmtCost q₁) (stmtCost q₂)
  | .goto _ => 1
  | .halt => 1

private lemma sim_pushBits (k : M.tm.K) (next : SubStmt M) (v : M.tm.σ) :
    ∀ (l : List Bool) (hl : l.length ≤ maxWidth M) (r : ℕ) (stk : M.tm.K → List Bool),
      absRun (code M) (l.length + 1 + r) (.pushBits k ⟨l, hl⟩ next v) stk =
        absRun (code M) r (.exec next v) (Function.update stk k (l.reverse ++ stk k))
  | [], hl, r, stk => by
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append,
      Function.update_eq_self]
    have : 1 + r = r + 1 := Nat.add_comm 1 r
    rw [this]
    simp [absRun, code]
  | b :: bs, hl, r, stk => by
    have hstep : (b :: bs).length + 1 + r = (bs.length + 1 + r) + 1 := by simp; omega
    rw [hstep]
    simp only [absRun, code]
    have hbs : bs.length ≤ maxWidth M := by simp at hl; omega
    rw [sim_pushBits k next v bs hbs r (Function.update stk k (b :: stk k))]
    simp only [Function.update_idem, Function.update_self, List.reverse_cons, List.append_assoc,
      List.singleton_append]

private lemma sim_popBits_pop (k : M.tm.K) (f : M.tm.σ → Option (M.tm.Γ k) → M.tm.σ)
    (q' : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (hq : TM2.Stmt.pop k f q' ∈ allStmts M)
    (hq' : q' ∈ allStmts M) (v : M.tm.σ) (rest : List Bool) :
    ∀ (rem acc : List Bool) (hacc : acc.length ≤ maxWidth M)
      (_hsum : acc.length + rem.length = width M k) (r : ℕ) (stk : M.tm.K → List Bool)
      (_hstk : stk k = rem ++ rest),
      absRun (code M) (rem.length + 1 + r)
          (.popBits ⟨.pop k f q', hq⟩ v ⟨acc, hacc⟩) stk =
        absRun (code M) r
          (.exec ⟨q', hq'⟩ (f v (decBits M k (acc.reverse ++ rem))))
          (Function.update stk k rest)
  | [], acc, hacc, hsum, r, stk, hstk => by
    have hlen : ¬ acc.length < width M k := by simp at hsum; omega
    have hstep : ([] : List Bool).length + 1 + r = r + 1 := by simp; omega
    rw [hstep]
    simp only [absRun, code, hlen, ↓reduceDIte, List.append_nil]
    have hupd : Function.update stk k rest = stk := by
      rw [← List.nil_append rest, ← hstk, Function.update_eq_self]
    rw [hupd]
  | b :: rem', acc, hacc, hsum, r, stk, hstk => by
    have hlt : acc.length < width M k := by simp at hsum; omega
    have hstep : (b :: rem').length + 1 + r = (rem'.length + 1 + r) + 1 := by simp; omega
    rw [hstep]
    have hacc' : (b :: acc).length ≤ maxWidth M := by
      have := width_le_maxWidth M k; simp; omega
    have hsum' : (b :: acc).length + rem'.length = width M k := by simp at hsum ⊢; omega
    cases b with
    | false =>
      simp only [absRun, code, hlt, ↓reduceDIte, hstk, List.cons_append]
      rw [sim_popBits_pop k f q' hq hq' v rest rem' (false :: acc) hacc' hsum' r
        (Function.update stk k (rem' ++ rest)) (by simp)]
      simp [Function.update_idem]
    | true =>
      simp only [absRun, code, hlt, ↓reduceDIte, hstk, List.cons_append]
      rw [sim_popBits_pop k f q' hq hq' v rest rem' (true :: acc) hacc' hsum' r
        (Function.update stk k (rem' ++ rest)) (by simp)]
      simp [Function.update_idem]

private lemma sim_popBits_peek (k : M.tm.K) (f : M.tm.σ → Option (M.tm.Γ k) → M.tm.σ)
    (q' : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (hq : TM2.Stmt.peek k f q' ∈ allStmts M)
    (hq' : q' ∈ allStmts M) (v : M.tm.σ) (rest : List Bool) :
    ∀ (rem acc : List Bool) (hacc : acc.length ≤ maxWidth M)
      (_hsum : acc.length + rem.length = width M k) (r : ℕ) (stk : M.tm.K → List Bool)
      (_hstk : stk k = rem ++ rest),
      absRun (code M) (rem.length + 1 + (width M k + 1) + r)
          (.popBits ⟨.peek k f q', hq⟩ v ⟨acc, hacc⟩) stk =
        absRun (code M) r
          (.exec ⟨q', hq'⟩ (f v (decBits M k (acc.reverse ++ rem))))
          (Function.update stk k ((acc.reverse ++ rem) ++ rest))
  | [], acc, hacc, hsum, r, stk, hstk => by
    have hlen : ¬ acc.length < width M k := by simp at hsum; omega
    have haccw : acc.length = width M k := by simp at hsum; omega
    have hstep : ([] : List Bool).length + 1 + (width M k + 1) + r =
        (acc.length + 1 + r) + 1 := by simp [haccw]; omega
    rw [hstep]
    simp only [absRun, code, hlen, ↓reduceDIte, List.append_nil]
    rw [sim_pushBits M k ⟨q', hq'⟩ (f v (decBits M k acc.reverse)) acc hacc r stk]
    simp only [hstk, List.nil_append]
  | b :: rem', acc, hacc, hsum, r, stk, hstk => by
    have hlt : acc.length < width M k := by simp at hsum; omega
    have hstep : (b :: rem').length + 1 + (width M k + 1) + r =
        (rem'.length + 1 + (width M k + 1) + r) + 1 := by simp; omega
    rw [hstep]
    have hacc' : (b :: acc).length ≤ maxWidth M := by
      have := width_le_maxWidth M k; simp; omega
    have hsum' : (b :: acc).length + rem'.length = width M k := by simp at hsum ⊢; omega
    cases b with
    | false =>
      simp only [absRun, code, hlt, ↓reduceDIte, hstk, List.cons_append]
      rw [sim_popBits_peek k f q' hq hq' v rest rem' (false :: acc) hacc' hsum' r
        (Function.update stk k (rem' ++ rest)) (by simp)]
      simp [Function.update_idem]
    | true =>
      simp only [absRun, code, hlt, ↓reduceDIte, hstk, List.cons_append]
      rw [sim_popBits_peek k f q' hq hq' v rest rem' (true :: acc) hacc' hsum' r
        (Function.update stk k (rem' ++ rest)) (by simp)]
      simp [Function.update_idem]

private lemma sim_checkOut (rest : List Bool) :
    ∀ (rem acc : List Bool) (hacc : acc.length ≤ maxWidth M)
      (_hsum : acc.length + rem.length = width M M.tm.k₁) (r : ℕ) (stk : M.tm.K → List Bool)
      (_hstk : stk M.tm.k₁ = rem ++ rest),
      absRun (code M) (rem.length + 1 + r) (.checkOut ⟨acc, hacc⟩) stk =
        decide (acc.reverse ++ rem = encSym M M.tm.k₁ (M.outputAlphabet.invFun true))
  | [], acc, hacc, hsum, r, stk, _ => by
    have hlen : ¬ acc.length < width M M.tm.k₁ := by simp at hsum; omega
    have hstep : ([] : List Bool).length + 1 + r = r + 1 := by simp; omega
    rw [hstep]
    simp [absRun, code, hlen]
  | b :: rem', acc, hacc, hsum, r, stk, hstk => by
    have hlt : acc.length < width M M.tm.k₁ := by simp at hsum; omega
    have hstep : (b :: rem').length + 1 + r = (rem'.length + 1 + r) + 1 := by simp; omega
    rw [hstep]
    have hacc' : (b :: acc).length ≤ maxWidth M := by
      have := width_le_maxWidth M M.tm.k₁; simp; omega
    have hsum' : (b :: acc).length + rem'.length = width M M.tm.k₁ := by simp at hsum ⊢; omega
    cases b with
    | false =>
      simp only [absRun, code, hlt, ↓reduceDIte, hstk, List.cons_append]
      rw [sim_checkOut rest rem' (false :: acc) hacc' hsum' r
        (Function.update stk M.tm.k₁ (rem' ++ rest)) (by simp)]
      simp
    | true =>
      simp only [absRun, code, hlt, ↓reduceDIte, hstk, List.cons_append]
      rw [sim_checkOut rest rem' (true :: acc) hacc' hsum' r
        (Function.update stk M.tm.k₁ (rem' ++ rest)) (by simp)]
      simp

private lemma encStacks_update (S : (k : M.tm.K) → List (M.tm.Γ k))
    (k : M.tm.K) (l : List (M.tm.Γ k)) :
    encStacks M (Function.update S k l) = Function.update (encStacks M S) k (encStack M k l) := by
  funext k'
  by_cases h : k' = k
  · subst h; simp [encStacks, Function.update_self]
  · simp [encStacks, Function.update_of_ne h]

private lemma sim_stepAux (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :
    ∀ (hq : q ∈ allStmts M) (v : M.tm.σ)
      (S : (k : M.tm.K) → List (M.tm.Γ k)), AllReachable M S →
      ∃ d ≤ stmtCost M q,
        AllReachable M (TM2.stepAux q v S).stk ∧
        ∀ fuel, d ≤ fuel →
          absRun (code M) fuel (.exec ⟨q, hq⟩ v) (encStacks M S) =
            absRun (code M) (fuel - d) (cfgState M (TM2.stepAux q v S))
              (encStacks M (TM2.stepAux q v S).stk) := by
  induction q with
  | goto f =>
    intro hq v S hS
    refine ⟨1, le_refl 1, hS, fun fuel hfuel => ?_⟩
    obtain ⟨r, rfl⟩ : ∃ r, fuel = r + 1 := ⟨fuel - 1, by omega⟩
    simp [TM2.stepAux.eq_6, cfgState, absRun, code]
  | halt =>
    intro hq v S hS
    refine ⟨1, le_refl 1, hS, fun fuel hfuel => ?_⟩
    obtain ⟨r, rfl⟩ : ∃ r, fuel = r + 1 := ⟨fuel - 1, by omega⟩
    simp [TM2.stepAux.eq_7, cfgState, absRun, code]
  | load f q' ih =>
    intro hq v S hS
    have hq' : q' ∈ allStmts M := load_sub_mem M hq
    obtain ⟨d', hd', hR', hrun'⟩ := ih hq' (f v) S hS
    refine ⟨1 + d', by simp [stmtCost]; omega, ?_, fun fuel hfuel => ?_⟩
    · simpa [TM2.stepAux.eq_4] using hR'
    · obtain ⟨r, rfl⟩ : ∃ r, fuel = r + 1 := ⟨fuel - 1, by omega⟩
      have h1 : absRun (code M) (r + 1) (.exec ⟨.load f q', hq⟩ v) (encStacks M S) =
          absRun (code M) r (.exec ⟨q', hq'⟩ (f v)) (encStacks M S) := by
        simp [absRun, code]
      rw [h1, hrun' r (by omega)]
      simp only [TM2.stepAux.eq_4]
      congr 1; omega
  | branch f q₁ q₂ ih1 ih2 =>
    intro hq v S hS
    have hq₁ : q₁ ∈ allStmts M := branch_left_sub_mem M hq
    have hq₂ : q₂ ∈ allStmts M := branch_right_sub_mem M hq
    cases hfv : f v with
    | true =>
      obtain ⟨d', hd', hR', hrun'⟩ := ih1 hq₁ v S hS
      refine ⟨1 + d', by simp [stmtCost]; omega, ?_, fun fuel hfuel => ?_⟩
      · simpa [TM2.stepAux.eq_5, hfv] using hR'
      · obtain ⟨r, rfl⟩ : ∃ r, fuel = r + 1 := ⟨fuel - 1, by omega⟩
        have h1 : absRun (code M) (r + 1) (.exec ⟨.branch f q₁ q₂, hq⟩ v) (encStacks M S) =
            absRun (code M) r (.exec ⟨q₁, hq₁⟩ v) (encStacks M S) := by
          simp [absRun, code, hfv]
        rw [h1, hrun' r (by omega)]
        simp only [TM2.stepAux.eq_5, hfv, Bool.cond_true]
        congr 1; omega
    | false =>
      obtain ⟨d', hd', hR', hrun'⟩ := ih2 hq₂ v S hS
      refine ⟨1 + d', by simp [stmtCost]; omega, ?_, fun fuel hfuel => ?_⟩
      · simpa [TM2.stepAux.eq_5, hfv] using hR'
      · obtain ⟨r, rfl⟩ : ∃ r, fuel = r + 1 := ⟨fuel - 1, by omega⟩
        have h1 : absRun (code M) (r + 1) (.exec ⟨.branch f q₁ q₂, hq⟩ v) (encStacks M S) =
            absRun (code M) r (.exec ⟨q₂, hq₂⟩ v) (encStacks M S) := by
          simp [absRun, code, hfv]
        rw [h1, hrun' r (by omega)]
        simp only [TM2.stepAux.eq_5, hfv, Bool.cond_false]
        congr 1; omega
  | push k f q' ih =>
    intro hq v S hS
    have hq' : q' ∈ allStmts M := push_sub_mem M hq
    have hfv : f v ∈ reachSet M k :=
      pushSyms_subset_reachSet M k hq (mem_pushSyms_push k f q' v)
    have hS' : AllReachable M (Function.update S k (f v :: S k)) := by
      intro k' x hx
      by_cases hk : k' = k
      · subst hk
        rw [Function.update_self, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hfv
        · exact hS k' x hx'
      · rw [Function.update_of_ne hk] at hx
        exact hS k' x hx
    obtain ⟨d', hd', hR', hrun'⟩ := ih hq' v (Function.update S k (f v :: S k)) hS'
    refine ⟨width M k + 2 + d', by simp [stmtCost]; omega, ?_, fun fuel hfuel => ?_⟩
    · simpa [TM2.stepAux.eq_1] using hR'
    · set r := fuel - (width M k + 2)
      have hfuel_eq : fuel = ((encSym M k (f v)).reverse.length + 1 + r) + 1 := by
        rw [List.length_reverse, encSym_length]; omega
      rw [hfuel_eq]
      simp only [absRun, code]
      have hlen : (encSym M k (f v)).reverse.length ≤ maxWidth M := by
        rw [List.length_reverse, encSym_length]; exact width_le_maxWidth M k
      rw [sim_pushBits M k ⟨q', hq'⟩ v (encSym M k (f v)).reverse hlen r (encStacks M S)]
      rw [List.reverse_reverse]
      have henc : Function.update (encStacks M S) k (encSym M k (f v) ++ encStacks M S k) =
          encStacks M (Function.update S k (f v :: S k)) := by
        rw [encStacks_update]; rfl
      rw [henc, hrun' r (by omega)]
      simp only [TM2.stepAux.eq_1]
      congr 1
      rw [List.length_reverse, encSym_length]; omega
  | pop k f q' ih =>
    intro hq v S hS
    have hq' : q' ∈ allStmts M := pop_sub_mem M hq
    have hS' : AllReachable M (Function.update S k (S k).tail) := by
      intro k' x hx
      by_cases hk : k' = k
      · subst hk
        rw [Function.update_self] at hx
        exact hS k' x (List.mem_of_mem_tail hx)
      · rw [Function.update_of_ne hk] at hx
        exact hS k' x hx
    obtain ⟨d', hd', hR', hrun'⟩ :=
      ih hq' (f v (S k).head?) (Function.update S k (S k).tail) hS'
    cases hSk : S k with
    | nil =>
      refine ⟨2 + d', by simp [stmtCost]; have := width_pos M k; omega, ?_,
        fun fuel hfuel => ?_⟩
      · simpa [TM2.stepAux.eq_3] using hR'
      · set r := fuel - 2
        have hfuel_eq : fuel = (r + 1) + 1 := by omega
        rw [hfuel_eq]
        have hlt : ([] : List Bool).length < width M k := by
          simp; have := width_pos M k; omega
        have henc0 : encStacks M S k = [] := by simp [encStacks, hSk, encStack]
        simp only [absRun, code, hlt, ↓reduceDIte, henc0, ↓reduceIte]
        have hupd : Function.update S k (S k).tail = S := by
          rw [hSk, List.tail_nil, ← hSk, Function.update_eq_self]
        have hrun'' := hrun' r (by omega)
        rw [hSk, List.head?_nil, ← hSk, hupd] at hrun''
        rw [hrun'']
        simp only [TM2.stepAux.eq_3, hSk, List.head?_nil, List.tail_nil]
        have hupd2 : Function.update S k [] = S := by rw [← hSk, Function.update_eq_self]
        rw [hupd2]
        congr 1; omega
    | cons x xs =>
      have hx : x ∈ reachSet M k := hS k x (by simp [hSk])
      refine ⟨width M k + 2 + d', by simp [stmtCost]; omega, ?_, fun fuel hfuel => ?_⟩
      · simpa [TM2.stepAux.eq_3] using hR'
      · set r := fuel - (width M k + 2)
        have hfuel_eq : fuel = ((encSym M k x).length + 1 + r) + 1 := by
          rw [encSym_length]; omega
        rw [hfuel_eq]
        simp only [absRun, code]
        have hsum : ([] : List Bool).length + (encSym M k x).length = width M k := by
          simp [encSym_length]
        have hstk : encStacks M S k = encSym M k x ++ encStack M k xs := by
          simp [encStacks, hSk, encStack]
        rw [sim_popBits_pop M k f q' hq hq' v (encStack M k xs) (encSym M k x) []
          (Nat.zero_le _) hsum r (encStacks M S) hstk]
        simp only [List.reverse_nil, List.nil_append, decBits_encSym M hx]
        have henc : Function.update (encStacks M S) k (encStack M k xs) =
            encStacks M (Function.update S k (S k).tail) := by
          rw [encStacks_update, hSk, List.tail_cons]
        rw [henc]
        have hrun'' := hrun' r (by omega)
        rw [hSk, List.head?_cons, ← hSk] at hrun''
        rw [hrun'']
        simp only [TM2.stepAux.eq_3, hSk, List.head?_cons, List.tail_cons]
        congr 1
        rw [encSym_length]; omega
  | peek k f q' ih =>
    intro hq v S hS
    have hq' : q' ∈ allStmts M := peek_sub_mem M hq
    obtain ⟨d', hd', hR', hrun'⟩ := ih hq' (f v (S k).head?) S hS
    cases hSk : S k with
    | nil =>
      refine ⟨2 + d', by simp [stmtCost]; have := width_pos M k; omega, ?_,
        fun fuel hfuel => ?_⟩
      · simpa [TM2.stepAux.eq_2] using hR'
      · set r := fuel - 2
        have hfuel_eq : fuel = (r + 1) + 1 := by omega
        rw [hfuel_eq]
        have hlt : ([] : List Bool).length < width M k := by
          simp; have := width_pos M k; omega
        have henc0 : encStacks M S k = [] := by simp [encStacks, hSk, encStack]
        simp only [absRun, code, hlt, ↓reduceDIte, henc0, ↓reduceIte]
        have hrun'' := hrun' r (by omega)
        rw [hSk, List.head?_nil] at hrun''
        rw [hrun'']
        simp only [TM2.stepAux.eq_2, hSk, List.head?_nil]
        congr 1; omega
    | cons x xs =>
      have hx : x ∈ reachSet M k := hS k x (by simp [hSk])
      refine ⟨2 * width M k + 3 + d', by simp [stmtCost]; omega, ?_, fun fuel hfuel => ?_⟩
      · simpa [TM2.stepAux.eq_2] using hR'
      · set r := fuel - (2 * width M k + 3)
        have hfuel_eq : fuel = ((encSym M k x).length + 1 + (width M k + 1) + r) + 1 := by
          rw [encSym_length]; omega
        rw [hfuel_eq]
        simp only [absRun, code]
        have hsum : ([] : List Bool).length + (encSym M k x).length = width M k := by
          simp [encSym_length]
        have hstk : encStacks M S k = encSym M k x ++ encStack M k xs := by
          simp [encStacks, hSk, encStack]
        rw [sim_popBits_peek M k f q' hq hq' v (encStack M k xs) (encSym M k x) []
          (Nat.zero_le _) hsum r (encStacks M S) hstk]
        simp only [List.reverse_nil, List.nil_append, decBits_encSym M hx]
        have hupd : Function.update (encStacks M S) k (encSym M k x ++ encStack M k xs) =
            encStacks M S := by
          rw [← hstk, Function.update_eq_self]
        rw [hupd]
        have hrun'' := hrun' r (by omega)
        rw [hSk, List.head?_cons] at hrun''
        rw [hrun'']
        simp only [TM2.stepAux.eq_2, hSk, List.head?_cons]
        congr 1
        rw [encSym_length]; omega

private noncomputable def stepBound : ℕ :=
  max (1 + Finset.univ.sup fun l : M.tm.Λ => stmtCost M (M.tm.m l)) (width M M.tm.k₁ + 1)

private lemma stepBound_pos : 1 ≤ stepBound M := by
  unfold stepBound
  omega

private lemma stmtCost_le_stepBound (l : M.tm.Λ) :
    stmtCost M (M.tm.m l) ≤ stepBound M := by
  have h1 : stmtCost M (M.tm.m l) ≤ Finset.univ.sup fun l' : M.tm.Λ => stmtCost M (M.tm.m l') :=
    Finset.le_sup (f := fun l' : M.tm.Λ => stmtCost M (M.tm.m l')) (Finset.mem_univ l)
  unfold stepBound
  omega

private lemma iter_bind_none (n : ℕ) :
    (flip bind M.tm.step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma sim_steps :
    ∀ (n : ℕ) (cfg cfg' : M.tm.Cfg),
      AllReachable M cfg.stk →
      (flip bind M.tm.step)^[n] (some cfg) = some cfg' →
      ∃ d ≤ stepBound M * n,
        AllReachable M cfg'.stk ∧
        ∀ fuel, d ≤ fuel →
          absRun (code M) fuel (cfgState M cfg) (encStacks M cfg.stk) =
            absRun (code M) (fuel - d) (cfgState M cfg') (encStacks M cfg'.stk)
  | 0, cfg, cfg', hR, hRun => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hRun
    subst hRun
    exact ⟨0, by simp, hR, fun fuel _ => by simp⟩
  | n + 1, cfg, cfg', hR, hRun => by
    rw [Function.iterate_succ_apply] at hRun
    rcases cfg with ⟨lOpt, var, stk⟩
    cases lOpt with
    | none =>
      have hstep : flip bind M.tm.step (some ⟨none, var, stk⟩) = none := rfl
      rw [hstep, iter_bind_none] at hRun
      cases hRun
    | some l =>
      let cfg₁ := TM2.stepAux (M.tm.m l) var stk
      have hstep : flip bind M.tm.step (some ⟨some l, var, stk⟩) = some cfg₁ := rfl
      rw [hstep] at hRun
      obtain ⟨d₁, hd₁, hR₁, hsim₁⟩ :=
        sim_stepAux M (M.tm.m l) (mem_allStmts M l) var stk hR
      obtain ⟨d₂, hd₂, hR₂, hsim₂⟩ := sim_steps n cfg₁ cfg' hR₁ hRun
      have hd₁C : d₁ ≤ stepBound M := le_trans hd₁ (stmtCost_le_stepBound M l)
      refine ⟨d₁ + d₂, ?_, hR₂, fun fuel hfuel => ?_⟩
      · calc d₁ + d₂ ≤ stepBound M + stepBound M * n := Nat.add_le_add hd₁C hd₂
          _ = stepBound M * (n + 1) := by ring
      · have hcfg : cfgState M ⟨some l, var, stk⟩ = .exec ⟨M.tm.m l, mem_allStmts M l⟩ var := rfl
        rw [hcfg, hsim₁ fuel (by omega), hsim₂ (fuel - d₁) (by omega)]
        congr 1; omega

end Compiler

theorem compile_finTM2 {R : List Bool × List Bool → Bool}
    (M : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode : List Bool × List Bool → List Bool)
      (BitstringEncoding.bitEncode : Bool → List Bool) R) :
    ∃ (numStacks : ℕ) (prog : List FlatInstr) (C : ℕ),
      1 ≤ numStacks ∧ 1 ≤ C ∧
      ∀ (a : List Bool × List Bool) (t : ℕ),
        C * (M.time.eval (BitstringEncoding.bitEncode a).length + 1) + C ≤ t →
        flatRun numStacks prog t (BitstringEncoding.bitEncode a) = R a := by
  let s₀ : State M := .exec ⟨M.tm.m M.tm.main, mem_allStmts M M.tm.main⟩ M.tm.initialState
  obtain ⟨numStacks, prog, hnum, hflat⟩ := flatten_absRun M.tm.k₀ s₀ (code M)
  refine ⟨numStacks, prog, stepBound M, hnum, stepBound_pos M, fun a t ht => ?_⟩
  rw [hflat t (bitEncode a)]
  have hOut := M.outputsFun a
  let initCfg := Turing.initList M.tm (List.map M.inputAlphabet.invFun (bitEncode a))
  let haltCfg := Turing.haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (R a)))
  have hRun : (flip bind M.tm.step)^[hOut.steps] (some initCfg) = some haltCfg :=
    hOut.evals_in_steps
  have hInitReach : AllReachable M initCfg.stk := by
    intro k x hx
    simp only [initCfg, Turing.initList] at hx
    split_ifs at hx with hk
    · subst hk
      exact mem_reachSet_k₀ M x
    · cases hx
  have hInitEnc :
      (fun k => if k = M.tm.k₀ then bitEncode a else []) = encStacks M initCfg.stk := by
    funext k
    simp only [encStacks, initCfg, Turing.initList]
    split_ifs with hk
    · subst hk
      exact (encStack_k₀_map M (bitEncode a)).symm
    · rfl
  have hInitState : s₀ = cfgState M initCfg := rfl
  rw [hInitEnc, hInitState]
  obtain ⟨d, hd, _, hsim⟩ := sim_steps M hOut.steps initCfg haltCfg hInitReach hRun
  have hsteps_le : hOut.steps ≤ M.time.eval (bitEncode a).length := hOut.steps_le_m
  have hd_le : d ≤ stepBound M * M.time.eval (bitEncode a).length :=
    le_trans hd (Nat.mul_le_mul_left _ hsteps_le)
  have hwk₁ : width M M.tm.k₁ + 1 ≤ stepBound M := le_max_right _ _
  have hd_lt : d + (width M M.tm.k₁ + 1) ≤ t := by
    calc d + (width M M.tm.k₁ + 1)
        ≤ stepBound M * M.time.eval (bitEncode a).length + stepBound M :=
          Nat.add_le_add hd_le hwk₁
      _ = stepBound M * (M.time.eval (bitEncode a).length + 1) := by ring
      _ ≤ stepBound M * (M.time.eval (bitEncode a).length + 1) + stepBound M :=
          Nat.le_add_right _ _
      _ ≤ t := ht
  rw [hsim t (by omega)]
  have hHaltState : cfgState M haltCfg = .checkOut ⟨[], Nat.zero_le _⟩ := rfl
  rw [hHaltState]
  set r := t - d - (width M M.tm.k₁ + 1)
  have hrem_eq : t - d = (encSym M M.tm.k₁ (M.outputAlphabet.invFun (R a))).length + 1 + r := by
    rw [encSym_length]; omega
  rw [hrem_eq]
  have hHaltStk :
      encStacks M haltCfg.stk M.tm.k₁ =
        encSym M M.tm.k₁ (M.outputAlphabet.invFun (R a)) ++ [] := by
    simp only [encStacks, haltCfg, Turing.haltList, dite_true]
    change encStack M M.tm.k₁ [M.outputAlphabet.invFun (R a)] = _
    rfl
  have hsum :
      ([] : List Bool).length + (encSym M M.tm.k₁ (M.outputAlphabet.invFun (R a))).length =
        width M M.tm.k₁ := by
    simp [encSym_length]
  rw [sim_checkOut M [] (encSym M M.tm.k₁ (M.outputAlphabet.invFun (R a))) []
    (Nat.zero_le _) hsum r (encStacks M haltCfg.stk) hHaltStk]
  cases hRa : R a with
  | true =>
    simp
  | false =>
    have hneq :
        encSym M M.tm.k₁ (M.outputAlphabet.invFun false) ≠
          encSym M M.tm.k₁ (M.outputAlphabet.invFun true) := by
      intro heq
      have h1 := encSym_inj M (mem_reachSet_output M false) (mem_reachSet_output M true) heq
      have h2 : M.outputAlphabet.symm false = M.outputAlphabet.symm true := h1
      have h3 := M.outputAlphabet.symm.injective h2
      cases h3
    exact decide_eq_false (by simpa using hneq)

end FlatSMPart

namespace UnivPart

open ComplexityTheory Turing BitstringEncoding StateTransition

open FlatSMPart

/- ## Section 1: Program Alphabet, Encoding, Parsing, and `execProgSyms` -/

/-- Eight-symbol program tape alphabet, bijectively encoded as 3-bit triples. -/
inductive ProgSym where
  | ONE | SEP | END | PUSH0 | PUSH1 | POP | JMP | HALT
  deriving DecidableEq

/-- Decode a 3-bit triple into a `ProgSym`. -/
def bitsToProgSym : Bool → Bool → Bool → ProgSym
  | false, false, false => .ONE
  | false, false, true  => .SEP
  | false, true,  false => .END
  | false, true,  true  => .PUSH0
  | true,  false, false => .PUSH1
  | true,  false, true  => .POP
  | true,  true,  false => .JMP
  | true,  true,  true  => .HALT

/-- Encode a `ProgSym` as a 3-bit triple. -/
def progSymToTriple : ProgSym → Bool × Bool × Bool
  | .ONE   => (false, false, false)
  | .SEP   => (false, false, true)
  | .END   => (false, true,  false)
  | .PUSH0 => (false, true,  true)
  | .PUSH1 => (true,  false, false)
  | .POP   => (true,  false, true)
  | .JMP   => (true,  true,  false)
  | .HALT  => (true,  true,  true)

/-- Equivalence between `ProgSym` and `Bool × Bool × Bool`. -/
def progSymEquiv : ProgSym ≃ Bool × Bool × Bool where
  toFun := progSymToTriple
  invFun p := bitsToProgSym p.1 p.2.1 p.2.2
  left_inv s := by cases s <;> rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl

instance : Fintype ProgSym := Fintype.ofEquiv _ progSymEquiv.symm

/-- Encode a `ProgSym` as a 3-element bitstring. -/
def progSymToBits (s : ProgSym) : List Bool :=
  let t := progSymToTriple s
  [t.1, t.2.1, t.2.2]

/-- Encode a list of `ProgSym`s as a bitstring (3 bits per symbol). -/
def encodeProgSyms : List ProgSym → List Bool
  | [] => []
  | s :: ss => progSymToBits s ++ encodeProgSyms ss

/-- Decode a bitstring of 3-bit triples back to `List ProgSym`. -/
def decodeProgBits : List Bool → Option (List ProgSym)
  | [] => some []
  | b0 :: b1 :: b2 :: rest => (decodeProgBits rest).map (bitsToProgSym b0 b1 b2 :: ·)
  | _ => none

@[simp]
theorem decodeProgBits_encodeProgSyms (ps : List ProgSym) :
    decodeProgBits (encodeProgSyms ps) = some ps := by
  induction ps with
  | nil => rfl
  | cons s ss ih =>
    cases s <;> simp [encodeProgSyms, progSymToBits, progSymToTriple, decodeProgBits,
      bitsToProgSym, ih]

theorem length_decodeProgBits {bs : List Bool} {ps : List ProgSym}
    (h : decodeProgBits bs = some ps) : 3 * ps.length = bs.length := by
  match bs with
  | [] =>
    simp [decodeProgBits] at h
    subst h; rfl
  | [b0] => simp [decodeProgBits] at h
  | [b0, b1] => simp [decodeProgBits] at h
  | b0 :: b1 :: b2 :: rest =>
    simp only [decodeProgBits, Option.map_eq_some_iff] at h
    obtain ⟨ps', hps', rfl⟩ := h
    have ih := length_decodeProgBits hps'
    simp only [List.length_cons]
    omega

/-- Encode a single `FlatInstr` into `List ProgSym`, terminated by a single `.END`. -/
def encodeInstr : FlatInstr → List ProgSym
  | .push k false next =>
    .PUSH0 :: List.replicate k .ONE ++ [.SEP] ++ List.replicate next .ONE ++ [.END]
  | .push k true next =>
    .PUSH1 :: List.replicate k .ONE ++ [.SEP] ++ List.replicate next .ONE ++ [.END]
  | .pop k onNone onFalse onTrue =>
    .POP :: List.replicate k .ONE ++ [.SEP] ++
      List.replicate onNone .ONE ++ [.SEP] ++
      List.replicate onFalse .ONE ++ [.SEP] ++
      List.replicate onTrue .ONE ++ [.END]
  | .jmp next =>
    .JMP :: List.replicate next .ONE ++ [.END]
  | .halt false => [.HALT, .END]
  | .halt true => [.HALT, .ONE, .END]

/-- Encode a `FlatInstr` program as a `List ProgSym`. -/
def encodeProg : List FlatInstr → List ProgSym
  | [] => []
  | instr :: rest => encodeInstr instr ++ encodeProg rest

/-- Encode a `FlatInstr` program directly as bits. -/
def encodeProgBits (prog : List FlatInstr) : List Bool :=
  encodeProgSyms (encodeProg prog)

/-- Parse a `0`-terminated unary natural number `1^n ++ [false]`. -/
def parseUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

@[simp]
theorem parseUnary_replicate (n : ℕ) (rest : List Bool) :
    parseUnary (List.replicate n true ++ false :: rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, parseUnary, ih]

theorem parseUnary_length {bs rest : List Bool} {n : ℕ}
    (h : parseUnary bs = some (n, rest)) : n + 1 + rest.length = bs.length := by
  induction bs generalizing n with
  | nil => simp [parseUnary] at h
  | cons b bs ih =>
    cases b with
    | false =>
      simp [parseUnary] at h
      obtain ⟨rfl, rfl⟩ := h
      simp; omega
    | true =>
      simp only [parseUnary, Option.map_eq_some_iff] at h
      obtain ⟨⟨n', r'⟩, hr, hpair⟩ := h
      injection hpair with hn hrest
      dsimp only at hn hrest
      subst hn hrest
      have := ih hr
      simp only [List.length_cons]
      omega

/-- Self-delimiting universal input encoding:
`1^t 0 1^m 0 1^numStacks 0 delimit(bitEncode x) progBits`. -/
def encodeUnivInput (numStacks : ℕ) (progBits : List Bool) (m t : ℕ) (x : List Bool) :
    List Bool :=
  List.replicate t true ++ [false] ++
  List.replicate m true ++ [false] ++
  List.replicate numStacks true ++ [false] ++
  delimit (bitEncode x) ++
  progBits

/-- Parse a universal input `z` into `(t, m, numStacks, delimit xEnc, progSyms)`. -/
def parseUnivInput (z : List Bool) : Option (ℕ × ℕ × ℕ × List Bool × List ProgSym) := do
  let (t, r1) ← parseUnary z
  let (m, r2) ← parseUnary r1
  let (numStacks, r3) ← parseUnary r2
  if numStacks = 0 then none
  else
    let (xEnc, r4) ← undelimit r3
    let progSyms ← decodeProgBits r4
    some (t, m, numStacks, delimit xEnc, progSyms)

theorem parseUnivInput_encodeUnivInput {numStacks m t : ℕ} (hnum : 1 ≤ numStacks)
    (prog : List FlatInstr) (x : List Bool) :
    parseUnivInput (encodeUnivInput numStacks (encodeProgBits prog) m t x) =
      some (t, m, numStacks, delimit (bitEncode x), encodeProg prog) := by
  unfold parseUnivInput encodeUnivInput encodeProgBits
  simp only [List.append_assoc, List.singleton_append]
  have hne : numStacks ≠ 0 := by omega
  simp [parseUnary_replicate, hne, undelimit_delimit, decodeProgBits_encodeProgSyms]

/-- Skip `n` `.END` markers in a `ProgSym` stream. -/
def skipEnds : ℕ → List ProgSym → Option (List ProgSym)
  | 0, ps => some ps
  | _ + 1, [] => none
  | n + 1, .END :: ps => skipEnds n ps
  | n + 1, _ :: ps => skipEnds (n + 1) ps

/-- Read a `term`-terminated run of `.ONE` symbols. -/
def readOnesUntil (term : ProgSym) : List ProgSym → Option (ℕ × List ProgSym)
  | [] => none
  | s :: ps =>
    if s = term then some (0, ps)
    else if s = .ONE then (readOnesUntil term ps).map fun p => (p.1 + 1, p.2)
    else none

theorem readOnesUntil_replicate {term : ProgSym} (ht : term ≠ .ONE) (n : ℕ) (rest : List ProgSym) :
    readOnesUntil term (List.replicate n .ONE ++ term :: rest) = some (n, rest) := by
  induction n with
  | zero => simp [readOnesUntil]
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, readOnesUntil, ht.symm, ↓reduceIte, ih,
      Option.map_some]

theorem readOnesUntil_le {term : ProgSym} {ps rest : List ProgSym} {n : ℕ}
    (h : readOnesUntil term ps = some (n, rest)) : n + 1 + rest.length = ps.length := by
  induction ps generalizing n with
  | nil => simp [readOnesUntil] at h
  | cons s ps ih =>
    simp only [readOnesUntil] at h
    split_ifs at h with h1 h2
    · injection h with hp
      injection hp with hn hr
      subst hn hr; simp; omega
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨n', r'⟩, hr, hp⟩ := h
      injection hp with hn hrest
      dsimp only at hn hrest
      subst hn hrest
      have := ih hr
      simp only [List.length_cons]; omega

/-- Direct `ProgSym`-level interpreter matching `univTM` step-for-step on every input. -/
def execProgSymsAux (prog : List ProgSym) : ℕ → ℕ → List (List Bool) → Bool
  | 0, _, _ => false
  | fuel + 1, st, stks =>
    match skipEnds st prog with
    | none => false
    | some [] => false
    | some (.HALT :: ps) =>
      match ps with
      | .ONE :: _ => true
      | _ => false
    | some (.JMP :: ps) =>
      match readOnesUntil .END ps with
      | none => false
      | some (next, _) => execProgSymsAux prog fuel next stks
    | some (.PUSH0 :: ps) =>
      match readOnesUntil .SEP ps with
      | none => false
      | some (k, ps1) =>
        match readOnesUntil .END ps1 with
        | none => false
        | some (next, _) =>
          match pushStackAt? k false stks with
          | none => false
          | some stks' => execProgSymsAux prog fuel next stks'
    | some (.PUSH1 :: ps) =>
      match readOnesUntil .SEP ps with
      | none => false
      | some (k, ps1) =>
        match readOnesUntil .END ps1 with
        | none => false
        | some (next, _) =>
          match pushStackAt? k true stks with
          | none => false
          | some stks' => execProgSymsAux prog fuel next stks'
    | some (.POP :: ps) =>
      match readOnesUntil .SEP ps with
      | none => false
      | some (k, ps1) =>
        match popStackAt? k stks with
        | none => false
        | some (ob, stks') =>
          match readOnesUntil .SEP ps1 with
          | none => false
          | some (onNone, ps2) =>
            match readOnesUntil .SEP ps2 with
            | none => false
            | some (onFalse, ps3) =>
              match readOnesUntil .END ps3 with
              | none => false
              | some (onTrue, _) =>
                let next := match ob with
                  | none => onNone
                  | some false => onFalse
                  | some true => onTrue
                execProgSymsAux prog fuel next stks'
    | some (_ :: _) => false

def execProgSyms (numStacks : ℕ) (prog : List ProgSym) (steps : ℕ) (input : List Bool) : Bool :=
  execProgSymsAux prog steps 0 (input :: List.replicate (numStacks - 1) [])

private theorem skipEnds_no_end (n : ℕ) (xs rest : List ProgSym) (hno : .END ∉ xs) :
    skipEnds (n + 1) (xs ++ .END :: rest) = skipEnds n rest := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    have hne : s ≠ .END := fun h => hno (h ▸ List.mem_cons_self)
    have hno' : .END ∉ xs := fun h => hno (List.mem_cons_of_mem s h)
    cases s with
    | END => exact (hne rfl).elim
    | ONE | SEP | PUSH0 | PUSH1 | POP | JMP | HALT => exact ih hno'

private theorem skipEnds_encodeInstr (n : ℕ) (instr : FlatInstr) (rest : List ProgSym) :
    skipEnds (n + 1) (encodeInstr instr ++ rest) = skipEnds n rest := by
  cases instr with
  | push k b next =>
    cases b with
    | false =>
      have hno : ProgSym.END ∉
          (ProgSym.PUSH0 :: List.replicate k ProgSym.ONE ++ ProgSym.SEP ::
            List.replicate next ProgSym.ONE) := by
        simp [List.mem_replicate]
      rw [show encodeInstr (FlatInstr.push k false next) ++ rest =
          (ProgSym.PUSH0 :: List.replicate k ProgSym.ONE ++ ProgSym.SEP ::
            List.replicate next ProgSym.ONE) ++ ProgSym.END :: rest by
        simp [encodeInstr, List.append_assoc]]
      exact skipEnds_no_end n _ rest hno
    | true =>
      have hno : ProgSym.END ∉
          (ProgSym.PUSH1 :: List.replicate k ProgSym.ONE ++ ProgSym.SEP ::
            List.replicate next ProgSym.ONE) := by
        simp [List.mem_replicate]
      rw [show encodeInstr (FlatInstr.push k true next) ++ rest =
          (ProgSym.PUSH1 :: List.replicate k ProgSym.ONE ++ ProgSym.SEP ::
            List.replicate next ProgSym.ONE) ++ ProgSym.END :: rest by
        simp [encodeInstr, List.append_assoc]]
      exact skipEnds_no_end n _ rest hno
  | pop k onNone onFalse onTrue =>
    have hno : ProgSym.END ∉ (ProgSym.POP :: List.replicate k ProgSym.ONE ++ ProgSym.SEP ::
        List.replicate onNone ProgSym.ONE ++ ProgSym.SEP ::
        List.replicate onFalse ProgSym.ONE ++ ProgSym.SEP ::
        List.replicate onTrue ProgSym.ONE) := by
      simp [List.mem_replicate]
    rw [show encodeInstr (FlatInstr.pop k onNone onFalse onTrue) ++ rest =
        (ProgSym.POP :: List.replicate k ProgSym.ONE ++ ProgSym.SEP ::
          List.replicate onNone ProgSym.ONE ++ ProgSym.SEP ::
          List.replicate onFalse ProgSym.ONE ++ ProgSym.SEP ::
          List.replicate onTrue ProgSym.ONE) ++ ProgSym.END :: rest by
      simp [encodeInstr, List.append_assoc]]
    exact skipEnds_no_end n _ rest hno
  | jmp next =>
    have hno : ProgSym.END ∉ (ProgSym.JMP :: List.replicate next ProgSym.ONE) := by
      simp [List.mem_replicate]
    rw [show encodeInstr (FlatInstr.jmp next) ++ rest =
        (ProgSym.JMP :: List.replicate next ProgSym.ONE) ++ ProgSym.END :: rest by
      simp [encodeInstr, List.append_assoc]]
    exact skipEnds_no_end n _ rest hno
  | halt b =>
    cases b <;> simp [encodeInstr, skipEnds]

private theorem skipEnds_encodeProg (prog : List FlatInstr) (st : ℕ) :
    match prog[st]? with
    | none => skipEnds st (encodeProg prog) = none ∨ skipEnds st (encodeProg prog) = some []
    | some instr => ∃ tail, skipEnds st (encodeProg prog) = some (encodeInstr instr ++ tail) := by
  induction prog generalizing st with
  | nil =>
    cases st with
    | zero => exact Or.inr rfl
    | succ n => exact Or.inl rfl
  | cons instr rest ih =>
    cases st with
    | zero => exact ⟨encodeProg rest, by simp [encodeProg, skipEnds]⟩
    | succ n =>
      simp only [List.getElem?_cons_succ, encodeProg, skipEnds_encodeInstr]
      exact ih n

theorem execProgSymsAux_encodeProg (prog : List FlatInstr) (fuel st : ℕ) (stks : List (List Bool)) :
    execProgSymsAux (encodeProg prog) fuel st stks = flatRunAux prog fuel st stks := by
  induction fuel generalizing st stks with
  | zero => rfl
  | succ fuel ih =>
    simp only [execProgSymsAux, flatRunAux]
    have hsk := skipEnds_encodeProg prog st
    cases hget : prog[st]? with
    | none =>
      rw [hget] at hsk
      rcases hsk with h | h <;> simp [h]
    | some instr =>
      rw [hget] at hsk
      obtain ⟨tail, hsk⟩ := hsk
      rw [hsk]
      cases instr with
      | halt b =>
        cases b <;> simp [encodeInstr]
      | jmp next =>
        simp only [encodeInstr, List.cons_append, List.append_assoc]
        rw [readOnesUntil_replicate (term := .END) (by decide)]
        exact ih next stks
      | push k b next =>
        cases b <;>
        · simp only [encodeInstr, List.cons_append, List.append_assoc]
          rw [readOnesUntil_replicate (term := .SEP) (by decide)]
          dsimp only
          simp only [List.nil_append]
          rw [readOnesUntil_replicate (term := .END) (by decide)]
          cases pushStackAt? k _ stks with
          | none => rfl
          | some stks' => exact ih next stks'
      | pop k onNone onFalse onTrue =>
        simp only [encodeInstr, List.cons_append, List.append_assoc]
        rw [readOnesUntil_replicate (term := .SEP) (by decide)]
        dsimp only
        cases hpop : popStackAt? k stks with
        | none => rfl
        | some p =>
          rcases p with ⟨ob, stks'⟩
          dsimp only
          simp only [List.nil_append]
          rw [readOnesUntil_replicate (term := .SEP) (by decide)]
          dsimp only
          rw [readOnesUntil_replicate (term := .SEP) (by decide)]
          dsimp only
          rw [readOnesUntil_replicate (term := .END) (by decide)]
          cases ob with
          | none => exact ih onNone stks'
          | some b => cases b <;> exact ih _ stks'

theorem execProgSyms_encodeProg (numStacks : ℕ) (prog : List FlatInstr) (steps : ℕ)
    (input : List Bool) :
    execProgSyms numStacks (encodeProg prog) steps input = flatRun numStacks prog steps input :=
  execProgSymsAux_encodeProg prog steps 0 _

/-- The canonical universal bounded verifier. -/
def univVerifier (p : List Bool × List Bool) : Bool :=
  match parseUnivInput p.1 with
  | none => false
  | some (t, m, numStacks, xDelimit, progSyms) =>
    if p.2.length ≤ m then
      execProgSyms numStacks progSyms t (xDelimit ++ bitEncode p.2)
    else
      false

/-- The canonical NP-complete language `univNP`: inputs `z` accepted by `univVerifier` with
a witness `w` of length at most `z.length`. -/
noncomputable def univNP : DecisionProblem :=
  fun z =>
    @decide (∃ w : List Bool, w.length ≤ z.length ∧ univVerifier (z, w) = true)
      (Classical.propDecidable _)

/- ## Section 2: Fixed Quadratic-Time `FinTM2` (`univTM`) for `univVerifier` -/

section UnivTM

private lemma cfg_eq {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : ∀ k, c₁.stk k = c₂.stk k) :
    c₁ = c₂ := by
  cases c₁; cases c₂
  dsimp only at hl hv hs
  subst hl; subst hv
  congr 1; funext k; exact hs k

private theorem flip_bind_iter_succ {α : Type*} (f : α → Option α) (m : ℕ) (a : α) :
    (flip bind f)^[m + 1] (some a) = (flip bind f)^[m] (f a) := by
  rw [Function.iterate_succ_apply]; rfl

private def evalsToInTime_one {α : Type*} {f : α → Option α} {a : α} {b : Option α}
    (h : f a = b) : EvalsToInTime f a b 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_rfl⟩

private def evalsToInTime_step {α : Type*} {f : α → Option α} {a a₁ : α} {b : Option α} {m : ℕ}
    (hstep : f a = some a₁) (hrest : EvalsToInTime f a₁ b m) :
    EvalsToInTime f a b (m + 1) :=
  ⟨⟨hrest.steps + 1, by
      rw [flip_bind_iter_succ, hstep]
      exact hrest.evals_in_steps⟩,
    Nat.add_le_add_right hrest.steps_le_m 1⟩

private def evalsToInTime_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

/-- Stack indices for `univTM`. -/
private inductive UK where
  | io | z | t | m | st | prog | progAux | sim | simAux | k
  deriving DecidableEq

private def ukEquiv : UK ≃ Fin 10 where
  toFun
    | .io => 0 | .z => 1 | .t => 2 | .m => 3 | .st => 4
    | .prog => 5 | .progAux => 6 | .sim => 7 | .simAux => 8 | .k => 9
  invFun
    | ⟨0, _⟩ => .io | ⟨1, _⟩ => .z | ⟨2, _⟩ => .t | ⟨3, _⟩ => .m | ⟨4, _⟩ => .st
    | ⟨5, _⟩ => .prog | ⟨6, _⟩ => .progAux | ⟨7, _⟩ => .sim | ⟨8, _⟩ => .simAux | ⟨9, _⟩ => .k
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private instance : Fintype UK := Fintype.ofEquiv _ ukEquiv.symm

/-- Stack alphabet per stack index for `univTM`. -/
private abbrev uΓ : UK → Type
  | .io => Bool
  | .z => Bool
  | .t => Unit
  | .m => Unit
  | .st => Unit
  | .prog => ProgSym
  | .progAux => ProgSym
  | .sim => Option Bool
  | .simAux => Option Bool
  | .k => Unit

/-- Control labels for `univTM`. -/
private inductive UL where
  | unpackZ1 | unpackZ2
  | parseT | parseM | parseNumStacks
  | copyW1 | copyW2 | copyX1 | copyX2 | parseProg1 | parseProg2
  | simStart | seekProg | dispatch
  | readJmp | readPushK | readPushNext | doPushSeek | restoreSimToProg
  | readPopK | doPopSeek | restoreSimForPop | readPop0 | readPop1 | readPop2
  | restoreProg
  | cleanF | cleanT
  | cleanIO | cleanZ | cleanT_ | cleanM | cleanSt
  | cleanProg | cleanProgAux | cleanSim | cleanSimAux | cleanK
  deriving DecidableEq

private def ulEquiv : UL ≃ Fin 38 where
  toFun
    | .unpackZ1 => 0 | .unpackZ2 => 1
    | .parseT => 2 | .parseM => 3 | .parseNumStacks => 4
    | .copyW1 => 5 | .copyW2 => 6 | .copyX1 => 7 | .copyX2 => 8
    | .parseProg1 => 9 | .parseProg2 => 10
    | .simStart => 11 | .seekProg => 12 | .dispatch => 13
    | .readJmp => 14 | .readPushK => 15 | .readPushNext => 16
    | .doPushSeek => 17 | .restoreSimToProg => 18
    | .readPopK => 19 | .doPopSeek => 20 | .restoreSimForPop => 21
    | .readPop0 => 22 | .readPop1 => 23 | .readPop2 => 24
    | .restoreProg => 25
    | .cleanF => 26 | .cleanT => 27
    | .cleanIO => 28 | .cleanZ => 29 | .cleanT_ => 30 | .cleanM => 31 | .cleanSt => 32
    | .cleanProg => 33 | .cleanProgAux => 34 | .cleanSim => 35 | .cleanSimAux => 36 | .cleanK => 37
  invFun x := match x.val with
    | 0 => .unpackZ1 | 1 => .unpackZ2
    | 2 => .parseT | 3 => .parseM | 4 => .parseNumStacks
    | 5 => .copyW1 | 6 => .copyW2 | 7 => .copyX1 | 8 => .copyX2
    | 9 => .parseProg1 | 10 => .parseProg2
    | 11 => .simStart | 12 => .seekProg | 13 => .dispatch
    | 14 => .readJmp | 15 => .readPushK | 16 => .readPushNext
    | 17 => .doPushSeek | 18 => .restoreSimToProg
    | 19 => .readPopK | 20 => .doPopSeek | 21 => .restoreSimForPop
    | 22 => .readPop0 | 23 => .readPop1 | 24 => .readPop2
    | 25 => .restoreProg
    | 26 => .cleanF | 27 => .cleanT
    | 28 => .cleanIO | 29 => .cleanZ | 30 => .cleanT_ | 31 => .cleanM
    | 32 => .cleanSt | 33 => .cleanProg | 34 => .cleanProgAux
    | 35 => .cleanSim | 36 => .cleanSimAux | _ => .cleanK
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
    | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
    | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
    | 30, _ | 31, _ | 32, _ | 33, _ | 34, _ | 35, _ | 36, _ | 37, _ => rfl
    | n + 38, hn => omega

private instance : Fintype UL := Fintype.ofEquiv _ ulEquiv.symm

/-- Finite register state `(b0, b1, b2, sym, optSim)` for `univTM`. -/
private abbrev UVar :=
  Option Bool × Option Bool × Option Bool × Option ProgSym × Option (Option Bool)

private def uInit : UVar := (none, none, none, none, none)

/-- Stack bundle constructor for `univTM`. -/
private def mkUStk (io z : List Bool) (t m st : List Unit) (prog progAux : List ProgSym)
    (sim simAux : List (Option Bool)) (k : List Unit) : ∀ idx : UK, List (uΓ idx)
  | .io => io | .z => z | .t => t | .m => m | .st => st
  | .prog => prog | .progAux => progAux | .sim => sim | .simAux => simAux | .k => k

private lemma mkUStk_upd_io (io z t m st prog progAux sim simAux k v) :
    Function.update (mkUStk io z t m st prog progAux sim simAux k) .io v =
      mkUStk v z t m st prog progAux sim simAux k := by
  funext x; cases x <;> rfl

private lemma mkUStk_upd_z (io z t m st prog progAux sim simAux k v) :
    Function.update (mkUStk io z t m st prog progAux sim simAux k) .z v =
      mkUStk io v t m st prog progAux sim simAux k := by
  funext x; cases x <;> rfl

private lemma mkUStk_upd_t (io z t m st prog progAux sim simAux k v) :
    Function.update (mkUStk io z t m st prog progAux sim simAux k) .t v =
      mkUStk io z v m st prog progAux sim simAux k := by
  funext x; cases x <;> rfl

private lemma mkUStk_upd_m (io z t m st prog progAux sim simAux k v) :
    Function.update (mkUStk io z t m st prog progAux sim simAux k) .m v =
      mkUStk io z t v st prog progAux sim simAux k := by
  funext x; cases x <;> rfl

private lemma mkUStk_upd_st (io z t m st prog progAux sim simAux k v) :
    Function.update (mkUStk io z t m st prog progAux sim simAux k) .st v =
      mkUStk io z t m v prog progAux sim simAux k := by
  funext x; cases x <;> rfl

private lemma mkUStk_upd_prog (io z t m st prog progAux sim simAux k v) :
    Function.update (mkUStk io z t m st prog progAux sim simAux k) .prog v =
      mkUStk io z t m st v progAux sim simAux k := by
  funext x; cases x <;> rfl

private lemma mkUStk_upd_progAux (io z t m st prog progAux sim simAux k v) :
    Function.update (mkUStk io z t m st prog progAux sim simAux k) .progAux v =
      mkUStk io z t m st prog v sim simAux k := by
  funext x; cases x <;> rfl

private lemma mkUStk_upd_sim (io z t m st prog progAux sim simAux k v) :
    Function.update (mkUStk io z t m st prog progAux sim simAux k) .sim v =
      mkUStk io z t m st prog progAux v simAux k := by
  funext x; cases x <;> rfl

private lemma mkUStk_upd_simAux (io z t m st prog progAux sim simAux k v) :
    Function.update (mkUStk io z t m st prog progAux sim simAux k) .simAux v =
      mkUStk io z t m st prog progAux sim v k := by
  funext x; cases x <;> rfl

private lemma mkUStk_upd_k (io z t m st prog progAux sim simAux k v) :
    Function.update (mkUStk io z t m st prog progAux sim simAux k) .k v =
      mkUStk io z t m st prog progAux sim simAux v := by
  funext x; cases x <;> rfl

/-- Total symbol count across all 10 stacks of `univTM`. -/
private def totalLen (S : ∀ idx : UK, List (uΓ idx)) : ℕ :=
  (S .io).length + (S .z).length + (S .t).length + (S .m).length + (S .st).length +
  (S .prog).length + (S .progAux).length + (S .sim).length + (S .simAux).length + (S .k).length

/-- Encode a list of `FlatSM` stacks as a `none`-delimited `List (Option Bool)`. -/
private def encodeStacks : List (List Bool) → List (Option Bool)
  | [] => []
  | s :: rest => s.map some ++ [none] ++ encodeStacks rest

/-- The fixed universal `FinTM2` computing `univVerifier`. -/
private def univTM : FinTM2 where
  K := UK
  k₀ := .io
  k₁ := .io
  Γ := uΓ
  Λ := UL
  main := .unpackZ1
  σ := UVar
  initialState := uInit
  m := fun
    | .unpackZ1 =>
      .pop .io (fun s o => (o, s.2))
        (.branch (fun s => s.1 == some true)
          (.pop .io (fun s o => (s.1, o, s.2.2))
            (.branch (fun s => s.2.1.isSome)
              (.push .sim (fun s => some (s.2.1.getD false)) (.goto (fun _ => .unpackZ1)))
              (.goto (fun _ => .cleanF))))
          (.branch (fun s => s.1 == some false)
            (.goto (fun _ => .unpackZ2))
            (.goto (fun _ => .cleanF))))
    | .unpackZ2 =>
      .pop .sim (fun s o => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, o))
        (.branch (fun s => s.2.2.2.2.isNone)
          (.goto (fun _ => .parseT))
          (.branch (fun s => s.2.2.2.2 == some (some false))
            (.pop .sim (fun s o => (s.1, o.join, s.2.2))
              (.pop .sim (fun s o => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, o))
                (.branch (fun s => s.2.1.isSome && (s.2.2.2.2 == some (some true)))
                  (.push .z (fun s => s.2.1.getD false) (.goto (fun _ => .unpackZ2)))
                  (.goto (fun _ => .cleanF)))))
            (.goto (fun _ => .cleanF))))
    | .parseT =>
      .pop .z (fun s o => (o, s.2))
        (.branch (fun s => s.1 == some true)
          (.push .t (fun _ => ()) (.goto (fun _ => .parseT)))
          (.branch (fun s => s.1 == some false)
            (.goto (fun _ => .parseM))
            (.goto (fun _ => .cleanF))))
    | .parseM =>
      .pop .z (fun s o => (o, s.2))
        (.branch (fun s => s.1 == some true)
          (.push .m (fun _ => ()) (.goto (fun _ => .parseM)))
          (.branch (fun s => s.1 == some false)
            (.goto (fun _ => .parseNumStacks))
            (.goto (fun _ => .cleanF))))
    | .parseNumStacks =>
      .pop .z (fun s o => (o, s.2))
        (.branch (fun s => s.1 == some true)
          (.push .sim (fun _ => none) (.goto (fun _ => .parseNumStacks)))
          (.branch (fun s => s.1 == some false)
            (.peek .sim (fun s o => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, o))
              (.branch (fun s => s.2.2.2.2.isSome)
                (.goto (fun _ => .copyW1))
                (.goto (fun _ => .cleanF))))
            (.goto (fun _ => .cleanF))))
    | .copyW1 =>
      .pop .io (fun s o => (o, s.2))
        (.branch (fun s => s.1.isNone)
          (.goto (fun _ => .copyW2))
          (.pop .io (fun s o => (s.1, o, s.2.2))
            (.pop .io (fun s o => (s.1, s.2.1, o, s.2.2.2))
              (.pop .m (fun s u => (s.1, s.2.1, s.2.2.1,
                  if u.isSome then some .ONE else none, s.2.2.2.2))
                (.branch (fun s => s.2.1.isSome && s.2.2.1.isSome && s.2.2.2.1.isSome)
                  (.push .simAux (fun s => some (s.1.getD false))
                    (.push .simAux (fun s => some (s.2.1.getD false))
                      (.push .simAux (fun s => some (s.2.2.1.getD false))
                        (.goto (fun _ => .copyW1)))))
                  (.goto (fun _ => .cleanF)))))))
    | .copyW2 =>
      .pop .simAux (fun s o => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, o))
        (.branch (fun s => s.2.2.2.2.isSome)
          (.push .sim (fun s => s.2.2.2.2.getD none) (.goto (fun _ => .copyW2)))
          (.goto (fun _ => .copyX1)))
    | .copyX1 =>
      .pop .z (fun s o => (o, s.2))
        (.branch (fun s => s.1 == some true)
          (.pop .z (fun s o => (s.1, o, s.2.2))
            (.branch (fun s => s.2.1.isSome)
              (.push .simAux (fun _ => some true)
                (.push .simAux (fun s => some (s.2.1.getD false))
                  (.goto (fun _ => .copyX1))))
              (.goto (fun _ => .cleanF))))
          (.branch (fun s => s.1 == some false)
            (.push .simAux (fun _ => some false) (.goto (fun _ => .copyX2)))
            (.goto (fun _ => .cleanF))))
    | .copyX2 =>
      .pop .simAux (fun s o => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, o))
        (.branch (fun s => s.2.2.2.2.isSome)
          (.push .sim (fun s => s.2.2.2.2.getD none) (.goto (fun _ => .copyX2)))
          (.goto (fun _ => .parseProg1)))
    | .parseProg1 =>
      .pop .z (fun s o => (o, s.2))
        (.branch (fun s => s.1.isNone)
          (.goto (fun _ => .parseProg2))
          (.pop .z (fun s o => (s.1, o, s.2.2))
            (.pop .z (fun s o => (s.1, s.2.1, o, s.2.2.2))
              (.branch (fun s => s.2.1.isSome && s.2.2.1.isSome)
                (.push .progAux
                  (fun s => bitsToProgSym (s.1.getD false) (s.2.1.getD false) (s.2.2.1.getD false))
                  (.goto (fun _ => .parseProg1)))
                (.goto (fun _ => .cleanF))))))
    | .parseProg2 =>
      .pop .progAux (fun s o => (s.1, s.2.1, s.2.2.1, o, s.2.2.2.2))
        (.branch (fun s => s.2.2.2.1.isSome)
          (.push .prog (fun s => s.2.2.2.1.getD .ONE) (.goto (fun _ => .parseProg2)))
          (.goto (fun _ => .simStart)))
    | .simStart =>
      .pop .t (fun s u => (if u.isSome then some true else none, s.2))
        (.branch (fun s => s.1.isSome)
          (.goto (fun _ => .seekProg))
          (.goto (fun _ => .cleanF)))
    | .seekProg =>
      .peek .st (fun s u => (if u.isSome then some true else none, s.2))
        (.branch (fun s => s.1.isNone)
          (.goto (fun _ => .dispatch))
          (.pop .prog (fun s o => (s.1, s.2.1, s.2.2.1, o, s.2.2.2.2))
            (.branch (fun s => s.2.2.2.1.isNone)
              (.goto (fun _ => .cleanF))
              (.push .progAux (fun s => s.2.2.2.1.getD .ONE)
                (.branch (fun s => s.2.2.2.1 == some .END)
                  (.pop .st (fun s _ => s) (.goto (fun _ => .seekProg)))
                  (.goto (fun _ => .seekProg)))))))
    | .dispatch =>
      .pop .prog (fun s o => (s.1, s.2.1, s.2.2.1, o, s.2.2.2.2))
        (.branch (fun s => s.2.2.2.1.isNone)
          (.goto (fun _ => .cleanF))
          (.push .progAux (fun s => s.2.2.2.1.getD .ONE)
            (.branch (fun s => s.2.2.2.1 == some .HALT)
              (.peek .prog (fun s o => (s.1, s.2.1, s.2.2.1, o, s.2.2.2.2))
                (.branch (fun s => s.2.2.2.1 == some .ONE)
                  (.goto (fun _ => .cleanT))
                  (.goto (fun _ => .cleanF))))
              (.branch (fun s => s.2.2.2.1 == some .JMP)
                (.goto (fun _ => .readJmp))
                (.branch (fun s => s.2.2.2.1 == some .PUSH0)
                  (.load (fun s => (some false, s.2)) (.goto (fun _ => .readPushK)))
                  (.branch (fun s => s.2.2.2.1 == some .PUSH1)
                    (.load (fun s => (some true, s.2)) (.goto (fun _ => .readPushK)))
                    (.branch (fun s => s.2.2.2.1 == some .POP)
                      (.goto (fun _ => .readPopK))
                      (.goto (fun _ => .cleanF)))))))))
    | .readJmp =>
      .pop .prog (fun s o => (s.1, s.2.1, s.2.2.1, o, s.2.2.2.2))
        (.branch (fun s => s.2.2.2.1 == some .END)
          (.push .progAux (fun _ => .END) (.goto (fun _ => .restoreProg)))
          (.branch (fun s => s.2.2.2.1 == some .ONE)
            (.push .progAux (fun _ => .ONE) (.push .st (fun _ => ()) (.goto (fun _ => .readJmp))))
            (.goto (fun _ => .cleanF))))
    | .readPushK =>
      .pop .prog (fun s o => (s.1, s.2.1, s.2.2.1, o, s.2.2.2.2))
        (.branch (fun s => s.2.2.2.1 == some .SEP)
          (.push .progAux (fun _ => .SEP) (.goto (fun _ => .readPushNext)))
          (.branch (fun s => s.2.2.2.1 == some .ONE)
            (.push .progAux (fun _ => .ONE) (.push .k (fun _ => ()) (.goto (fun _ => .readPushK))))
            (.goto (fun _ => .cleanF))))
    | .readPushNext =>
      .pop .prog (fun s o => (s.1, s.2.1, s.2.2.1, o, s.2.2.2.2))
        (.branch (fun s => s.2.2.2.1 == some .END)
          (.push .progAux (fun _ => .END) (.goto (fun _ => .doPushSeek)))
          (.branch (fun s => s.2.2.2.1 == some .ONE)
            (.push .progAux (fun _ => .ONE)
              (.push .st (fun _ => ()) (.goto (fun _ => .readPushNext))))
            (.goto (fun _ => .cleanF))))
    | .doPushSeek =>
      .peek .k (fun s u => (s.1, if u.isSome then some true else none, s.2.2))
        (.branch (fun s => s.2.1.isNone)
          (.peek .sim (fun s o => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, o))
            (.branch (fun s => s.2.2.2.2.isNone)
              (.goto (fun _ => .cleanF))
              (.push .sim (fun s => some (s.1.getD false))
                (.goto (fun _ => .restoreSimToProg)))))
          (.pop .sim (fun s o => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, o))
            (.branch (fun s => s.2.2.2.2.isNone)
              (.goto (fun _ => .cleanF))
              (.push .simAux (fun s => s.2.2.2.2.getD none)
                (.branch (fun s => s.2.2.2.2 == some none)
                  (.pop .k (fun s _ => s) (.goto (fun _ => .doPushSeek)))
                  (.goto (fun _ => .doPushSeek)))))))
    | .restoreSimToProg =>
      .pop .simAux (fun s o => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, o))
        (.branch (fun s => s.2.2.2.2.isSome)
          (.push .sim (fun s => s.2.2.2.2.getD none) (.goto (fun _ => .restoreSimToProg)))
          (.goto (fun _ => .restoreProg)))
    | .readPopK =>
      .pop .prog (fun s o => (s.1, s.2.1, s.2.2.1, o, s.2.2.2.2))
        (.branch (fun s => s.2.2.2.1 == some .SEP)
          (.push .progAux (fun _ => .SEP) (.goto (fun _ => .doPopSeek)))
          (.branch (fun s => s.2.2.2.1 == some .ONE)
            (.push .progAux (fun _ => .ONE) (.push .k (fun _ => ()) (.goto (fun _ => .readPopK))))
            (.goto (fun _ => .cleanF))))
    | .doPopSeek =>
      .peek .k (fun s u => (s.1, if u.isSome then some true else none, s.2.2))
        (.branch (fun s => s.2.1.isNone)
          (.pop .sim (fun s o => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, o))
            (.branch (fun s => s.2.2.2.2.isNone)
              (.goto (fun _ => .cleanF))
              (.branch (fun s => s.2.2.2.2 == some none)
                (.push .sim (fun _ => none)
                  (.load (fun s => (none, s.2)) (.goto (fun _ => .restoreSimForPop))))
                (.load (fun s => (s.2.2.2.2.join, s.2)) (.goto (fun _ => .restoreSimForPop))))))
          (.pop .sim (fun s o => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, o))
            (.branch (fun s => s.2.2.2.2.isNone)
              (.goto (fun _ => .cleanF))
              (.push .simAux (fun s => s.2.2.2.2.getD none)
                (.branch (fun s => s.2.2.2.2 == some none)
                  (.pop .k (fun s _ => s) (.goto (fun _ => .doPopSeek)))
                  (.goto (fun _ => .doPopSeek)))))))
    | .restoreSimForPop =>
      .pop .simAux (fun s o => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, o))
        (.branch (fun s => s.2.2.2.2.isSome)
          (.push .sim (fun s => s.2.2.2.2.getD none) (.goto (fun _ => .restoreSimForPop)))
          (.goto (fun _ => .readPop0)))
    | .readPop0 =>
      .pop .prog (fun s o => (s.1, s.2.1, s.2.2.1, o, s.2.2.2.2))
        (.branch (fun s => s.2.2.2.1 == some .SEP)
          (.push .progAux (fun _ => .SEP) (.goto (fun _ => .readPop1)))
          (.branch (fun s => s.2.2.2.1 == some .ONE)
            (.push .progAux (fun _ => .ONE)
              (.branch (fun s => s.1.isNone)
                (.push .st (fun _ => ()) (.goto (fun _ => .readPop0)))
                (.goto (fun _ => .readPop0))))
            (.goto (fun _ => .cleanF))))
    | .readPop1 =>
      .pop .prog (fun s o => (s.1, s.2.1, s.2.2.1, o, s.2.2.2.2))
        (.branch (fun s => s.2.2.2.1 == some .SEP)
          (.push .progAux (fun _ => .SEP) (.goto (fun _ => .readPop2)))
          (.branch (fun s => s.2.2.2.1 == some .ONE)
            (.push .progAux (fun _ => .ONE)
              (.branch (fun s => s.1 == some false)
                (.push .st (fun _ => ()) (.goto (fun _ => .readPop1)))
                (.goto (fun _ => .readPop1))))
            (.goto (fun _ => .cleanF))))
    | .readPop2 =>
      .pop .prog (fun s o => (s.1, s.2.1, s.2.2.1, o, s.2.2.2.2))
        (.branch (fun s => s.2.2.2.1 == some .END)
          (.push .progAux (fun _ => .END) (.goto (fun _ => .restoreProg)))
          (.branch (fun s => s.2.2.2.1 == some .ONE)
            (.push .progAux (fun _ => .ONE)
              (.branch (fun s => s.1 == some true)
                (.push .st (fun _ => ()) (.goto (fun _ => .readPop2)))
                (.goto (fun _ => .readPop2))))
            (.goto (fun _ => .cleanF))))
    | .restoreProg =>
      .pop .progAux (fun s o => (s.1, s.2.1, s.2.2.1, o, s.2.2.2.2))
        (.branch (fun s => s.2.2.2.1.isSome)
          (.push .prog (fun s => s.2.2.2.1.getD .ONE) (.goto (fun _ => .restoreProg)))
          (.goto (fun _ => .simStart)))
    | .cleanF =>
      .load (fun _ => (some false, none, none, none, none)) (.goto (fun _ => .cleanIO))
    | .cleanT =>
      .load (fun _ => (some true, none, none, none, none)) (.goto (fun _ => .cleanIO))
    | .cleanIO =>
      .pop .io (fun s o => (s.1, o, s.2.2))
        (.branch (fun s => s.2.1.isSome)
          (.goto (fun _ => .cleanIO)) (.goto (fun _ => .cleanZ)))
    | .cleanZ =>
      .pop .z (fun s o => (s.1, o, s.2.2))
        (.branch (fun s => s.2.1.isSome)
          (.goto (fun _ => .cleanZ)) (.goto (fun _ => .cleanT_)))
    | .cleanT_ =>
      .pop .t (fun s u => (s.1, if u.isSome then some true else none, s.2.2))
        (.branch (fun s => s.2.1.isSome)
          (.goto (fun _ => .cleanT_)) (.goto (fun _ => .cleanM)))
    | .cleanM =>
      .pop .m (fun s u => (s.1, if u.isSome then some true else none, s.2.2))
        (.branch (fun s => s.2.1.isSome)
          (.goto (fun _ => .cleanM)) (.goto (fun _ => .cleanSt)))
    | .cleanSt =>
      .pop .st (fun s u => (s.1, if u.isSome then some true else none, s.2.2))
        (.branch (fun s => s.2.1.isSome)
          (.goto (fun _ => .cleanSt)) (.goto (fun _ => .cleanProg)))
    | .cleanProg =>
      .pop .prog (fun s o => (s.1, s.2.1, s.2.2.1, o, s.2.2.2.2))
        (.branch (fun s => s.2.2.2.1.isSome)
          (.goto (fun _ => .cleanProg)) (.goto (fun _ => .cleanProgAux)))
    | .cleanProgAux =>
      .pop .progAux (fun s o => (s.1, s.2.1, s.2.2.1, o, s.2.2.2.2))
        (.branch (fun s => s.2.2.2.1.isSome)
          (.goto (fun _ => .cleanProgAux)) (.goto (fun _ => .cleanSim)))
    | .cleanSim =>
      .pop .sim (fun s o => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, o))
        (.branch (fun s => s.2.2.2.2.isSome)
          (.goto (fun _ => .cleanSim)) (.goto (fun _ => .cleanSimAux)))
    | .cleanSimAux =>
      .pop .simAux (fun s o => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, o))
        (.branch (fun s => s.2.2.2.2.isSome)
          (.goto (fun _ => .cleanSimAux)) (.goto (fun _ => .cleanK)))
    | .cleanK =>
      .pop .k (fun s u => (s.1, if u.isSome then some true else none, s.2.2))
        (.branch (fun s => s.2.1.isSome)
          (.goto (fun _ => .cleanK))
          (.push .io (fun s => s.1.getD false)
            (.load (fun _ => uInit) .halt)))

/- ## Section 3a: Cleanup and Reversal Evaluation Lemmas -/

noncomputable section UnivTMEvals

private lemma ustep_eq {l₁ l₂ : Option UL} {v₁ v₂ : UVar} {S₁ S₂ : ∀ idx : UK, List (uΓ idx)}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hs : ∀ idx, S₁ idx = S₂ idx) :
    some (TM2.Cfg.mk l₁ v₁ S₁) = some (TM2.Cfg.mk l₂ v₂ S₂) :=
  congrArg some (cfg_eq hl hv hs)

private def cleanK_evals (res : Bool) (b1 b2 sym optSim) (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .cleanK, (some res, b1, b2, sym, optSim),
        mkUStk [] [] [] [] [] [] [] [] [] k⟩
      (some (haltList univTM [res]))
      (k.length + 1) := by
  induction k generalizing b1 with
  | nil =>
    exact evalsToInTime_one (ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
  | cons u k ih =>
    have hstep : univTM.step
        ⟨some .cleanK, (some res, b1, b2, sym, optSim),
          mkUStk [] [] [] [] [] [] [] [] [] (u :: k)⟩ =
        some ⟨some .cleanK, (some res, some true, b2, sym, optSim),
          mkUStk [] [] [] [] [] [] [] [] [] k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_step hstep (ih (some true))

private def cleanSimAux_evals (res : Bool) (b1 b2 sym optSim) (simAux : List (Option Bool))
    (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .cleanSimAux, (some res, b1, b2, sym, optSim),
        mkUStk [] [] [] [] [] [] [] [] simAux k⟩
      (some (haltList univTM [res]))
      (simAux.length + k.length + 2) := by
  induction simAux generalizing optSim with
  | nil =>
    have hstep : univTM.step
        ⟨some .cleanSimAux, (some res, b1, b2, sym, optSim),
          mkUStk [] [] [] [] [] [] [] [] [] k⟩ =
        some ⟨some .cleanK, (some res, b1, b2, sym, none),
          mkUStk [] [] [] [] [] [] [] [] [] k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono (evalsToInTime_step hstep (cleanK_evals res b1 b2 sym none k))
      (by simp)
  | cons a sa ih =>
    have hstep : univTM.step
        ⟨some .cleanSimAux, (some res, b1, b2, sym, optSim),
          mkUStk [] [] [] [] [] [] [] [] (a :: sa) k⟩ =
        some ⟨some .cleanSimAux, (some res, b1, b2, sym, some a),
          mkUStk [] [] [] [] [] [] [] [] sa k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono (evalsToInTime_step hstep (ih (some a))) (by simp)

private def cleanSim_evals (res : Bool) (b1 b2 sym optSim)
    (sim simAux : List (Option Bool)) (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .cleanSim, (some res, b1, b2, sym, optSim),
        mkUStk [] [] [] [] [] [] [] sim simAux k⟩
      (some (haltList univTM [res]))
      (sim.length + simAux.length + k.length + 3) := by
  induction sim generalizing optSim with
  | nil =>
    have hstep : univTM.step
        ⟨some .cleanSim, (some res, b1, b2, sym, optSim),
          mkUStk [] [] [] [] [] [] [] [] simAux k⟩ =
        some ⟨some .cleanSimAux, (some res, b1, b2, sym, none),
          mkUStk [] [] [] [] [] [] [] [] simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono
      (evalsToInTime_step hstep (cleanSimAux_evals res b1 b2 sym none simAux k)) (by simp)
  | cons a s ih =>
    have hstep : univTM.step
        ⟨some .cleanSim, (some res, b1, b2, sym, optSim),
          mkUStk [] [] [] [] [] [] [] (a :: s) simAux k⟩ =
        some ⟨some .cleanSim, (some res, b1, b2, sym, some a),
          mkUStk [] [] [] [] [] [] [] s simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono (evalsToInTime_step hstep (ih (some a))) (by simp)

private def cleanProgAux_evals (res : Bool) (b1 b2 sym optSim)
    (progAux : List ProgSym) (sim simAux : List (Option Bool)) (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .cleanProgAux, (some res, b1, b2, sym, optSim),
        mkUStk [] [] [] [] [] [] progAux sim simAux k⟩
      (some (haltList univTM [res]))
      (progAux.length + sim.length + simAux.length + k.length + 4) := by
  induction progAux generalizing sym with
  | nil =>
    have hstep : univTM.step
        ⟨some .cleanProgAux, (some res, b1, b2, sym, optSim),
          mkUStk [] [] [] [] [] [] [] sim simAux k⟩ =
        some ⟨some .cleanSim, (some res, b1, b2, none, optSim),
          mkUStk [] [] [] [] [] [] [] sim simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono
      (evalsToInTime_step hstep (cleanSim_evals res b1 b2 none optSim sim simAux k)) (by simp)
  | cons a pa ih =>
    have hstep : univTM.step
        ⟨some .cleanProgAux, (some res, b1, b2, sym, optSim),
          mkUStk [] [] [] [] [] [] (a :: pa) sim simAux k⟩ =
        some ⟨some .cleanProgAux, (some res, b1, b2, some a, optSim),
          mkUStk [] [] [] [] [] [] pa sim simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono (evalsToInTime_step hstep (ih (some a))) (by simp)

private def cleanProg_evals (res : Bool) (b1 b2 sym optSim)
    (prog progAux : List ProgSym) (sim simAux : List (Option Bool)) (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .cleanProg, (some res, b1, b2, sym, optSim),
        mkUStk [] [] [] [] [] prog progAux sim simAux k⟩
      (some (haltList univTM [res]))
      (prog.length + progAux.length + sim.length + simAux.length + k.length + 5) := by
  induction prog generalizing sym with
  | nil =>
    have hstep : univTM.step
        ⟨some .cleanProg, (some res, b1, b2, sym, optSim),
          mkUStk [] [] [] [] [] [] progAux sim simAux k⟩ =
        some ⟨some .cleanProgAux, (some res, b1, b2, none, optSim),
          mkUStk [] [] [] [] [] [] progAux sim simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono
      (evalsToInTime_step hstep (cleanProgAux_evals res b1 b2 none optSim progAux sim simAux k))
      (by simp)
  | cons a p ih =>
    have hstep : univTM.step
        ⟨some .cleanProg, (some res, b1, b2, sym, optSim),
          mkUStk [] [] [] [] [] (a :: p) progAux sim simAux k⟩ =
        some ⟨some .cleanProg, (some res, b1, b2, some a, optSim),
          mkUStk [] [] [] [] [] p progAux sim simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono (evalsToInTime_step hstep (ih (some a))) (by simp)

private def cleanSt_evals (res : Bool) (b1 b2 sym optSim)
    (st : List Unit) (prog progAux : List ProgSym) (sim simAux : List (Option Bool))
    (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .cleanSt, (some res, b1, b2, sym, optSim),
        mkUStk [] [] [] [] st prog progAux sim simAux k⟩
      (some (haltList univTM [res]))
      (st.length + prog.length + progAux.length + sim.length + simAux.length + k.length + 6) := by
  induction st generalizing b1 with
  | nil =>
    have hstep : univTM.step
        ⟨some .cleanSt, (some res, b1, b2, sym, optSim),
          mkUStk [] [] [] [] [] prog progAux sim simAux k⟩ =
        some ⟨some .cleanProg, (some res, none, b2, sym, optSim),
          mkUStk [] [] [] [] [] prog progAux sim simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono
      (evalsToInTime_step hstep (cleanProg_evals res none b2 sym optSim prog progAux sim simAux k))
      (by simp)
  | cons u st ih =>
    have hstep : univTM.step
        ⟨some .cleanSt, (some res, b1, b2, sym, optSim),
          mkUStk [] [] [] [] (u :: st) prog progAux sim simAux k⟩ =
        some ⟨some .cleanSt, (some res, some true, b2, sym, optSim),
          mkUStk [] [] [] [] st prog progAux sim simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono (evalsToInTime_step hstep (ih (some true))) (by simp)

private def cleanM_evals (res : Bool) (b1 b2 sym optSim)
    (m st : List Unit) (prog progAux : List ProgSym) (sim simAux : List (Option Bool))
    (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .cleanM, (some res, b1, b2, sym, optSim),
        mkUStk [] [] [] m st prog progAux sim simAux k⟩
      (some (haltList univTM [res]))
      (m.length + st.length + prog.length + progAux.length + sim.length + simAux.length +
        k.length + 7) := by
  induction m generalizing b1 with
  | nil =>
    have hstep : univTM.step
        ⟨some .cleanM, (some res, b1, b2, sym, optSim),
          mkUStk [] [] [] [] st prog progAux sim simAux k⟩ =
        some ⟨some .cleanSt, (some res, none, b2, sym, optSim),
          mkUStk [] [] [] [] st prog progAux sim simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono
      (evalsToInTime_step hstep (cleanSt_evals res none b2 sym optSim st prog progAux sim simAux k))
      (by simp)
  | cons u m ih =>
    have hstep : univTM.step
        ⟨some .cleanM, (some res, b1, b2, sym, optSim),
          mkUStk [] [] [] (u :: m) st prog progAux sim simAux k⟩ =
        some ⟨some .cleanM, (some res, some true, b2, sym, optSim),
          mkUStk [] [] [] m st prog progAux sim simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono (evalsToInTime_step hstep (ih (some true))) (by simp)

private def cleanTVal_evals (res : Bool) (b1 b2 sym optSim)
    (t m st : List Unit) (prog progAux : List ProgSym) (sim simAux : List (Option Bool))
    (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .cleanT_, (some res, b1, b2, sym, optSim),
        mkUStk [] [] t m st prog progAux sim simAux k⟩
      (some (haltList univTM [res]))
      (t.length + m.length + st.length + prog.length + progAux.length + sim.length +
        simAux.length + k.length + 8) := by
  induction t generalizing b1 with
  | nil =>
    have hstep : univTM.step
        ⟨some .cleanT_, (some res, b1, b2, sym, optSim),
          mkUStk [] [] [] m st prog progAux sim simAux k⟩ =
        some ⟨some .cleanM, (some res, none, b2, sym, optSim),
          mkUStk [] [] [] m st prog progAux sim simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono
      (evalsToInTime_step hstep
        (cleanM_evals res none b2 sym optSim m st prog progAux sim simAux k))
      (by simp)
  | cons u t ih =>
    have hstep : univTM.step
        ⟨some .cleanT_, (some res, b1, b2, sym, optSim),
          mkUStk [] [] (u :: t) m st prog progAux sim simAux k⟩ =
        some ⟨some .cleanT_, (some res, some true, b2, sym, optSim),
          mkUStk [] [] t m st prog progAux sim simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono (evalsToInTime_step hstep (ih (some true))) (by simp)

private def cleanZ_evals (res : Bool) (b1 b2 sym optSim)
    (z : List Bool) (t m st : List Unit) (prog progAux : List ProgSym)
    (sim simAux : List (Option Bool)) (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .cleanZ, (some res, b1, b2, sym, optSim),
        mkUStk [] z t m st prog progAux sim simAux k⟩
      (some (haltList univTM [res]))
      (z.length + t.length + m.length + st.length + prog.length + progAux.length + sim.length +
        simAux.length + k.length + 9) := by
  induction z generalizing b1 with
  | nil =>
    have hstep : univTM.step
        ⟨some .cleanZ, (some res, b1, b2, sym, optSim),
          mkUStk [] [] t m st prog progAux sim simAux k⟩ =
        some ⟨some .cleanT_, (some res, none, b2, sym, optSim),
          mkUStk [] [] t m st prog progAux sim simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono
      (evalsToInTime_step hstep
        (cleanTVal_evals res none b2 sym optSim t m st prog progAux sim simAux k))
      (by simp)
  | cons a z ih =>
    have hstep : univTM.step
        ⟨some .cleanZ, (some res, b1, b2, sym, optSim),
          mkUStk [] (a :: z) t m st prog progAux sim simAux k⟩ =
        some ⟨some .cleanZ, (some res, some a, b2, sym, optSim),
          mkUStk [] z t m st prog progAux sim simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono (evalsToInTime_step hstep (ih (some a))) (by simp)

private def cleanIO_evals (res : Bool) (b1 b2 sym optSim)
    (io z : List Bool) (t m st : List Unit) (prog progAux : List ProgSym)
    (sim simAux : List (Option Bool)) (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .cleanIO, (some res, b1, b2, sym, optSim),
        mkUStk io z t m st prog progAux sim simAux k⟩
      (some (haltList univTM [res]))
      (io.length + z.length + t.length + m.length + st.length + prog.length + progAux.length +
        sim.length + simAux.length + k.length + 10) := by
  induction io generalizing b1 with
  | nil =>
    have hstep : univTM.step
        ⟨some .cleanIO, (some res, b1, b2, sym, optSim),
          mkUStk [] z t m st prog progAux sim simAux k⟩ =
        some ⟨some .cleanZ, (some res, none, b2, sym, optSim),
          mkUStk [] z t m st prog progAux sim simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono
      (evalsToInTime_step hstep
        (cleanZ_evals res none b2 sym optSim z t m st prog progAux sim simAux k))
      (by simp)
  | cons a io ih =>
    have hstep : univTM.step
        ⟨some .cleanIO, (some res, b1, b2, sym, optSim),
          mkUStk (a :: io) z t m st prog progAux sim simAux k⟩ =
        some ⟨some .cleanIO, (some res, some a, b2, sym, optSim),
          mkUStk io z t m st prog progAux sim simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    exact evalsToInTime_mono (evalsToInTime_step hstep (ih (some a))) (by simp)

private def cleanF_evals (v : UVar) (io z : List Bool) (t m st : List Unit)
    (prog progAux : List ProgSym) (sim simAux : List (Option Bool)) (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .cleanF, v, mkUStk io z t m st prog progAux sim simAux k⟩
      (some (haltList univTM [false]))
      (io.length + z.length + t.length + m.length + st.length + prog.length + progAux.length +
        sim.length + simAux.length + k.length + 11) := by
  have hstep : univTM.step ⟨some .cleanF, v, mkUStk io z t m st prog progAux sim simAux k⟩ =
      some ⟨some .cleanIO, (some false, none, none, none, none),
        mkUStk io z t m st prog progAux sim simAux k⟩ := rfl
  exact evalsToInTime_mono
    (evalsToInTime_step hstep
      (cleanIO_evals false none none none none io z t m st prog progAux sim simAux k))
    (by omega)

private def cleanT_evals (v : UVar) (io z : List Bool) (t m st : List Unit)
    (prog progAux : List ProgSym) (sim simAux : List (Option Bool)) (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .cleanT, v, mkUStk io z t m st prog progAux sim simAux k⟩
      (some (haltList univTM [true]))
      (io.length + z.length + t.length + m.length + st.length + prog.length + progAux.length +
        sim.length + simAux.length + k.length + 11) := by
  have hstep : univTM.step ⟨some .cleanT, v, mkUStk io z t m st prog progAux sim simAux k⟩ =
      some ⟨some .cleanIO, (some true, none, none, none, none),
        mkUStk io z t m st prog progAux sim simAux k⟩ := rfl
  exact evalsToInTime_mono
    (evalsToInTime_step hstep
      (cleanIO_evals true none none none none io z t m st prog progAux sim simAux k))
    (by omega)

/- Reversal loop lemmas -/

private def restoreProg_evals (v : UVar) (io z : List Bool) (t m st : List Unit)
    (prog progAux : List ProgSym) (sim simAux : List (Option Bool)) (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .restoreProg, v, mkUStk io z t m st prog progAux sim simAux k⟩
      (some ⟨some .simStart, (v.1, v.2.1, v.2.2.1, none, v.2.2.2.2),
        mkUStk io z t m st (progAux.reverse ++ prog) [] sim simAux k⟩)
      (progAux.length + 1) := by
  rcases v with ⟨b0, b1, b2, sym, optSim⟩
  induction progAux generalizing prog sym with
  | nil =>
    exact evalsToInTime_one (ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
  | cons s pa ih =>
    have hstep : univTM.step
        ⟨some .restoreProg, (b0, b1, b2, sym, optSim),
          mkUStk io z t m st prog (s :: pa) sim simAux k⟩ =
        some ⟨some .restoreProg, (b0, b1, b2, some s, optSim),
          mkUStk io z t m st (s :: prog) pa sim simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hrest := ih (s :: prog) (some s)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
    exact evalsToInTime_step hstep hrest

private def restoreSimToProg_evals (v : UVar) (io z : List Bool) (t m st : List Unit)
    (prog progAux : List ProgSym) (sim simAux : List (Option Bool)) (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .restoreSimToProg, v, mkUStk io z t m st prog progAux sim simAux k⟩
      (some ⟨some .restoreProg, (v.1, v.2.1, v.2.2.1, v.2.2.2.1, none),
        mkUStk io z t m st prog progAux (simAux.reverse ++ sim) [] k⟩)
      (simAux.length + 1) := by
  rcases v with ⟨b0, b1, b2, sym, optSim⟩
  induction simAux generalizing sim optSim with
  | nil =>
    exact evalsToInTime_one (ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
  | cons a sa ih =>
    have hstep : univTM.step
        ⟨some .restoreSimToProg, (b0, b1, b2, sym, optSim),
          mkUStk io z t m st prog progAux sim (a :: sa) k⟩ =
        some ⟨some .restoreSimToProg, (b0, b1, b2, sym, some a),
          mkUStk io z t m st prog progAux (a :: sim) sa k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hrest := ih (a :: sim) (some a)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
    exact evalsToInTime_step hstep hrest

private def restoreSimForPop_evals (v : UVar) (io z : List Bool) (t m st : List Unit)
    (prog progAux : List ProgSym) (sim simAux : List (Option Bool)) (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .restoreSimForPop, v, mkUStk io z t m st prog progAux sim simAux k⟩
      (some ⟨some .readPop0, (v.1, v.2.1, v.2.2.1, v.2.2.2.1, none),
        mkUStk io z t m st prog progAux (simAux.reverse ++ sim) [] k⟩)
      (simAux.length + 1) := by
  rcases v with ⟨b0, b1, b2, sym, optSim⟩
  induction simAux generalizing sim optSim with
  | nil =>
    exact evalsToInTime_one (ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
  | cons a sa ih =>
    have hstep : univTM.step
        ⟨some .restoreSimForPop, (b0, b1, b2, sym, optSim),
          mkUStk io z t m st prog progAux sim (a :: sa) k⟩ =
        some ⟨some .restoreSimForPop, (b0, b1, b2, sym, some a),
          mkUStk io z t m st prog progAux (a :: sim) sa k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hrest := ih (a :: sim) (some a)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
    exact evalsToInTime_step hstep hrest

private def copyW2_evals (v : UVar) (io z : List Bool) (t m st : List Unit)
    (prog progAux : List ProgSym) (sim simAux : List (Option Bool)) (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .copyW2, v, mkUStk io z t m st prog progAux sim simAux k⟩
      (some ⟨some .copyX1, (v.1, v.2.1, v.2.2.1, v.2.2.2.1, none),
        mkUStk io z t m st prog progAux (simAux.reverse ++ sim) [] k⟩)
      (simAux.length + 1) := by
  rcases v with ⟨b0, b1, b2, sym, optSim⟩
  induction simAux generalizing sim optSim with
  | nil =>
    exact evalsToInTime_one (ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
  | cons a sa ih =>
    have hstep : univTM.step
        ⟨some .copyW2, (b0, b1, b2, sym, optSim),
          mkUStk io z t m st prog progAux sim (a :: sa) k⟩ =
        some ⟨some .copyW2, (b0, b1, b2, sym, some a),
          mkUStk io z t m st prog progAux (a :: sim) sa k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hrest := ih (a :: sim) (some a)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
    exact evalsToInTime_step hstep hrest

private def copyX2_evals (v : UVar) (io z : List Bool) (t m st : List Unit)
    (prog progAux : List ProgSym) (sim simAux : List (Option Bool)) (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .copyX2, v, mkUStk io z t m st prog progAux sim simAux k⟩
      (some ⟨some .parseProg1, (v.1, v.2.1, v.2.2.1, v.2.2.2.1, none),
        mkUStk io z t m st prog progAux (simAux.reverse ++ sim) [] k⟩)
      (simAux.length + 1) := by
  rcases v with ⟨b0, b1, b2, sym, optSim⟩
  induction simAux generalizing sim optSim with
  | nil =>
    exact evalsToInTime_one (ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
  | cons a sa ih =>
    have hstep : univTM.step
        ⟨some .copyX2, (b0, b1, b2, sym, optSim),
          mkUStk io z t m st prog progAux sim (a :: sa) k⟩ =
        some ⟨some .copyX2, (b0, b1, b2, sym, some a),
          mkUStk io z t m st prog progAux (a :: sim) sa k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hrest := ih (a :: sim) (some a)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
    exact evalsToInTime_step hstep hrest

private def parseProg2_evals (v : UVar) (io z : List Bool) (t m st : List Unit)
    (prog progAux : List ProgSym) (sim simAux : List (Option Bool)) (k : List Unit) :
    EvalsToInTime univTM.step
      ⟨some .parseProg2, v, mkUStk io z t m st prog progAux sim simAux k⟩
      (some ⟨some .simStart, (v.1, v.2.1, v.2.2.1, none, v.2.2.2.2),
        mkUStk io z t m st (progAux.reverse ++ prog) [] sim simAux k⟩)
      (progAux.length + 1) := by
  rcases v with ⟨b0, b1, b2, sym, optSim⟩
  induction progAux generalizing prog sym with
  | nil =>
    exact evalsToInTime_one (ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
  | cons s pa ih =>
    have hstep : univTM.step
        ⟨some .parseProg2, (b0, b1, b2, sym, optSim),
          mkUStk io z t m st prog (s :: pa) sim simAux k⟩ =
        some ⟨some .parseProg2, (b0, b1, b2, some s, optSim),
          mkUStk io z t m st (s :: prog) pa sim simAux k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hrest := ih (s :: prog) (some s)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
    exact evalsToInTime_step hstep hrest

/- ## Section 3b: Phase C Simulation Loop (`simStart_evals`) -/

private lemma length_encodeStacks_push {k : ℕ} {b : Bool} {stks stks' : List (List Bool)}
    (h : pushStackAt? k b stks = some stks') :
    (encodeStacks stks').length = (encodeStacks stks).length + 1 := by
  induction k generalizing stks stks' with
  | zero =>
    cases stks with
    | nil => simp [pushStackAt?] at h
    | cons s rest =>
      simp [pushStackAt?] at h
      subst h
      simp [encodeStacks]
  | succ k ih =>
    cases stks with
    | nil => simp [pushStackAt?] at h
    | cons s rest =>
      simp only [pushStackAt?, Option.map_eq_some_iff] at h
      obtain ⟨rest', hrest, rfl⟩ := h
      have := ih hrest
      simp only [encodeStacks, List.length_append, List.length_map, List.length_cons,
        List.length_nil] at this ⊢
      omega

private lemma length_encodeStacks_pop {k : ℕ} {stks stks' : List (List Bool)} {ob : Option Bool}
    (h : popStackAt? k stks = some (ob, stks')) :
    (encodeStacks stks').length ≤ (encodeStacks stks).length := by
  induction k generalizing stks stks' ob with
  | zero =>
    cases stks with
    | nil => simp [popStackAt?] at h
    | cons s rest =>
      cases s with
      | nil =>
        simp [popStackAt?] at h
        obtain ⟨rfl, rfl⟩ := h
        exact le_rfl
      | cons b bs =>
        simp [popStackAt?] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [encodeStacks]
  | succ k ih =>
    cases stks with
    | nil => simp [popStackAt?] at h
    | cons s rest =>
      simp only [popStackAt?, Option.map_eq_some_iff] at h
      obtain ⟨⟨ob', rest'⟩, hrest, hp⟩ := h
      injection hp with hob hst
      dsimp only at hob hst
      subst hob hst
      have := ih hrest
      simp only [encodeStacks, List.length_append, List.length_map, List.length_cons,
        List.length_nil] at this ⊢
      omega

private def doPushSeek_skipBits (b : Bool) (v : UVar) (hv : v.1 = some b)
    (t m st : List Unit) (prog progAux : List ProgSym)
    (s : List Bool) (rest simAux : List (Option Bool)) (ks : List Unit)
    {target : Option univTM.Cfg} {B : ℕ}
    (hcont : ∀ v' : UVar, v'.1 = some b →
      EvalsToInTime univTM.step
        ⟨some .doPushSeek, v',
          mkUStk [] [] t m st prog progAux rest ((s.map some).reverse ++ simAux) (() :: ks)⟩
        target B) :
    EvalsToInTime univTM.step
      ⟨some .doPushSeek, v,
        mkUStk [] [] t m st prog progAux (s.map some ++ rest) simAux (() :: ks)⟩
      target (s.length + B) := by
  induction s generalizing v simAux with
  | nil => simpa using hcont v hv
  | cons a s ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    dsimp only at hv; subst b0
    have hstep : univTM.step
        ⟨some .doPushSeek, (some b, b1, b2, sym, optSim),
          mkUStk [] [] t m st prog progAux (some a :: (s.map some ++ rest)) simAux (() :: ks)⟩ =
        some ⟨some .doPushSeek, (some b, some true, b2, sym, some (some a)),
          mkUStk [] [] t m st prog progAux (s.map some ++ rest) (some a :: simAux) (() :: ks)⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hrest := ih (some b, some true, b2, sym, some (some a)) rfl (some a :: simAux) (by
      intro v' hv'
      simpa [List.reverse_cons, List.append_assoc] using hcont v' hv')
    exact evalsToInTime_mono (evalsToInTime_step hstep hrest)
      (by simp only [List.length_cons]; omega)

private def doPushSeek_cps (idx : ℕ) (b : Bool) (v : UVar) (hv : v.1 = some b)
    (t m st : List Unit) (prog progAux : List ProgSym)
    (stks : List (List Bool)) (simAux : List (Option Bool))
    {res : Bool} {B : ℕ}
    (hNone : pushStackAt? idx b stks = none → res = false)
    (hSome : ∀ stks', pushStackAt? idx b stks = some stks' → ∀ v' : UVar,
      EvalsToInTime univTM.step
        ⟨some .restoreProg, v',
          mkUStk [] [] t m st prog progAux (simAux.reverse ++ encodeStacks stks') [] []⟩
        (some (haltList univTM [res])) B) :
    EvalsToInTime univTM.step
      ⟨some .doPushSeek, v,
        mkUStk [] [] t m st prog progAux (encodeStacks stks) simAux (List.replicate idx ())⟩
      (some (haltList univTM [res]))
      (max
        (2 * (encodeStacks stks).length + simAux.length + 3 + B)
        (2 * (encodeStacks stks).length + simAux.length + idx + t.length + m.length +
          st.length + prog.length + progAux.length + 14)) := by
  induction idx generalizing stks simAux v with
  | zero =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    dsimp only at hv; subst b0
    cases stks with
    | nil =>
      have hr : res = false := hNone rfl
      subst hr
      have hstep : univTM.step
          ⟨some .doPushSeek, (some b, b1, b2, sym, optSim),
            mkUStk [] [] t m st prog progAux [] simAux []⟩ =
          some ⟨some .cleanF, (some b, none, b2, sym, none),
            mkUStk [] [] t m st prog progAux [] simAux []⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hc := cleanF_evals (some b, none, b2, sym, none) [] [] t m st prog progAux [] simAux []
      exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
    | cons s rest =>
      cases s with
      | nil =>
        have hstep : univTM.step
            ⟨some .doPushSeek, (some b, b1, b2, sym, optSim),
              mkUStk [] [] t m st prog progAux (none :: encodeStacks rest) simAux []⟩ =
            some ⟨some .restoreSimToProg, (some b, none, b2, sym, some none),
              mkUStk [] [] t m st prog progAux (some b :: none :: encodeStacks rest) simAux []⟩ :=
          ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
        have hres := restoreSimToProg_evals (some b, none, b2, sym, some none) [] [] t m st
          prog progAux (encodeStacks ([b] :: rest)) simAux []
        have hc := hSome ([b] :: rest) rfl (some b, none, b2, sym, none)
        have htot := EvalsToInTime.trans univTM.step _ _ _ _ _ hres hc
        have hstep' : univTM.step
            ⟨some .doPushSeek, (some b, b1, b2, sym, optSim),
              mkUStk [] [] t m st prog progAux (encodeStacks ([] :: rest)) simAux []⟩ =
            some ⟨some .restoreSimToProg, (some b, none, b2, sym, some none),
              mkUStk [] [] t m st prog progAux (encodeStacks ([b] :: rest)) simAux []⟩ := hstep
        exact evalsToInTime_mono (evalsToInTime_step hstep' htot) (by omega)
      | cons a as =>
        have hstep : univTM.step
            ⟨some .doPushSeek, (some b, b1, b2, sym, optSim),
              mkUStk [] [] t m st prog progAux
                (some a :: (as.map some ++ [none] ++ encodeStacks rest)) simAux []⟩ =
            some ⟨some .restoreSimToProg, (some b, none, b2, sym, some (some a)),
              mkUStk [] [] t m st prog progAux
                (some b :: some a :: (as.map some ++ [none] ++ encodeStacks rest)) simAux []⟩ :=
          ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
        have hres := restoreSimToProg_evals (some b, none, b2, sym, some (some a)) [] [] t m st
          prog progAux (encodeStacks ((b :: a :: as) :: rest)) simAux []
        have hc := hSome ((b :: a :: as) :: rest) rfl (some b, none, b2, sym, none)
        have htot := EvalsToInTime.trans univTM.step _ _ _ _ _ hres hc
        have hstep' : univTM.step
            ⟨some .doPushSeek, (some b, b1, b2, sym, optSim),
              mkUStk [] [] t m st prog progAux (encodeStacks ((a :: as) :: rest)) simAux []⟩ =
            some ⟨some .restoreSimToProg, (some b, none, b2, sym, some (some a)),
              mkUStk [] [] t m st prog progAux
                (encodeStacks ((b :: a :: as) :: rest)) simAux []⟩ := hstep
        exact evalsToInTime_mono (evalsToInTime_step hstep' htot) (by omega)
  | succ idx ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    dsimp only at hv; subst b0
    cases stks with
    | nil =>
      have hr : res = false := hNone rfl
      subst hr
      have hstep : univTM.step
          ⟨some .doPushSeek, (some b, b1, b2, sym, optSim),
            mkUStk [] [] t m st prog progAux [] simAux (() :: List.replicate idx ())⟩ =
          some ⟨some .cleanF, (some b, some true, b2, sym, none),
            mkUStk [] [] t m st prog progAux [] simAux (() :: List.replicate idx ())⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hc := cleanF_evals (some b, some true, b2, sym, none) [] [] t m st prog progAux
        [] simAux (() :: List.replicate idx ())
      exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
    | cons s rest =>
      have hskip := doPushSeek_skipBits b (some b, b1, b2, sym, optSim) rfl t m st prog progAux
        s (none :: encodeStacks rest) simAux (List.replicate idx ()) (by
          intro v' hv'
          rcases v' with ⟨b0', b1', b2', sym', optSim'⟩
          dsimp only at hv'; subst hv'
          have hstep : univTM.step
              ⟨some .doPushSeek, (some b, b1', b2', sym', optSim'),
                mkUStk [] [] t m st prog progAux (none :: encodeStacks rest)
                  ((s.map some).reverse ++ simAux) (() :: List.replicate idx ())⟩ =
              some ⟨some .doPushSeek, (some b, some true, b2', sym', some none),
                mkUStk [] [] t m st prog progAux (encodeStacks rest)
                  (none :: ((s.map some).reverse ++ simAux)) (List.replicate idx ())⟩ :=
            ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
          have hih := ih (some b, some true, b2', sym', some none) rfl rest
            (none :: ((s.map some).reverse ++ simAux))
            (fun hn => hNone (by simp [pushStackAt?, hn]))
            (fun rest' hr' v'' => by
              have hc := hSome (s :: rest') (by simp [pushStackAt?, hr']) v''
              have heq : (none :: ((s.map some).reverse ++ simAux)).reverse ++ encodeStacks rest' =
                  simAux.reverse ++ encodeStacks (s :: rest') := by
                simp [encodeStacks, List.append_assoc]
              rwa [heq])
          exact evalsToInTime_step hstep hih)
      have hlen :
          (encodeStacks (s :: rest)).length = s.length + 1 + (encodeStacks rest).length := by
        simp [encodeStacks]; omega
      have hrev : (none :: ((s.map some).reverse ++ simAux)).length =
          s.length + 1 + simAux.length := by
        simp; omega
      have hstep_eq : encodeStacks (s :: rest) = s.map some ++ none :: encodeStacks rest := by
        simp [encodeStacks, List.append_assoc]
      rw [hstep_eq, List.replicate_succ]
      exact evalsToInTime_mono hskip (by
        simp only [List.length_append, List.length_map, List.length_cons] at hrev ⊢
        omega)

private def doPopSeek_skipBits (v : UVar)
    (t m st : List Unit) (prog progAux : List ProgSym)
    (s : List Bool) (rest simAux : List (Option Bool)) (ks : List Unit)
    {target : Option univTM.Cfg} {B : ℕ}
    (hcont : ∀ v' : UVar,
      EvalsToInTime univTM.step
        ⟨some .doPopSeek, v',
          mkUStk [] [] t m st prog progAux rest ((s.map some).reverse ++ simAux) (() :: ks)⟩
        target B) :
    EvalsToInTime univTM.step
      ⟨some .doPopSeek, v,
        mkUStk [] [] t m st prog progAux (s.map some ++ rest) simAux (() :: ks)⟩
      target (s.length + B) := by
  induction s generalizing v simAux with
  | nil => simpa using hcont v
  | cons a s ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hstep : univTM.step
        ⟨some .doPopSeek, (b0, b1, b2, sym, optSim),
          mkUStk [] [] t m st prog progAux (some a :: (s.map some ++ rest)) simAux (() :: ks)⟩ =
        some ⟨some .doPopSeek, (b0, some true, b2, sym, some (some a)),
          mkUStk [] [] t m st prog progAux (s.map some ++ rest) (some a :: simAux) (() :: ks)⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hrest := ih (b0, some true, b2, sym, some (some a)) (some a :: simAux) (by
      intro v'
      simpa [List.reverse_cons, List.append_assoc] using hcont v')
    exact evalsToInTime_mono (evalsToInTime_step hstep hrest)
      (by simp only [List.length_cons]; omega)

private def doPopSeek_cps (idx : ℕ) (v : UVar)
    (t m st : List Unit) (prog progAux : List ProgSym)
    (stks : List (List Bool)) (simAux : List (Option Bool))
    {res : Bool} {B : ℕ}
    (hNone : popStackAt? idx stks = none → res = false)
    (hSome : ∀ ob stks', popStackAt? idx stks = some (ob, stks') →
      ∀ v' : UVar, v'.1 = ob →
      EvalsToInTime univTM.step
        ⟨some .readPop0, v',
          mkUStk [] [] t m st prog progAux (simAux.reverse ++ encodeStacks stks') [] []⟩
        (some (haltList univTM [res])) B) :
    EvalsToInTime univTM.step
      ⟨some .doPopSeek, v,
        mkUStk [] [] t m st prog progAux (encodeStacks stks) simAux (List.replicate idx ())⟩
      (some (haltList univTM [res]))
      (max
        (2 * (encodeStacks stks).length + simAux.length + 3 + B)
        (2 * (encodeStacks stks).length + simAux.length + idx + t.length + m.length +
          st.length + prog.length + progAux.length + 14)) := by
  induction idx generalizing stks simAux v with
  | zero =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    cases stks with
    | nil =>
      have hr : res = false := hNone rfl
      subst hr
      have hstep : univTM.step
          ⟨some .doPopSeek, (b0, b1, b2, sym, optSim),
            mkUStk [] [] t m st prog progAux [] simAux []⟩ =
          some ⟨some .cleanF, (b0, none, b2, sym, none),
            mkUStk [] [] t m st prog progAux [] simAux []⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hc := cleanF_evals (b0, none, b2, sym, none) [] [] t m st prog progAux [] simAux []
      exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
    | cons s rest =>
      cases s with
      | nil =>
        have hstep : univTM.step
            ⟨some .doPopSeek, (b0, b1, b2, sym, optSim),
              mkUStk [] [] t m st prog progAux (none :: encodeStacks rest) simAux []⟩ =
            some ⟨some .restoreSimForPop, (none, none, b2, sym, some none),
              mkUStk [] [] t m st prog progAux (none :: encodeStacks rest) simAux []⟩ :=
          ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
        have hres := restoreSimForPop_evals (none, none, b2, sym, some none) [] [] t m st
          prog progAux (none :: encodeStacks rest) simAux []
        have hc := hSome none ([] :: rest) rfl (none, none, b2, sym, none) rfl
        have htot := EvalsToInTime.trans univTM.step _ _ _ _ _ hres hc
        exact evalsToInTime_mono (evalsToInTime_step hstep htot) (by omega)
      | cons b bs =>
        have hstep : univTM.step
            ⟨some .doPopSeek, (b0, b1, b2, sym, optSim),
              mkUStk [] [] t m st prog progAux
                (some b :: (bs.map some ++ none :: encodeStacks rest)) simAux []⟩ =
            some ⟨some .restoreSimForPop, (some b, none, b2, sym, some (some b)),
              mkUStk [] [] t m st prog progAux
                (bs.map some ++ none :: encodeStacks rest) simAux []⟩ :=
          ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
        have hres := restoreSimForPop_evals (some b, none, b2, sym, some (some b)) [] [] t m st
          prog progAux (encodeStacks (bs :: rest)) simAux []
        have hc := hSome (some b) (bs :: rest) rfl (some b, none, b2, sym, none) rfl
        have htot := EvalsToInTime.trans univTM.step _ _ _ _ _ hres hc
        have hstep' : univTM.step
            ⟨some .doPopSeek, (b0, b1, b2, sym, optSim),
              mkUStk [] [] t m st prog progAux (encodeStacks ((b :: bs) :: rest)) simAux []⟩ =
            some ⟨some .restoreSimForPop, (some b, none, b2, sym, some (some b)),
              mkUStk [] [] t m st prog progAux (encodeStacks (bs :: rest)) simAux []⟩ := by
          simpa [encodeStacks, List.append_assoc] using hstep
        exact evalsToInTime_mono (evalsToInTime_step hstep' htot) (by omega)
  | succ idx ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    cases stks with
    | nil =>
      have hr : res = false := hNone rfl
      subst hr
      have hstep : univTM.step
          ⟨some .doPopSeek, (b0, b1, b2, sym, optSim),
            mkUStk [] [] t m st prog progAux [] simAux (() :: List.replicate idx ())⟩ =
          some ⟨some .cleanF, (b0, some true, b2, sym, none),
            mkUStk [] [] t m st prog progAux [] simAux (() :: List.replicate idx ())⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hc := cleanF_evals (b0, some true, b2, sym, none) [] [] t m st prog progAux
        [] simAux (() :: List.replicate idx ())
      exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
    | cons s rest =>
      have hskip := doPopSeek_skipBits (b0, b1, b2, sym, optSim) t m st prog progAux
        s (none :: encodeStacks rest) simAux (List.replicate idx ()) (by
          intro v'
          rcases v' with ⟨b0', b1', b2', sym', optSim'⟩
          have hstep : univTM.step
              ⟨some .doPopSeek, (b0', b1', b2', sym', optSim'),
                mkUStk [] [] t m st prog progAux (none :: encodeStacks rest)
                  ((s.map some).reverse ++ simAux) (() :: List.replicate idx ())⟩ =
              some ⟨some .doPopSeek, (b0', some true, b2', sym', some none),
                mkUStk [] [] t m st prog progAux (encodeStacks rest)
                  (none :: ((s.map some).reverse ++ simAux)) (List.replicate idx ())⟩ :=
            ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
          have hih := ih (b0', some true, b2', sym', some none) rest
            (none :: ((s.map some).reverse ++ simAux))
            (fun hn => hNone (by simp [popStackAt?, hn]))
            (fun ob rest' hr' v'' hv'' => by
              have hc := hSome ob (s :: rest') (by simp [popStackAt?, hr']) v'' hv''
              have heq : (none :: ((s.map some).reverse ++ simAux)).reverse ++ encodeStacks rest' =
                  simAux.reverse ++ encodeStacks (s :: rest') := by
                simp [encodeStacks, List.append_assoc]
              rwa [heq])
          exact evalsToInTime_step hstep hih)
      have hlen :
          (encodeStacks (s :: rest)).length = s.length + 1 + (encodeStacks rest).length := by
        simp [encodeStacks]; omega
      have hrev : (none :: ((s.map some).reverse ++ simAux)).length =
          s.length + 1 + simAux.length := by
        simp; omega
      have hstep_eq : encodeStacks (s :: rest) = s.map some ++ none :: encodeStacks rest := by
        simp [encodeStacks, List.append_assoc]
      rw [hstep_eq, List.replicate_succ]
      exact evalsToInTime_mono hskip (by
        simp only [List.length_append, List.length_map, List.length_cons] at hrev ⊢
        omega)

private def seekProg_cps (n : ℕ) (v : UVar) (t m : List Unit)
    (prog progAux : List ProgSym) (sim : List (Option Bool))
    {res : Bool} {B : ℕ}
    (hNone : skipEnds n prog = none → res = false)
    (hSome : ∀ rem progAux', skipEnds n prog = some rem →
      progAux'.reverse ++ rem = progAux.reverse ++ prog →
      progAux'.length + rem.length = progAux.length + prog.length →
      ∀ v' : UVar,
      EvalsToInTime univTM.step
        ⟨some .dispatch, v', mkUStk [] [] t m [] rem progAux' sim [] []⟩
        (some (haltList univTM [res])) B) :
    EvalsToInTime univTM.step
      ⟨some .seekProg, v,
        mkUStk [] [] t m (List.replicate n ()) prog progAux sim [] []⟩
      (some (haltList univTM [res]))
      (max
        (prog.length + 1 + B)
        (2 * prog.length + progAux.length + n + t.length + m.length + sim.length + 13)) := by
  induction prog generalizing n progAux v with
  | nil =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    cases n with
    | zero =>
      have hstep : univTM.step
          ⟨some .seekProg, (b0, b1, b2, sym, optSim),
            mkUStk [] [] t m [] [] progAux sim [] []⟩ =
          some ⟨some .dispatch, (none, b1, b2, sym, optSim),
            mkUStk [] [] t m [] [] progAux sim [] []⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      exact evalsToInTime_mono
        (evalsToInTime_step hstep (hSome [] progAux rfl rfl rfl _)) (by omega)
    | succ n =>
      have hr : res = false := hNone rfl
      subst hr
      have hstep : univTM.step
          ⟨some .seekProg, (b0, b1, b2, sym, optSim),
            mkUStk [] [] t m (() :: List.replicate n ()) [] progAux sim [] []⟩ =
          some ⟨some .cleanF, (some true, b1, b2, none, optSim),
            mkUStk [] [] t m (() :: List.replicate n ()) [] progAux sim [] []⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hc := cleanF_evals (some true, b1, b2, none, optSim) [] [] t m
        (() :: List.replicate n ()) [] progAux sim [] []
      exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
  | cons s prog ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    cases n with
    | zero =>
      have hstep : univTM.step
          ⟨some .seekProg, (b0, b1, b2, sym, optSim),
            mkUStk [] [] t m [] (s :: prog) progAux sim [] []⟩ =
          some ⟨some .dispatch, (none, b1, b2, sym, optSim),
            mkUStk [] [] t m [] (s :: prog) progAux sim [] []⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      exact evalsToInTime_mono
        (evalsToInTime_step hstep (hSome (s :: prog) progAux rfl rfl rfl _)) (by omega)
    | succ n =>
      by_cases hs : s = .END
      · subst hs
        have hstep : univTM.step
            ⟨some .seekProg, (b0, b1, b2, sym, optSim),
              mkUStk [] [] t m (() :: List.replicate n ()) (.END :: prog) progAux sim [] []⟩ =
            some ⟨some .seekProg, (some true, b1, b2, some .END, optSim),
              mkUStk [] [] t m (List.replicate n ()) prog (.END :: progAux) sim [] []⟩ :=
          ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
        have hih := ih n (some true, b1, b2, some .END, optSim) (.END :: progAux)
          (fun hn => hNone hn)
          (fun rem pa' hsk hrev hlen v' =>
            hSome rem pa' hsk (by simpa [List.append_assoc] using hrev)
              (by simp at hlen ⊢; omega) v')
        exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)
      · have hstep : univTM.step
            ⟨some .seekProg, (b0, b1, b2, sym, optSim),
              mkUStk [] [] t m (() :: List.replicate n ()) (s :: prog) progAux sim [] []⟩ =
            some ⟨some .seekProg, (some true, b1, b2, some s, optSim),
              mkUStk [] [] t m (() :: List.replicate n ()) prog (s :: progAux) sim [] []⟩ := by
          cases s <;> (first
            | exact absurd rfl hs
            | exact ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
        have hsk_eq : skipEnds (n + 1) (s :: prog) = skipEnds (n + 1) prog := by
          cases s <;> first | exact absurd rfl hs | rfl
        have hih := ih (n + 1) (some true, b1, b2, some s, optSim) (s :: progAux)
          (fun hn => hNone (by rw [hsk_eq]; exact hn))
          (fun rem pa' hsk hrev hlen v' =>
            hSome rem pa' (by rw [hsk_eq]; exact hsk) (by simpa [List.append_assoc] using hrev)
              (by simp at hlen ⊢; omega) v')
        exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)

private def readJmp_cps (v : UVar) (t m : List Unit) (acc : ℕ)
    (prog progAux : List ProgSym) (sim : List (Option Bool))
    {res : Bool} {B : ℕ}
    (hNone : readOnesUntil .END prog = none → res = false)
    (hSome : ∀ val rem progAux', readOnesUntil .END prog = some (val, rem) →
      progAux'.reverse ++ rem = progAux.reverse ++ prog →
      progAux'.length + rem.length = progAux.length + prog.length →
      ∀ v' : UVar,
      EvalsToInTime univTM.step
        ⟨some .restoreProg, v',
          mkUStk [] [] t m (List.replicate (val + acc) ()) rem progAux' sim [] []⟩
        (some (haltList univTM [res])) B) :
    EvalsToInTime univTM.step
      ⟨some .readJmp, v,
        mkUStk [] [] t m (List.replicate acc ()) prog progAux sim [] []⟩
      (some (haltList univTM [res]))
      (max
        (prog.length + 1 + B)
        (3 * prog.length + progAux.length + acc + t.length + m.length + sim.length + 13)) := by
  induction prog generalizing acc progAux v with
  | nil =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hr : res = false := hNone rfl
    subst hr
    have hstep : univTM.step
        ⟨some .readJmp, (b0, b1, b2, sym, optSim),
          mkUStk [] [] t m (List.replicate acc ()) [] progAux sim [] []⟩ =
        some ⟨some .cleanF, (b0, b1, b2, none, optSim),
          mkUStk [] [] t m (List.replicate acc ()) [] progAux sim [] []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := cleanF_evals (b0, b1, b2, none, optSim) [] [] t m
      (List.replicate acc ()) [] progAux sim [] []
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
  | cons s prog ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    by_cases h1 : s = .END
    · subst h1
      have hstep : univTM.step
          ⟨some .readJmp, (b0, b1, b2, sym, optSim),
            mkUStk [] [] t m (List.replicate acc ()) (.END :: prog) progAux sim [] []⟩ =
          some ⟨some .restoreProg, (b0, b1, b2, some .END, optSim),
            mkUStk [] [] t m (List.replicate acc ()) prog (.END :: progAux) sim [] []⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hc := hSome 0 prog (.END :: progAux) (by simp [readOnesUntil])
        (by simp [List.append_assoc]) (by simp; omega) (b0, b1, b2, some .END, optSim)
      simp only [Nat.zero_add] at hc
      exact evalsToInTime_mono (evalsToInTime_step hstep hc)
        (by simp only [List.length_cons]; omega)
    · by_cases h2 : s = .ONE
      · subst h2
        have hstep : univTM.step
            ⟨some .readJmp, (b0, b1, b2, sym, optSim),
              mkUStk [] [] t m (List.replicate acc ()) (.ONE :: prog) progAux sim [] []⟩ =
            some ⟨some .readJmp, (b0, b1, b2, some .ONE, optSim),
              mkUStk [] [] t m (List.replicate (acc + 1) ()) prog (.ONE :: progAux) sim [] []⟩ :=
          ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
        have hih := ih (b0, b1, b2, some .ONE, optSim) (acc + 1) (.ONE :: progAux)
          (fun hn => hNone (by simp [readOnesUntil, hn]))
          (fun val rem pa' hr hrev hlen v' => by
            have hc := hSome (val + 1) rem pa' (by simp [readOnesUntil, hr])
              (by simpa [List.append_assoc] using hrev) (by simp at hlen ⊢; omega) v'
            have hadd : val + 1 + acc = val + (acc + 1) := by omega
            rwa [hadd] at hc)
        exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)
      · have hr : res = false := hNone (by cases s <;> simp_all [readOnesUntil])
        subst hr
        have hstep : univTM.step
            ⟨some .readJmp, (b0, b1, b2, sym, optSim),
              mkUStk [] [] t m (List.replicate acc ()) (s :: prog) progAux sim [] []⟩ =
            some ⟨some .cleanF, (b0, b1, b2, some s, optSim),
              mkUStk [] [] t m (List.replicate acc ()) prog progAux sim [] []⟩ := by
          cases s <;> (first
            | exact absurd rfl h1
            | exact absurd rfl h2
            | exact ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
        have hc := cleanF_evals (b0, b1, b2, some s, optSim) [] [] t m
          (List.replicate acc ()) prog progAux sim [] []
        exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)

private def readPushK_cps (b : Bool) (v : UVar) (hv : v.1 = some b)
    (t m : List Unit) (acc : ℕ) (prog progAux : List ProgSym) (sim : List (Option Bool))
    {res : Bool} {B : ℕ}
    (hNone : readOnesUntil .SEP prog = none → res = false)
    (hSome : ∀ val rem progAux', readOnesUntil .SEP prog = some (val, rem) →
      progAux'.reverse ++ rem = progAux.reverse ++ prog →
      progAux'.length + rem.length = progAux.length + prog.length →
      ∀ v' : UVar, v'.1 = some b →
      EvalsToInTime univTM.step
        ⟨some .readPushNext, v',
          mkUStk [] [] t m [] rem progAux' sim [] (List.replicate (val + acc) ())⟩
        (some (haltList univTM [res])) B) :
    EvalsToInTime univTM.step
      ⟨some .readPushK, v,
        mkUStk [] [] t m [] prog progAux sim [] (List.replicate acc ())⟩
      (some (haltList univTM [res]))
      (max
        (prog.length + 1 + B)
        (3 * prog.length + progAux.length + acc + t.length + m.length + sim.length + 13)) := by
  induction prog generalizing acc progAux v with
  | nil =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    dsimp only at hv; subst b0
    have hr : res = false := hNone rfl
    subst hr
    have hstep : univTM.step
        ⟨some .readPushK, (some b, b1, b2, sym, optSim),
          mkUStk [] [] t m [] [] progAux sim [] (List.replicate acc ())⟩ =
        some ⟨some .cleanF, (some b, b1, b2, none, optSim),
          mkUStk [] [] t m [] [] progAux sim [] (List.replicate acc ())⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := cleanF_evals (some b, b1, b2, none, optSim) [] [] t m [] [] progAux sim []
      (List.replicate acc ())
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
  | cons s prog ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    dsimp only at hv; subst b0
    by_cases h1 : s = .SEP
    · subst h1
      have hstep : univTM.step
          ⟨some .readPushK, (some b, b1, b2, sym, optSim),
            mkUStk [] [] t m [] (.SEP :: prog) progAux sim [] (List.replicate acc ())⟩ =
          some ⟨some .readPushNext, (some b, b1, b2, some .SEP, optSim),
            mkUStk [] [] t m [] prog (.SEP :: progAux) sim [] (List.replicate acc ())⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hc := hSome 0 prog (.SEP :: progAux) (by simp [readOnesUntil])
        (by simp [List.append_assoc]) (by simp; omega) (some b, b1, b2, some .SEP, optSim) rfl
      simp only [Nat.zero_add] at hc
      exact evalsToInTime_mono (evalsToInTime_step hstep hc)
        (by simp only [List.length_cons]; omega)
    · by_cases h2 : s = .ONE
      · subst h2
        have hstep : univTM.step
            ⟨some .readPushK, (some b, b1, b2, sym, optSim),
              mkUStk [] [] t m [] (.ONE :: prog) progAux sim [] (List.replicate acc ())⟩ =
            some ⟨some .readPushK, (some b, b1, b2, some .ONE, optSim),
              mkUStk [] [] t m [] prog (.ONE :: progAux) sim [] (List.replicate (acc + 1) ())⟩ :=
          ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
        have hih := ih (some b, b1, b2, some .ONE, optSim) rfl (acc + 1) (.ONE :: progAux)
          (fun hn => hNone (by simp [readOnesUntil, hn]))
          (fun val rem pa' hr hrev hlen v' hv' => by
            have hc := hSome (val + 1) rem pa' (by simp [readOnesUntil, hr])
              (by simpa [List.append_assoc] using hrev) (by simp at hlen ⊢; omega) v' hv'
            have hadd : val + 1 + acc = val + (acc + 1) := by omega
            rwa [hadd] at hc)
        exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)
      · have hr : res = false := hNone (by cases s <;> simp_all [readOnesUntil])
        subst hr
        have hstep : univTM.step
            ⟨some .readPushK, (some b, b1, b2, sym, optSim),
              mkUStk [] [] t m [] (s :: prog) progAux sim [] (List.replicate acc ())⟩ =
            some ⟨some .cleanF, (some b, b1, b2, some s, optSim),
              mkUStk [] [] t m [] prog progAux sim [] (List.replicate acc ())⟩ := by
          cases s <;> (first
            | exact absurd rfl h1
            | exact absurd rfl h2
            | exact ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
        have hc := cleanF_evals (some b, b1, b2, some s, optSim) [] [] t m [] prog progAux sim []
          (List.replicate acc ())
        exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)

private def readPushNext_cps (b : Bool) (v : UVar) (hv : v.1 = some b)
    (t m k : List Unit) (acc : ℕ) (prog progAux : List ProgSym) (sim : List (Option Bool))
    {res : Bool} {B : ℕ}
    (hNone : readOnesUntil .END prog = none → res = false)
    (hSome : ∀ val rem progAux', readOnesUntil .END prog = some (val, rem) →
      progAux'.reverse ++ rem = progAux.reverse ++ prog →
      progAux'.length + rem.length = progAux.length + prog.length →
      ∀ v' : UVar, v'.1 = some b →
      EvalsToInTime univTM.step
        ⟨some .doPushSeek, v',
          mkUStk [] [] t m (List.replicate (val + acc) ()) rem progAux' sim [] k⟩
        (some (haltList univTM [res])) B) :
    EvalsToInTime univTM.step
      ⟨some .readPushNext, v,
        mkUStk [] [] t m (List.replicate acc ()) prog progAux sim [] k⟩
      (some (haltList univTM [res]))
      (max
        (prog.length + 1 + B)
        (3 * prog.length + progAux.length + acc + k.length + t.length + m.length +
          sim.length + 13)) := by
  induction prog generalizing acc progAux v with
  | nil =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    dsimp only at hv; subst b0
    have hr : res = false := hNone rfl
    subst hr
    have hstep : univTM.step
        ⟨some .readPushNext, (some b, b1, b2, sym, optSim),
          mkUStk [] [] t m (List.replicate acc ()) [] progAux sim [] k⟩ =
        some ⟨some .cleanF, (some b, b1, b2, none, optSim),
          mkUStk [] [] t m (List.replicate acc ()) [] progAux sim [] k⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := cleanF_evals (some b, b1, b2, none, optSim) [] [] t m
      (List.replicate acc ()) [] progAux sim [] k
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
  | cons s prog ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    dsimp only at hv; subst b0
    by_cases h1 : s = .END
    · subst h1
      have hstep : univTM.step
          ⟨some .readPushNext, (some b, b1, b2, sym, optSim),
            mkUStk [] [] t m (List.replicate acc ()) (.END :: prog) progAux sim [] k⟩ =
          some ⟨some .doPushSeek, (some b, b1, b2, some .END, optSim),
            mkUStk [] [] t m (List.replicate acc ()) prog (.END :: progAux) sim [] k⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hc := hSome 0 prog (.END :: progAux) (by simp [readOnesUntil])
        (by simp [List.append_assoc]) (by simp; omega) (some b, b1, b2, some .END, optSim) rfl
      simp only [Nat.zero_add] at hc
      exact evalsToInTime_mono (evalsToInTime_step hstep hc)
        (by simp only [List.length_cons]; omega)
    · by_cases h2 : s = .ONE
      · subst h2
        have hstep : univTM.step
            ⟨some .readPushNext, (some b, b1, b2, sym, optSim),
              mkUStk [] [] t m (List.replicate acc ()) (.ONE :: prog) progAux sim [] k⟩ =
            some ⟨some .readPushNext, (some b, b1, b2, some .ONE, optSim),
              mkUStk [] [] t m (List.replicate (acc + 1) ()) prog (.ONE :: progAux) sim [] k⟩ :=
          ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
        have hih := ih (some b, b1, b2, some .ONE, optSim) rfl (acc + 1) (.ONE :: progAux)
          (fun hn => hNone (by simp [readOnesUntil, hn]))
          (fun val rem pa' hr hrev hlen v' hv' => by
            have hc := hSome (val + 1) rem pa' (by simp [readOnesUntil, hr])
              (by simpa [List.append_assoc] using hrev) (by simp at hlen ⊢; omega) v' hv'
            have hadd : val + 1 + acc = val + (acc + 1) := by omega
            rwa [hadd] at hc)
        exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)
      · have hr : res = false := hNone (by cases s <;> simp_all [readOnesUntil])
        subst hr
        have hstep : univTM.step
            ⟨some .readPushNext, (some b, b1, b2, sym, optSim),
              mkUStk [] [] t m (List.replicate acc ()) (s :: prog) progAux sim [] k⟩ =
            some ⟨some .cleanF, (some b, b1, b2, some s, optSim),
              mkUStk [] [] t m (List.replicate acc ()) prog progAux sim [] k⟩ := by
          cases s <;> (first
            | exact absurd rfl h1
            | exact absurd rfl h2
            | exact ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
        have hc := cleanF_evals (some b, b1, b2, some s, optSim) [] [] t m
          (List.replicate acc ()) prog progAux sim [] k
        exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)

private def readPopK_cps (v : UVar)
    (t m : List Unit) (acc : ℕ) (prog progAux : List ProgSym) (sim : List (Option Bool))
    {res : Bool} {B : ℕ}
    (hNone : readOnesUntil .SEP prog = none → res = false)
    (hSome : ∀ val rem progAux', readOnesUntil .SEP prog = some (val, rem) →
      progAux'.reverse ++ rem = progAux.reverse ++ prog →
      progAux'.length + rem.length = progAux.length + prog.length →
      ∀ v' : UVar,
      EvalsToInTime univTM.step
        ⟨some .doPopSeek, v',
          mkUStk [] [] t m [] rem progAux' sim [] (List.replicate (val + acc) ())⟩
        (some (haltList univTM [res])) B) :
    EvalsToInTime univTM.step
      ⟨some .readPopK, v,
        mkUStk [] [] t m [] prog progAux sim [] (List.replicate acc ())⟩
      (some (haltList univTM [res]))
      (max
        (prog.length + 1 + B)
        (3 * prog.length + progAux.length + acc + t.length + m.length + sim.length + 13)) := by
  induction prog generalizing acc progAux v with
  | nil =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hr : res = false := hNone rfl
    subst hr
    have hstep : univTM.step
        ⟨some .readPopK, (b0, b1, b2, sym, optSim),
          mkUStk [] [] t m [] [] progAux sim [] (List.replicate acc ())⟩ =
        some ⟨some .cleanF, (b0, b1, b2, none, optSim),
          mkUStk [] [] t m [] [] progAux sim [] (List.replicate acc ())⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := cleanF_evals (b0, b1, b2, none, optSim) [] [] t m [] [] progAux sim []
      (List.replicate acc ())
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
  | cons s prog ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    by_cases h1 : s = .SEP
    · subst h1
      have hstep : univTM.step
          ⟨some .readPopK, (b0, b1, b2, sym, optSim),
            mkUStk [] [] t m [] (.SEP :: prog) progAux sim [] (List.replicate acc ())⟩ =
          some ⟨some .doPopSeek, (b0, b1, b2, some .SEP, optSim),
            mkUStk [] [] t m [] prog (.SEP :: progAux) sim [] (List.replicate acc ())⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hc := hSome 0 prog (.SEP :: progAux) (by simp [readOnesUntil])
        (by simp [List.append_assoc]) (by simp; omega) (b0, b1, b2, some .SEP, optSim)
      simp only [Nat.zero_add] at hc
      exact evalsToInTime_mono (evalsToInTime_step hstep hc)
        (by simp only [List.length_cons]; omega)
    · by_cases h2 : s = .ONE
      · subst h2
        have hstep : univTM.step
            ⟨some .readPopK, (b0, b1, b2, sym, optSim),
              mkUStk [] [] t m [] (.ONE :: prog) progAux sim [] (List.replicate acc ())⟩ =
            some ⟨some .readPopK, (b0, b1, b2, some .ONE, optSim),
              mkUStk [] [] t m [] prog (.ONE :: progAux) sim [] (List.replicate (acc + 1) ())⟩ :=
          ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
        have hih := ih (b0, b1, b2, some .ONE, optSim) (acc + 1) (.ONE :: progAux)
          (fun hn => hNone (by simp [readOnesUntil, hn]))
          (fun val rem pa' hr hrev hlen v' => by
            have hc := hSome (val + 1) rem pa' (by simp [readOnesUntil, hr])
              (by simpa [List.append_assoc] using hrev) (by simp at hlen ⊢; omega) v'
            have hadd : val + 1 + acc = val + (acc + 1) := by omega
            rwa [hadd] at hc)
        exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)
      · have hr : res = false := hNone (by cases s <;> simp_all [readOnesUntil])
        subst hr
        have hstep : univTM.step
            ⟨some .readPopK, (b0, b1, b2, sym, optSim),
              mkUStk [] [] t m [] (s :: prog) progAux sim [] (List.replicate acc ())⟩ =
            some ⟨some .cleanF, (b0, b1, b2, some s, optSim),
              mkUStk [] [] t m [] prog progAux sim [] (List.replicate acc ())⟩ := by
          cases s <;> (first
            | exact absurd rfl h1
            | exact absurd rfl h2
            | exact ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
        have hc := cleanF_evals (b0, b1, b2, some s, optSim) [] [] t m [] prog progAux sim []
          (List.replicate acc ())
        exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)

private def readPop0_cps (ob : Option Bool) (v : UVar) (hv : v.1 = ob)
    (t m : List Unit) (acc : ℕ) (prog progAux : List ProgSym) (sim : List (Option Bool))
    {res : Bool} {B : ℕ}
    (hNone : readOnesUntil .SEP prog = none → res = false)
    (hSome : ∀ val rem progAux', readOnesUntil .SEP prog = some (val, rem) →
      progAux'.reverse ++ rem = progAux.reverse ++ prog →
      progAux'.length + rem.length = progAux.length + prog.length →
      ∀ v' : UVar, v'.1 = ob →
      EvalsToInTime univTM.step
        ⟨some .readPop1, v',
          mkUStk [] [] t m (List.replicate (if ob.isNone then val + acc else acc) ())
            rem progAux' sim [] []⟩
        (some (haltList univTM [res])) B) :
    EvalsToInTime univTM.step
      ⟨some .readPop0, v,
        mkUStk [] [] t m (List.replicate acc ()) prog progAux sim [] []⟩
      (some (haltList univTM [res]))
      (max
        (prog.length + 1 + B)
        (3 * prog.length + progAux.length + acc + t.length + m.length + sim.length + 13)) := by
  induction prog generalizing acc progAux v with
  | nil =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    dsimp only at hv; subst b0
    have hr : res = false := hNone rfl
    subst hr
    have hstep : univTM.step
        ⟨some .readPop0, (ob, b1, b2, sym, optSim),
          mkUStk [] [] t m (List.replicate acc ()) [] progAux sim [] []⟩ =
        some ⟨some .cleanF, (ob, b1, b2, none, optSim),
          mkUStk [] [] t m (List.replicate acc ()) [] progAux sim [] []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := cleanF_evals (ob, b1, b2, none, optSim) [] [] t m
      (List.replicate acc ()) [] progAux sim [] []
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
  | cons s prog ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    dsimp only at hv; subst b0
    by_cases h1 : s = .SEP
    · subst h1
      have hstep : univTM.step
          ⟨some .readPop0, (ob, b1, b2, sym, optSim),
            mkUStk [] [] t m (List.replicate acc ()) (.SEP :: prog) progAux sim [] []⟩ =
          some ⟨some .readPop1, (ob, b1, b2, some .SEP, optSim),
            mkUStk [] [] t m (List.replicate acc ()) prog (.SEP :: progAux) sim [] []⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hc := hSome 0 prog (.SEP :: progAux) (by simp [readOnesUntil])
        (by simp [List.append_assoc]) (by simp; omega) (ob, b1, b2, some .SEP, optSim) rfl
      simp only [Nat.zero_add, ite_self] at hc
      exact evalsToInTime_mono (evalsToInTime_step hstep hc)
        (by simp only [List.length_cons]; omega)
    · by_cases h2 : s = .ONE
      · subst h2
        cases ob with
        | none =>
          have hstep : univTM.step
              ⟨some .readPop0, (none, b1, b2, sym, optSim),
                mkUStk [] [] t m (List.replicate acc ()) (.ONE :: prog) progAux sim [] []⟩ =
              some ⟨some .readPop0, (none, b1, b2, some .ONE, optSim),
                mkUStk [] [] t m (List.replicate (acc + 1) ()) prog (.ONE :: progAux) sim [] []⟩ :=
            ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
          have hih := ih (none, b1, b2, some .ONE, optSim) rfl (acc + 1) (.ONE :: progAux)
            (fun hn => hNone (by simp [readOnesUntil, hn]))
            (fun val rem pa' hr hrev hlen v' hv' => by
              have hc := hSome (val + 1) rem pa' (by simp [readOnesUntil, hr])
                (by simpa [List.append_assoc] using hrev) (by simp at hlen ⊢; omega) v' hv'
              simp only [Option.isNone_none, ↓reduceIte] at hc ⊢
              have hadd : val + 1 + acc = val + (acc + 1) := by omega
              rwa [hadd] at hc)
          exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)
        | some b =>
          have hstep : univTM.step
              ⟨some .readPop0, (some b, b1, b2, sym, optSim),
                mkUStk [] [] t m (List.replicate acc ()) (.ONE :: prog) progAux sim [] []⟩ =
              some ⟨some .readPop0, (some b, b1, b2, some .ONE, optSim),
                mkUStk [] [] t m (List.replicate acc ()) prog (.ONE :: progAux) sim [] []⟩ :=
            ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
          have hih := ih (some b, b1, b2, some .ONE, optSim) rfl acc (.ONE :: progAux)
            (fun hn => hNone (by simp [readOnesUntil, hn]))
            (fun val rem pa' hr hrev hlen v' hv' => by
              have hc := hSome (val + 1) rem pa' (by simp [readOnesUntil, hr])
                (by simpa [List.append_assoc] using hrev) (by simp at hlen ⊢; omega) v' hv'
              simpa using hc)
          exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)
      · have hr : res = false := hNone (by cases s <;> simp_all [readOnesUntil])
        subst hr
        have hstep : univTM.step
            ⟨some .readPop0, (ob, b1, b2, sym, optSim),
              mkUStk [] [] t m (List.replicate acc ()) (s :: prog) progAux sim [] []⟩ =
            some ⟨some .cleanF, (ob, b1, b2, some s, optSim),
              mkUStk [] [] t m (List.replicate acc ()) prog progAux sim [] []⟩ := by
          cases s <;> (first
            | exact absurd rfl h1
            | exact absurd rfl h2
            | exact ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
        have hc := cleanF_evals (ob, b1, b2, some s, optSim) [] [] t m
          (List.replicate acc ()) prog progAux sim [] []
        exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)

private def readPop1_cps (ob : Option Bool) (v : UVar) (hv : v.1 = ob)
    (t m : List Unit) (acc : ℕ) (prog progAux : List ProgSym) (sim : List (Option Bool))
    {res : Bool} {B : ℕ}
    (hNone : readOnesUntil .SEP prog = none → res = false)
    (hSome : ∀ val rem progAux', readOnesUntil .SEP prog = some (val, rem) →
      progAux'.reverse ++ rem = progAux.reverse ++ prog →
      progAux'.length + rem.length = progAux.length + prog.length →
      ∀ v' : UVar, v'.1 = ob →
      EvalsToInTime univTM.step
        ⟨some .readPop2, v',
          mkUStk [] [] t m (List.replicate (if ob == some false then val + acc else acc) ())
            rem progAux' sim [] []⟩
        (some (haltList univTM [res])) B) :
    EvalsToInTime univTM.step
      ⟨some .readPop1, v,
        mkUStk [] [] t m (List.replicate acc ()) prog progAux sim [] []⟩
      (some (haltList univTM [res]))
      (max
        (prog.length + 1 + B)
        (3 * prog.length + progAux.length + acc + t.length + m.length + sim.length + 13)) := by
  induction prog generalizing acc progAux v with
  | nil =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    dsimp only at hv; subst b0
    have hr : res = false := hNone rfl
    subst hr
    have hstep : univTM.step
        ⟨some .readPop1, (ob, b1, b2, sym, optSim),
          mkUStk [] [] t m (List.replicate acc ()) [] progAux sim [] []⟩ =
        some ⟨some .cleanF, (ob, b1, b2, none, optSim),
          mkUStk [] [] t m (List.replicate acc ()) [] progAux sim [] []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := cleanF_evals (ob, b1, b2, none, optSim) [] [] t m
      (List.replicate acc ()) [] progAux sim [] []
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
  | cons s prog ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    dsimp only at hv; subst b0
    by_cases h1 : s = .SEP
    · subst h1
      have hstep : univTM.step
          ⟨some .readPop1, (ob, b1, b2, sym, optSim),
            mkUStk [] [] t m (List.replicate acc ()) (.SEP :: prog) progAux sim [] []⟩ =
          some ⟨some .readPop2, (ob, b1, b2, some .SEP, optSim),
            mkUStk [] [] t m (List.replicate acc ()) prog (.SEP :: progAux) sim [] []⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hc := hSome 0 prog (.SEP :: progAux) (by simp [readOnesUntil])
        (by simp [List.append_assoc]) (by simp; omega) (ob, b1, b2, some .SEP, optSim) rfl
      simp only [Nat.zero_add, ite_self] at hc
      exact evalsToInTime_mono (evalsToInTime_step hstep hc)
        (by simp only [List.length_cons]; omega)
    · by_cases h2 : s = .ONE
      · subst h2
        cases ob with
        | none =>
          have hstep : univTM.step
              ⟨some .readPop1, (none, b1, b2, sym, optSim),
                mkUStk [] [] t m (List.replicate acc ()) (.ONE :: prog) progAux sim [] []⟩ =
              some ⟨some .readPop1, (none, b1, b2, some .ONE, optSim),
                mkUStk [] [] t m (List.replicate acc ()) prog (.ONE :: progAux) sim [] []⟩ :=
            ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
          have hih := ih (none, b1, b2, some .ONE, optSim) rfl acc (.ONE :: progAux)
            (fun hn => hNone (by simp [readOnesUntil, hn]))
            (fun val rem pa' hr hrev hlen v' hv' => by
              have hc := hSome (val + 1) rem pa' (by simp [readOnesUntil, hr])
                (by simpa [List.append_assoc] using hrev) (by simp at hlen ⊢; omega) v' hv'
              simpa using hc)
          exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)
        | some b =>
          cases b with
          | false =>
            have hstep : univTM.step
                ⟨some .readPop1, (some false, b1, b2, sym, optSim),
                  mkUStk [] [] t m (List.replicate acc ()) (.ONE :: prog) progAux sim [] []⟩ =
                some ⟨some .readPop1, (some false, b1, b2, some .ONE, optSim),
                  mkUStk [] [] t m (List.replicate (acc + 1) ()) prog (.ONE :: progAux)
                    sim [] []⟩ :=
              ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
            have hih := ih (some false, b1, b2, some .ONE, optSim) rfl (acc + 1) (.ONE :: progAux)
              (fun hn => hNone (by simp [readOnesUntil, hn]))
              (fun val rem pa' hr hrev hlen v' hv' => by
                have hc := hSome (val + 1) rem pa' (by simp [readOnesUntil, hr])
                  (by simpa [List.append_assoc] using hrev) (by simp at hlen ⊢; omega) v' hv'
                simp only [BEq.rfl, ↓reduceIte] at hc ⊢
                have hadd : val + 1 + acc = val + (acc + 1) := by omega
                rwa [hadd] at hc)
            exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)
          | true =>
            have hstep : univTM.step
                ⟨some .readPop1, (some true, b1, b2, sym, optSim),
                  mkUStk [] [] t m (List.replicate acc ()) (.ONE :: prog) progAux sim [] []⟩ =
                some ⟨some .readPop1, (some true, b1, b2, some .ONE, optSim),
                  mkUStk [] [] t m (List.replicate acc ()) prog (.ONE :: progAux) sim [] []⟩ :=
              ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
            have hih := ih (some true, b1, b2, some .ONE, optSim) rfl acc (.ONE :: progAux)
              (fun hn => hNone (by simp [readOnesUntil, hn]))
              (fun val rem pa' hr hrev hlen v' hv' => by
                have hc := hSome (val + 1) rem pa' (by simp [readOnesUntil, hr])
                  (by simpa [List.append_assoc] using hrev) (by simp at hlen ⊢; omega) v' hv'
                simpa using hc)
            exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)
      · have hr : res = false := hNone (by cases s <;> simp_all [readOnesUntil])
        subst hr
        have hstep : univTM.step
            ⟨some .readPop1, (ob, b1, b2, sym, optSim),
              mkUStk [] [] t m (List.replicate acc ()) (s :: prog) progAux sim [] []⟩ =
            some ⟨some .cleanF, (ob, b1, b2, some s, optSim),
              mkUStk [] [] t m (List.replicate acc ()) prog progAux sim [] []⟩ := by
          cases s <;> (first
            | exact absurd rfl h1
            | exact absurd rfl h2
            | exact ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
        have hc := cleanF_evals (ob, b1, b2, some s, optSim) [] [] t m
          (List.replicate acc ()) prog progAux sim [] []
        exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)

private def readPop2_cps (ob : Option Bool) (v : UVar) (hv : v.1 = ob)
    (t m : List Unit) (acc : ℕ) (prog progAux : List ProgSym) (sim : List (Option Bool))
    {res : Bool} {B : ℕ}
    (hNone : readOnesUntil .END prog = none → res = false)
    (hSome : ∀ val rem progAux', readOnesUntil .END prog = some (val, rem) →
      progAux'.reverse ++ rem = progAux.reverse ++ prog →
      progAux'.length + rem.length = progAux.length + prog.length →
      ∀ v' : UVar,
      EvalsToInTime univTM.step
        ⟨some .restoreProg, v',
          mkUStk [] [] t m (List.replicate (if ob == some true then val + acc else acc) ())
            rem progAux' sim [] []⟩
        (some (haltList univTM [res])) B) :
    EvalsToInTime univTM.step
      ⟨some .readPop2, v,
        mkUStk [] [] t m (List.replicate acc ()) prog progAux sim [] []⟩
      (some (haltList univTM [res]))
      (max
        (prog.length + 1 + B)
        (3 * prog.length + progAux.length + acc + t.length + m.length + sim.length + 13)) := by
  induction prog generalizing acc progAux v with
  | nil =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    dsimp only at hv; subst b0
    have hr : res = false := hNone rfl
    subst hr
    have hstep : univTM.step
        ⟨some .readPop2, (ob, b1, b2, sym, optSim),
          mkUStk [] [] t m (List.replicate acc ()) [] progAux sim [] []⟩ =
        some ⟨some .cleanF, (ob, b1, b2, none, optSim),
          mkUStk [] [] t m (List.replicate acc ()) [] progAux sim [] []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := cleanF_evals (ob, b1, b2, none, optSim) [] [] t m
      (List.replicate acc ()) [] progAux sim [] []
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
  | cons s prog ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    dsimp only at hv; subst b0
    by_cases h1 : s = .END
    · subst h1
      have hstep : univTM.step
          ⟨some .readPop2, (ob, b1, b2, sym, optSim),
            mkUStk [] [] t m (List.replicate acc ()) (.END :: prog) progAux sim [] []⟩ =
          some ⟨some .restoreProg, (ob, b1, b2, some .END, optSim),
            mkUStk [] [] t m (List.replicate acc ()) prog (.END :: progAux) sim [] []⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hc := hSome 0 prog (.END :: progAux) (by simp [readOnesUntil])
        (by simp [List.append_assoc]) (by simp; omega) (ob, b1, b2, some .END, optSim)
      simp only [Nat.zero_add, ite_self] at hc
      exact evalsToInTime_mono (evalsToInTime_step hstep hc)
        (by simp only [List.length_cons]; omega)
    · by_cases h2 : s = .ONE
      · subst h2
        cases ob with
        | none =>
          have hstep : univTM.step
              ⟨some .readPop2, (none, b1, b2, sym, optSim),
                mkUStk [] [] t m (List.replicate acc ()) (.ONE :: prog) progAux sim [] []⟩ =
              some ⟨some .readPop2, (none, b1, b2, some .ONE, optSim),
                mkUStk [] [] t m (List.replicate acc ()) prog (.ONE :: progAux) sim [] []⟩ :=
            ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
          have hih := ih (none, b1, b2, some .ONE, optSim) rfl acc (.ONE :: progAux)
            (fun hn => hNone (by simp [readOnesUntil, hn]))
            (fun val rem pa' hr hrev hlen v' => by
              have hc := hSome (val + 1) rem pa' (by simp [readOnesUntil, hr])
                (by simpa [List.append_assoc] using hrev) (by simp at hlen ⊢; omega) v'
              simpa using hc)
          exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)
        | some b =>
          cases b with
          | false =>
            have hstep : univTM.step
                ⟨some .readPop2, (some false, b1, b2, sym, optSim),
                  mkUStk [] [] t m (List.replicate acc ()) (.ONE :: prog) progAux sim [] []⟩ =
                some ⟨some .readPop2, (some false, b1, b2, some .ONE, optSim),
                  mkUStk [] [] t m (List.replicate acc ()) prog (.ONE :: progAux) sim [] []⟩ :=
              ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
            have hih := ih (some false, b1, b2, some .ONE, optSim) rfl acc (.ONE :: progAux)
              (fun hn => hNone (by simp [readOnesUntil, hn]))
              (fun val rem pa' hr hrev hlen v' => by
                have hc := hSome (val + 1) rem pa' (by simp [readOnesUntil, hr])
                  (by simpa [List.append_assoc] using hrev) (by simp at hlen ⊢; omega) v'
                simpa using hc)
            exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)
          | true =>
            have hstep : univTM.step
                ⟨some .readPop2, (some true, b1, b2, sym, optSim),
                  mkUStk [] [] t m (List.replicate acc ()) (.ONE :: prog) progAux sim [] []⟩ =
                some ⟨some .readPop2, (some true, b1, b2, some .ONE, optSim),
                  mkUStk [] [] t m (List.replicate (acc + 1) ()) prog (.ONE :: progAux)
                    sim [] []⟩ :=
              ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
            have hih := ih (some true, b1, b2, some .ONE, optSim) rfl (acc + 1) (.ONE :: progAux)
              (fun hn => hNone (by simp [readOnesUntil, hn]))
              (fun val rem pa' hr hrev hlen v' => by
                have hc := hSome (val + 1) rem pa' (by simp [readOnesUntil, hr])
                  (by simpa [List.append_assoc] using hrev) (by simp at hlen ⊢; omega) v'
                simp only [BEq.rfl, ↓reduceIte] at hc ⊢
                have hadd : val + 1 + acc = val + (acc + 1) := by omega
                rwa [hadd] at hc)
            exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)
      · have hr : res = false := hNone (by cases s <;> simp_all [readOnesUntil])
        subst hr
        have hstep : univTM.step
            ⟨some .readPop2, (ob, b1, b2, sym, optSim),
              mkUStk [] [] t m (List.replicate acc ()) (s :: prog) progAux sim [] []⟩ =
            some ⟨some .cleanF, (ob, b1, b2, some s, optSim),
              mkUStk [] [] t m (List.replicate acc ()) prog progAux sim [] []⟩ := by
          cases s <;> (first
            | exact absurd rfl h1
            | exact absurd rfl h2
            | exact ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
        have hc := cleanF_evals (ob, b1, b2, some s, optSim) [] [] t m
          (List.replicate acc ()) prog progAux sim [] []
        exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)

/-- Telescoping step budget for `simStart_evals` (uses invariant `simLen + fuel`). -/
private def simBudget (fuel pLen simLen mLen : ℕ) : ℕ :=
  (fuel + 1) * (6 * pLen + 2 * (simLen + fuel) + 24) +
    6 * pLen + 2 * simLen + mLen + fuel + 30

private lemma simBudget_mono_sim {fuel pLen s₁ s₂ mLen : ℕ} (h : s₁ ≤ s₂) :
    simBudget fuel pLen s₁ mLen ≤ simBudget fuel pLen s₂ mLen := by
  simp only [simBudget]
  gcongr

private def simStart_evals (P : List ProgSym) (fuel : ℕ) :
    ∀ (st : ℕ), st ≤ P.length →
    ∀ (stks : List (List Bool)) (m : List Unit) (v : UVar),
    EvalsToInTime univTM.step
      ⟨some .simStart, v,
        mkUStk [] [] (List.replicate fuel ()) m (List.replicate st ()) P []
          (encodeStacks stks) [] []⟩
      (some (haltList univTM [execProgSymsAux P fuel st stks]))
      (simBudget fuel P.length (encodeStacks stks).length m.length) := by
  induction fuel with
  | zero =>
    intro st hst stks m v
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hstep : univTM.step
        ⟨some .simStart, (b0, b1, b2, sym, optSim),
          mkUStk [] [] [] m (List.replicate st ()) P [] (encodeStacks stks) [] []⟩ =
        some ⟨some .cleanF, (none, b1, b2, sym, optSim),
          mkUStk [] [] [] m (List.replicate st ()) P [] (encodeStacks stks) [] []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := cleanF_evals (none, b1, b2, sym, optSim) [] [] [] m (List.replicate st ()) P []
      (encodeStacks stks) [] []
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by
      simp only [simBudget, List.length_nil, List.length_replicate]
      omega)
  | succ fuel ih =>
    intro st hst stks m v
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    set res := execProgSymsAux P (fuel + 1) st stks with hres_def
    have hstep0 : univTM.step
        ⟨some .simStart, (b0, b1, b2, sym, optSim),
          mkUStk [] [] (() :: List.replicate fuel ()) m (List.replicate st ()) P []
            (encodeStacks stks) [] []⟩ =
        some ⟨some .seekProg, (some true, b1, b2, sym, optSim),
          mkUStk [] [] (List.replicate fuel ()) m (List.replicate st ()) P []
            (encodeStacks stks) [] []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hseek := seekProg_cps st (some true, b1, b2, sym, optSim)
      (List.replicate fuel ()) m P [] (encodeStacks stks) (res := res)
      (B := 5 * P.length + 2 * (encodeStacks stks).length + 18 +
        simBudget fuel P.length ((encodeStacks stks).length + 1) m.length)
      (fun hn => by simp [hres_def, execProgSymsAux, hn])
      (fun rem pa hsk hrev hlen v1 => by
        rcases v1 with ⟨b0', b1', b2', sym', optSim'⟩
        have hrem_le : rem.length ≤ P.length := by simp at hlen; omega
        have hpa_le : pa.length ≤ P.length := by simp at hlen; omega
        cases rem with
        | nil =>
          have hr : res = false := by simp [hres_def, execProgSymsAux, hsk]
          rw [hr]
          have hd : univTM.step
              ⟨some .dispatch, (b0', b1', b2', sym', optSim'),
                mkUStk [] [] (List.replicate fuel ()) m [] [] pa (encodeStacks stks) [] []⟩ =
              some ⟨some .cleanF, (b0', b1', b2', none, optSim'),
                mkUStk [] [] (List.replicate fuel ()) m [] [] pa (encodeStacks stks) [] []⟩ :=
            ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
          have hc := cleanF_evals (b0', b1', b2', none, optSim') [] []
            (List.replicate fuel ()) m [] [] pa (encodeStacks stks) [] []
          exact evalsToInTime_mono (evalsToInTime_step hd hc) (by
            simp only [simBudget, List.length_nil, List.length_replicate]; omega)
        | cons op ps =>
          have hps_le : ps.length ≤ P.length := by simp at hlen; omega
          cases op with
          | HALT =>
            cases ps with
            | nil =>
              have hr : res = false := by simp [hres_def, execProgSymsAux, hsk]
              rw [hr]
              have hd : univTM.step
                  ⟨some .dispatch, (b0', b1', b2', sym', optSim'),
                    mkUStk [] [] (List.replicate fuel ()) m [] [.HALT] pa
                      (encodeStacks stks) [] []⟩ =
                  some ⟨some .cleanF, (b0', b1', b2', none, optSim'),
                    mkUStk [] [] (List.replicate fuel ()) m [] [] (.HALT :: pa)
                      (encodeStacks stks) [] []⟩ :=
                ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
              have hc := cleanF_evals (b0', b1', b2', none, optSim') [] []
                (List.replicate fuel ()) m [] [] (.HALT :: pa) (encodeStacks stks) [] []
              exact evalsToInTime_mono (evalsToInTime_step hd hc) (by
                simp only [simBudget, List.length_nil, List.length_cons, List.length_replicate]
                omega)
            | cons s1 ps' =>
              by_cases hc1 : s1 = .ONE
              · subst hc1
                have hr : res = true := by simp [hres_def, execProgSymsAux, hsk]
                rw [hr]
                have hd : univTM.step
                    ⟨some .dispatch, (b0', b1', b2', sym', optSim'),
                      mkUStk [] [] (List.replicate fuel ()) m [] (.HALT :: .ONE :: ps') pa
                        (encodeStacks stks) [] []⟩ =
                    some ⟨some .cleanT, (b0', b1', b2', some .ONE, optSim'),
                      mkUStk [] [] (List.replicate fuel ()) m [] (.ONE :: ps') (.HALT :: pa)
                        (encodeStacks stks) [] []⟩ :=
                  ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
                have hc := cleanT_evals (b0', b1', b2', some .ONE, optSim') [] []
                  (List.replicate fuel ()) m [] (.ONE :: ps') (.HALT :: pa)
                  (encodeStacks stks) [] []
                exact evalsToInTime_mono (evalsToInTime_step hd hc) (by
                  simp only [simBudget, List.length_nil, List.length_cons,
                    List.length_replicate] at hlen ⊢
                  omega)
              · have hr : res = false := by
                  cases s1 <;> simp_all [execProgSymsAux]
                rw [hr]
                have hd : univTM.step
                    ⟨some .dispatch, (b0', b1', b2', sym', optSim'),
                      mkUStk [] [] (List.replicate fuel ()) m [] (.HALT :: s1 :: ps') pa
                        (encodeStacks stks) [] []⟩ =
                    some ⟨some .cleanF, (b0', b1', b2', some s1, optSim'),
                      mkUStk [] [] (List.replicate fuel ()) m [] (s1 :: ps') (.HALT :: pa)
                        (encodeStacks stks) [] []⟩ := by
                  cases s1 <;> (first
                    | exact absurd rfl hc1
                    | exact ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
                have hc := cleanF_evals (b0', b1', b2', some s1, optSim') [] []
                  (List.replicate fuel ()) m [] (s1 :: ps') (.HALT :: pa)
                  (encodeStacks stks) [] []
                exact evalsToInTime_mono (evalsToInTime_step hd hc) (by
                  simp only [simBudget, List.length_nil, List.length_cons,
                    List.length_replicate] at hlen ⊢
                  omega)
          | JMP =>
            have hd : univTM.step
                ⟨some .dispatch, (b0', b1', b2', sym', optSim'),
                  mkUStk [] [] (List.replicate fuel ()) m [] (.JMP :: ps) pa
                    (encodeStacks stks) [] []⟩ =
                some ⟨some .readJmp, (b0', b1', b2', some .JMP, optSim'),
                  mkUStk [] [] (List.replicate fuel ()) m [] ps (.JMP :: pa)
                    (encodeStacks stks) [] []⟩ :=
              ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
            have hrj := readJmp_cps (b0', b1', b2', some .JMP, optSim')
              (List.replicate fuel ()) m 0 ps (.JMP :: pa) (encodeStacks stks) (res := res)
              (B := P.length + 1 +
                simBudget fuel P.length ((encodeStacks stks).length + 1) m.length)
              (fun hn => by simp [hres_def, execProgSymsAux, hsk, hn])
              (fun next rem1 pa1 hr1 hrev1 hlen1 v2 => by
                have hnext_le : next ≤ P.length := by
                  have := readOnesUntil_le hr1; omega
                have hPeq : pa1.reverse ++ rem1 = P := by
                  have : (.JMP :: pa).reverse ++ ps = pa.reverse ++ (.JMP :: ps) := by
                    simp [List.append_assoc]
                  rw [hrev1, this, hrev]; rfl
                have hpa1_le : pa1.length ≤ P.length := by
                  simp at hlen hlen1; omega
                have hrp := restoreProg_evals v2 [] [] (List.replicate fuel ()) m
                  (List.replicate next ()) rem1 pa1 (encodeStacks stks) [] []
                rw [hPeq] at hrp
                have hrec := ih next hnext_le stks m (v2.1, v2.2.1, v2.2.2.1, none, v2.2.2.2.2)
                have hres_eq : execProgSymsAux P fuel next stks = res := by
                  simp [hres_def, execProgSymsAux, hsk, hr1]
                rw [hres_eq] at hrec
                have htot := EvalsToInTime.trans univTM.step _ _ _ _ _ hrp hrec
                have hmono : simBudget fuel P.length (encodeStacks stks).length m.length ≤
                    simBudget fuel P.length ((encodeStacks stks).length + 1) m.length :=
                  simBudget_mono_sim (Nat.le_succ _)
                simpa using evalsToInTime_mono htot (by omega))
            exact evalsToInTime_mono (evalsToInTime_step hd hrj) (by
              simp only [simBudget, List.length_cons, List.length_replicate] at hlen ⊢; omega)
          | PUSH0 =>
            have hd : univTM.step
                ⟨some .dispatch, (b0', b1', b2', sym', optSim'),
                  mkUStk [] [] (List.replicate fuel ()) m [] (.PUSH0 :: ps) pa
                    (encodeStacks stks) [] []⟩ =
                some ⟨some .readPushK, (some false, b1', b2', some .PUSH0, optSim'),
                  mkUStk [] [] (List.replicate fuel ()) m [] ps (.PUSH0 :: pa)
                    (encodeStacks stks) [] []⟩ :=
              ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
            have hrk := readPushK_cps false (some false, b1', b2', some .PUSH0, optSim') rfl
              (List.replicate fuel ()) m 0 ps (.PUSH0 :: pa) (encodeStacks stks) (res := res)
              (B := 3 * P.length + 2 * (encodeStacks stks).length + 10 +
                simBudget fuel P.length ((encodeStacks stks).length + 1) m.length)
              (fun hn => by simp [hres_def, execProgSymsAux, hsk, hn])
              (fun kIdx ps1 pa1 hrk1 hrev1 hlen1 v2 hv2 => by
                have hk_le : kIdx ≤ P.length := by have := readOnesUntil_le hrk1; omega
                have hps1_le : ps1.length ≤ P.length := by
                  simp at hlen hlen1; omega
                have hpa1_le : pa1.length ≤ P.length := by
                  simp at hlen hlen1; omega
                have hrn := readPushNext_cps false v2 hv2 (List.replicate fuel ()) m
                  (List.replicate kIdx ()) 0 ps1 pa1 (encodeStacks stks) (res := res)
                  (B := P.length + 2 * (encodeStacks stks).length + 5 +
                    simBudget fuel P.length ((encodeStacks stks).length + 1) m.length)
                  (fun hn => by simp [hres_def, execProgSymsAux, hsk, hrk1, hn])
                  (fun next ps2 pa2 hrn2 hrev2 hlen2 v3 hv3 => by
                    have hnext_le : next ≤ P.length := by have := readOnesUntil_le hrn2; omega
                    have hPeq : pa2.reverse ++ ps2 = P := by
                      have : (.PUSH0 :: pa).reverse ++ ps = pa.reverse ++ (.PUSH0 :: ps) := by
                        simp [List.append_assoc]
                      rw [hrev2, hrev1, this, hrev]; rfl
                    have hpa2_le : pa2.length ≤ P.length := by
                      simp at hlen hlen1 hlen2; omega
                    have hps2_le : ps2.length ≤ P.length := by
                      simp at hlen hlen1 hlen2; omega
                    have hdp := doPushSeek_cps kIdx false v3 hv3 (List.replicate fuel ()) m
                      (List.replicate next ()) ps2 pa2 stks [] (res := res)
                      (B := P.length + 1 +
                        simBudget fuel P.length ((encodeStacks stks).length + 1) m.length)
                      (fun hn => by simp [hres_def, execProgSymsAux, hsk, hrk1, hrn2, hn])
                      (fun stks' hpush v4 => by
                        have hrp := restoreProg_evals v4 [] [] (List.replicate fuel ()) m
                          (List.replicate next ()) ps2 pa2 (encodeStacks stks') [] []
                        rw [hPeq] at hrp
                        have hrec := ih next hnext_le stks' m
                          (v4.1, v4.2.1, v4.2.2.1, none, v4.2.2.2.2)
                        have hres_eq : execProgSymsAux P fuel next stks' = res := by
                          simp [hres_def, execProgSymsAux, hsk, hrk1, hrn2, hpush]
                        rw [hres_eq] at hrec
                        have hlen_s' := length_encodeStacks_push hpush
                        rw [hlen_s'] at hrec
                        have htot := EvalsToInTime.trans univTM.step _ _ _ _ _ hrp hrec
                        simpa using evalsToInTime_mono htot (by omega))
                    simpa using evalsToInTime_mono hdp (by
                      simp only [simBudget, List.length_nil, List.length_replicate]; omega))
                simpa using evalsToInTime_mono hrn (by
                  simp only [simBudget, List.length_replicate]; omega))
            exact evalsToInTime_mono (evalsToInTime_step hd hrk) (by
              simp only [simBudget, List.length_cons, List.length_replicate] at hlen ⊢; omega)
          | PUSH1 =>
            have hd : univTM.step
                ⟨some .dispatch, (b0', b1', b2', sym', optSim'),
                  mkUStk [] [] (List.replicate fuel ()) m [] (.PUSH1 :: ps) pa
                    (encodeStacks stks) [] []⟩ =
                some ⟨some .readPushK, (some true, b1', b2', some .PUSH1, optSim'),
                  mkUStk [] [] (List.replicate fuel ()) m [] ps (.PUSH1 :: pa)
                    (encodeStacks stks) [] []⟩ :=
              ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
            have hrk := readPushK_cps true (some true, b1', b2', some .PUSH1, optSim') rfl
              (List.replicate fuel ()) m 0 ps (.PUSH1 :: pa) (encodeStacks stks) (res := res)
              (B := 3 * P.length + 2 * (encodeStacks stks).length + 10 +
                simBudget fuel P.length ((encodeStacks stks).length + 1) m.length)
              (fun hn => by simp [hres_def, execProgSymsAux, hsk, hn])
              (fun kIdx ps1 pa1 hrk1 hrev1 hlen1 v2 hv2 => by
                have hk_le : kIdx ≤ P.length := by have := readOnesUntil_le hrk1; omega
                have hps1_le : ps1.length ≤ P.length := by simp at hlen hlen1; omega
                have hpa1_le : pa1.length ≤ P.length := by simp at hlen hlen1; omega
                have hrn := readPushNext_cps true v2 hv2 (List.replicate fuel ()) m
                  (List.replicate kIdx ()) 0 ps1 pa1 (encodeStacks stks) (res := res)
                  (B := P.length + 2 * (encodeStacks stks).length + 5 +
                    simBudget fuel P.length ((encodeStacks stks).length + 1) m.length)
                  (fun hn => by simp [hres_def, execProgSymsAux, hsk, hrk1, hn])
                  (fun next ps2 pa2 hrn2 hrev2 hlen2 v3 hv3 => by
                    have hnext_le : next ≤ P.length := by have := readOnesUntil_le hrn2; omega
                    have hPeq : pa2.reverse ++ ps2 = P := by
                      have : (.PUSH1 :: pa).reverse ++ ps = pa.reverse ++ (.PUSH1 :: ps) := by
                        simp [List.append_assoc]
                      rw [hrev2, hrev1, this, hrev]; rfl
                    have hpa2_le : pa2.length ≤ P.length := by simp at hlen hlen1 hlen2; omega
                    have hps2_le : ps2.length ≤ P.length := by simp at hlen hlen1 hlen2; omega
                    have hdp := doPushSeek_cps kIdx true v3 hv3 (List.replicate fuel ()) m
                      (List.replicate next ()) ps2 pa2 stks [] (res := res)
                      (B := P.length + 1 +
                        simBudget fuel P.length ((encodeStacks stks).length + 1) m.length)
                      (fun hn => by simp [hres_def, execProgSymsAux, hsk, hrk1, hrn2, hn])
                      (fun stks' hpush v4 => by
                        have hrp := restoreProg_evals v4 [] [] (List.replicate fuel ()) m
                          (List.replicate next ()) ps2 pa2 (encodeStacks stks') [] []
                        rw [hPeq] at hrp
                        have hrec := ih next hnext_le stks' m
                          (v4.1, v4.2.1, v4.2.2.1, none, v4.2.2.2.2)
                        have hres_eq : execProgSymsAux P fuel next stks' = res := by
                          simp [hres_def, execProgSymsAux, hsk, hrk1, hrn2, hpush]
                        rw [hres_eq] at hrec
                        have hlen_s' := length_encodeStacks_push hpush
                        rw [hlen_s'] at hrec
                        have htot := EvalsToInTime.trans univTM.step _ _ _ _ _ hrp hrec
                        simpa using evalsToInTime_mono htot (by omega))
                    simpa using evalsToInTime_mono hdp (by
                      simp only [simBudget, List.length_nil, List.length_replicate]; omega))
                simpa using evalsToInTime_mono hrn (by
                  simp only [simBudget, List.length_replicate]; omega))
            exact evalsToInTime_mono (evalsToInTime_step hd hrk) (by
              simp only [simBudget, List.length_cons, List.length_replicate] at hlen ⊢; omega)
          | POP =>
            have hd : univTM.step
                ⟨some .dispatch, (b0', b1', b2', sym', optSim'),
                  mkUStk [] [] (List.replicate fuel ()) m [] (.POP :: ps) pa
                    (encodeStacks stks) [] []⟩ =
                some ⟨some .readPopK, (b0', b1', b2', some .POP, optSim'),
                  mkUStk [] [] (List.replicate fuel ()) m [] ps (.POP :: pa)
                    (encodeStacks stks) [] []⟩ :=
              ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
            have hrk := readPopK_cps (b0', b1', b2', some .POP, optSim')
              (List.replicate fuel ()) m 0 ps (.POP :: pa) (encodeStacks stks) (res := res)
              (B := 4 * P.length + 2 * (encodeStacks stks).length + 14 +
                simBudget fuel P.length ((encodeStacks stks).length + 1) m.length)
              (fun hn => by simp [hres_def, execProgSymsAux, hsk, hn])
              (fun kIdx ps1 pa1 hrk1 hrev1 hlen1 v2 => by
                have hk_le : kIdx ≤ P.length := by have := readOnesUntil_le hrk1; omega
                have hps1_le : ps1.length ≤ P.length := by simp at hlen hlen1; omega
                have hpa1_le : pa1.length ≤ P.length := by simp at hlen hlen1; omega
                have hdp := doPopSeek_cps kIdx v2 (List.replicate fuel ()) m [] ps1 pa1 stks []
                  (res := res)
                  (B := 4 * P.length + 8 +
                    simBudget fuel P.length ((encodeStacks stks).length + 1) m.length)
                  (fun hn => by simp [hres_def, execProgSymsAux, hsk, hrk1, hn])
                  (fun ob stks' hpop v3 hv3 => by
                    have hlen_s' := length_encodeStacks_pop hpop
                    have hp0 := readPop0_cps ob v3 hv3 (List.replicate fuel ()) m 0 ps1 pa1
                      (encodeStacks stks') (res := res)
                      (B := 3 * P.length + 5 +
                        simBudget fuel P.length ((encodeStacks stks).length + 1) m.length)
                      (fun hn => by simp [hres_def, execProgSymsAux, hsk, hrk1, hpop, hn])
                      (fun onN ps2 pa2 hr2 hrev2 hlen2 v4 hv4 => by
                        have honN_le : onN ≤ P.length := by have := readOnesUntil_le hr2; omega
                        have hps2_le : ps2.length ≤ P.length := by simp at hlen hlen1 hlen2; omega
                        have hpa2_le : pa2.length ≤ P.length := by simp at hlen hlen1 hlen2; omega
                        set acc1 := if ob.isNone then onN + 0 else 0
                        have hacc1_le : acc1 ≤ P.length := by
                          dsimp only [acc1]; split_ifs <;> omega
                        have hp1 := readPop1_cps ob v4 hv4 (List.replicate fuel ()) m acc1 ps2 pa2
                          (encodeStacks stks') (res := res)
                          (B := 2 * P.length + 3 +
                            simBudget fuel P.length ((encodeStacks stks).length + 1) m.length)
                          (fun hn => by simp [hres_def, execProgSymsAux, hsk, hrk1, hpop, hr2, hn])
                          (fun onF ps3 pa3 hr3 hrev3 hlen3 v5 hv5 => by
                            have honF_le : onF ≤ P.length := by have := readOnesUntil_le hr3; omega
                            have hps3_le : ps3.length ≤ P.length := by
                              simp at hlen hlen1 hlen2 hlen3; omega
                            have hpa3_le : pa3.length ≤ P.length := by
                              simp at hlen hlen1 hlen2 hlen3; omega
                            set acc2 := if ob == some false then onF + acc1 else acc1
                            have hacc2_le : acc2 ≤ P.length := by
                              dsimp only [acc2, acc1]; cases ob with
                              | none => simp; omega
                              | some b => cases b <;> (simp; try omega)
                            have hp2 := readPop2_cps ob v5 hv5 (List.replicate fuel ()) m acc2
                              ps3 pa3 (encodeStacks stks') (res := res)
                              (B := P.length + 1 +
                                simBudget fuel P.length ((encodeStacks stks).length + 1) m.length)
                              (fun hn => by
                                simp [hres_def, execProgSymsAux, hsk, hrk1, hpop, hr2, hr3, hn])
                              (fun onT ps4 pa4 hr4 hrev4 hlen4 v6 => by
                                have honT_le : onT ≤ P.length := by
                                  have := readOnesUntil_le hr4; omega
                                have hpa4_le : pa4.length ≤ P.length := by
                                  simp at hlen hlen1 hlen2 hlen3 hlen4; omega
                                have hPeq : pa4.reverse ++ ps4 = P := by
                                  have :
                                      (.POP :: pa).reverse ++ ps = pa.reverse ++ (.POP :: ps) := by
                                    simp [List.append_assoc]
                                  rw [hrev4, hrev3, hrev2, hrev1, this, hrev]; rfl
                                set next := match ob with
                                  | none => onN | some false => onF | some true => onT
                                have hacc3 :
                                    (if ob == some true then onT + acc2 else acc2) = next := by
                                  dsimp only [acc2, acc1, next]
                                  cases ob with
                                  | none => simp
                                  | some b => cases b <;> simp
                                have hnext_le : next ≤ P.length := by
                                  dsimp only [next]
                                  cases ob with
                                  | none => exact honN_le
                                  | some b => cases b <;> assumption
                                rw [hacc3]
                                have hrp := restoreProg_evals v6 [] [] (List.replicate fuel ()) m
                                  (List.replicate next ()) ps4 pa4 (encodeStacks stks') [] []
                                rw [hPeq] at hrp
                                have hrec := ih next hnext_le stks' m
                                  (v6.1, v6.2.1, v6.2.2.1, none, v6.2.2.2.2)
                                have hres_eq : execProgSymsAux P fuel next stks' = res := by
                                  simp [hres_def, execProgSymsAux, hsk, hrk1, hpop, hr2, hr3, hr4,
                                    next]
                                rw [hres_eq] at hrec
                                have hmono :
                                    simBudget fuel P.length (encodeStacks stks').length m.length ≤
                                    simBudget fuel P.length ((encodeStacks stks).length + 1)
                                      m.length :=
                                  simBudget_mono_sim (by omega)
                                have htot := EvalsToInTime.trans univTM.step _ _ _ _ _ hrp hrec
                                exact evalsToInTime_mono htot (by omega))
                            exact evalsToInTime_mono hp2 (by
                              simp only [simBudget, List.length_replicate]; omega))
                        exact evalsToInTime_mono hp1 (by
                          simp only [simBudget, List.length_replicate]; omega))
                    simpa using evalsToInTime_mono hp0 (by
                      simp only [simBudget, List.length_replicate]; omega))
                simpa using evalsToInTime_mono hdp (by
                  simp only [simBudget, List.length_nil, List.length_replicate]; omega))
            exact evalsToInTime_mono (evalsToInTime_step hd hrk) (by
              simp only [simBudget, List.length_cons, List.length_replicate] at hlen ⊢; omega)
          | ONE =>
            have hr : res = false := by simp [hres_def, execProgSymsAux, hsk]
            rw [hr]
            have hd : univTM.step
                ⟨some .dispatch, (b0', b1', b2', sym', optSim'),
                  mkUStk [] [] (List.replicate fuel ()) m [] (.ONE :: ps) pa
                    (encodeStacks stks) [] []⟩ =
                some ⟨some .cleanF, (b0', b1', b2', some .ONE, optSim'),
                  mkUStk [] [] (List.replicate fuel ()) m [] ps (.ONE :: pa)
                    (encodeStacks stks) [] []⟩ :=
              ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
            have hc := cleanF_evals (b0', b1', b2', some .ONE, optSim') [] []
              (List.replicate fuel ()) m [] ps (.ONE :: pa) (encodeStacks stks) [] []
            exact evalsToInTime_mono (evalsToInTime_step hd hc) (by
              simp only [simBudget, List.length_nil, List.length_cons, List.length_replicate]
              omega)
          | SEP =>
            have hr : res = false := by simp [hres_def, execProgSymsAux, hsk]
            rw [hr]
            have hd : univTM.step
                ⟨some .dispatch, (b0', b1', b2', sym', optSim'),
                  mkUStk [] [] (List.replicate fuel ()) m [] (.SEP :: ps) pa
                    (encodeStacks stks) [] []⟩ =
                some ⟨some .cleanF, (b0', b1', b2', some .SEP, optSim'),
                  mkUStk [] [] (List.replicate fuel ()) m [] ps (.SEP :: pa)
                    (encodeStacks stks) [] []⟩ :=
              ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
            have hc := cleanF_evals (b0', b1', b2', some .SEP, optSim') [] []
              (List.replicate fuel ()) m [] ps (.SEP :: pa) (encodeStacks stks) [] []
            exact evalsToInTime_mono (evalsToInTime_step hd hc) (by
              simp only [simBudget, List.length_nil, List.length_cons, List.length_replicate]
              omega)
          | END =>
            have hr : res = false := by simp [hres_def, execProgSymsAux, hsk]
            rw [hr]
            have hd : univTM.step
                ⟨some .dispatch, (b0', b1', b2', sym', optSim'),
                  mkUStk [] [] (List.replicate fuel ()) m [] (.END :: ps) pa
                    (encodeStacks stks) [] []⟩ =
                some ⟨some .cleanF, (b0', b1', b2', some .END, optSim'),
                  mkUStk [] [] (List.replicate fuel ()) m [] ps (.END :: pa)
                    (encodeStacks stks) [] []⟩ :=
              ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
            have hc := cleanF_evals (b0', b1', b2', some .END, optSim') [] []
              (List.replicate fuel ()) m [] ps (.END :: pa) (encodeStacks stks) [] []
            exact evalsToInTime_mono (evalsToInTime_step hd hc) (by
              simp only [simBudget, List.length_nil, List.length_cons, List.length_replicate]
              omega))
    rw [List.replicate_succ]
    exact evalsToInTime_mono (evalsToInTime_step hstep0 hseek) (by
      simp only [simBudget, List.length_nil, List.length_replicate]
      have htele : ((encodeStacks stks).length + 1) + fuel =
          (encodeStacks stks).length + (fuel + 1) := by omega
      rw [htele]
      have hmul : (fuel + 1 + 1) *
          (6 * P.length + 2 * ((encodeStacks stks).length + (fuel + 1)) + 24) =
          (fuel + 1) * (6 * P.length + 2 * ((encodeStacks stks).length + (fuel + 1)) + 24) +
            (6 * P.length + 2 * ((encodeStacks stks).length + (fuel + 1)) + 24) :=
        Nat.succ_mul _ _
      omega)

/- ## Section 3c: Phases A & B + `isPolyTime_univVerifier` + `univNP_mem_NP` -/

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma bitEncode_list_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b l₁ ih => simp [bitEncode_list_cons, ih]

private lemma length_bitEncode_list (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [bitEncode_list_cons, ih]; omega

private lemma bitEncode_pair_def (z w : List Bool) :
    bitEncode (z, w) = delimit (bitEncode z) ++ bitEncode w := rfl

private lemma length_bitEncode_pair (z w : List Bool) :
    (bitEncode (z, w)).length = 6 * z.length + 3 * w.length + 1 := by
  rw [bitEncode_pair_def, List.length_append, length_delimit, length_bitEncode_list,
    length_bitEncode_list]
  omega

private lemma encodeStacks_replicate_nil (n : ℕ) :
    encodeStacks (List.replicate n ([] : List Bool)) = List.replicate n none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, encodeStacks, ih]

private lemma encodeStacks_init (inp : List Bool) (n : ℕ) (hn : 1 ≤ n) :
    inp.map some ++ List.replicate n none =
      encodeStacks (inp :: List.replicate (n - 1) []) := by
  cases n with
  | zero => omega
  | succ n =>
    simp [encodeStacks, encodeStacks_replicate_nil, List.replicate_succ, List.append_assoc]

private lemma length_encodeStacks_init (inp : List Bool) (n : ℕ) (hn : 1 ≤ n) :
    (encodeStacks (inp :: List.replicate (n - 1) [])).length = inp.length + n := by
  rw [← encodeStacks_init inp n hn]
  simp

private def unpackZ1_evals (bs rest : List Bool) (sim : List (Option Bool)) (v : UVar) :
    EvalsToInTime univTM.step
      ⟨some .unpackZ1, v, mkUStk (delimit bs ++ rest) [] [] [] [] [] [] sim [] []⟩
      (some ⟨some .unpackZ2, (some false,
          match bs.reverse with | [] => v.2.1 | b :: _ => some b,
          v.2.2),
        mkUStk rest [] [] [] [] [] [] ((bs.map some).reverse ++ sim) [] []⟩)
      (bs.length + 1) := by
  rcases v with ⟨b0, b1, b2, sym, optSim⟩
  induction bs generalizing b0 b1 sim with
  | nil =>
    exact evalsToInTime_one (ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))
  | cons b bs ih =>
    have hstep : univTM.step
        ⟨some .unpackZ1, (b0, b1, b2, sym, optSim),
          mkUStk (true :: b :: (delimit bs ++ rest)) [] [] [] [] [] [] sim [] []⟩ =
        some ⟨some .unpackZ1, (some true, some b, b2, sym, optSim),
          mkUStk (delimit bs ++ rest) [] [] [] [] [] [] (some b :: sim) [] []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hrest := ih (some b :: sim) (some true) (some b)
    cases hbr : bs.reverse with
    | nil =>
      have hbs : bs = [] := List.reverse_eq_nil_iff.mp hbr
      subst hbs
      simp only [delimit, List.cons_append, List.map_cons, List.reverse_cons,
        List.nil_append, List.map_nil, List.reverse_nil] at hrest ⊢
      exact evalsToInTime_step hstep hrest
    | cons b' bs' =>
      simp only [delimit, List.cons_append, List.map_cons, List.reverse_cons, List.append_assoc,
        hbr] at hrest ⊢
      exact evalsToInTime_step hstep hrest

private def unpackZ2_rev_evals (zr acc io : List Bool) (v : UVar) :
    Σ v' : UVar,
      EvalsToInTime univTM.step
        ⟨some .unpackZ2, v,
          mkUStk io acc [] [] [] [] [] (((bitEncode zr.reverse).map some).reverse) [] []⟩
        (some ⟨some .parseT, v', mkUStk io (zr.reverse ++ acc) [] [] [] [] [] [] [] []⟩)
        (zr.length + 1) := by
  induction zr generalizing acc v with
  | nil =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    exact ⟨(b0, b1, b2, sym, none),
      evalsToInTime_one (ustep_eq rfl rfl (fun idx => by cases idx <;> rfl))⟩
  | cons b zr ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hrev : ((bitEncode (b :: zr).reverse).map some).reverse =
        some false :: some b :: some true :: ((bitEncode zr.reverse).map some).reverse := by
      simp [List.reverse_cons, bitEncode_list_append, bitEncode_list_cons, bitEncode_list_nil]
    have hstep : univTM.step
        ⟨some .unpackZ2, (b0, b1, b2, sym, optSim),
          mkUStk io acc [] [] [] [] []
            (some false :: some b :: some true :: ((bitEncode zr.reverse).map some).reverse)
            [] []⟩ =
        some ⟨some .unpackZ2, (b0, some b, b2, sym, some (some true)),
          mkUStk io (b :: acc) [] [] [] [] []
            (((bitEncode zr.reverse).map some).reverse) [] []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    rcases ih (b :: acc) (b0, some b, b2, sym, some (some true)) with ⟨v', hrest⟩
    refine ⟨v', ?_⟩
    rw [hrev]
    simp only [List.reverse_cons, List.append_assoc, List.length_cons]
    exact evalsToInTime_step hstep hrest

private def parseT_cps (z io : List Bool) (acc : ℕ) (v : UVar)
    {res : Bool} {B : ℕ}
    (hNone : parseUnary z = none → res = false)
    (hSome : ∀ val rest, parseUnary z = some (val, rest) → ∀ v' : UVar,
      EvalsToInTime univTM.step
        ⟨some .parseM, v', mkUStk io rest (List.replicate (val + acc) ()) [] [] [] [] [] [] []⟩
        (some (haltList univTM [res])) B) :
    EvalsToInTime univTM.step
      ⟨some .parseT, v, mkUStk io z (List.replicate acc ()) [] [] [] [] [] [] []⟩
      (some (haltList univTM [res]))
      (max (z.length + 1 + B) (3 * z.length + acc + io.length + 12)) := by
  induction z generalizing acc v with
  | nil =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hr : res = false := hNone rfl
    subst hr
    have hstep : univTM.step
        ⟨some .parseT, (b0, b1, b2, sym, optSim),
          mkUStk io [] (List.replicate acc ()) [] [] [] [] [] [] []⟩ =
        some ⟨some .cleanF, (none, b1, b2, sym, optSim),
          mkUStk io [] (List.replicate acc ()) [] [] [] [] [] [] []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := cleanF_evals (none, b1, b2, sym, optSim) io [] (List.replicate acc ())
      [] [] [] [] [] [] []
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
  | cons b z ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    cases b with
    | false =>
      have hstep : univTM.step
          ⟨some .parseT, (b0, b1, b2, sym, optSim),
            mkUStk io (false :: z) (List.replicate acc ()) [] [] [] [] [] [] []⟩ =
          some ⟨some .parseM, (some false, b1, b2, sym, optSim),
            mkUStk io z (List.replicate acc ()) [] [] [] [] [] [] []⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hc := hSome 0 z rfl (some false, b1, b2, sym, optSim)
      simp only [Nat.zero_add] at hc
      exact evalsToInTime_mono (evalsToInTime_step hstep hc)
        (by simp only [List.length_cons]; omega)
    | true =>
      have hstep : univTM.step
          ⟨some .parseT, (b0, b1, b2, sym, optSim),
            mkUStk io (true :: z) (List.replicate acc ()) [] [] [] [] [] [] []⟩ =
          some ⟨some .parseT, (some true, b1, b2, sym, optSim),
            mkUStk io z (List.replicate (acc + 1) ()) [] [] [] [] [] [] []⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hih := ih (acc + 1) (some true, b1, b2, sym, optSim)
        (fun hn => hNone (by simp [parseUnary, hn]))
        (fun val rest hr v' => by
          have hc := hSome (val + 1) rest (by simp [parseUnary, hr]) v'
          have hadd : val + 1 + acc = val + (acc + 1) := by omega
          rwa [hadd] at hc)
      exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)

private def parseM_cps (z io : List Bool) (t : List Unit) (acc : ℕ) (v : UVar)
    {res : Bool} {B : ℕ}
    (hNone : parseUnary z = none → res = false)
    (hSome : ∀ val rest, parseUnary z = some (val, rest) → ∀ v' : UVar,
      EvalsToInTime univTM.step
        ⟨some .parseNumStacks, v',
          mkUStk io rest t (List.replicate (val + acc) ()) [] [] [] [] [] []⟩
        (some (haltList univTM [res])) B) :
    EvalsToInTime univTM.step
      ⟨some .parseM, v, mkUStk io z t (List.replicate acc ()) [] [] [] [] [] []⟩
      (some (haltList univTM [res]))
      (max (z.length + 1 + B) (3 * z.length + acc + t.length + io.length + 12)) := by
  induction z generalizing acc v with
  | nil =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hr : res = false := hNone rfl
    subst hr
    have hstep : univTM.step
        ⟨some .parseM, (b0, b1, b2, sym, optSim),
          mkUStk io [] t (List.replicate acc ()) [] [] [] [] [] []⟩ =
        some ⟨some .cleanF, (none, b1, b2, sym, optSim),
          mkUStk io [] t (List.replicate acc ()) [] [] [] [] [] []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := cleanF_evals (none, b1, b2, sym, optSim) io [] t (List.replicate acc ())
      [] [] [] [] [] []
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
  | cons b z ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    cases b with
    | false =>
      have hstep : univTM.step
          ⟨some .parseM, (b0, b1, b2, sym, optSim),
            mkUStk io (false :: z) t (List.replicate acc ()) [] [] [] [] [] []⟩ =
          some ⟨some .parseNumStacks, (some false, b1, b2, sym, optSim),
            mkUStk io z t (List.replicate acc ()) [] [] [] [] [] []⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hc := hSome 0 z rfl (some false, b1, b2, sym, optSim)
      simp only [Nat.zero_add] at hc
      exact evalsToInTime_mono (evalsToInTime_step hstep hc)
        (by simp only [List.length_cons]; omega)
    | true =>
      have hstep : univTM.step
          ⟨some .parseM, (b0, b1, b2, sym, optSim),
            mkUStk io (true :: z) t (List.replicate acc ()) [] [] [] [] [] []⟩ =
          some ⟨some .parseM, (some true, b1, b2, sym, optSim),
            mkUStk io z t (List.replicate (acc + 1) ()) [] [] [] [] [] []⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hih := ih (acc + 1) (some true, b1, b2, sym, optSim)
        (fun hn => hNone (by simp [parseUnary, hn]))
        (fun val rest hr v' => by
          have hc := hSome (val + 1) rest (by simp [parseUnary, hr]) v'
          have hadd : val + 1 + acc = val + (acc + 1) := by omega
          rwa [hadd] at hc)
      exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)

private def parseNumStacks_cps (z io : List Bool) (t m : List Unit) (acc : ℕ) (v : UVar)
    {res : Bool} {B : ℕ}
    (hNone : (parseUnary z = none ∨ ∃ rest, parseUnary z = some (0, rest) ∧ acc = 0) →
      res = false)
    (hSome : ∀ val rest, parseUnary z = some (val, rest) → 1 ≤ val + acc → ∀ v' : UVar,
      EvalsToInTime univTM.step
        ⟨some .copyW1, v',
          mkUStk io rest t m [] [] [] (List.replicate (val + acc) none) [] []⟩
        (some (haltList univTM [res])) B) :
    EvalsToInTime univTM.step
      ⟨some .parseNumStacks, v,
        mkUStk io z t m [] [] [] (List.replicate acc none) [] []⟩
      (some (haltList univTM [res]))
      (max (z.length + 1 + B) (3 * z.length + acc + t.length + m.length + io.length + 12)) := by
  induction z generalizing acc v with
  | nil =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hr : res = false := hNone (Or.inl rfl)
    subst hr
    have hstep : univTM.step
        ⟨some .parseNumStacks, (b0, b1, b2, sym, optSim),
          mkUStk io [] t m [] [] [] (List.replicate acc none) [] []⟩ =
        some ⟨some .cleanF, (none, b1, b2, sym, optSim),
          mkUStk io [] t m [] [] [] (List.replicate acc none) [] []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := cleanF_evals (none, b1, b2, sym, optSim) io [] t m [] [] []
      (List.replicate acc none) [] []
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
  | cons b z ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    cases b with
    | false =>
      cases acc with
      | zero =>
        have hr : res = false := hNone (Or.inr ⟨z, rfl, rfl⟩)
        subst hr
        have hstep : univTM.step
            ⟨some .parseNumStacks, (b0, b1, b2, sym, optSim),
              mkUStk io (false :: z) t m [] [] [] [] [] []⟩ =
            some ⟨some .cleanF, (some false, b1, b2, sym, none),
              mkUStk io z t m [] [] [] [] [] []⟩ :=
          ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
        have hc := cleanF_evals (some false, b1, b2, sym, none) io z t m [] [] [] [] [] []
        exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
      | succ acc =>
        have hstep : univTM.step
            ⟨some .parseNumStacks, (b0, b1, b2, sym, optSim),
              mkUStk io (false :: z) t m [] [] [] (none :: List.replicate acc none) [] []⟩ =
            some ⟨some .copyW1, (some false, b1, b2, sym, some none),
              mkUStk io z t m [] [] [] (none :: List.replicate acc none) [] []⟩ :=
          ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
        have hc := hSome 0 z rfl (by omega) (some false, b1, b2, sym, some none)
        simp only [Nat.zero_add, List.replicate_succ] at hc ⊢
        exact evalsToInTime_mono (evalsToInTime_step hstep hc)
          (by simp only [List.length_cons]; omega)
    | true =>
      have hstep : univTM.step
          ⟨some .parseNumStacks, (b0, b1, b2, sym, optSim),
            mkUStk io (true :: z) t m [] [] [] (List.replicate acc none) [] []⟩ =
          some ⟨some .parseNumStacks, (some true, b1, b2, sym, optSim),
            mkUStk io z t m [] [] [] (List.replicate (acc + 1) none) [] []⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hih := ih (acc + 1) (some true, b1, b2, sym, optSim)
        (fun h => by
          rcases h with hn | ⟨r, _, h0⟩
          · exact hNone (Or.inl (by simp [parseUnary, hn]))
          · omega)
        (fun val rest hr hpos v' => by
          have hc := hSome (val + 1) rest (by simp [parseUnary, hr]) (by omega) v'
          have hadd : val + 1 + acc = val + (acc + 1) := by omega
          rwa [hadd] at hc)
      exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)

private def copyW1_cps (w z : List Bool) (t m : List Unit) (sim simAux : List (Option Bool))
    (v : UVar) {res : Bool} {B : ℕ}
    (hFail : ¬ w.length ≤ m.length → res = false)
    (hOk : w.length ≤ m.length → ∀ m' : List Unit, m'.length + w.length = m.length →
      ∀ v' : UVar,
      EvalsToInTime univTM.step
        ⟨some .copyW2, v',
          mkUStk [] z t m' [] [] [] sim (((bitEncode w).map some).reverse ++ simAux) []⟩
        (some (haltList univTM [res])) B) :
    EvalsToInTime univTM.step
      ⟨some .copyW1, v, mkUStk (bitEncode w) z t m [] [] [] sim simAux []⟩
      (some (haltList univTM [res]))
      (max
        (w.length + 1 + B)
        (4 * w.length + z.length + t.length + m.length + sim.length + simAux.length + 15)) := by
  induction w generalizing m simAux v with
  | nil =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hstep : univTM.step
        ⟨some .copyW1, (b0, b1, b2, sym, optSim),
          mkUStk [] z t m [] [] [] sim simAux []⟩ =
        some ⟨some .copyW2, (none, b1, b2, sym, optSim),
          mkUStk [] z t m [] [] [] sim simAux []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := hOk (Nat.zero_le _) m (by simp) (none, b1, b2, sym, optSim)
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by omega)
  | cons b ws ih =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    cases m with
    | nil =>
      have hr : res = false := hFail (by simp)
      subst hr
      have hstep : univTM.step
          ⟨some .copyW1, (b0, b1, b2, sym, optSim),
            mkUStk (true :: b :: false :: bitEncode ws) z t [] [] [] [] sim simAux []⟩ =
          some ⟨some .cleanF, (some true, some b, some false, none, optSim),
            mkUStk (bitEncode ws) z t [] [] [] [] sim simAux []⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hc := cleanF_evals (some true, some b, some false, none, optSim)
        (bitEncode ws) z t [] [] [] [] sim simAux []
      have hlen_ws : (bitEncode ws).length = 3 * ws.length := length_bitEncode_list ws
      exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by
        simp only [List.length_nil, List.length_cons] at hlen_ws ⊢; omega)
    | cons u m' =>
      have hstep : univTM.step
          ⟨some .copyW1, (b0, b1, b2, sym, optSim),
            mkUStk (true :: b :: false :: bitEncode ws) z t (u :: m') [] [] [] sim simAux []⟩ =
          some ⟨some .copyW1, (some true, some b, some false, some .ONE, optSim),
            mkUStk (bitEncode ws) z t m' [] [] [] sim
              (some false :: some b :: some true :: simAux) []⟩ :=
        ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
      have hih := ih m' (some false :: some b :: some true :: simAux)
        (some true, some b, some false, some .ONE, optSim)
        (fun hlt => hFail (by simp at hlt ⊢; omega))
        (fun hle m'' hm'' v' => by
          have hc := hOk (by simp at hle ⊢; omega) m'' (by simp at hm'' ⊢; omega) v'
          simpa [bitEncode_list_cons, List.append_assoc] using hc)
      exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)

private def copyX1_cps (z : List Bool) (t m : List Unit) (sim simAux : List (Option Bool))
    (v : UVar) {res : Bool} {B : ℕ}
    (hNone : undelimit z = none → res = false)
    (hSome : ∀ xEnc rest, undelimit z = some (xEnc, rest) →
      (delimit xEnc).length + rest.length = z.length → ∀ v' : UVar,
      EvalsToInTime univTM.step
        ⟨some .copyX2, v',
          mkUStk [] rest t m [] [] [] sim (((delimit xEnc).map some).reverse ++ simAux) []⟩
        (some (haltList univTM [res])) B) :
    EvalsToInTime univTM.step
      ⟨some .copyX1, v, mkUStk [] z t m [] [] [] sim simAux []⟩
      (some (haltList univTM [res]))
      (max
        (z.length + 1 + B)
        (3 * z.length + t.length + m.length + sim.length + simAux.length + 14)) := by
  match z with
  | [] =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hr : res = false := hNone rfl
    subst hr
    have hstep : univTM.step
        ⟨some .copyX1, (b0, b1, b2, sym, optSim),
          mkUStk [] [] t m [] [] [] sim simAux []⟩ =
        some ⟨some .cleanF, (none, b1, b2, sym, optSim),
          mkUStk [] [] t m [] [] [] sim simAux []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := cleanF_evals (none, b1, b2, sym, optSim) [] [] t m [] [] [] sim simAux []
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
  | false :: rest =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hstep : univTM.step
        ⟨some .copyX1, (b0, b1, b2, sym, optSim),
          mkUStk [] (false :: rest) t m [] [] [] sim simAux []⟩ =
        some ⟨some .copyX2, (some false, b1, b2, sym, optSim),
          mkUStk [] rest t m [] [] [] sim (some false :: simAux) []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := hSome [] rest rfl (by simp [delimit]; omega) (some false, b1, b2, sym, optSim)
    exact evalsToInTime_mono (evalsToInTime_step hstep hc)
      (by simp only [List.length_cons]; omega)
  | [true] =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hr : res = false := hNone rfl
    subst hr
    have hstep : univTM.step
        ⟨some .copyX1, (b0, b1, b2, sym, optSim),
          mkUStk [] [true] t m [] [] [] sim simAux []⟩ =
        some ⟨some .cleanF, (some true, none, b2, sym, optSim),
          mkUStk [] [] t m [] [] [] sim simAux []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := cleanF_evals (some true, none, b2, sym, optSim) [] [] t m [] [] [] sim simAux []
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
  | true :: b :: rest =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hstep : univTM.step
        ⟨some .copyX1, (b0, b1, b2, sym, optSim),
          mkUStk [] (true :: b :: rest) t m [] [] [] sim simAux []⟩ =
        some ⟨some .copyX1, (some true, some b, b2, sym, optSim),
          mkUStk [] rest t m [] [] [] sim (some b :: some true :: simAux) []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hih := copyX1_cps rest t m sim (some b :: some true :: simAux)
      (some true, some b, b2, sym, optSim) (res := res) (B := B)
      (fun hn => hNone (by simp [undelimit, hn]))
      (fun xEnc r4 hu hlen v' => by
        have hc := hSome (b :: xEnc) r4 (by simp [undelimit, hu])
          (by simp only [delimit, List.length_cons] at hlen ⊢; omega) v'
        simpa [delimit, List.append_assoc] using hc)
    exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)

private def parseProg1_cps (z : List Bool) (t m : List Unit) (progAux : List ProgSym)
    (sim : List (Option Bool)) (v : UVar) {res : Bool} {B : ℕ}
    (hNone : decodeProgBits z = none → res = false)
    (hSome : ∀ ps, decodeProgBits z = some ps → ∀ v' : UVar,
      EvalsToInTime univTM.step
        ⟨some .parseProg2, v', mkUStk [] [] t m [] [] (ps.reverse ++ progAux) sim [] []⟩
        (some (haltList univTM [res])) B) :
    EvalsToInTime univTM.step
      ⟨some .parseProg1, v, mkUStk [] z t m [] [] progAux sim [] []⟩
      (some (haltList univTM [res]))
      (max
        (z.length + 1 + B)
        (2 * z.length + t.length + m.length + progAux.length + sim.length + 14)) := by
  match z with
  | [] =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hstep : univTM.step
        ⟨some .parseProg1, (b0, b1, b2, sym, optSim),
          mkUStk [] [] t m [] [] progAux sim [] []⟩ =
        some ⟨some .parseProg2, (none, b1, b2, sym, optSim),
          mkUStk [] [] t m [] [] progAux sim [] []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := hSome [] rfl (none, b1, b2, sym, optSim)
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by omega)
  | [b0'] =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hr : res = false := hNone rfl
    subst hr
    have hstep : univTM.step
        ⟨some .parseProg1, (b0, b1, b2, sym, optSim),
          mkUStk [] [b0'] t m [] [] progAux sim [] []⟩ =
        some ⟨some .cleanF, (some b0', none, none, sym, optSim),
          mkUStk [] [] t m [] [] progAux sim [] []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := cleanF_evals (some b0', none, none, sym, optSim) [] [] t m [] [] progAux sim [] []
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
  | [b0', b1'] =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hr : res = false := hNone rfl
    subst hr
    have hstep : univTM.step
        ⟨some .parseProg1, (b0, b1, b2, sym, optSim),
          mkUStk [] [b0', b1'] t m [] [] progAux sim [] []⟩ =
        some ⟨some .cleanF, (some b0', some b1', none, sym, optSim),
          mkUStk [] [] t m [] [] progAux sim [] []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hc := cleanF_evals (some b0', some b1', none, sym, optSim)
      [] [] t m [] [] progAux sim [] []
    exact evalsToInTime_mono (evalsToInTime_step hstep hc) (by simp; try omega)
  | b0' :: b1' :: b2' :: rest =>
    rcases v with ⟨b0, b1, b2, sym, optSim⟩
    have hstep : univTM.step
        ⟨some .parseProg1, (b0, b1, b2, sym, optSim),
          mkUStk [] (b0' :: b1' :: b2' :: rest) t m [] [] progAux sim [] []⟩ =
        some ⟨some .parseProg1, (some b0', some b1', some b2', sym, optSim),
          mkUStk [] rest t m [] [] (bitsToProgSym b0' b1' b2' :: progAux) sim [] []⟩ :=
      ustep_eq rfl rfl (fun idx => by cases idx <;> rfl)
    have hih := parseProg1_cps rest t m (bitsToProgSym b0' b1' b2' :: progAux) sim
      (some b0', some b1', some b2', sym, optSim) (res := res) (B := B)
      (fun hn => hNone (by simp [decodeProgBits, hn]))
      (fun ps hdec v' => by
        have hc := hSome (bitsToProgSym b0' b1' b2' :: ps) (by simp [decodeProgBits, hdec]) v'
        simpa [List.reverse_cons, List.append_assoc] using hc)
    exact evalsToInTime_mono (evalsToInTime_step hstep hih) (by simp; omega)

/-- Quadratic time bound polynomial for `univTM`. -/
private noncomputable def univPoly : Polynomial ℕ :=
  Polynomial.C 20 * Polynomial.X ^ 2 + Polynomial.C 80 * Polynomial.X + Polynomial.C 160

private lemma univPoly_eval (n : ℕ) :
    univPoly.eval n = 20 * n ^ 2 + 80 * n + 160 := by
  simp [univPoly]

private lemma initList_univTM (l : List Bool) :
    Turing.initList univTM l =
      ⟨some .unpackZ1, uInit, mkUStk l [] [] [] [] [] [] [] [] []⟩ :=
  cfg_eq rfl rfl (fun idx => by cases idx <;> rfl)

private def univTM_evals (z w : List Bool) :
    EvalsToInTime univTM.step
      (Turing.initList univTM (bitEncode (z, w)))
      (some (haltList univTM [univVerifier (z, w)]))
      (univPoly.eval (bitEncode (z, w)).length) := by
  rw [initList_univTM, bitEncode_pair_def]
  set N := (bitEncode (z, w)).length with hN_def
  have hN : N = 6 * z.length + 3 * w.length + 1 := length_bitEncode_pair z w
  have hN_sq : 2 * N ≤ N ^ 2 + 1 := by nlinarith
  have hw_len : (bitEncode w).length = 3 * w.length := length_bitEncode_list w
  have hz_len : (bitEncode z).length = 3 * z.length := length_bitEncode_list z
  set res := univVerifier (z, w) with hres_def
  have hu1 := unpackZ1_evals (bitEncode z) (bitEncode w) [] uInit
  simp only [List.append_nil] at hu1
  rcases unpackZ2_rev_evals z.reverse [] (bitEncode w)
      (some false,
        (match (bitEncode z).reverse with | [] => uInit.2.1 | b :: _ => some b),
        uInit.2.2) with ⟨v2, hu2⟩
  simp only [List.reverse_reverse, List.append_nil] at hu2
  have hu12 := EvalsToInTime.trans univTM.step _ _ _ _ _ hu1 hu2
  -- Budget after parseT -> parseM -> ... -> simStart
  have hpt := parseT_cps z (bitEncode w) 0 v2 (res := res)
    (B := 20 * N ^ 2 + 60 * N + 140)
    (fun hn => by simp [hres_def, univVerifier, parseUnivInput, hn])
    (fun t r1 ht v3 => by
      have ht_len : t + 1 + r1.length = z.length := parseUnary_length ht
      have hpm := parseM_cps r1 (bitEncode w) (List.replicate t ()) 0 v3 (res := res)
        (B := 20 * N ^ 2 + 56 * N + 130)
        (fun hn => by simp [hres_def, univVerifier, parseUnivInput, ht, hn])
        (fun m r2 hm v4 => by
          have hm_len : m + 1 + r2.length = r1.length := parseUnary_length hm
          have hpns := parseNumStacks_cps r2 (bitEncode w)
            (List.replicate t ()) (List.replicate m ()) 0 v4 (res := res)
            (B := 20 * N ^ 2 + 52 * N + 120)
            (fun h => by
              rcases h with hn | ⟨r3, h0, _⟩
              · simp [hres_def, univVerifier, parseUnivInput, ht, hm, hn]
              · simp [hres_def, univVerifier, parseUnivInput, ht, hm, h0])
            (fun numStacks r3 hns hns_pos v5 => by
              have hns_len : numStacks + 1 + r3.length = r2.length := parseUnary_length hns
              have hns_ne : numStacks ≠ 0 := by omega
              have hcw1 := copyW1_cps w r3 (List.replicate t ()) (List.replicate m ())
                (List.replicate numStacks none) [] v5 (res := res)
                (B := 20 * N ^ 2 + 48 * N + 110)
                (fun hfail => by
                  simp only [List.length_replicate] at hfail
                  simp only [hres_def, univVerifier, parseUnivInput, ht, hm, hns, hns_ne,
                    ↓reduceIte, bind, Option.bind]
                  cases undelimit r3 with
                  | none => rfl
                  | some p =>
                    dsimp only
                    cases decodeProgBits p.2 with
                    | none => rfl
                    | some ps => simp only [hfail, ↓reduceIte])
                (fun hok m' hm' v6 => by
                  simp only [List.length_replicate] at hok hm'
                  simp only [List.append_nil]
                  have hcw2 := copyW2_evals v6 [] r3 (List.replicate t ()) m' [] [] []
                    (List.replicate numStacks none)
                    ((bitEncode w).map some).reverse []
                  simp only [List.reverse_reverse] at hcw2
                  have hcx1 := copyX1_cps r3 (List.replicate t ()) m'
                    ((bitEncode w).map some ++ List.replicate numStacks none) []
                    (v6.1, v6.2.1, v6.2.2.1, v6.2.2.2.1, none)
                    (res := res) (B := 20 * N ^ 2 + 42 * N + 95)
                    (fun hn => by
                      simp [hres_def, univVerifier, parseUnivInput, ht, hm, hns, hns_ne, hn])
                    (fun xEnc r4 hux hux_len v7 => by
                      have hcx2 := copyX2_evals v7 [] r4 (List.replicate t ()) m' [] [] []
                        ((bitEncode w).map some ++ List.replicate numStacks none)
                        ((delimit xEnc).map some).reverse []
                      simp only [List.reverse_reverse] at hcx2
                      simp only [List.append_nil]
                      have hsim_eq : (delimit xEnc).map some ++
                          ((bitEncode w).map some ++ List.replicate numStacks none) =
                          encodeStacks ((delimit xEnc ++ bitEncode w) ::
                            List.replicate (numStacks - 1) []) := by
                        rw [← List.append_assoc, ← List.map_append,
                          encodeStacks_init _ numStacks hns_pos]
                      rw [hsim_eq] at hcx2
                      have hpp1 := parseProg1_cps r4 (List.replicate t ()) m' []
                        (encodeStacks ((delimit xEnc ++ bitEncode w) ::
                          List.replicate (numStacks - 1) []))
                        (v7.1, v7.2.1, v7.2.2.1, v7.2.2.2.1, none)
                        (res := res) (B := 20 * N ^ 2 + 34 * N + 80)
                        (fun hn => by
                          simp [hres_def, univVerifier, parseUnivInput, ht, hm, hns, hns_ne,
                            hux, hn])
                        (fun ps hdec v8 => by
                          have hps_len : 3 * ps.length = r4.length := length_decodeProgBits hdec
                          have hpp2 := parseProg2_evals v8 [] [] (List.replicate t ()) m' [] []
                            ps.reverse
                            (encodeStacks ((delimit xEnc ++ bitEncode w) ::
                              List.replicate (numStacks - 1) [])) [] []
                          simp only [List.reverse_reverse, List.append_nil] at hpp2
                          simp only [List.append_nil]
                          have hsim := simStart_evals ps t 0 (Nat.zero_le _)
                            ((delimit xEnc ++ bitEncode w) :: List.replicate (numStacks - 1) [])
                            m' (v8.1, v8.2.1, v8.2.2.1, none, v8.2.2.2.2)
                          have hres_eq : execProgSymsAux ps t 0
                              ((delimit xEnc ++ bitEncode w) ::
                                List.replicate (numStacks - 1) []) = res := by
                            simp [hres_def, univVerifier, parseUnivInput, execProgSyms,
                              ht, hm, hns, hns_ne, hux, hdec, hok]
                          rw [hres_eq] at hsim
                          have htot := EvalsToInTime.trans univTM.step _ _ _ _ _ hpp2 hsim
                          have hsim_len :
                              (encodeStacks ((delimit xEnc ++ bitEncode w) ::
                                List.replicate (numStacks - 1) [])).length =
                              (delimit xEnc).length + 3 * w.length + numStacks := by
                            rw [length_encodeStacks_init _ numStacks hns_pos,
                              List.length_append, hw_len]
                          have hsim_le :
                              (encodeStacks ((delimit xEnc ++ bitEncode w) ::
                                List.replicate (numStacks - 1) [])).length ≤ N := by
                            rw [hsim_len]; omega
                          have hsb_le :
                              simBudget t ps.length
                                (encodeStacks ((delimit xEnc ++ bitEncode w) ::
                                  List.replicate (numStacks - 1) [])).length m'.length ≤
                              10 * N ^ 2 + 44 * N + 54 := by
                            simp only [simBudget]
                            have hprod :
                                (t + 1) * (6 * ps.length +
                                  2 * ((encodeStacks ((delimit xEnc ++ bitEncode w) ::
                                    List.replicate (numStacks - 1) [])).length + t) + 24) ≤
                                (N + 1) * (10 * N + 24) := by
                              apply Nat.mul_le_mul <;> omega
                            have hsq : (N + 1) * (10 * N + 24) = 10 * N ^ 2 + 34 * N + 24 := by
                              ring
                            omega
                          exact evalsToInTime_mono htot (by
                            simp only [List.length_reverse]
                            omega))
                      have htot := EvalsToInTime.trans univTM.step _ _ _ _ _ hcx2 hpp1
                      exact evalsToInTime_mono htot (by
                        simp only [List.length_nil, List.length_reverse, List.length_map,
                          List.length_replicate, length_encodeStacks_init _ numStacks hns_pos,
                          List.length_append, hw_len]
                        omega))
                  have htot := EvalsToInTime.trans univTM.step _ _ _ _ _ hcw2 hcx1
                  exact evalsToInTime_mono htot (by
                    simp only [List.length_nil, List.length_reverse, List.length_map,
                      List.length_append, List.length_replicate, hw_len]
                    omega))
              exact evalsToInTime_mono hcw1 (by
                simp only [List.length_nil, List.length_replicate]
                omega))
          exact evalsToInTime_mono hpns (by
            simp only [List.length_replicate, hw_len]
            omega))
      exact evalsToInTime_mono hpm (by
        simp only [List.length_replicate, hw_len]
        omega))
  have htot := EvalsToInTime.trans univTM.step _ _ _ _ _ hu12 hpt
  rw [univPoly_eval, ← bitEncode_pair_def, ← hN_def]
  exact evalsToInTime_mono htot (by
    simp only [List.length_reverse, hz_len, hw_len]
    omega)

end UnivTMEvals

/-- The universal bounded verifier `univVerifier` is computable in polynomial time. -/
theorem isPolyTime_univVerifier : IsPolyTime univVerifier := by
  refine ⟨{
    tm := univTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := univPoly
    outputsFun := fun ⟨z, w⟩ => ?_
  }⟩
  have hmap : ∀ l : List Bool, List.map (Equiv.refl Bool).symm l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => exact congrArg (b :: ·) ih
  have h := univTM_evals z w
  have hi : Turing.initList univTM (List.map (Equiv.refl Bool).symm (bitEncode (z, w))) =
      Turing.initList univTM (bitEncode (z, w)) := congrArg (Turing.initList univTM) (hmap _)
  have ho : haltList univTM (List.map (Equiv.refl Bool).symm (bitEncode (univVerifier (z, w)))) =
      haltList univTM [univVerifier (z, w)] := congrArg (haltList univTM) (hmap _)
  show EvalsToInTime univTM.step
    (Turing.initList univTM (List.map (Equiv.refl Bool).symm (bitEncode (z, w))))
    (some (haltList univTM (List.map (Equiv.refl Bool).symm (bitEncode (univVerifier (z, w))))))
    (univPoly.eval (bitEncode (z, w)).length)
  exact hi.symm ▸ ho.symm ▸ h

/-- The universal bounded halting language `univNP` belongs to `NP`. -/
theorem univNP_mem_NP : univNP ∈ NP := by
  refine ⟨Polynomial.X, univVerifier, isPolyTime_univVerifier, fun z => ?_⟩
  simp [univNP]

end UnivTM


end UnivPart

namespace RedPart

open ComplexityTheory Turing BitstringEncoding StateTransition

/-- The universal reduction function mapping an instance `x` to a padded encoding of
`(p_t(|x|), p_m(|x|), numStacks, bitEncode x, progBits)`. -/
def redFn (numStacks : ℕ) (progBits : List Bool) (p_m p_t : Polynomial ℕ) (x : List Bool) :
    List Bool :=
  List.replicate (p_t.eval x.length) true ++ [false] ++
  List.replicate (p_m.eval x.length) true ++ [false] ++
  List.replicate numStacks true ++ [false] ++
  BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++
  progBits

section Helpers

private theorem polynomial_eval_mono {p : Polynomial ℕ} {m n : ℕ} (h : m ≤ n) :
    p.eval m ≤ p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h k)

private theorem cfg_eq {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {l₁ l₂ : Option Λ} {v₁ v₂ : σ} {S₁ S₂ : ∀ k, List (Γ k)}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hS : ∀ k, S₁ k = S₂ k) :
    TM2.Cfg.mk l₁ v₁ S₁ = TM2.Cfg.mk l₂ v₂ S₂ := by
  subst hl; subst hv; exact congrArg _ (funext hS)

private theorem flip_bind_iter_succ {α : Type*} (f : α → Option α) (n : ℕ) (a : α) :
    (flip bind f)^[n + 1] (some a) = (flip bind f)^[n] (f a) :=
  Function.iterate_succ_apply (flip bind f) n (some a)

private def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) :
    EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) :=
  ⟨⟨hrest.steps + 1, by
      rw [flip_bind_iter_succ, hstep]
      exact hrest.evals_in_steps⟩,
    Nat.add_le_add_right hrest.steps_le_m 1⟩

private def evalsToInTime_one {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    (hstep : f a = b) : EvalsToInTime f a b 1 :=
  ⟨⟨1, by simpa [flip] using hstep⟩, le_rfl⟩

private def pushListStmt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], cont => cont
  | y :: ys, cont => pushListStmt k ys (.push k (fun _ => y) cont)

private theorem stepAux_pushListStmt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (ys : List (Γ k)) (cont : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushListStmt k ys cont) v S =
      TM2.stepAux cont v (Function.update S k (ys ++ S k)) := by
  induction ys generalizing cont S with
  | nil => simp [pushListStmt]
  | cons y ys ih =>
    simp only [pushListStmt]
    rw [ih]
    simp only [TM2.stepAux, Function.update_self, Function.update_idem, List.cons_append]

private theorem bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private theorem bitEncode_list_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private theorem bitEncode_list_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b l₁ ih =>
    simp only [List.cons_append, bitEncode_list_cons, ih]

private def delimitPrefix : List Bool → List Bool
  | [] => []
  | b :: l => true :: b :: delimitPrefix l

private theorem delimitPrefix_append (l₁ l₂ : List Bool) :
    delimitPrefix (l₁ ++ l₂) = delimitPrefix l₁ ++ delimitPrefix l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b l₁ ih =>
    simp only [List.cons_append, delimitPrefix, ih]

private theorem delimit_eq_delimitPrefix_append (l : List Bool) :
    delimit l = delimitPrefix l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [delimit, delimitPrefix, List.cons_append, ih]

end Helpers

section Horner

/-- Top-down list of the first `k` coefficients of `p`: `[p.coeff (k-1), ..., p.coeff 0]`. -/
private def polyCoeffsAux (p : Polynomial ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => p.coeff k :: polyCoeffsAux p k

private theorem length_polyCoeffsAux (p : Polynomial ℕ) (k : ℕ) :
    (polyCoeffsAux p k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [polyCoeffsAux, ih]

/-- Horner evaluation of a top-down coefficient list starting from accumulator `acc`. -/
private def hornerEval : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | c :: cs, n, acc => hornerEval cs n (acc * n + c)

private theorem hornerEval_polyCoeffsAux (p : Polynomial ℕ) (k n acc : ℕ) :
    hornerEval (polyCoeffsAux p k) n acc =
      acc * n ^ k + ∑ i ∈ Finset.range k, p.coeff i * n ^ i := by
  induction k generalizing acc with
  | zero => simp [polyCoeffsAux, hornerEval]
  | succ k ih =>
    simp only [polyCoeffsAux, hornerEval]
    rw [ih (acc * n + p.coeff k), Finset.sum_range_succ]
    ring

private theorem hornerEval_polyCoeffsAux_eq_eval (p : Polynomial ℕ) (d n : ℕ)
    (hd : p.natDegree < d) :
    hornerEval (polyCoeffsAux p d) n 0 = p.eval n := by
  rw [hornerEval_polyCoeffsAux, Nat.zero_mul, Nat.zero_add,
    Polynomial.eval_eq_sum_range' hd]

private theorem hornerEval_mono_acc (cs : List ℕ) (n : ℕ) {a₁ a₂ : ℕ} (h : a₁ ≤ a₂) :
    hornerEval cs n a₁ ≤ hornerEval cs n a₂ := by
  induction cs generalizing a₁ a₂ with
  | nil => exact h
  | cons c cs ih =>
    exact ih (Nat.add_le_add_right (Nat.mul_le_mul_right n h) c)

private theorem le_hornerEval_succ (cs : List ℕ) (n acc : ℕ) :
    acc ≤ hornerEval cs (n + 1) acc := by
  induction cs generalizing acc with
  | nil => exact le_rfl
  | cons c cs ih =>
    have h1 : acc ≤ acc * (n + 1) + c := by
      calc acc = acc * 1 := (Nat.mul_one acc).symm
        _ ≤ acc * (n + 1) := Nat.mul_le_mul_left acc (Nat.succ_pos n)
        _ ≤ acc * (n + 1) + c := Nat.le_add_right _ _
    exact le_trans h1 (ih (acc * (n + 1) + c))

/-- Exact TM2 step count of the unary Horner loop over coefficient list `cs`. -/
private def hornerSteps : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | c :: cs, n, acc => (acc * (3 * n + 3) + 2) + hornerSteps cs n (acc * n + c)

private theorem hornerSteps_le (cs : List ℕ) (n acc : ℕ) :
    hornerSteps cs n acc ≤ cs.length * (hornerEval cs (n + 1) acc * (3 * n + 3) + 2) := by
  induction cs generalizing acc with
  | nil => simp [hornerSteps]
  | cons c cs ih =>
    simp only [hornerSteps, List.length_cons, hornerEval]
    have hacc : acc ≤ hornerEval cs (n + 1) (acc * (n + 1) + c) :=
      le_hornerEval_succ (c :: cs) n acc
    have h1 : acc * (3 * n + 3) + 2 ≤
        hornerEval cs (n + 1) (acc * (n + 1) + c) * (3 * n + 3) + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hacc) 2
    have hacc' : acc * n + c ≤ acc * (n + 1) + c :=
      Nat.add_le_add_right (Nat.mul_le_mul_left acc (Nat.le_succ n)) c
    have h2 : hornerSteps cs n (acc * n + c) ≤
        cs.length * (hornerEval cs (n + 1) (acc * (n + 1) + c) * (3 * n + 3) + 2) := by
      refine le_trans (ih (acc * n + c)) ?_
      exact Nat.mul_le_mul_left cs.length
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hornerEval_mono_acc cs (n + 1) hacc')) 2)
    have hsum := Nat.add_le_add h1 h2
    calc acc * (3 * n + 3) + 2 + hornerSteps cs n (acc * n + c)
        ≤ (hornerEval cs (n + 1) (acc * (n + 1) + c) * (3 * n + 3) + 2) +
          cs.length * (hornerEval cs (n + 1) (acc * (n + 1) + c) * (3 * n + 3) + 2) := hsum
      _ = (cs.length + 1) * (hornerEval cs (n + 1) (acc * (n + 1) + c) * (3 * n + 3) + 2) := by
          ring

end Horner

section Machine

/-- Stack alphabets for the 6-stack reduction machine:
- `0`: `S_io : List Bool` (input/output stack)
- `1`: `S_x : List Bool` (reversed `bitEncode x`)
- `2`: `S_n : List Unit` (unary `x.length`)
- `3`: `S_nbak : List Unit` (backup of `S_n` during multiplication)
- `4`: `S_acc : List Unit` (Horner accumulator)
- `5`: `S_tmp : List Unit` (multiplication product accumulator) -/
private abbrev RedΓ : Fin 6 → Type
  | ⟨0, _⟩ => Bool
  | ⟨1, _⟩ => Bool
  | ⟨2, _⟩ => Unit
  | ⟨3, _⟩ => Unit
  | ⟨4, _⟩ => Unit
  | ⟨5, _⟩ => Unit

private def mkStk (io x : List Bool) (n nbak acc tmp : List Unit) : ∀ k : Fin 6, List (RedΓ k)
  | ⟨0, _⟩ => io
  | ⟨1, _⟩ => x
  | ⟨2, _⟩ => n
  | ⟨3, _⟩ => nbak
  | ⟨4, _⟩ => acc
  | ⟨5, _⟩ => tmp

private theorem update_mkStk_0 (io x n nbak acc tmp io') :
    Function.update (mkStk io x n nbak acc tmp) 0 io' = mkStk io' x n nbak acc tmp := by
  funext k; fin_cases k <;> rfl

private theorem update_mkStk_1 (io x n nbak acc tmp x') :
    Function.update (mkStk io x n nbak acc tmp) 1 x' = mkStk io x' n nbak acc tmp := by
  funext k; fin_cases k <;> rfl

private theorem update_mkStk_2 (io x n nbak acc tmp n') :
    Function.update (mkStk io x n nbak acc tmp) 2 n' = mkStk io x n' nbak acc tmp := by
  funext k; fin_cases k <;> rfl

private theorem update_mkStk_3 (io x n nbak acc tmp nbak') :
    Function.update (mkStk io x n nbak acc tmp) 3 nbak' = mkStk io x n nbak' acc tmp := by
  funext k; fin_cases k <;> rfl

private theorem update_mkStk_4 (io x n nbak acc tmp acc') :
    Function.update (mkStk io x n nbak acc tmp) 4 acc' = mkStk io x n nbak acc' tmp := by
  funext k; fin_cases k <;> rfl

private theorem update_mkStk_5 (io x n nbak acc tmp tmp') :
    Function.update (mkStk io x n nbak acc tmp) 5 tmp' = mkStk io x n nbak acc tmp' := by
  funext k; fin_cases k <;> rfl

/-- Control labels of the reduction TM2, parameterized by `d = max deg(p_m) deg(p_t) + 1`. -/
private inductive RedΛ (d : ℕ) : Type
  | unpack
  | emitX
  | mulOuter (which : Bool) (k : Fin d)
  | mulInner (which : Bool) (k : Fin d)
  | mulRestore (which : Bool) (k : Fin d)
  | mulMove (which : Bool) (k : Fin d)
  | drainAcc (which : Bool)
  | cleanup
  deriving DecidableEq

private def redΛEquiv (d : ℕ) : RedΛ d ≃ Fin 3 ⊕ Bool ⊕ (Fin 4 × Bool × Fin d) where
  toFun
    | .unpack => .inl 0
    | .emitX => .inl 1
    | .cleanup => .inl 2
    | .drainAcc w => .inr (.inl w)
    | .mulOuter w k => .inr (.inr (0, w, k))
    | .mulInner w k => .inr (.inr (1, w, k))
    | .mulRestore w k => .inr (.inr (2, w, k))
    | .mulMove w k => .inr (.inr (3, w, k))
  invFun
    | .inl ⟨0, _⟩ => .unpack
    | .inl ⟨1, _⟩ => .emitX
    | .inl ⟨2, _⟩ => .cleanup
    | .inr (.inl w) => .drainAcc w
    | .inr (.inr (⟨0, _⟩, w, k)) => .mulOuter w k
    | .inr (.inr (⟨1, _⟩, w, k)) => .mulInner w k
    | .inr (.inr (⟨2, _⟩, w, k)) => .mulRestore w k
    | .inr (.inr (⟨3, _⟩, w, k)) => .mulMove w k
  left_inv a := by cases a <;> rfl
  right_inv b := by
    rcases b with i | w | ⟨j, w, k⟩
    · fin_cases i <;> rfl
    · rfl
    · fin_cases j <;> rfl

private instance (d : ℕ) : Fintype (RedΛ d) :=
  Fintype.ofEquiv _ (redΛEquiv d).symm

private def pOf (p_m p_t : Polynomial ℕ) (which : Bool) : Polynomial ℕ :=
  if which then p_t else p_m

private def nextHorner (d : ℕ) (which : Bool) (k : Fin d) : RedΛ d :=
  if h : 0 < k.val then
    .mulOuter which ⟨k.val - 1, by omega⟩
  else
    .drainAcc which

private def redDeg (p_m p_t : Polynomial ℕ) : ℕ :=
  max p_m.natDegree p_t.natDegree + 1

private def redTM (numStacks : ℕ) (progBits : List Bool) (p_m p_t : Polynomial ℕ) : FinTM2 :=
  let d := redDeg p_m p_t
  let hd : 0 < d := Nat.succ_pos _
  let topIdx : Fin d := ⟨d - 1, by omega⟩
  { K := Fin 6
    k₀ := 0
    k₁ := 0
    Γ := RedΓ
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    Λ := RedΛ d
    main := .unpack
    σ := Option Bool
    initialState := none
    m := fun
      | .unpack =>
        .pop 0 (fun _ o => o)
          (.branch Option.isSome
            (.pop 0 (fun _ o => o)
              (.pop 0 (fun v _ => v)
                (.push 1 (fun _ => true)
                  (.push 1 (fun v => v.getD false)
                    (.push 1 (fun _ => false)
                      (.push 2 (fun _ => ())
                        (.goto (fun _ => .unpack))))))))
            (pushListStmt 0 (bitEncode ([false] ++ progBits))
              (.goto (fun _ => .emitX))))
      | .emitX =>
        .pop 1 (fun _ o => o)
          (.branch Option.isSome
            (.push 0 (fun _ => false)
              (.push 0 (fun v => v.getD false)
                (.push 0 (fun _ => true)
                  (.push 0 (fun _ => false)
                    (.push 0 (fun _ => true)
                      (.push 0 (fun _ => true)
                        (.goto (fun _ => .emitX))))))))
            (pushListStmt 0 (bitEncode ([false] ++ List.replicate numStacks true ++ [false]))
              (.goto (fun _ => .mulOuter false topIdx))))
      | .mulOuter which k =>
        .pop 4 (fun _ o => o.map (fun _ => true))
          (.branch Option.isSome
            (.goto (fun _ => .mulInner which k))
            (.goto (fun _ => .mulMove which k)))
      | .mulInner which k =>
        .pop 2 (fun _ o => o.map (fun _ => true))
          (.branch Option.isSome
            (.push 3 (fun _ => ())
              (.push 5 (fun _ => ())
                (.goto (fun _ => .mulInner which k))))
            (.goto (fun _ => .mulRestore which k)))
      | .mulRestore which k =>
        .pop 3 (fun _ o => o.map (fun _ => true))
          (.branch Option.isSome
            (.push 2 (fun _ => ())
              (.goto (fun _ => .mulRestore which k)))
            (.goto (fun _ => .mulOuter which k)))
      | .mulMove which k =>
        .pop 5 (fun _ o => o.map (fun _ => true))
          (.branch Option.isSome
            (.push 4 (fun _ => ())
              (.goto (fun _ => .mulMove which k)))
            (pushListStmt 4 (List.replicate ((pOf p_m p_t which).coeff k.val) ())
              (.goto (fun _ => nextHorner d which k))))
      | .drainAcc which =>
        .pop 4 (fun _ o => o.map (fun _ => true))
          (.branch Option.isSome
            (pushListStmt 0 [true, true, false]
              (.goto (fun _ => .drainAcc which)))
            (if which then
              .goto (fun _ => .cleanup)
            else
              pushListStmt 0 [true, false, false]
                (.goto (fun _ => .mulOuter true topIdx))))
      | .cleanup =>
        .pop 2 (fun _ o => o.map (fun _ => true))
          (.branch Option.isSome
            (.goto (fun _ => .cleanup))
            (.load (fun _ => none) .halt)) }

section EvalLemmas

variable (numStacks : ℕ) (progBits : List Bool) (p_m p_t : Polynomial ℕ)

private theorem redTM_step (l : RedΛ (redDeg p_m p_t)) (v : Option Bool)
    (S : ∀ k, List (RedΓ k)) :
    (redTM numStacks progBits p_m p_t).step ⟨some l, v, S⟩ =
      some (@TM2.stepAux (Fin 6) RedΓ (RedΛ (redDeg p_m p_t)) (Option Bool) _
        ((redTM numStacks progBits p_m p_t).m l) v S) := rfl

private def eval_unpack (x sx : List Bool) (sn : List Unit) (v : Option Bool) :
    EvalsToInTime (redTM numStacks progBits p_m p_t).step
      ⟨some .unpack, v, mkStk (bitEncode x) sx sn [] [] []⟩
      (some ⟨some .emitX, none,
        mkStk (bitEncode ([false] ++ progBits))
          ((bitEncode x).reverse ++ sx)
          (List.replicate x.length () ++ sn) [] [] []⟩)
      (x.length + 1) := by
  induction x generalizing sx sn v with
  | nil =>
    refine evalsToInTime_one ?_
    rw [redTM_step]
    simp only [redTM, TM2.stepAux, bitEncode_list_nil, mkStk,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkStk_0]
    rw [stepAux_pushListStmt]
    simp only [TM2.stepAux, update_mkStk_0, mkStk, List.append_nil, List.reverse_nil,
      List.nil_append, List.length_nil, List.replicate_zero]
    rfl
  | cons b x ih =>
    have hstep : (redTM numStacks progBits p_m p_t).step
        ⟨some .unpack, v, mkStk (bitEncode (b :: x)) sx sn [] [] []⟩ =
        some ⟨some .unpack, some b,
          mkStk (bitEncode x) (false :: b :: true :: sx) (() :: sn) [] [] []⟩ := by
      rw [redTM_step]
      simp only [redTM, TM2.stepAux, bitEncode_list_cons, mkStk,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_mkStk_0, update_mkStk_1, update_mkStk_2]
      rfl
    have hrest := ih (false :: b :: true :: sx) (() :: sn) (some b)
    have hrev : (bitEncode x).reverse ++ (false :: b :: true :: sx) =
        (bitEncode (b :: x)).reverse ++ sx := by
      simp [bitEncode_list_cons, List.reverse_cons, List.append_assoc]
    have hrep : List.replicate x.length () ++ (() :: sn) =
        List.replicate (b :: x).length () ++ sn := by
      rw [List.length_cons, List.replicate_succ', List.append_assoc]
      rfl
    rw [hrev, hrep] at hrest
    exact evalsToInTime_step hstep hrest

private def eval_emitX (xs io : List Bool) (sn : List Unit) (v : Option Bool) :
    EvalsToInTime (redTM numStacks progBits p_m p_t).step
      ⟨some .emitX, v, mkStk io xs sn [] [] []⟩
      (some ⟨some (.mulOuter false ⟨redDeg p_m p_t - 1, by dsimp [redDeg]; omega⟩), none,
        mkStk (bitEncode ([false] ++ List.replicate numStacks true ++ [false]) ++
          bitEncode (delimitPrefix xs.reverse) ++ io)
          [] sn [] [] []⟩)
      (xs.length + 1) := by
  induction xs generalizing io v with
  | nil =>
    refine evalsToInTime_one ?_
    rw [redTM_step]
    simp only [redTM, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, update_mkStk_1]
    rw [stepAux_pushListStmt]
    simp only [TM2.stepAux, update_mkStk_0, mkStk, List.reverse_nil, delimitPrefix,
      bitEncode_list_nil, List.append_nil]
    rfl
  | cons b xs ih =>
    have hstep : (redTM numStacks progBits p_m p_t).step
        ⟨some .emitX, v, mkStk io (b :: xs) sn [] [] []⟩ =
        some ⟨some .emitX, some b,
          mkStk (bitEncode [true, b] ++ io) xs sn [] [] []⟩ := by
      rw [redTM_step]
      simp only [redTM, TM2.stepAux, mkStk, List.head?_cons,
        List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
        update_mkStk_0, update_mkStk_1, bitEncode_list_cons, bitEncode_list_nil,
        List.cons_append, List.nil_append]
      rfl
    have hrest := ih (bitEncode [true, b] ++ io) (some b)
    have heq : bitEncode ([false] ++ List.replicate numStacks true ++ [false]) ++
        bitEncode (delimitPrefix xs.reverse) ++ (bitEncode [true, b] ++ io) =
        bitEncode ([false] ++ List.replicate numStacks true ++ [false]) ++
        bitEncode (delimitPrefix (b :: xs).reverse) ++ io := by
      rw [List.reverse_cons, delimitPrefix_append]
      simp only [delimitPrefix, bitEncode_list_append, List.append_assoc]
    rw [heq] at hrest
    exact evalsToInTime_step hstep hrest

private def eval_mulInner (which : Bool) (k : Fin (redDeg p_m p_t)) (io : List Bool) (a b c : ℕ)
    (acc : List Unit) (v : Option Bool) :
    EvalsToInTime (redTM numStacks progBits p_m p_t).step
      ⟨some (.mulInner which k), v,
        mkStk io [] (List.replicate a ()) (List.replicate b ()) acc (List.replicate c ())⟩
      (some ⟨some (.mulRestore which k), none,
        mkStk io [] [] (List.replicate (a + b) ()) acc (List.replicate (a + c) ())⟩)
      (a + 1) := by
  induction a generalizing b c v with
  | zero =>
    refine evalsToInTime_one ?_
    rw [redTM_step]
    simp only [redTM, TM2.stepAux, mkStk, List.replicate_zero,
      List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, Bool.cond_false,
      update_mkStk_2, Nat.zero_add]
    rfl
  | succ a ih =>
    have hstep : (redTM numStacks progBits p_m p_t).step
        ⟨some (.mulInner which k), v,
          mkStk io [] (List.replicate (a + 1) ()) (List.replicate b ()) acc
            (List.replicate c ())⟩ =
        some ⟨some (.mulInner which k), some true,
          mkStk io [] (List.replicate a ()) (List.replicate (b + 1) ()) acc
            (List.replicate (c + 1) ())⟩ := by
      rw [redTM_step]
      simp only [redTM, TM2.stepAux, mkStk, List.replicate_succ,
        List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, Bool.cond_true,
        update_mkStk_2, update_mkStk_3, update_mkStk_5]
      rfl
    have hrest := ih (b + 1) (c + 1) (some true)
    have hb : a + (b + 1) = a + 1 + b := by omega
    have hc : a + (c + 1) = a + 1 + c := by omega
    rw [hb, hc] at hrest
    exact evalsToInTime_step hstep hrest

private def eval_mulRestore (which : Bool) (k : Fin (redDeg p_m p_t)) (io : List Bool) (a b : ℕ)
    (acc tmp : List Unit) (v : Option Bool) :
    EvalsToInTime (redTM numStacks progBits p_m p_t).step
      ⟨some (.mulRestore which k), v,
        mkStk io [] (List.replicate a ()) (List.replicate b ()) acc tmp⟩
      (some ⟨some (.mulOuter which k), none,
        mkStk io [] (List.replicate (b + a) ()) [] acc tmp⟩)
      (b + 1) := by
  induction b generalizing a v with
  | zero =>
    refine evalsToInTime_one ?_
    rw [redTM_step]
    simp only [redTM, TM2.stepAux, mkStk, List.replicate_zero,
      List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, Bool.cond_false,
      update_mkStk_3, Nat.zero_add]
    rfl
  | succ b ih =>
    have hstep : (redTM numStacks progBits p_m p_t).step
        ⟨some (.mulRestore which k), v,
          mkStk io [] (List.replicate a ()) (List.replicate (b + 1) ()) acc tmp⟩ =
        some ⟨some (.mulRestore which k), some true,
          mkStk io [] (List.replicate (a + 1) ()) (List.replicate b ()) acc tmp⟩ := by
      rw [redTM_step]
      simp only [redTM, TM2.stepAux, mkStk, List.replicate_succ,
        List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, Bool.cond_true,
        update_mkStk_2, update_mkStk_3]
      rfl
    have hrest := ih (a + 1) (some true)
    have ha : b + (a + 1) = b + 1 + a := by omega
    rw [ha] at hrest
    exact evalsToInTime_step hstep hrest

private def eval_mulOuter (which : Bool) (k : Fin (redDeg p_m p_t)) (io : List Bool) (n a t : ℕ)
    (v : Option Bool) :
    EvalsToInTime (redTM numStacks progBits p_m p_t).step
      ⟨some (.mulOuter which k), v,
        mkStk io [] (List.replicate n ()) [] (List.replicate a ()) (List.replicate t ())⟩
      (some ⟨some (.mulMove which k), none,
        mkStk io [] (List.replicate n ()) [] [] (List.replicate (a * n + t) ())⟩)
      (a * (2 * n + 3) + 1) := by
  induction a generalizing t v with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    refine evalsToInTime_one ?_
    rw [redTM_step]
    simp only [redTM, TM2.stepAux, mkStk, List.replicate_zero,
      List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, Bool.cond_false,
      update_mkStk_4]
    rfl
  | succ a ih =>
    have hstep : (redTM numStacks progBits p_m p_t).step
        ⟨some (.mulOuter which k), v,
          mkStk io [] (List.replicate n ()) [] (List.replicate (a + 1) ())
            (List.replicate t ())⟩ =
        some ⟨some (.mulInner which k), some true,
          mkStk io [] (List.replicate n ()) [] (List.replicate a ())
            (List.replicate t ())⟩ := by
      rw [redTM_step]
      simp only [redTM, TM2.stepAux, mkStk, List.replicate_succ,
        List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, Bool.cond_true,
        update_mkStk_4]
      rfl
    have h1 := eval_mulInner numStacks progBits p_m p_t which k io n 0 t
      (List.replicate a ()) (some true)
    simp only [List.replicate_zero, Nat.add_zero] at h1
    have h2 := eval_mulRestore numStacks progBits p_m p_t which k io 0 n
      (List.replicate a ()) (List.replicate (n + t) ()) none
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := ih (n + t) none
    have ht : a * n + (n + t) = (a + 1) * n + t := by
      rw [Nat.add_one_mul]; omega
    rw [ht] at h3
    have h12 := EvalsToInTime.trans (redTM numStacks progBits p_m p_t).step _ _ _ _ _ h1 h2
    have h123 := EvalsToInTime.trans (redTM numStacks progBits p_m p_t).step _ _ _ _ _ h12 h3
    have hall := evalsToInTime_step hstep h123
    exact evalsToInTime_mono hall (by
      ring_nf
      omega)

private def eval_mulMove (which : Bool) (k : Fin (redDeg p_m p_t)) (io : List Bool)
    (sn : List Unit) (a t : ℕ) (v : Option Bool) :
    EvalsToInTime (redTM numStacks progBits p_m p_t).step
      ⟨some (.mulMove which k), v,
        mkStk io [] sn [] (List.replicate a ()) (List.replicate t ())⟩
      (some ⟨some (nextHorner (redDeg p_m p_t) which k), none,
        mkStk io [] sn []
          (List.replicate (t + a + (pOf p_m p_t which).coeff k.val) ()) []⟩)
      (t + 1) := by
  induction t generalizing a v with
  | zero =>
    refine evalsToInTime_one ?_
    rw [redTM_step]
    simp only [redTM, TM2.stepAux, mkStk, List.replicate_zero,
      List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, Bool.cond_false,
      update_mkStk_5]
    rw [stepAux_pushListStmt]
    simp only [TM2.stepAux, update_mkStk_4, mkStk, ← List.replicate_add, Nat.add_comm]
    rfl
  | succ t ih =>
    have hstep : (redTM numStacks progBits p_m p_t).step
        ⟨some (.mulMove which k), v,
          mkStk io [] sn [] (List.replicate a ()) (List.replicate (t + 1) ())⟩ =
        some ⟨some (.mulMove which k), some true,
          mkStk io [] sn [] (List.replicate (a + 1) ()) (List.replicate t ())⟩ := by
      rw [redTM_step]
      simp only [redTM, TM2.stepAux, mkStk, List.replicate_succ,
        List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, Bool.cond_true,
        update_mkStk_4, update_mkStk_5]
      rfl
    have hrest := ih (a + 1) (some true)
    have ha : t + (a + 1) + (pOf p_m p_t which).coeff k.val =
        t + 1 + a + (pOf p_m p_t which).coeff k.val := by omega
    rw [ha] at hrest
    exact evalsToInTime_step hstep hrest

private def eval_hornerStage (which : Bool) (k : Fin (redDeg p_m p_t)) (io : List Bool)
    (n acc : ℕ) (v : Option Bool) :
    EvalsToInTime (redTM numStacks progBits p_m p_t).step
      ⟨some (.mulOuter which k), v,
        mkStk io [] (List.replicate n ()) [] (List.replicate acc ()) []⟩
      (some ⟨some (nextHorner (redDeg p_m p_t) which k), none,
        mkStk io [] (List.replicate n ()) []
          (List.replicate (acc * n + (pOf p_m p_t which).coeff k.val) ()) []⟩)
      (acc * (3 * n + 3) + 2) := by
  have h1 := eval_mulOuter numStacks progBits p_m p_t which k io n acc 0 v
  simp only [List.replicate_zero, Nat.add_zero] at h1
  have h2 := eval_mulMove numStacks progBits p_m p_t which k io
    (List.replicate n ()) 0 (acc * n) none
  simp only [List.replicate_zero, Nat.add_zero] at h2
  have h12 := EvalsToInTime.trans (redTM numStacks progBits p_m p_t).step _ _ _ _ _ h1 h2
  exact evalsToInTime_mono h12 (by
    ring_nf
    omega)

private def eval_hornerLoop (which : Bool) (io : List Bool) (n : ℕ) :
    ∀ (k : ℕ) (hk : k < redDeg p_m p_t) (acc : ℕ) (v : Option Bool),
    EvalsToInTime (redTM numStacks progBits p_m p_t).step
      ⟨some (.mulOuter which ⟨k, hk⟩), v,
        mkStk io [] (List.replicate n ()) [] (List.replicate acc ()) []⟩
      (some ⟨some (.drainAcc which), none,
        mkStk io [] (List.replicate n ()) []
          (List.replicate (hornerEval (polyCoeffsAux (pOf p_m p_t which) (k + 1)) n acc) ())
          []⟩)
      (hornerSteps (polyCoeffsAux (pOf p_m p_t which) (k + 1)) n acc)
  | 0, hk, acc, v => by
    have h1 := eval_hornerStage numStacks progBits p_m p_t which ⟨0, hk⟩ io n acc v
    have hnext : nextHorner (redDeg p_m p_t) which ⟨0, hk⟩ = .drainAcc which := by
      simp [nextHorner]
    rw [hnext] at h1
    simpa [polyCoeffsAux, hornerEval, hornerSteps] using h1
  | k + 1, hk, acc, v => by
    have h1 := eval_hornerStage numStacks progBits p_m p_t which ⟨k + 1, hk⟩ io n acc v
    have hnext : nextHorner (redDeg p_m p_t) which ⟨k + 1, hk⟩ = .mulOuter which ⟨k, by omega⟩ := by
      simp [nextHorner]
    rw [hnext] at h1
    have h2 := eval_hornerLoop which io n k (by omega)
      (acc * n + (pOf p_m p_t which).coeff (k + 1)) none
    have h12 := EvalsToInTime.trans (redTM numStacks progBits p_m p_t).step _ _ _ _ _ h1 h2
    exact evalsToInTime_mono h12 (by
      simp only [polyCoeffsAux, hornerSteps]
      omega)

private def eval_drainAcc_false (io : List Bool) (sn : List Unit) (m : ℕ) (v : Option Bool) :
    EvalsToInTime (redTM numStacks progBits p_m p_t).step
      ⟨some (.drainAcc false), v, mkStk io [] sn [] (List.replicate m ()) []⟩
      (some ⟨some (.mulOuter true ⟨redDeg p_m p_t - 1, by dsimp [redDeg]; omega⟩), none,
        mkStk (bitEncode [false] ++ bitEncode (List.replicate m true) ++ io) [] sn [] [] []⟩)
      (m + 1) := by
  induction m generalizing io v with
  | zero =>
    refine evalsToInTime_one ?_
    rw [redTM_step]
    simp only [redTM, TM2.stepAux, mkStk, List.replicate_zero,
      List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, Bool.cond_false,
      Bool.false_eq_true, ↓reduceIte, update_mkStk_4]
    rw [stepAux_pushListStmt]
    simp only [TM2.stepAux, update_mkStk_0, mkStk, bitEncode_list_cons, bitEncode_list_nil,
      List.append_nil, List.cons_append, List.nil_append]
    rfl
  | succ m ih =>
    have hstep : (redTM numStacks progBits p_m p_t).step
        ⟨some (.drainAcc false), v, mkStk io [] sn [] (List.replicate (m + 1) ()) []⟩ =
        some ⟨some (.drainAcc false), some true,
          mkStk (bitEncode [true] ++ io) [] sn [] (List.replicate m ()) []⟩ := by
      rw [redTM_step]
      simp only [redTM, TM2.stepAux, mkStk, List.replicate_succ,
        List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, Bool.cond_true,
        update_mkStk_4]
      rw [stepAux_pushListStmt]
      simp only [TM2.stepAux, update_mkStk_0, mkStk, bitEncode_list_cons, bitEncode_list_nil,
        List.cons_append, List.nil_append]
      rfl
    have hrest := ih (bitEncode [true] ++ io) (some true)
    have hio : bitEncode [false] ++ bitEncode (List.replicate m true) ++ (bitEncode [true] ++ io) =
        bitEncode [false] ++ bitEncode (List.replicate (m + 1) true) ++ io := by
      rw [List.replicate_succ', bitEncode_list_append]
      simp only [List.append_assoc]
    rw [hio] at hrest
    exact evalsToInTime_step hstep hrest

private def eval_drainAcc_true (io : List Bool) (sn : List Unit) (m : ℕ) (v : Option Bool) :
    EvalsToInTime (redTM numStacks progBits p_m p_t).step
      ⟨some (.drainAcc true), v, mkStk io [] sn [] (List.replicate m ()) []⟩
      (some ⟨some .cleanup, none,
        mkStk (bitEncode (List.replicate m true) ++ io) [] sn [] [] []⟩)
      (m + 1) := by
  induction m generalizing io v with
  | zero =>
    refine evalsToInTime_one ?_
    rw [redTM_step]
    simp only [redTM, TM2.stepAux, mkStk, List.replicate_zero,
      List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, Bool.cond_false,
      ↓reduceIte, update_mkStk_4, bitEncode_list_nil, List.nil_append]
    rfl
  | succ m ih =>
    have hstep : (redTM numStacks progBits p_m p_t).step
        ⟨some (.drainAcc true), v, mkStk io [] sn [] (List.replicate (m + 1) ()) []⟩ =
        some ⟨some (.drainAcc true), some true,
          mkStk (bitEncode [true] ++ io) [] sn [] (List.replicate m ()) []⟩ := by
      rw [redTM_step]
      simp only [redTM, TM2.stepAux, mkStk, List.replicate_succ,
        List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, Bool.cond_true,
        update_mkStk_4]
      rw [stepAux_pushListStmt]
      simp only [TM2.stepAux, update_mkStk_0, mkStk, bitEncode_list_cons, bitEncode_list_nil,
        List.cons_append, List.nil_append]
      rfl
    have hrest := ih (bitEncode [true] ++ io) (some true)
    have hio : bitEncode (List.replicate m true) ++ (bitEncode [true] ++ io) =
        bitEncode (List.replicate (m + 1) true) ++ io := by
      rw [List.replicate_succ', bitEncode_list_append]
      simp only [List.append_assoc]
    rw [hio] at hrest
    exact evalsToInTime_step hstep hrest

private def eval_cleanup (io : List Bool) (a : ℕ) (v : Option Bool) :
    EvalsToInTime (redTM numStacks progBits p_m p_t).step
      ⟨some .cleanup, v, mkStk io [] (List.replicate a ()) [] [] []⟩
      (some (haltList (redTM numStacks progBits p_m p_t) io))
      (a + 1) := by
  induction a generalizing v with
  | zero =>
    refine evalsToInTime_one ?_
    rw [redTM_step]
    simp only [redTM, TM2.stepAux, mkStk, List.replicate_zero,
      List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, Bool.cond_false,
      update_mkStk_2]
    exact congrArg some (cfg_eq rfl rfl (fun k => by fin_cases k <;> rfl))
  | succ a ih =>
    have hstep : (redTM numStacks progBits p_m p_t).step
        ⟨some .cleanup, v, mkStk io [] (List.replicate (a + 1) ()) [] [] []⟩ =
        some ⟨some .cleanup, some true, mkStk io [] (List.replicate a ()) [] [] []⟩ := by
      rw [redTM_step]
      simp only [redTM, TM2.stepAux, mkStk, List.replicate_succ,
        List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, Bool.cond_true,
        update_mkStk_2]
      rfl
    exact evalsToInTime_step hstep (ih (some true))

end EvalLemmas

end Machine

/-- The universal reduction `redFn` is computable in polynomial time. -/
theorem isPolyTime_redFn (numStacks : ℕ) (progBits : List Bool) (p_m p_t : Polynomial ℕ) :
    ComplexityTheory.IsPolyTime (redFn numStacks progBits p_m p_t) := by
  let tm := redTM numStacks progBits p_m p_t
  let d := redDeg p_m p_t
  let p_m1 := p_m.comp (Polynomial.X + 1)
  let p_t1 := p_t.comp (Polynomial.X + 1)
  let lin : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
  let T : Polynomial ℕ :=
    Polynomial.C 5 * Polynomial.X + Polynomial.C 5 + p_m + p_t +
    Polynomial.C d * (p_m1 * lin + Polynomial.C 2) +
    Polynomial.C d * (p_t1 * lin + Polynomial.C 2)
  refine ⟨⟨⟨tm, Equiv.refl _, Equiv.refl _⟩, T, ?_⟩⟩
  intro x
  let n := x.length
  have hd_eq : d - 1 + 1 = d := rfl
  have hdm : p_m.natDegree < d := by dsimp [d, redDeg]; omega
  have hdt : p_t.natDegree < d := by dsimp [d, redDeg]; omega
  -- Phase 0 + Phase 1: unpack `bitEncode x`
  have h0 := eval_unpack numStacks progBits p_m p_t x [] [] none
  simp only [List.append_nil] at h0
  -- Phase 2: emit `delimit (bitEncode x)` and fixed `numStacks` header
  have h1 := eval_emitX numStacks progBits p_m p_t (bitEncode x).reverse
    (bitEncode ([false] ++ progBits)) (List.replicate n ()) none
  have hio1 :
      bitEncode ([false] ++ List.replicate numStacks true ++ [false]) ++
      bitEncode (delimitPrefix (bitEncode x).reverse.reverse) ++
      bitEncode ([false] ++ progBits) =
      bitEncode ([false] ++ List.replicate numStacks true ++ [false] ++
        delimit (bitEncode x) ++ progBits) := by
    rw [List.reverse_reverse, delimit_eq_delimitPrefix_append]
    simp only [bitEncode_list_append, List.append_assoc]
  rw [hio1] at h1
  let io1 := bitEncode ([false] ++ List.replicate numStacks true ++ [false] ++
    delimit (bitEncode x) ++ progBits)
  -- Phase 3: Horner evaluation of `p_m` and unary emission
  have h2 := eval_hornerLoop numStacks progBits p_m p_t false io1 n
    (d - 1) (by dsimp [d, redDeg]; omega) 0 none
  have h2_val : hornerEval (polyCoeffsAux (pOf p_m p_t false) (d - 1 + 1)) n 0 = p_m.eval n := by
    rw [hd_eq]
    exact hornerEval_polyCoeffsAux_eq_eval p_m d n hdm
  rw [h2_val] at h2
  have h3 := eval_drainAcc_false numStacks progBits p_m p_t io1
    (List.replicate n ()) (p_m.eval n) none
  let io2 := bitEncode [false] ++ bitEncode (List.replicate (p_m.eval n) true) ++ io1
  -- Phase 4: Horner evaluation of `p_t` and unary emission
  have h4 := eval_hornerLoop numStacks progBits p_m p_t true io2 n
    (d - 1) (by dsimp [d, redDeg]; omega) 0 none
  have h4_val : hornerEval (polyCoeffsAux (pOf p_m p_t true) (d - 1 + 1)) n 0 = p_t.eval n := by
    rw [hd_eq]
    exact hornerEval_polyCoeffsAux_eq_eval p_t d n hdt
  rw [h4_val] at h4
  have h5 := eval_drainAcc_true numStacks progBits p_m p_t io2
    (List.replicate n ()) (p_t.eval n) none
  -- Phase 5: cleanup `S_n` and halt
  have h6 := eval_cleanup numStacks progBits p_m p_t
    (bitEncode (List.replicate (p_t.eval n) true) ++ io2) n none
  -- Combine all phases
  have h01 := EvalsToInTime.trans tm.step _ _ _ _ _ h0 h1
  have h012 := EvalsToInTime.trans tm.step _ _ _ _ _ h01 h2
  have h0123 := EvalsToInTime.trans tm.step _ _ _ _ _ h012 h3
  have h01234 := EvalsToInTime.trans tm.step _ _ _ _ _ h0123 h4
  have h012345 := EvalsToInTime.trans tm.step _ _ _ _ _ h01234 h5
  have hall := EvalsToInTime.trans tm.step _ _ _ _ _ h012345 h6
  -- Align initial/halting configs and output encoding
  have hinit : initList tm (bitEncode x) =
      ⟨some .unpack, none, mkStk (bitEncode x) [] [] [] [] []⟩ :=
    cfg_eq rfl rfl (fun k => by dsimp only [tm, redTM] at k; fin_cases k <;> rfl)
  have hout : bitEncode (List.replicate (p_t.eval n) true) ++ io2 =
      bitEncode (redFn numStacks progBits p_m p_t x) := by
    simp only [io2, io1, redFn, n, bitEncode_list_append, List.append_assoc]
  have hmap : ∀ l : List Bool, List.map (Equiv.refl Bool).symm l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => exact congrArg (b :: ·) ih
  have hinit' : initList tm (List.map (Equiv.refl Bool).symm (bitEncode x)) =
      ⟨some .unpack, none, mkStk (bitEncode x) [] [] [] [] []⟩ :=
    (congrArg (initList tm) (hmap (bitEncode x))).trans hinit
  have hhalt' : haltList tm (List.map (Equiv.refl Bool).symm
        (bitEncode (redFn numStacks progBits p_m p_t x))) =
      haltList tm (bitEncode (List.replicate (p_t.eval n) true) ++ io2) :=
    congrArg (haltList tm) ((hmap _).trans hout.symm)
  have hall' : EvalsToInTime tm.step
      (initList tm (List.map (Equiv.refl Bool).symm (bitEncode x)))
      (some (haltList tm (List.map (Equiv.refl Bool).symm
        (bitEncode (redFn numStacks progBits p_m p_t x))))) _ :=
    hinit' ▸ hhalt' ▸ hall
  refine evalsToInTime_mono hall' ?_
  -- Bound total steps by `T.eval (bitEncode x).length`
  have hlen : (bitEncode x).length = 3 * n := length_bitEncode_bitstring x
  have hrev_len : (bitEncode x).reverse.length = 3 * n := by rw [List.length_reverse, hlen]
  have hhm : hornerSteps (polyCoeffsAux p_m d) n 0 ≤ d * (p_m.eval (n + 1) * (3 * n + 3) + 2) := by
    have hle := hornerSteps_le (polyCoeffsAux p_m d) n 0
    rw [length_polyCoeffsAux, hornerEval_polyCoeffsAux_eq_eval p_m d (n + 1) hdm] at hle
    exact hle
  have hht : hornerSteps (polyCoeffsAux p_t d) n 0 ≤ d * (p_t.eval (n + 1) * (3 * n + 3) + 2) := by
    have hle := hornerSteps_le (polyCoeffsAux p_t d) n 0
    rw [length_polyCoeffsAux, hornerEval_polyCoeffsAux_eq_eval p_t d (n + 1) hdt] at hle
    exact hle
  have hpm_le : p_m.eval n ≤ p_m.eval (3 * n) := polynomial_eval_mono (by omega)
  have hpt_le : p_t.eval n ≤ p_t.eval (3 * n) := polynomial_eval_mono (by omega)
  have hpm1_le : p_m.eval (n + 1) ≤ p_m1.eval (3 * n) := by
    simp only [p_m1, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    exact polynomial_eval_mono (by omega)
  have hpt1_le : p_t.eval (n + 1) ≤ p_t1.eval (3 * n) := by
    simp only [p_t1, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    exact polynomial_eval_mono (by omega)
  have hlin_le : 3 * n + 3 ≤ lin.eval (3 * n) := by
    simp only [lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
  have hm_term : d * (p_m.eval (n + 1) * (3 * n + 3) + 2) ≤
      d * (p_m1.eval (3 * n) * lin.eval (3 * n) + 2) :=
    Nat.mul_le_mul_left d (Nat.add_le_add_right (Nat.mul_le_mul hpm1_le hlin_le) 2)
  have ht_term : d * (p_t.eval (n + 1) * (3 * n + 3) + 2) ≤
      d * (p_t1.eval (3 * n) * lin.eval (3 * n) + 2) :=
    Nat.mul_le_mul_left d (Nat.add_le_add_right (Nat.mul_le_mul hpt1_le hlin_le) 2)
  have hhm' : hornerSteps (polyCoeffsAux (pOf p_m p_t false) (d - 1 + 1)) n 0 ≤
      d * (p_m1.eval (3 * n) * lin.eval (3 * n) + 2) := by
    rw [hd_eq]; exact le_trans hhm hm_term
  have hht' : hornerSteps (polyCoeffsAux (pOf p_m p_t true) (d - 1 + 1)) n 0 ≤
      d * (p_t1.eval (3 * n) * lin.eval (3 * n) + 2) := by
    rw [hd_eq]; exact le_trans hht ht_term
  change _ ≤ T.eval (bitEncode x).length
  rw [hlen, hrev_len]
  simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

end RedPart

/- ## Universal NP-completeness via `UnivPart.univNP` -/

/-- The universal bounded halting language `UnivPart.univNP` is complete for `NP` under
polynomial-time many-one reductions. -/
theorem isClassComplete_univNP : Part1.IsClassComplete NP UnivPart.univNP := by
  refine ⟨UnivPart.univNP_mem_NP, fun L hL => ?_⟩
  obtain ⟨p_w, R, ⟨M⟩, hLR⟩ := hL
  obtain ⟨numStacks, prog, C, hnum, _, hflat⟩ := FlatSMPart.compile_finTM2 M
  let B : Polynomial ℕ :=
    Polynomial.C 6 * Polynomial.X + Polynomial.C 3 * p_w + Polynomial.C 1
  let p_t : Polynomial ℕ :=
    Polynomial.C C * (M.time.comp B + Polynomial.C 1) + Polynomial.C C
  refine ⟨RedPart.redFn numStacks (UnivPart.encodeProgBits prog) p_w p_t,
    RedPart.isPolyTime_redFn numStacks (UnivPart.encodeProgBits prog) p_w p_t, fun x => ?_⟩
  set z := RedPart.redFn numStacks (UnivPart.encodeProgBits prog) p_w p_t x
  have hz_enc : z = UnivPart.encodeUnivInput numStacks (UnivPart.encodeProgBits prog)
      (p_w.eval x.length) (p_t.eval x.length) x := rfl
  have hparse : UnivPart.parseUnivInput z =
      some (p_t.eval x.length, p_w.eval x.length, numStacks,
        BitstringEncoding.delimit (BitstringEncoding.bitEncode x),
        UnivPart.encodeProg prog) := by
    rw [hz_enc]
    exact UnivPart.parseUnivInput_encodeUnivInput hnum prog x
  have hmw_le_z : p_w.eval x.length ≤ z.length := by
    rw [hz_enc, UnivPart.encodeUnivInput]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have hbitLen : ∀ l : List Bool, (BitstringEncoding.bitEncode l).length = 3 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons b ls ih =>
      change (true :: b :: false :: BitstringEncoding.bitEncode ls).length = 3 * (ls.length + 1)
      simp only [List.length_cons]
      omega
  have hdelLen : ∀ l : List Bool, (BitstringEncoding.delimit l).length = 2 * l.length + 1 := by
    intro l
    induction l with
    | nil => rfl
    | cons b ls ih => simp only [BitstringEncoding.delimit, List.length_cons]; omega
  have hver : ∀ w : List Bool, w.length ≤ p_w.eval x.length →
      UnivPart.univVerifier (z, w) = R (x, w) := by
    intro w hw_le
    simp only [UnivPart.univVerifier, hparse, hw_le, ↓reduceIte]
    rw [UnivPart.execProgSyms_encodeProg]
    have hlen_pair : (BitstringEncoding.bitEncode (x, w)).length ≤ B.eval x.length := by
      have hpair : (BitstringEncoding.bitEncode (x, w)).length =
          6 * x.length + 3 * w.length + 1 := by
        change (BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++
          BitstringEncoding.bitEncode w).length = _
        rw [List.length_append, hdelLen, hbitLen x, hbitLen w]
        omega
      rw [hpair]
      simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    have ht_ge : C * (M.time.eval (BitstringEncoding.bitEncode (x, w)).length + 1) + C ≤
        p_t.eval x.length := by
      simp only [p_t, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_C]
      have hmono := Part1.polynomial_eval_mono (p := M.time) hlen_pair
      exact Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.add_le_add_right hmono 1)) C
    exact hflat (x, w) (p_t.eval x.length) ht_ge
  have hiff : L x = true ↔ UnivPart.univNP z = true := by
    rw [hLR x]
    simp only [UnivPart.univNP, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw_le, hR⟩
      exact ⟨w, le_trans hw_le hmw_le_z, (hver w hw_le).trans hR⟩
    · rintro ⟨w, _, hV⟩
      by_cases hw_le : w.length ≤ p_w.eval x.length
      · exact ⟨w, hw_le, (hver w hw_le).symm.trans hV⟩
      · simp only [UnivPart.univVerifier, hparse, hw_le, ↓reduceIte] at hV
        exact absurd hV Bool.false_ne_true
  cases hLx : L x <;> cases hUz : UnivPart.univNP z
  · rfl
  · exact absurd (hiff.mpr hUz) (by simp [hLx])
  · exact absurd (hiff.mp hLx) (by simp [hUz])
  · rfl

/-- **Existence of an NP-complete language** (canonical universal bounded halting theorem):
there exists a decision problem complete for `NP` under polynomial-time many-one reductions. -/
theorem exists_NP_complete : ∃ L : DecisionProblem, Part1.IsClassComplete NP L :=
  ⟨UnivPart.univNP, isClassComplete_univNP⟩

/--
**If `NP = coNP` then a complete disjoint NP pair exists** [GSSZ04, Pu17].

The pair `(SAT, ¬SAT)` is then a disjoint NP pair, and every disjoint NP pair `(A, B)` reduces
to it via a Cook–Levin reduction of `A` to `SAT`, since `B` is disjoint from `A`.
-/
theorem no_complete_disjoint_NP_pair_exists_of_NP_eq_coNP (h : NP = coNP) :
    ∃ A B : DecisionProblem, IsCompleteNPPair A B :=
  ⟨UnivPart.univNP, UnivPart.univNPᶜ,
    Part1.isCompleteNPPair_compl_of_isClassComplete h isClassComplete_univNP⟩

end DisjointNPPairs
