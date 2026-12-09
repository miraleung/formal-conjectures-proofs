/-
Copyright 2025 The Formal Conjectures Authors.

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

public import Erdos1062.Ws43.Erdos1062ClosureCheck

/-!
# Erdős Problem 1062 — Branch-Splitting Helper for Giant Closure Cells
-/


@[expose] public section

namespace Erdos1062Closure

def noEarlyHead : List TaggedTree → Bool
  | .early _ _ :: _ => false
  | _ => true

structure BranchState where
  idx : Nat
  remLeaves : Nat
  order : List (Nat × Nat)
  curActs : List LazyIneq
  piMap : List ((Nat × Nat) × Bool)
  nodeBounds : List (Nat × NRat × NRat)
  imax : List ((Nat × Nat) × List Term)

def mkWinMap (epsRoot : Bool) (xl xr yl yr : QRat)
    (info4 : List Info4) (info3 : List Info3) : List (List PreWin) :=
  allNodes.flatMap fun ij =>
    [(windowExprs ij false epsRoot info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr),
     (windowExprs ij true epsRoot info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr)]

def initBranch (xl xr yl yr : QRat) : BranchState :=
  let baseIneqs : List Ineq :=
    [⟨[(0, (-1, 1))], qNeg xl, true⟩,
     ⟨[(0, (1, 1))], xr, false⟩,
     ⟨[(1, (-1, 1))], qNeg yl, true⟩,
     ⟨[(1, (1, 1))], yr, false⟩]
  ⟨0, 6, fullOrder, [LazyIneq.raw baseIneqs], [], [], []⟩

def expandOne (winMap : List (List PreWin)) (b : BranchState) : List BranchState :=
  let getWins (ij : Nat × Nat) (p : Bool) : List PreWin :=
    listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) []
  match b.order, b.remLeaves with
  | ij :: restOrder, rL + 1 =>
    let v := vNode ij
    let vn : NRat := (1, 5 ^ ij.1 * 7 ^ ij.2)
    let zIdx := nodeIdx ij
    let baseVn : NRat := (3, 4 * (5 ^ ij.1 * 7 ^ ij.2))
    [false, true].flatMap fun p =>
      (getWins ij p).flatMap fun pw =>
        let loB := nMax baseVn pw.loMin
        let hiB := nMin vn pw.hiHi
        if (if pw.hiStrict then nLe hiB loB else nLt hiB loB) then []
        else
          let act := LazyIneq.leaf pw.bIneqs zIdx (qMul (3, 4) v) pw.loTerms v
            pw.hiTerm pw.hiStrict
          [⟨b.idx + 1, rL, restOrder, act :: b.curActs, (ij, p) :: b.piMap,
            (zIdx, (loB, hiB)) :: b.nodeBounds, b.imax⟩]
  | _, _ => [b]

def expandDepth (winMap : List (List PreWin)) : Nat → List BranchState → List BranchState
  | 0, bs => bs
  | d + 1, bs => expandDepth winMap d (bs.flatMap (expandOne winMap))

def runBranch (xl xr yl yr : QRat) (xln xrn yln yrn : NRat) (info4 : List Info4)
    (winMap : List (List PreWin)) (b : BranchState) (ts : List TaggedTree) :
    Option (List TaggedTree) :=
  checkDfsGo xl xr yl yr xln xrn yln yrn info4 winMap
    b.idx b.remLeaves b.order b.curActs b.piMap b.nodeBounds b.imax ts

def runBranchList (xl xr yl yr : QRat) (xln xrn yln yrn : NRat) (info4 : List Info4)
    (winMap : List (List PreWin)) (bs : List BranchState) (ts : List TaggedTree) :
    Option (List TaggedTree) :=
  bs.foldl (fun st b =>
    match st with
    | none => none
    | some curTs => runBranch xl xr yl yr xln xrn yln yrn info4 winMap b curTs) (some ts)

private theorem foldl_opt_append {α : Type} (l : List α)
    (g : Option (List TaggedTree) → α → Option (List TaggedTree))
    (ts2 : List TaggedTree)
    (hnone : ∀ a, g none a = none)
    (hsome : ∀ a t1 r, g (some t1) a = some r → g (some (t1 ++ ts2)) a = some (r ++ ts2)) :
    l.foldl g none = none ∧
    ∀ t1 r, l.foldl g (some t1) = some r → l.foldl g (some (t1 ++ ts2)) = some (r ++ ts2) := by
  induction l with
  | nil =>
    refine ⟨rfl, fun t1 r h => ?_⟩
    simp only [List.foldl_nil, Option.some.injEq] at h ⊢
    rw [h]
  | cons a as ih =>
    refine ⟨?_, fun t1 r h => ?_⟩
    · simp only [List.foldl_cons, hnone a, ih.1]
    · simp only [List.foldl_cons] at h ⊢
      cases hga : g (some t1) a with
      | none => rw [hga, ih.1] at h; cases h
      | some mid => rw [hga] at h; rw [hsome a t1 mid hga]; exact ih.2 mid r h

private theorem foldl_prod_opt_append {α : Type} (l : List α)
    (g : Option (List TaggedTree) × Bool → α → Option (List TaggedTree) × Bool)
    (ts2 : List TaggedTree)
    (hnone : ∀ a cf, (g (none, cf) a).1 = none)
    (hsome : ∀ a t1 cf r cf', g (some t1, cf) a = (some r, cf') →
      g (some (t1 ++ ts2), cf) a = (some (r ++ ts2), cf')) :
    (∀ cf, (l.foldl g (none, cf)).1 = none) ∧
    (∀ t1 cf r cf', l.foldl g (some t1, cf) = (some r, cf') →
      l.foldl g (some (t1 ++ ts2), cf) = (some (r ++ ts2), cf')) := by
  induction l with
  | nil =>
    refine ⟨fun _ => rfl, fun t1 cf r cf' h => ?_⟩
    simp only [List.foldl_nil, Prod.mk.injEq, Option.some.injEq] at h ⊢
    exact ⟨by rw [h.1], h.2⟩
  | cons a as ih =>
    refine ⟨fun cf => ?_, fun t1 cf r cf' h => ?_⟩
    · simp only [List.foldl_cons]
      cases hga : g (none, cf) a with
      | mk s c =>
        have hs : s = none := by have := hnone a cf; rw [hga] at this; exact this
        subst hs; exact ih.1 c
    · simp only [List.foldl_cons] at h ⊢
      cases hga : g (some t1, cf) a with
      | mk s c =>
        rw [hga] at h
        cases s with
        | none => have h1 := ih.1 c; rw [h] at h1; cases h1
        | some mid => rw [hsome a t1 cf mid c hga]; exact ih.2 mid c r cf' h

private theorem foldl_match_none {α : Type} (l : List α)
    (f : List TaggedTree → α → Option (List TaggedTree)) :
    l.foldl (fun st a => match st with | none => none | some x => f x a) none = none := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem foldl_opt_append_none {α : Type} {l : List α}
    {g : Option (List TaggedTree) → α → Option (List TaggedTree)}
    (hnone : ∀ a, g none a = none) :
    l.foldl g none = none := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.foldl_cons, hnone a, ih]

private theorem foldl_opt_append_some {α : Type} {l : List α}
    {g : Option (List TaggedTree) → α → Option (List TaggedTree)}
    {ts2 t1 r : List TaggedTree}
    (h : l.foldl g (some t1) = some r)
    (hnone : ∀ a, g none a = none)
    (hsome : ∀ a t1' r', g (some t1') a = some r' → g (some (t1' ++ ts2)) a = some (r' ++ ts2)) :
    l.foldl g (some (t1 ++ ts2)) = some (r ++ ts2) :=
  (foldl_opt_append l g ts2 hnone hsome).2 t1 r h

private theorem foldl_prod_opt_append_some {α : Type} {l : List α}
    {g : Option (List TaggedTree) × Bool → α → Option (List TaggedTree) × Bool}
    {ts2 t1 r : List TaggedTree} {cf cf' : Bool}
    (h : l.foldl g (some t1, cf) = (some r, cf'))
    (hnone : ∀ a c, (g (none, c) a).1 = none)
    (hsome : ∀ a t1' c r' c', g (some t1', c) a = (some r', c') →
      g (some (t1' ++ ts2), c) a = (some (r' ++ ts2), c')) :
    l.foldl g (some (t1 ++ ts2), cf) = (some (r ++ ts2), cf') :=
  (foldl_prod_opt_append l g ts2 hnone hsome).2 t1 cf r cf' h

private theorem list_eq_concat_of_ne_nil {α : Type} :
    ∀ {l : List α}, l ≠ [] → ∃ pre x, l = pre ++ [x]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | a :: b :: t, _ =>
    let ⟨pre, x, h⟩ := list_eq_concat_of_ne_nil (List.cons_ne_nil b t)
    ⟨a :: pre, x, by simp [h]⟩

private theorem list_append_singleton_inj_right {α : Type} {a b : List α} {x y : α}
    (h : a ++ [x] = b ++ [y]) : x = y := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq] at hrev
  exact hrev.1

private theorem suffix_append_singleton {α : Type} {a b : List α} {x : α}
    (h : b <:+ a ++ [x]) (hne : b ≠ []) : ∃ b', b = b' ++ [x] := by
  rcases list_eq_concat_of_ne_nil hne with ⟨b', y, rfl⟩
  rcases h with ⟨p, hp⟩
  have h1 : (p ++ b') ++ [y] = a ++ [x] := by simpa [List.append_assoc] using hp
  have hxy : y = x := list_append_singleton_inj_right h1
  subst hxy
  exact ⟨b', rfl⟩

private theorem ne_nil_of_append_singleton_suffix {α : Type} {v s : List α} {x : α}
    (h : v ++ [x] <:+ s) : s ≠ [] := by
  intro hnil; subst hnil
  rcases h with ⟨p, hp⟩
  exact List.append_ne_nil_of_right_ne_nil v (List.cons_ne_nil x [])
    (List.append_eq_nil_iff.mp hp).2

private theorem foldl_opt_suffix {α : Type} {l : List α}
    {g : Option (List TaggedTree) → α → Option (List TaggedTree)}
    {t1 r : List TaggedTree}
    (h : l.foldl g (some t1) = some r)
    (hnone : ∀ a, g none a = none)
    (hsuf : ∀ a s s', g (some s) a = some s' → s' <:+ s) :
    r <:+ t1 := by
  induction l generalizing t1 with
  | nil => cases h; exact List.suffix_refl _
  | cons a as ih =>
    simp only [List.foldl_cons] at h
    cases hga : g (some t1) a with
    | none => rw [hga, foldl_opt_append_none hnone] at h; cases h
    | some mid =>
      rw [hga] at h
      exact (ih h).trans (hsuf a t1 mid hga)

private theorem foldl_prod_opt_none {α : Type} {l : List α}
    {g : Option (List TaggedTree) × Bool → α → Option (List TaggedTree) × Bool}
    (hnone : ∀ a c, (g (none, c) a).1 = none) :
    ∀ c, (l.foldl g (none, c)).1 = none := by
  induction l with
  | nil => intro _; rfl
  | cons a as ih =>
    intro c
    simp only [List.foldl_cons]
    cases hga : g (none, c) a with
    | mk s c' =>
      have hs : s = none := by have := hnone a c; rw [hga] at this; exact this
      subst hs; exact ih c'

private theorem foldl_prod_opt_suffix {α : Type} {l : List α}
    {g : Option (List TaggedTree) × Bool → α → Option (List TaggedTree) × Bool}
    {t1 r : List TaggedTree} {cf cf' : Bool}
    (h : l.foldl g (some t1, cf) = (some r, cf'))
    (hnone : ∀ a c, (g (none, c) a).1 = none)
    (hsuf : ∀ a s c s' c', g (some s, c) a = (some s', c') → s' <:+ s) :
    r <:+ t1 := by
  induction l generalizing t1 cf with
  | nil =>
    simp only [List.foldl_nil, Prod.mk.injEq, Option.some.injEq] at h
    rw [h.1]
    exact List.suffix_refl _
  | cons a as ih =>
    simp only [List.foldl_cons] at h
    cases hga : g (some t1, cf) a with
    | mk s c' =>
      rw [hga] at h
      cases s with
      | none => have h1 := foldl_prod_opt_none (l := as) hnone c'; rw [h] at h1; cases h1
      | some mid => exact (ih h).trans (hsuf a t1 cf mid c' hga)

private theorem foldl_opt_replace_tail {α : Type} {l : List α}
    {g : Option (List TaggedTree) → α → Option (List TaggedTree)}
    {t2 : TaggedTree} {r2 u v : List TaggedTree}
    (h : l.foldl g (some (u ++ [t2])) = some (v ++ [t2]))
    (hnone : ∀ a, g none a = none)
    (hsuf : ∀ a s s', g (some s) a = some s' → s' <:+ s)
    (hstep : ∀ a u' v', g (some (u' ++ [t2])) a = some (v' ++ [t2]) →
      g (some (u' ++ t2 :: r2)) a = some (v' ++ t2 :: r2)) :
    l.foldl g (some (u ++ t2 :: r2)) = some (v ++ t2 :: r2) := by
  induction l generalizing u with
  | nil =>
    simp only [List.foldl_nil, Option.some.injEq] at h ⊢
    rw [List.append_cancel_right h]
  | cons a as ih =>
    simp only [List.foldl_cons] at h ⊢
    cases hga : g (some (u ++ [t2])) a with
    | none => rw [hga, foldl_opt_append_none hnone] at h; cases h
    | some mid =>
      rw [hga] at h
      have h1 : mid <:+ u ++ [t2] := hsuf a (u ++ [t2]) mid hga
      have h2 : v ++ [t2] <:+ mid := foldl_opt_suffix h hnone hsuf
      rcases suffix_append_singleton h1 (ne_nil_of_append_singleton_suffix h2) with ⟨w, rfl⟩
      rw [hstep a u w hga]
      exact ih h

private theorem foldl_prod_opt_replace_tail {α : Type} {l : List α}
    {g : Option (List TaggedTree) × Bool → α → Option (List TaggedTree) × Bool}
    {t2 : TaggedTree} {r2 u v : List TaggedTree} {cf cf' : Bool}
    (h : l.foldl g (some (u ++ [t2]), cf) = (some (v ++ [t2]), cf'))
    (hnone : ∀ a c, (g (none, c) a).1 = none)
    (hsuf : ∀ a s c s' c', g (some s, c) a = (some s', c') → s' <:+ s)
    (hstep : ∀ a u' c v' c', g (some (u' ++ [t2]), c) a = (some (v' ++ [t2]), c') →
      g (some (u' ++ t2 :: r2), c) a = (some (v' ++ t2 :: r2), c')) :
    l.foldl g (some (u ++ t2 :: r2), cf) = (some (v ++ t2 :: r2), cf') := by
  induction l generalizing u cf with
  | nil =>
    simp only [List.foldl_nil, Prod.mk.injEq, Option.some.injEq] at h ⊢
    exact ⟨by rw [List.append_cancel_right h.1], h.2⟩
  | cons a as ih =>
    simp only [List.foldl_cons] at h ⊢
    cases hga : g (some (u ++ [t2]), cf) a with
    | mk s c' =>
      rw [hga] at h
      cases s with
      | none => have h1 := foldl_prod_opt_none (l := as) hnone c'; rw [h] at h1; cases h1
      | some mid =>
        have h1 : mid <:+ u ++ [t2] := hsuf a (u ++ [t2]) cf mid c' hga
        have h2 : v ++ [t2] <:+ mid := foldl_prod_opt_suffix h hnone hsuf
        rcases suffix_append_singleton h1 (ne_nil_of_append_singleton_suffix h2) with ⟨w, rfl⟩
        rw [hstep a u cf w c' hga]
        exact ih h

private theorem checkDfsGo_suffix
    (xl xr yl yr : QRat) (xln xrn yln yrn : NRat) (info4 : List Info4)
    (winMap : List (List PreWin))
    (order : List (Nat × Nat))
    (idx remLeaves : Nat) (curActs : List LazyIneq)
    (piMap : List ((Nat × Nat) × Bool))
    (nodeBounds : List (Nat × NRat × NRat))
    (imax : List ((Nat × Nat) × List Term))
    (ts rem : List TaggedTree)
    (h : checkDfsGo xl xr yl yr xln xrn yln yrn info4 winMap
      idx remLeaves order curActs piMap nodeBounds imax ts = some rem) :
    rem <:+ ts := by
  induction order generalizing idx remLeaves curActs piMap nodeBounds imax ts rem with
  | nil =>
    by_cases hEarly : ∃ tidx pairs rest, remLeaves = 0 ∧ ts = .early tidx pairs :: rest ∧
        (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
    · rcases hEarly with ⟨tidx, pairs, rest, rfl, rfl, he⟩
      rw [checkDfsGo.eq_def] at h
      simp only [he, ↓reduceIte] at h
      cases h; exact List.suffix_cons _ _
    · rw [checkDfsGo.eq_def] at h
      extract_lets getWins hit1 at h
      have hhit1 : hit1 = none := by
        dsimp only [hit1]
        cases remLeaves with
        | succ _ => rfl
        | zero =>
          cases ts with
          | nil => rfl
          | cons t1 r1 =>
            cases t1 with
            | leaf _ => rfl
            | split _ _ => rfl
            | early tidx pairs =>
              by_cases he : (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
              · exfalso; exact hEarly ⟨tidx, pairs, r1, rfl, rfl, he⟩
              · simp only [he, Bool.false_eq_true, ↓reduceIte]
      rw [hhit1] at h
      dsimp only at h
      split at h
      · cases h; exact List.suffix_refl _
      · refine foldl_opt_suffix h (fun _ => foldl_opt_append_none (fun _ => rfl))
          (fun o0 s s' ho0 => ?_)
        refine foldl_opt_suffix ho0 (fun _ => rfl) (fun o1 s1 s1' ho1 => ?_)
        cases s1 with
        | nil => cases ho1
        | cons tr r1 =>
          dsimp only at ho1
          split at ho1
          · cases ho1; exact List.suffix_cons _ _
          · cases ho1
  | cons ij restOrder ih =>
    by_cases hEarly : ∃ tidx pairs rest, remLeaves = 0 ∧ ts = .early tidx pairs :: rest ∧
        (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
    · rcases hEarly with ⟨tidx, pairs, rest, rfl, rfl, he⟩
      rw [checkDfsGo.eq_def] at h
      simp only [he, ↓reduceIte] at h
      cases h; exact List.suffix_cons _ _
    · rw [checkDfsGo.eq_def] at h
      extract_lets getWins hit1 at h
      have hhit1 : hit1 = none := by
        dsimp only [hit1]
        cases remLeaves with
        | succ _ => rfl
        | zero =>
          cases ts with
          | nil => rfl
          | cons t1 r1 =>
            cases t1 with
            | leaf _ => rfl
            | split _ _ => rfl
            | early tidx pairs =>
              by_cases he : (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
              · exfalso; exact hEarly ⟨tidx, pairs, r1, rfl, rfl, he⟩
              · simp only [he, Bool.false_eq_true, ↓reduceIte]
      rw [hhit1] at h
      cases remLeaves with
      | succ rL =>
        dsimp only at h
        refine foldl_opt_suffix h (fun _ => foldl_match_none _ _) (fun p s s' hp => ?_)
        refine foldl_opt_suffix hp (fun _ => rfl) (fun pw s1 s1' hpw => ?_)
        dsimp only at hpw
        by_cases hc : (if pw.hiStrict then nLe (nMin (1, 5 ^ ij.1 * 7 ^ ij.2) pw.hiHi)
            (nMax (3, 4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin)
          else nLt (nMin (1, 5 ^ ij.1 * 7 ^ ij.2) pw.hiHi)
            (nMax (3, 4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin)) = true
        · simp only [hc, ↓reduceIte] at hpw; cases hpw; exact List.suffix_refl _
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw
          exact ih _ _ _ _ _ _ s1 s1' hpw
      | zero =>
        dsimp -zeta -zetaHave only at h
        extract_lets v vn zIdx i4 pPref idx5 idx7 p5 p7 winsPref baseVn
          g5 g7 winsAlt h5 h7 getTHi g5a g7a stAfter1 at h
        generalize hpr : List.foldl _ (some ts, winsPref.isEmpty) winsPref = pr at h
        rcases pr with ⟨stP, cfP⟩
        cases stP with
        | none =>
          split at h
          · cases h
          · have hst1n : stAfter1 = none := by
              dsimp -zetaHave only [stAfter1]
              rw [hpr]
              exact foldl_opt_append_none (fun _ =>
                foldl_opt_append_none (fun _ => foldl_match_none _ _))
            rw [hst1n] at h
            split at h
            · cases h
            · rw [foldl_opt_append_none (fun _ => rfl)] at h; cases h
        | some mid1 =>
          have hmid1_suf : mid1 <:+ ts := foldl_prod_opt_suffix hpr (fun _ _ => rfl)
            (fun pw s c s' c' hp => by
              dsimp -zeta -zetaHave only at hp
              extract_lets zLo zHi at hp
              by_cases hc : (nLt vn zLo ||
                  if pw.hiStrict then nLe pw.hiHi zLo else nLt pw.hiHi zLo) = true
              · simp only [hc, ↓reduceIte] at hp; cases hp; exact List.suffix_refl _
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hp
                exact ih _ _ _ _ _ _ s s' (Prod.mk.inj hp).1)
          split at h
          · cases h; exact hmid1_suf
          · have hst1_suf : ∀ midB, stAfter1 = some midB → midB <:+ mid1 := by
              intro midB hst1
              dsimp -zetaHave only [stAfter1] at hst1
              rw [hpr] at hst1
              refine foldl_opt_suffix hst1
                (fun _ => foldl_opt_append_none (fun _ => foldl_match_none _ _))
                (fun pw s s' hpw => ?_)
              extract_lets terms failOpts at hpw
              refine foldl_opt_suffix hpw (fun _ => foldl_match_none _ _)
                (fun fIneqs s1 s1' hf => ?_)
              refine foldl_opt_suffix hf (fun _ => rfl) (fun pw2 s2 s2' hpw2 => ?_)
              dsimp -zeta -zetaHave only at hpw2
              extract_lets z2Lo z2Hi at hpw2
              by_cases hc : (nLt vn z2Lo ||
                  if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) = true
              · simp only [hc, ↓reduceIte] at hpw2; cases hpw2; exact List.suffix_refl _
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw2
                exact ih _ _ _ _ _ _ s2 s2' hpw2
            split at h
            · exact (hst1_suf rem h).trans hmid1_suf
            · cases hst1 : stAfter1 with
              | none => rw [hst1, foldl_opt_append_none (fun _ => rfl)] at h; cases h
              | some mid2 =>
                rw [hst1] at h
                have hrem_suf : rem <:+ mid2 := foldl_opt_suffix h (fun _ => rfl)
                  (fun pw2 s s' hpw2 => by
                    dsimp -zeta -zetaHave only at hpw2
                    extract_lets z2Lo z2Hi at hpw2
                    by_cases hc : (nLt vn z2Lo ||
                        if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) = true
                    · simp only [hc, ↓reduceIte] at hpw2; cases hpw2; exact List.suffix_refl _
                    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw2
                      exact ih _ _ _ _ _ _ s s' hpw2)
                exact (hrem_suf.trans (hst1_suf mid2 hst1)).trans hmid1_suf

private theorem checkDfsGo_replace_tail
    (xl xr yl yr : QRat) (xln xrn yln yrn : NRat) (info4 : List Info4)
    (winMap : List (List PreWin))
    (order : List (Nat × Nat))
    (idx remLeaves : Nat) (curActs : List LazyIneq)
    (piMap : List ((Nat × Nat) × Bool))
    (nodeBounds : List (Nat × NRat × NRat))
    (imax : List ((Nat × Nat) × List Term))
    (ts1 rem1 : List TaggedTree) (t2 : TaggedTree) (r2 : List TaggedTree)
    (h : checkDfsGo xl xr yl yr xln xrn yln yrn info4 winMap
      idx remLeaves order curActs piMap nodeBounds imax (ts1 ++ [t2]) = some (rem1 ++ [t2])) :
    checkDfsGo xl xr yl yr xln xrn yln yrn info4 winMap
      idx remLeaves order curActs piMap nodeBounds imax (ts1 ++ t2 :: r2) =
        some (rem1 ++ t2 :: r2) := by
  induction order generalizing idx remLeaves curActs piMap nodeBounds imax ts1 rem1 with
  | nil =>
    by_cases hEarly : ∃ tidx pairs rest, remLeaves = 0 ∧ ts1 = .early tidx pairs :: rest ∧
        (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
    · rcases hEarly with ⟨tidx, pairs, rest, rfl, rfl, he⟩
      rw [checkDfsGo.eq_def] at h ⊢
      simp only [List.cons_append, he, ↓reduceIte] at h ⊢
      have hEq : rest ++ [t2] = rem1 ++ [t2] := Option.some.inj h
      rw [List.append_cancel_right hEq]
    · by_cases hEarly2 : ∃ tidx pairs, remLeaves = 0 ∧ ts1 = [] ∧ t2 = .early tidx pairs ∧
          (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
      · rcases hEarly2 with ⟨tidx, pairs, rfl, rfl, rfl, he⟩
        rw [checkDfsGo.eq_def] at h
        simp only [List.nil_append, he, ↓reduceIte] at h
        have hEq : [] = rem1 ++ [.early tidx pairs] := Option.some.inj h
        exact absurd hEq.symm (List.append_ne_nil_of_right_ne_nil rem1 (List.cons_ne_nil _ _))
      · rw [checkDfsGo.eq_def] at h ⊢
        extract_lets getWins hit1 at h
        extract_lets hit2
        have hhit1 : hit1 = none := by
          dsimp only [hit1]
          cases remLeaves with
          | succ _ => rfl
          | zero =>
            cases ts1 with
            | nil =>
              cases t2 with
              | leaf _ => rfl
              | split _ _ => rfl
              | early tidx pairs =>
                by_cases he : (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
                · exfalso; exact hEarly2 ⟨tidx, pairs, rfl, rfl, rfl, he⟩
                · simp only [List.nil_append, he, Bool.false_eq_true, ↓reduceIte]
            | cons t1 r1 =>
              cases t1 with
              | leaf _ => rfl
              | split _ _ => rfl
              | early tidx pairs =>
                by_cases he : (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
                · exfalso; exact hEarly ⟨tidx, pairs, r1, rfl, rfl, he⟩
                · simp only [List.cons_append, he, Bool.false_eq_true, ↓reduceIte]
        have hhit2 : hit2 = none := by
          dsimp only [hit2]
          cases remLeaves with
          | succ _ => rfl
          | zero =>
            cases ts1 with
            | nil =>
              cases t2 with
              | leaf _ => rfl
              | split _ _ => rfl
              | early tidx pairs =>
                by_cases he : (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
                · exfalso; exact hEarly2 ⟨tidx, pairs, rfl, rfl, rfl, he⟩
                · simp only [List.nil_append, he, Bool.false_eq_true, ↓reduceIte]
            | cons t1 r1 =>
              cases t1 with
              | leaf _ => rfl
              | split _ _ => rfl
              | early tidx pairs =>
                by_cases he : (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
                · exfalso; exact hEarly ⟨tidx, pairs, r1, rfl, rfl, he⟩
                · simp only [List.cons_append, he, Bool.false_eq_true, ↓reduceIte]
        rw [hhit1] at h
        rw [hhit2]
        dsimp only at h ⊢
        split at h
        · rename_i hne; rw [ite_eq_left hne]
          have hEq : ts1 ++ [t2] = rem1 ++ [t2] := Option.some.inj h
          rw [List.append_cancel_right hEq]
        · rename_i hne; rw [ite_eq_right hne]
          refine foldl_opt_replace_tail h
            (fun _ => foldl_opt_append_none (fun _ => rfl))
            (fun o0 s s' ho0 => foldl_opt_suffix ho0 (fun _ => rfl)
              (fun o1 s1 s1' ho1 => by
                cases s1 with
                | nil => cases ho1
                | cons tr r1 =>
                  dsimp only at ho1
                  split at ho1
                  · cases ho1; exact List.suffix_cons _ _
                  · cases ho1))
            (fun o0 u v ho0 => ?_)
          refine foldl_opt_replace_tail ho0 (fun _ => rfl)
            (fun o1 s1 s1' ho1 => by
              cases s1 with
              | nil => cases ho1
              | cons tr r1 =>
                dsimp only at ho1
                split at ho1
                · cases ho1; exact List.suffix_cons _ _
                · cases ho1)
            (fun o1 u' v' ho1 => ?_)
          cases u' with
          | nil =>
            simp only [List.nil_append] at ho1
            split at ho1
            · have hEq : [] = v' ++ [t2] := Option.some.inj ho1
              exact absurd hEq.symm (List.append_ne_nil_of_right_ne_nil v' (List.cons_ne_nil _ _))
            · cases ho1
          | cons tr r1 =>
            simp only [List.cons_append] at ho1 ⊢
            split at ho1
            · rename_i hc; rw [ite_eq_left hc]
              have hEq : r1 ++ [t2] = v' ++ [t2] := Option.some.inj ho1
              rw [List.append_cancel_right hEq]
            · cases ho1
  | cons ij restOrder ih =>
    by_cases hEarly : ∃ tidx pairs rest, remLeaves = 0 ∧ ts1 = .early tidx pairs :: rest ∧
        (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
    · rcases hEarly with ⟨tidx, pairs, rest, rfl, rfl, he⟩
      rw [checkDfsGo.eq_def] at h ⊢
      simp only [List.cons_append, he, ↓reduceIte] at h ⊢
      have hEq : rest ++ [t2] = rem1 ++ [t2] := Option.some.inj h
      rw [List.append_cancel_right hEq]
    · by_cases hEarly2 : ∃ tidx pairs, remLeaves = 0 ∧ ts1 = [] ∧ t2 = .early tidx pairs ∧
          (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
      · rcases hEarly2 with ⟨tidx, pairs, rfl, rfl, rfl, he⟩
        rw [checkDfsGo.eq_def] at h
        simp only [List.nil_append, he, ↓reduceIte] at h
        have hEq : [] = rem1 ++ [.early tidx pairs] := Option.some.inj h
        exact absurd hEq.symm (List.append_ne_nil_of_right_ne_nil rem1 (List.cons_ne_nil _ _))
      · rw [checkDfsGo.eq_def] at h ⊢
        extract_lets getWins hit1 at h
        extract_lets hit2
        have hhit1 : hit1 = none := by
          dsimp only [hit1]
          cases remLeaves with
          | succ _ => rfl
          | zero =>
            cases ts1 with
            | nil =>
              cases t2 with
              | leaf _ => rfl
              | split _ _ => rfl
              | early tidx pairs =>
                by_cases he : (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
                · exfalso; exact hEarly2 ⟨tidx, pairs, rfl, rfl, rfl, he⟩
                · simp only [List.nil_append, he, Bool.false_eq_true, ↓reduceIte]
            | cons t1 r1 =>
              cases t1 with
              | leaf _ => rfl
              | split _ _ => rfl
              | early tidx pairs =>
                by_cases he : (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
                · exfalso; exact hEarly ⟨tidx, pairs, r1, rfl, rfl, he⟩
                · simp only [List.cons_append, he, Bool.false_eq_true, ↓reduceIte]
        have hhit2 : hit2 = none := by
          dsimp only [hit2]
          cases remLeaves with
          | succ _ => rfl
          | zero =>
            cases ts1 with
            | nil =>
              cases t2 with
              | leaf _ => rfl
              | split _ _ => rfl
              | early tidx pairs =>
                by_cases he : (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
                · exfalso; exact hEarly2 ⟨tidx, pairs, rfl, rfl, rfl, he⟩
                · simp only [List.nil_append, he, Bool.false_eq_true, ↓reduceIte]
            | cons t1 r1 =>
              cases t1 with
              | leaf _ => rfl
              | split _ _ => rfl
              | early tidx pairs =>
                by_cases he : (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
                · exfalso; exact hEarly ⟨tidx, pairs, r1, rfl, rfl, he⟩
                · simp only [List.cons_append, he, Bool.false_eq_true, ↓reduceIte]
        rw [hhit1] at h
        rw [hhit2]
        cases remLeaves with
        | succ rL =>
          dsimp only at h ⊢
          refine foldl_opt_replace_tail h (fun _ => foldl_match_none _ _)
            (fun p s s' hp => foldl_opt_suffix hp (fun _ => rfl) (fun pw s1 s1' hpw => by
              dsimp only at hpw
              by_cases hc : (if pw.hiStrict then nLe (nMin (1, 5 ^ ij.1 * 7 ^ ij.2) pw.hiHi)
                  (nMax (3, 4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin)
                else nLt (nMin (1, 5 ^ ij.1 * 7 ^ ij.2) pw.hiHi)
                  (nMax (3, 4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin)) = true
              · simp only [hc, ↓reduceIte] at hpw; cases hpw; exact List.suffix_refl _
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw
                exact checkDfsGo_suffix xl xr yl yr xln xrn yln yrn info4 winMap restOrder
                  _ _ _ _ _ _ s1 s1' hpw))
            (fun p u v hp => ?_)
          refine foldl_opt_replace_tail hp (fun _ => rfl)
            (fun pw s1 s1' hpw => by
              dsimp only at hpw
              by_cases hc : (if pw.hiStrict then nLe (nMin (1, 5 ^ ij.1 * 7 ^ ij.2) pw.hiHi)
                  (nMax (3, 4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin)
                else nLt (nMin (1, 5 ^ ij.1 * 7 ^ ij.2) pw.hiHi)
                  (nMax (3, 4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin)) = true
              · simp only [hc, ↓reduceIte] at hpw; cases hpw; exact List.suffix_refl _
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw
                exact checkDfsGo_suffix xl xr yl yr xln xrn yln yrn info4 winMap restOrder
                  _ _ _ _ _ _ s1 s1' hpw)
            (fun pw u' v' hpw => ?_)
          dsimp only at hpw ⊢
          by_cases hc : (if pw.hiStrict then nLe (nMin (1, 5 ^ ij.1 * 7 ^ ij.2) pw.hiHi)
              (nMax (3, 4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin)
            else nLt (nMin (1, 5 ^ ij.1 * 7 ^ ij.2) pw.hiHi)
              (nMax (3, 4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin)) = true
          · simp only [hc, ↓reduceIte] at hpw ⊢
            have hEq : u' ++ [t2] = v' ++ [t2] := Option.some.inj hpw
            rw [List.append_cancel_right hEq]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw ⊢
            exact ih _ _ _ _ _ _ u' v' hpw
        | zero =>
          dsimp -zeta -zetaHave only at h ⊢
          extract_lets v vn zIdx i4 pPref idx5 idx7 p5 p7 winsPref baseVn
            g5 g7 winsAlt h5 h7 getTHi g5a g7a stAfter1 at h
          extract_lets stAfter12 at ⊢
          generalize hpr : List.foldl _ (some (ts1 ++ [t2]), winsPref.isEmpty) winsPref = pr at h
          rcases pr with ⟨stP, cfP⟩
          cases stP with
          | none =>
            split at h
            · cases h
            · have hst1n : stAfter1 = none := by
                dsimp -zetaHave only [stAfter1]
                rw [hpr]
                exact foldl_opt_append_none (fun _ =>
                  foldl_opt_append_none (fun _ => foldl_match_none _ _))
              rw [hst1n] at h
              split at h
              · cases h
              · rw [foldl_opt_append_none (fun _ => rfl)] at h; cases h
          | some mid1 =>
            have hmid1_suf : mid1 <:+ ts1 ++ [t2] :=
              foldl_prod_opt_suffix hpr (fun _ _ => rfl) (fun pw s c s' c' hp => by
                dsimp -zeta -zetaHave only at hp
                extract_lets zLo zHi at hp
                by_cases hc : (nLt vn zLo ||
                    if pw.hiStrict then nLe pw.hiHi zLo else nLt pw.hiHi zLo) = true
                · simp only [hc, ↓reduceIte] at hp; cases hp; exact List.suffix_refl _
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hp
                  exact checkDfsGo_suffix xl xr yl yr xln xrn yln yrn info4 winMap restOrder
                    _ _ _ _ _ _ s s' (Prod.mk.inj hp).1)
            have hst1_suf : ∀ midB, stAfter1 = some midB → midB <:+ mid1 := by
              intro midB hst1
              dsimp -zetaHave only [stAfter1] at hst1
              rw [hpr] at hst1
              refine foldl_opt_suffix hst1
                (fun _ => foldl_opt_append_none (fun _ => foldl_match_none _ _))
                (fun pw s s' hpw => ?_)
              extract_lets terms failOpts at hpw
              refine foldl_opt_suffix hpw (fun _ => foldl_match_none _ _)
                (fun fIneqs s1 s1' hf => ?_)
              refine foldl_opt_suffix hf (fun _ => rfl) (fun pw2 s2 s2' hpw2 => ?_)
              dsimp -zeta -zetaHave only at hpw2
              extract_lets z2Lo z2Hi at hpw2
              by_cases hc : (nLt vn z2Lo ||
                  if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) = true
              · simp only [hc, ↓reduceIte] at hpw2; cases hpw2; exact List.suffix_refl _
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw2
                exact checkDfsGo_suffix xl xr yl yr xln xrn yln yrn info4 winMap restOrder
                  _ _ _ _ _ _ s2 s2' hpw2
            have hrem_suf_mid1 : rem1 ++ [t2] <:+ mid1 := by
              split at h
              · cases h; exact List.suffix_refl _
              · split at h
                · exact hst1_suf (rem1 ++ [t2]) h
                · cases hst1 : stAfter1 with
                  | none => rw [hst1, foldl_opt_append_none (fun _ => rfl)] at h; cases h
                  | some mid2 =>
                    rw [hst1] at h
                    have hrem_mid2 : rem1 ++ [t2] <:+ mid2 := foldl_opt_suffix h (fun _ => rfl)
                      (fun pw2 s s' hpw2 => by
                        dsimp -zeta -zetaHave only at hpw2
                        extract_lets z2Lo z2Hi at hpw2
                        by_cases hc : (nLt vn z2Lo ||
                            if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) = true
                        · simp only [hc, ↓reduceIte] at hpw2; cases hpw2; exact List.suffix_refl _
                        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw2
                          exact checkDfsGo_suffix xl xr yl yr xln xrn yln yrn info4 winMap restOrder
                            _ _ _ _ _ _ s s' hpw2)
                    exact hrem_mid2.trans (hst1_suf mid2 hst1)
            rcases suffix_append_singleton hmid1_suf
              (ne_nil_of_append_singleton_suffix hrem_suf_mid1) with ⟨m1, rfl⟩
            have hpr2 := foldl_prod_opt_replace_tail (r2 := r2) hpr (fun _ _ => rfl)
              (fun pw s c s' c' hp => by
                dsimp -zeta -zetaHave only at hp
                extract_lets zLo zHi at hp
                by_cases hc : (nLt vn zLo ||
                    if pw.hiStrict then nLe pw.hiHi zLo else nLt pw.hiHi zLo) = true
                · simp only [hc, ↓reduceIte] at hp; cases hp; exact List.suffix_refl _
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hp
                  exact checkDfsGo_suffix xl xr yl yr xln xrn yln yrn info4 winMap restOrder
                    _ _ _ _ _ _ s s' (Prod.mk.inj hp).1)
              (fun pw u' c v' c' hp => by
                dsimp -zeta -zetaHave only at hp ⊢
                extract_lets zLo zHi at hp
                extract_lets at ⊢
                by_cases hc : (nLt vn zLo ||
                    if pw.hiStrict then nLe pw.hiHi zLo else nLt pw.hiHi zLo) = true
                · simp only [hc, ↓reduceIte] at hp ⊢
                  have hEq : u' ++ [t2] = v' ++ [t2] := Option.some.inj (Prod.mk.inj hp).1
                  exact Prod.ext (by rw [List.append_cancel_right hEq]) (Prod.mk.inj hp).2
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hp ⊢
                  exact Prod.ext (ih _ _ _ _ _ _ u' v' (Prod.mk.inj hp).1) (Prod.mk.inj hp).2)
            rw [hpr2]
            split at h
            · rename_i hcf; rw [ite_eq_left hcf]
              have hEq : m1 ++ [t2] = rem1 ++ [t2] := Option.some.inj h
              rw [List.append_cancel_right hEq]
            · rename_i hcf; rw [ite_eq_right hcf]
              have halt1_step : ∀ midB,
                  stAfter1 = some (midB ++ [t2]) → stAfter12 = some (midB ++ t2 :: r2) := by
                intro midB hst1
                dsimp -zetaHave only [stAfter1] at hst1
                rw [hpr] at hst1
                dsimp -zetaHave only [stAfter12]
                rw [hpr2]
                refine foldl_opt_replace_tail (r2 := r2) hst1
                  (fun _ => foldl_opt_append_none (fun _ => foldl_match_none _ _))
                  (fun pw s s' hpw => by
                    extract_lets terms failOpts at hpw
                    refine foldl_opt_suffix hpw (fun _ => foldl_match_none _ _)
                      (fun fIneqs s1 s1' hf => ?_)
                    refine foldl_opt_suffix hf (fun _ => rfl) (fun pw2 s2 s2' hpw2 => ?_)
                    dsimp -zeta -zetaHave only at hpw2
                    extract_lets z2Lo z2Hi at hpw2
                    by_cases hc : (nLt vn z2Lo ||
                        if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) = true
                    · simp only [hc, ↓reduceIte] at hpw2; cases hpw2; exact List.suffix_refl _
                    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw2
                      exact checkDfsGo_suffix xl xr yl yr xln xrn yln yrn info4 winMap restOrder
                        _ _ _ _ _ _ s2 s2' hpw2)
                  (fun pw u v hpw => ?_)
                extract_lets terms failOpts at hpw
                extract_lets at ⊢
                refine foldl_opt_replace_tail hpw (fun _ => foldl_match_none _ _)
                  (fun fIneqs s1 s1' hf => foldl_opt_suffix hf (fun _ => rfl)
                    (fun pw2 s2 s2' hpw2 => by
                      dsimp -zeta -zetaHave only at hpw2
                      extract_lets z2Lo z2Hi at hpw2
                      by_cases hc : (nLt vn z2Lo ||
                          if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) = true
                      · simp only [hc, ↓reduceIte] at hpw2; cases hpw2; exact List.suffix_refl _
                      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw2
                        exact checkDfsGo_suffix xl xr yl yr xln xrn yln yrn info4 winMap restOrder
                          _ _ _ _ _ _ s2 s2' hpw2))
                  (fun fIneqs u' v' hf => ?_)
                refine foldl_opt_replace_tail hf (fun _ => rfl)
                  (fun pw2 s2 s2' hpw2 => by
                    dsimp -zeta -zetaHave only at hpw2
                    extract_lets z2Lo z2Hi at hpw2
                    by_cases hc : (nLt vn z2Lo ||
                        if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) = true
                    · simp only [hc, ↓reduceIte] at hpw2; cases hpw2; exact List.suffix_refl _
                    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw2
                      exact checkDfsGo_suffix xl xr yl yr xln xrn yln yrn info4 winMap restOrder
                        _ _ _ _ _ _ s2 s2' hpw2)
                  (fun pw2 u'' v'' hpw2 => ?_)
                dsimp -zeta -zetaHave only at hpw2 ⊢
                extract_lets z2Lo z2Hi at hpw2
                extract_lets at ⊢
                by_cases hc : (nLt vn z2Lo ||
                    if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) = true
                · simp only [hc, ↓reduceIte] at hpw2 ⊢
                  have hEq : u'' ++ [t2] = v'' ++ [t2] := Option.some.inj hpw2
                  rw [List.append_cancel_right hEq]
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw2 ⊢
                  exact ih _ _ _ _ _ _ u'' v'' hpw2
              split at h
              · rename_i hwe; rw [ite_eq_left hwe]; exact halt1_step rem1 h
              · rename_i hwe; rw [ite_eq_right hwe]
                cases hst1 : stAfter1 with
                | none => rw [hst1, foldl_opt_append_none (fun _ => rfl)] at h; cases h
                | some mid2 =>
                  rw [hst1] at h
                  have hmid2_suf : mid2 <:+ m1 ++ [t2] := hst1_suf mid2 hst1
                  have hrem_mid2 : rem1 ++ [t2] <:+ mid2 :=
                    foldl_opt_suffix h (fun _ => rfl) (fun pw2 s s' hpw2 => by
                      dsimp -zeta -zetaHave only at hpw2
                      extract_lets z2Lo z2Hi at hpw2
                      by_cases hc : (nLt vn z2Lo ||
                          if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) = true
                      · simp only [hc, ↓reduceIte] at hpw2; cases hpw2; exact List.suffix_refl _
                      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw2
                        exact checkDfsGo_suffix xl xr yl yr xln xrn yln yrn info4 winMap restOrder
                          _ _ _ _ _ _ s s' hpw2)
                  rcases suffix_append_singleton hmid2_suf
                    (ne_nil_of_append_singleton_suffix hrem_mid2) with ⟨m2, rfl⟩
                  rw [halt1_step m2 hst1]
                  refine foldl_opt_replace_tail h (fun _ => rfl)
                    (fun pw2 s s' hpw2 => by
                      dsimp -zeta -zetaHave only at hpw2
                      extract_lets z2Lo z2Hi at hpw2
                      by_cases hc : (nLt vn z2Lo ||
                          if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) = true
                      · simp only [hc, ↓reduceIte] at hpw2; cases hpw2; exact List.suffix_refl _
                      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw2
                        exact checkDfsGo_suffix xl xr yl yr xln xrn yln yrn info4 winMap restOrder
                          _ _ _ _ _ _ s s' hpw2)
                    (fun pw2 u v hpw2 => ?_)
                  dsimp -zeta -zetaHave only at hpw2 ⊢
                  extract_lets z2Lo z2Hi at hpw2
                  extract_lets at ⊢
                  by_cases hc : (nLt vn z2Lo ||
                      if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) = true
                  · simp only [hc, ↓reduceIte] at hpw2 ⊢
                    have hEq : u ++ [t2] = v ++ [t2] := Option.some.inj hpw2
                    rw [List.append_cancel_right hEq]
                  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw2 ⊢
                    exact ih _ _ _ _ _ _ u v hpw2

private theorem checkDfsGo_append
    (xl xr yl yr : QRat) (xln xrn yln yrn : NRat) (info4 : List Info4)
    (winMap : List (List PreWin))
    (order : List (Nat × Nat))
    (idx remLeaves : Nat) (curActs : List LazyIneq)
    (piMap : List ((Nat × Nat) × Bool))
    (nodeBounds : List (Nat × NRat × NRat))
    (imax : List ((Nat × Nat) × List Term))
    (ts1 ts2 rem : List TaggedTree) (hNo : noEarlyHead ts2 = true)
    (h : checkDfsGo xl xr yl yr xln xrn yln yrn info4 winMap
      idx remLeaves order curActs piMap nodeBounds imax ts1 = some rem) :
    checkDfsGo xl xr yl yr xln xrn yln yrn info4 winMap
      idx remLeaves order curActs piMap nodeBounds imax (ts1 ++ ts2) = some (rem ++ ts2) := by
  induction order generalizing idx remLeaves curActs piMap nodeBounds imax ts1 rem with
  | nil =>
    by_cases hEarly : ∃ tidx pairs rest, remLeaves = 0 ∧ ts1 = .early tidx pairs :: rest ∧
        (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
    · rcases hEarly with ⟨tidx, pairs, rest, rfl, rfl, he⟩
      rw [checkDfsGo.eq_def] at h ⊢
      simp only [List.cons_append, he, ↓reduceIte] at h ⊢
      cases h; rfl
    · rw [checkDfsGo.eq_def] at h ⊢
      extract_lets getWins hit1 at h
      extract_lets hit2
      have hhit1 : hit1 = none := by
        dsimp only [hit1]
        cases remLeaves with
        | succ _ => rfl
        | zero =>
          cases ts1 with
          | nil => rfl
          | cons t1 r1 =>
            cases t1 with
            | leaf _ => rfl
            | split _ _ => rfl
            | early tidx pairs =>
              by_cases he : (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
              · exfalso; exact hEarly ⟨tidx, pairs, r1, rfl, rfl, he⟩
              · simp only [he, Bool.false_eq_true, ↓reduceIte]
      have hhit2 : hit2 = none := by
        dsimp only [hit2]
        cases remLeaves with
        | succ _ => rfl
        | zero =>
          cases ts1 with
          | nil =>
            cases ts2 with
            | nil => rfl
            | cons t2 _ =>
              cases t2 with
              | early _ _ => simp [noEarlyHead] at hNo
              | leaf _ => rfl
              | split _ _ => rfl
          | cons t1 r1 =>
            cases t1 with
            | leaf _ => rfl
            | split _ _ => rfl
            | early tidx pairs =>
              simp only [List.cons_append]
              by_cases he : (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
              · exfalso; exact hEarly ⟨tidx, pairs, r1, rfl, rfl, he⟩
              · simp only [he, Bool.false_eq_true, ↓reduceIte]
      rw [hhit1] at h
      rw [hhit2]
      dsimp only at h ⊢
      split at h
      · rename_i hne; rw [ite_eq_left hne]; cases h; rfl
      · rename_i hne; rw [ite_eq_right hne]
        refine foldl_opt_append_some h (fun o0 => foldl_opt_append_none (fun _ => rfl))
          (fun o0 t1 r ho0 => ?_)
        refine foldl_opt_append_some ho0 (fun _ => rfl) (fun o1 t1' r' ho1 => ?_)
        cases t1' with
        | nil => cases ho1
        | cons tr r1 =>
          simp only [List.cons_append]
          dsimp only at ho1 ⊢
          split at ho1
          · rename_i hc; rw [ite_eq_left hc]; cases ho1; rfl
          · cases ho1
  | cons ij restOrder ih =>
    by_cases hEarly : ∃ tidx pairs rest, remLeaves = 0 ∧ ts1 = .early tidx pairs :: rest ∧
        (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
    · rcases hEarly with ⟨tidx, pairs, rest, rfl, rfl, he⟩
      rw [checkDfsGo.eq_def] at h ⊢
      simp only [List.cons_append, he, ↓reduceIte] at h ⊢
      cases h; rfl
    · rw [checkDfsGo.eq_def] at h ⊢
      extract_lets getWins hit1 at h
      extract_lets hit2
      have hhit1 : hit1 = none := by
        dsimp only [hit1]
        cases remLeaves with
        | succ _ => rfl
        | zero =>
          cases ts1 with
          | nil => rfl
          | cons t1 r1 =>
            cases t1 with
            | leaf _ => rfl
            | split _ _ => rfl
            | early tidx pairs =>
              by_cases he : (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
              · exfalso; exact hEarly ⟨tidx, pairs, r1, rfl, rfl, he⟩
              · simp only [he, Bool.false_eq_true, ↓reduceIte]
      have hhit2 : hit2 = none := by
        dsimp only [hit2]
        cases remLeaves with
        | succ _ => rfl
        | zero =>
          cases ts1 with
          | nil =>
            cases ts2 with
            | nil => rfl
            | cons t2 _ =>
              cases t2 with
              | early _ _ => simp [noEarlyHead] at hNo
              | leaf _ => rfl
              | split _ _ => rfl
          | cons t1 r1 =>
            cases t1 with
            | leaf _ => rfl
            | split _ _ => rfl
            | early tidx pairs =>
              simp only [List.cons_append]
              by_cases he : (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs) = true
              · exfalso; exact hEarly ⟨tidx, pairs, r1, rfl, rfl, he⟩
              · simp only [he, Bool.false_eq_true, ↓reduceIte]
      rw [hhit1] at h
      rw [hhit2]
      cases remLeaves with
      | succ rL =>
        dsimp only at h ⊢
        refine foldl_opt_append_some h (fun _ => foldl_match_none _ _) (fun p t1 r hp => ?_)
        refine foldl_opt_append_some hp (fun _ => rfl) (fun pw t1' r' hpw => ?_)
        dsimp only at hpw ⊢
        by_cases hc : (if pw.hiStrict then nLe (nMin (1, 5 ^ ij.1 * 7 ^ ij.2) pw.hiHi)
            (nMax (3, 4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin)
          else nLt (nMin (1, 5 ^ ij.1 * 7 ^ ij.2) pw.hiHi)
            (nMax (3, 4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin)) = true
        · simp only [hc, ↓reduceIte] at hpw ⊢; cases hpw; rfl
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw ⊢
          exact ih _ _ _ _ _ _ t1' r' hpw
      | zero =>
        dsimp -zeta -zetaHave only at h ⊢
        extract_lets v vn zIdx i4 pPref idx5 idx7 p5 p7 winsPref baseVn
          g5 g7 winsAlt h5 h7 getTHi g5a g7a stAfter1 at h
        extract_lets stAfter12 at ⊢
        generalize hpr : List.foldl _ (some ts1, winsPref.isEmpty) winsPref = pr at h
        rcases pr with ⟨stP, cfP⟩
        cases stP with
        | none =>
          split at h
          · cases h
          · have hst1n : stAfter1 = none := by
              dsimp -zetaHave only [stAfter1]
              rw [hpr]
              exact foldl_opt_append_none (fun _ =>
                foldl_opt_append_none (fun _ => foldl_match_none _ _))
            rw [hst1n] at h
            split at h
            · cases h
            · rw [foldl_opt_append_none (fun _ => rfl)] at h; cases h
        | some mid1 =>
          have hpr2 := foldl_prod_opt_append_some (ts2 := ts2) hpr (fun _ _ => rfl)
            (fun pw t1 cf r cf' hp => by
              dsimp -zeta -zetaHave only at hp ⊢
              extract_lets zLo zHi at hp
              extract_lets at ⊢
              by_cases hc : (nLt vn zLo ||
                  if pw.hiStrict then nLe pw.hiHi zLo else nLt pw.hiHi zLo) = true
              · simp only [hc, ↓reduceIte] at hp ⊢; cases hp; rfl
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hp ⊢
                exact Prod.ext (ih _ _ _ _ _ _ t1 r (Prod.mk.inj hp).1) (Prod.mk.inj hp).2)
          rw [hpr2]
          split at h
          · rename_i hcf; rw [ite_eq_left hcf]; cases h; rfl
          · rename_i hcf; rw [ite_eq_right hcf]
            have halt1_step : ∀ midB,
                stAfter1 = some midB → stAfter12 = some (midB ++ ts2) := by
              intro midB hst1
              dsimp -zetaHave only [stAfter1] at hst1
              rw [hpr] at hst1
              dsimp -zetaHave only [stAfter12]
              rw [hpr2]
              exact foldl_opt_append_some (ts2 := ts2) hst1
                (fun _ => foldl_opt_append_none (fun _ => foldl_match_none _ _))
                (fun pw t1 r hpw => by
                  extract_lets terms failOpts at hpw
                  extract_lets at ⊢
                  refine foldl_opt_append_some hpw (fun _ => foldl_match_none _ _)
                    (fun fIneqs t1' r' hf => ?_)
                  refine foldl_opt_append_some hf (fun _ => rfl) (fun pw2 t1'' r'' hpw2 => ?_)
                  dsimp -zeta -zetaHave only at hpw2 ⊢
                  extract_lets z2Lo z2Hi at hpw2
                  extract_lets at ⊢
                  by_cases hc : (nLt vn z2Lo ||
                      if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) = true
                  · simp only [hc, ↓reduceIte] at hpw2 ⊢; cases hpw2; rfl
                  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw2 ⊢
                    exact ih _ _ _ _ _ _ t1'' r'' hpw2)
            split at h
            · rename_i hwe; rw [ite_eq_left hwe]; exact halt1_step rem h
            · rename_i hwe; rw [ite_eq_right hwe]
              cases hst1 : stAfter1 with
              | none => rw [hst1, foldl_opt_append_none (fun _ => rfl)] at h; cases h
              | some mid2 =>
                rw [hst1] at h
                rw [halt1_step mid2 hst1]
                refine foldl_opt_append_some h (fun _ => rfl) (fun pw2 t1 r hpw2 => ?_)
                dsimp -zeta -zetaHave only at hpw2 ⊢
                extract_lets z2Lo z2Hi at hpw2
                extract_lets at ⊢
                by_cases hc : (nLt vn z2Lo ||
                    if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) = true
                · simp only [hc, ↓reduceIte] at hpw2 ⊢; cases hpw2; rfl
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpw2 ⊢
                  exact ih _ _ _ _ _ _ t1 r hpw2

private theorem runBranchList_append (xl xr yl yr : QRat) (xln xrn yln yrn : NRat)
    (info4 : List Info4) (winMap : List (List PreWin))
    (bs : List BranchState) (ts1 ts2 rem : List TaggedTree) (hNo : noEarlyHead ts2 = true)
    (h : runBranchList xl xr yl yr xln xrn yln yrn info4 winMap bs ts1 = some rem) :
    runBranchList xl xr yl yr xln xrn yln yrn info4 winMap bs (ts1 ++ ts2) = some (rem ++ ts2) := by
  refine (foldl_opt_append bs _ ts2 (fun _ => rfl) (fun b t1 r hb => ?_)).2 ts1 rem h
  exact checkDfsGo_append xl xr yl yr xln xrn yln yrn info4 winMap b.order b.idx b.remLeaves
    b.curActs b.piMap b.nodeBounds b.imax t1 ts2 r hNo hb

private theorem runBranchList_replace_tail (xl xr yl yr : QRat) (xln xrn yln yrn : NRat)
    (info4 : List Info4) (winMap : List (List PreWin))
    (bs : List BranchState) (ts1 rem1 : List TaggedTree) (t2 : TaggedTree) (r2 : List TaggedTree)
    (h : runBranchList xl xr yl yr xln xrn yln yrn info4 winMap bs (ts1 ++ [t2]) =
      some (rem1 ++ [t2])) :
    runBranchList xl xr yl yr xln xrn yln yrn info4 winMap bs (ts1 ++ t2 :: r2) =
      some (rem1 ++ t2 :: r2) := by
  refine foldl_opt_replace_tail h (fun _ => rfl)
    (fun b s s' hb => checkDfsGo_suffix xl xr yl yr xln xrn yln yrn info4 winMap b.order b.idx
      b.remLeaves b.curActs b.piMap b.nodeBounds b.imax s s' hb)
    (fun b u v hb => checkDfsGo_replace_tail xl xr yl yr xln xrn yln yrn info4 winMap b.order b.idx
      b.remLeaves b.curActs b.piMap b.nodeBounds b.imax u v t2 r2 hb)

private theorem runBranch_expandOne (xl xr yl yr : QRat) (xln xrn yln yrn : NRat)
    (info4 : List Info4) (winMap : List (List PreWin))
    (b : BranchState) (ts : List TaggedTree) :
    runBranchList xl xr yl yr xln xrn yln yrn info4 winMap (expandOne winMap b) ts =
      runBranch xl xr yl yr xln xrn yln yrn info4 winMap b ts := by
  dsimp only [expandOne, runBranchList]
  cases ho : b.order with
  | nil => simp [List.foldl_cons, List.foldl_nil]
  | cons ij restOrder =>
    cases hr : b.remLeaves with
    | zero => simp [List.foldl_cons, List.foldl_nil]
    | succ rL =>
      have hflat : ∀ (α : Type) (l : List α) (f : α → List BranchState)
          (st : Option (List TaggedTree)),
          (l.flatMap f).foldl (fun s x => match s with
            | none => none
            | some c => runBranch xl xr yl yr xln xrn yln yrn info4 winMap x c) st =
          l.foldl (fun s a => match s with
            | none => none
            | some c => (f a).foldl (fun s2 x => match s2 with
              | none => none
              | some c2 => runBranch xl xr yl yr xln xrn yln yrn info4 winMap x c2) (some c))
            st := by
        intro α l f st
        induction l generalizing st with
        | nil => cases st <;> rfl
        | cons a as ih =>
          simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]
          cases st with
          | none => rw [foldl_match_none]; exact ih none
          | some c => exact ih _
      rw [hflat]
      conv =>
        rhs
        dsimp only [runBranch]
        rw [ho, hr, checkDfsGo.eq_def]
        dsimp -zeta only
      congr 1
      funext st p
      cases st with
      | none => exact (foldl_match_none _ _).symm
      | some c =>
        dsimp only
        rw [hflat]
        congr 1
        funext st2 pw
        cases st2 with
        | none => rfl
        | some c2 =>
          dsimp only
          by_cases hc : (if pw.hiStrict then nLe (nMin (1, 5 ^ ij.1 * 7 ^ ij.2) pw.hiHi)
              (nMax (3, 4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin)
            else nLt (nMin (1, 5 ^ ij.1 * 7 ^ ij.2) pw.hiHi)
              (nMax (3, 4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin)) = true
          · simp only [hc, ↓reduceIte]; rfl
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem runBranchList_expandOne_list (xl xr yl yr : QRat) (xln xrn yln yrn : NRat)
    (info4 : List Info4) (winMap : List (List PreWin))
    (bs : List BranchState) (ts : List TaggedTree) :
    runBranchList xl xr yl yr xln xrn yln yrn info4 winMap (bs.flatMap (expandOne winMap)) ts =
      runBranchList xl xr yl yr xln xrn yln yrn info4 winMap bs ts := by
  dsimp only [runBranchList]
  induction bs generalizing ts with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]
    have hb := runBranch_expandOne xl xr yl yr xln xrn yln yrn info4 winMap b ts
    dsimp only [runBranchList] at hb
    rw [hb]
    cases runBranch xl xr yl yr xln xrn yln yrn info4 winMap b ts with
    | none => rw [foldl_match_none, foldl_match_none]
    | some mid => exact ih mid

private theorem runBranchList_expandDepth (xl xr yl yr : QRat) (xln xrn yln yrn : NRat)
    (info4 : List Info4) (winMap : List (List PreWin))
    (depth : Nat) (bs : List BranchState) (ts : List TaggedTree) :
    runBranchList xl xr yl yr xln xrn yln yrn info4 winMap
      (expandDepth winMap depth bs) ts =
      runBranchList xl xr yl yr xln xrn yln yrn info4 winMap bs ts := by
  induction depth generalizing bs with
  | zero => rfl
  | succ d ih =>
    simp only [expandDepth]
    rw [ih, runBranchList_expandOne_list]

private theorem runBranchList_singleton (xl xr yl yr : QRat) (xln xrn yln yrn : NRat)
    (info4 : List Info4) (winMap : List (List PreWin))
    (b : BranchState) (ts : List TaggedTree) :
    runBranchList xl xr yl yr xln xrn yln yrn info4 winMap [b] ts =
      runBranch xl xr yl yr xln xrn yln yrn info4 winMap b ts := rfl

def optNilBool : Option (List TaggedTree) → Bool
  | some [] => true
  | _ => false

theorem checkDfs_eq_runBranchListE (epsRoot : Bool) (xl xr yl yr : QRat)
    (info4 : List Info4) (info3 : List Info3) (depth : Nat)
    (ts : List TaggedTree) :
    checkDfs epsRoot xl xr yl yr info4 info3 ts =
      optNilBool (runBranchList xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
        info4 (mkWinMap epsRoot xl xr yl yr info4 info3)
        (expandDepth (mkWinMap epsRoot xl xr yl yr info4 info3) depth [initBranch xl xr yl yr])
        ts) := by
  rw [runBranchList_expandDepth, runBranchList_singleton]
  unfold checkDfs runBranch initBranch
  generalize checkDfsGo = go
  have hwm : (allNodes.flatMap fun ij =>
      [(windowExprs ij false epsRoot info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr),
       (windowExprs ij true epsRoot info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr)]) =
      mkWinMap epsRoot xl xr yl yr info4 info3 := rfl
  dsimp only
  rw [hwm]
  cases go xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr) info4
      (mkWinMap epsRoot xl xr yl yr info4 info3) 0 6 fullOrder
      [LazyIneq.raw [⟨[(0, (-1, 1))], qNeg xl, true⟩,
                     ⟨[(0, (1, 1))], xr, false⟩,
                     ⟨[(1, (-1, 1))], qNeg yl, true⟩,
                     ⟨[(1, (1, 1))], yr, false⟩]] [] [] [] ts with
  | none => rfl
  | some l => cases l <;> rfl

theorem checkDfs_eq_runBranchList (xl xr yl yr : QRat)
    (info4 : List Info4) (info3 : List Info3) (depth : Nat)
    (ts : List TaggedTree) :
    checkDfs false xl xr yl yr info4 info3 ts =
      optNilBool (runBranchList xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
        info4 (mkWinMap false xl xr yl yr info4 info3)
        (expandDepth (mkWinMap false xl xr yl yr info4 info3) depth [initBranch xl xr yl yr])
        ts) :=
  checkDfs_eq_runBranchListE false xl xr yl yr info4 info3 depth ts

abbrev EarlyHead := Option (Nat × List (Nat × Nat))

def headEarly : List TaggedTree → EarlyHead
  | .early tidx pairs :: _ => some (tidx, pairs)
  | _ => none

def optIsSingletonEarly (tidx : Nat) (pairs : List (Nat × Nat)) :
    Option (List TaggedTree) → Bool
  | some [.early tidx' pairs'] => tidx' == tidx && pairs' == pairs
  | _ => false

def sliceCheck (xl xr yl yr : QRat) (xln xrn yln yrn : NRat) (info4 : List Info4)
    (winMap : List (List PreWin)) (bs : List BranchState)
    (start len nb : Nat) (bytes : List (List Nat))
    (myEarly nextEarly : EarlyHead) : Bool :=
  match decodeTrees nb bytes with
  | none => false
  | some ts =>
    !ts.isEmpty &&
    (headEarly ts == myEarly) &&
    match nextEarly with
    | none =>
      optNilBool (runBranchList xl xr yl yr xln xrn yln yrn info4 winMap
        ((bs.drop start).take len) ts)
    | some (tidx, pairs) =>
      optIsSingletonEarly tidx pairs
        (runBranchList xl xr yl yr xln xrn yln yrn info4 winMap
          ((bs.drop start).take len) (ts ++ [.early tidx pairs]))

def chunkSliceOkE (epsRoot : Bool) (ix iy depth start len nb : Nat) (bytes : List (List Nat))
    (myEarly nextEarly : EarlyHead) : Bool :=
  let xl := listGetD xBps ix (0, 1)
  let xr := listGetD xBps (ix + 1) (0, 1)
  let yl := listGetD yBps iy (0, 1)
  let yr := listGetD yBps (iy + 1) (0, 1)
  let info4 := listGetD xInfos ix []
  let info3 := listGetD yInfos iy []
  let winMap := mkWinMap epsRoot xl xr yl yr info4 info3
  let bs := expandDepth winMap depth [initBranch xl xr yl yr]
  sliceCheck xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
    info4 winMap bs start len nb bytes myEarly nextEarly

def chunkSliceOk (ix iy depth start len nb : Nat) (bytes : List (List Nat))
    (myEarly nextEarly : EarlyHead) : Bool :=
  chunkSliceOkE false ix iy depth start len nb bytes myEarly nextEarly

def expandLenOkE (epsRoot : Bool) (ix iy depth totalLen : Nat) : Bool :=
  let xl := listGetD xBps ix (0, 1)
  let xr := listGetD xBps (ix + 1) (0, 1)
  let yl := listGetD yBps iy (0, 1)
  let yr := listGetD yBps (iy + 1) (0, 1)
  let info4 := listGetD xInfos ix []
  let info3 := listGetD yInfos iy []
  let winMap := mkWinMap epsRoot xl xr yl yr info4 info3
  (expandDepth winMap depth [initBranch xl xr yl yr]).length == totalLen

def expandLenOk (ix iy depth totalLen : Nat) : Bool :=
  expandLenOkE false ix iy depth totalLen

def slicesChainOk (pos totalLen : Nat) (expectedEarly : EarlyHead) :
    List (Nat × Nat × EarlyHead × EarlyHead) → Bool
  | [] => pos == totalLen && expectedEarly == none
  | (s, len, myE, nextE) :: rest =>
    s == pos && decide (0 < len) &&
    (pos == 0 || myE == expectedEarly) &&
    slicesChainOk (pos + len) totalLen nextE rest

private theorem drop_drop_add {α : Type} (l : List α) (s n : Nat) :
    (l.drop s).drop n = l.drop (s + n) := by
  induction s generalizing l with
  | zero => simp
  | succ s ih =>
    cases l with
    | nil => simp
    | cons _ tl => simp only [List.drop_succ_cons, Nat.succ_add]; exact ih tl

private theorem take_drop_append {α : Type} (l : List α) (s n : Nat) :
    (l.drop s).take n ++ l.drop (s + n) = l.drop s := by
  rw [← drop_drop_add, List.take_append_drop]

private theorem noEarlyHead_of_headEarly_none {ts : List TaggedTree}
    (h : headEarly ts = none) : noEarlyHead ts = true := by
  cases ts with
  | nil => rfl
  | cons t _ =>
    cases t with
    | early _ _ => simp [headEarly] at h
    | leaf _ => rfl
    | split _ _ => rfl

private theorem headEarly_append_of_ne_nil {a b : List TaggedTree} (ha : a ≠ []) :
    headEarly (a ++ b) = headEarly a := by
  cases a with
  | nil => exact absurd rfl ha
  | cons t _ => cases t <;> rfl

private theorem exists_early_cons_of_headEarly_some {ts : List TaggedTree}
    {tidx : Nat} {pairs : List (Nat × Nat)}
    (h : headEarly ts = some (tidx, pairs)) :
    ∃ r, ts = .early tidx pairs :: r := by
  cases ts with
  | nil => simp [headEarly] at h
  | cons t r =>
    cases t with
    | leaf _ => simp [headEarly] at h
    | split _ _ => simp [headEarly] at h
    | early tidx' pairs' =>
      simp only [headEarly, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨r, rfl⟩

private theorem eq_some_nil_of_optNilBool {o : Option (List TaggedTree)}
    (h : optNilBool o = true) : o = some [] := by
  cases o with
  | none => simp [optNilBool] at h
  | some l =>
    cases l with
    | nil => rfl
    | cons _ _ => simp [optNilBool] at h

private theorem eq_some_singleton_early_of_optIsSingletonEarly
    {tidx : Nat} {pairs : List (Nat × Nat)} {o : Option (List TaggedTree)}
    (h : optIsSingletonEarly tidx pairs o = true) :
    o = some [.early tidx pairs] := by
  cases o with
  | none => simp [optIsSingletonEarly] at h
  | some l =>
    cases l with
    | nil => simp [optIsSingletonEarly] at h
    | cons t r =>
      cases r with
      | cons _ _ => simp [optIsSingletonEarly] at h
      | nil =>
        cases t with
        | leaf _ => simp [optIsSingletonEarly] at h
        | split _ _ => simp [optIsSingletonEarly] at h
        | early tidx' pairs' =>
          simp only [optIsSingletonEarly, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨rfl, rfl⟩
          rfl

abbrev ChunkSpec := Nat × Nat × Nat × List (List Nat) × EarlyHead × EarlyHead

private theorem exists_runBranchList_of_slices (xl xr yl yr : QRat)
    (xln xrn yln yrn : NRat) (info4 : List Info4) (winMap : List (List PreWin))
    (bs : List BranchState) (specs : List ChunkSpec)
    (pos : Nat) (expectedEarly : EarlyHead)
    (hcont : slicesChainOk pos bs.length expectedEarly
      (specs.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true)
    (hok : ∀ sp ∈ specs,
      sliceCheck xl xr yl yr xln xrn yln yrn info4 winMap bs
        sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1 sp.2.2.2.2.1 sp.2.2.2.2.2 = true) :
    ∃ ts, (pos = 0 ∨ headEarly ts = expectedEarly) ∧
      runBranchList xl xr yl yr xln xrn yln yrn info4 winMap (bs.drop pos) ts = some [] := by
  induction specs generalizing pos expectedEarly with
  | nil =>
    simp only [List.map_nil, slicesChainOk, Bool.and_eq_true, beq_iff_eq] at hcont
    refine ⟨[], Or.inr hcont.2.symm, ?_⟩
    rw [hcont.1, List.drop_length]; rfl
  | cons sp rest ih =>
    rcases sp with ⟨s, len, nb, bytes, myE, nextE⟩
    simp only [List.map_cons, slicesChainOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hcont
    rcases hcont with ⟨⟨⟨rfl, hlen_pos⟩, hmatch⟩, hcont_rest⟩
    have hhead := hok (s, len, nb, bytes, myE, nextE) List.mem_cons_self
    unfold sliceCheck at hhead
    cases hdec : decodeTrees nb bytes with
    | none => rw [hdec] at hhead; simp at hhead
    | some ts1 =>
      rw [hdec] at hhead
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        beq_iff_eq] at hhead
      rcases hhead with ⟨⟨hts1_ne, hts1_myE⟩, hrun1_bool⟩
      have hrest := ih (s + len) nextE hcont_rest
        (fun x hx => hok x (List.mem_cons_of_mem _ hx))
      rcases hrest with ⟨ts2, hts2_early, hrun2⟩
      have hts2_eq : headEarly ts2 = nextE := by
        rcases hts2_early with h0 | heq
        · omega
        · exact heq
      refine ⟨ts1 ++ ts2, ?_, ?_⟩
      · rcases hmatch with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (by rw [headEarly_append_of_ne_nil hts1_ne, hts1_myE])
      · rw [← take_drop_append bs s len]
        simp only [runBranchList, List.foldl_append]
        cases nextE with
        | none =>
          have hrun1 := eq_some_nil_of_optNilBool hrun1_bool
          have hno2 := noEarlyHead_of_headEarly_none hts2_eq
          have hstep := runBranchList_append xl xr yl yr xln xrn yln yrn info4 winMap
            ((bs.drop s).take len) ts1 ts2 [] hno2 hrun1
          dsimp only [runBranchList] at hstep
          rw [hstep, List.nil_append]
          exact hrun2
        | some ep =>
          rcases ep with ⟨tidx, pairs⟩
          have hrun1 := eq_some_singleton_early_of_optIsSingletonEarly hrun1_bool
          rcases exists_early_cons_of_headEarly_some hts2_eq with ⟨r2, rfl⟩
          have hstep := runBranchList_replace_tail xl xr yl yr xln xrn yln yrn info4 winMap
            ((bs.drop s).take len) ts1 [] (.early tidx pairs) r2 hrun1
          dsimp only [runBranchList, List.nil_append] at hstep
          rw [hstep]
          exact hrun2

theorem exists_checkDfs_of_slices_eps (epsRoot : Bool) (ix iy depth totalLen : Nat)
    (specs : List ChunkSpec)
    (hlen : expandLenOkE epsRoot ix iy depth totalLen = true)
    (hcont : slicesChainOk 0 totalLen none
      (specs.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true)
    (hchunks : ∀ sp ∈ specs,
      chunkSliceOkE epsRoot ix iy depth sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1 sp.2.2.2.2.1 sp.2.2.2.2.2 = true) :
    ∃ ts, checkDfs epsRoot (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
      (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))
      (listGetD xInfos ix []) (listGetD yInfos iy []) ts = true := by
  let xl := listGetD xBps ix (0, 1)
  let xr := listGetD xBps (ix + 1) (0, 1)
  let yl := listGetD yBps iy (0, 1)
  let yr := listGetD yBps (iy + 1) (0, 1)
  let info4 := listGetD xInfos ix []
  let info3 := listGetD yInfos iy []
  let winMap := mkWinMap epsRoot xl xr yl yr info4 info3
  let bs := expandDepth winMap depth [initBranch xl xr yl yr]
  have hlen_eq : bs.length = totalLen := beq_iff_eq.mp hlen
  rw [← hlen_eq] at hcont
  have hex := exists_runBranchList_of_slices xl xr yl yr (toNRat xl) (toNRat xr)
    (toNRat yl) (toNRat yr) info4 winMap bs specs 0 none hcont hchunks
  rcases hex with ⟨ts, _, hrun⟩
  refine ⟨ts, ?_⟩
  rw [checkDfs_eq_runBranchListE epsRoot xl xr yl yr info4 info3 depth ts]
  rw [List.drop_zero] at hrun
  rw [hrun]
  rfl

theorem exists_checkDfs_of_slices (ix iy depth totalLen : Nat)
    (specs : List ChunkSpec)
    (hlen : expandLenOk ix iy depth totalLen = true)
    (hcont : slicesChainOk 0 totalLen none
      (specs.map fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) = true)
    (hchunks : ∀ sp ∈ specs,
      chunkSliceOk ix iy depth sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1 sp.2.2.2.2.1 sp.2.2.2.2.2 = true) :
    ∃ ts, checkDfs false (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
      (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))
      (listGetD xInfos ix []) (listGetD yInfos iy []) ts = true :=
  exists_checkDfs_of_slices_eps false ix iy depth totalLen specs hlen hcont hchunks

end Erdos1062Closure
