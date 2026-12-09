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
public import Erdos1062.Ws43.Erdos1062ClosureCheck
public import Erdos1062.Ws43.Erdos1062Closure0
public import Erdos1062.Ws43.Erdos1062Closure1
public import Erdos1062.Ws43.Erdos1062Closure2
public import Erdos1062.Ws43.Erdos1062Closure3
public import Erdos1062.Ws43.Erdos1062Closure4
public import Erdos1062.Ws43.Erdos1062Closure5
public import Erdos1062.Ws43.Erdos1062Closure6
public import Erdos1062.Ws43.Erdos1062Closure7
public import Erdos1062.Ws43.Erdos1062ClosureGiant
public import Erdos1062.Ws43.Erdos1062ClosureSplitSmall
public import Erdos1062.Ws43.Erdos1062ClosureFast
public import Erdos1062.Ws43.Erdos1062Lower
public import Erdos1062.Ws43.Erdos1062Grid
public import Erdos1062.Ws43.Erdos1062LowerBridge1
public import Erdos1062.Ws43.Erdos1062LowerBridge2

/-!
# Erdős Problem 1062 — Lower Bound Bridge

Combines `Erdos1062Lower.base_range_succeeds` on `[1, T₀)` with the closure certificates
in `Erdos1062Closure0..7`, `Erdos1062ClosureGiant`, and `Erdos1062ClosureFast` on `[T₀, ∞)`
to prove `U_le_f : ∀ n ≥ 1, Erdos1062Grid.U n ≤ Erdos1062Grid.f n`.
-/


@[expose] public section

namespace Erdos1062LowerBridge

set_option Elab.async false

open Erdos1062Closure

/- ### Section 6: Global Closure Refutation & Cutoff Recursion Theorem -/

def allCertCells : List (Nat × Nat × Nat × Nat × List (List Nat)) :=
  shard0Cells ++ shard1Cells ++ shard2Cells ++ shard3Cells ++
  shard4Cells ++ shard5Cells ++ shard6Cells ++ shard7Cells

lemma allCertCells_map_hdr : allCertCells.map cellHdr = allCertHdrs := by
  simp only [allCertCells, allCertHdrs, List.map_append,
    shard0Hdrs_eq, shard1Hdrs_eq, shard2Hdrs_eq, shard3Hdrs_eq,
    shard4Hdrs_eq, shard5Hdrs_eq, shard6Hdrs_eq, shard7Hdrs_eq]

def allCertCovered : Bool :=
  certPairs0.all fun (ix, iy) =>
    (giantPairs.contains (ix, iy) || splitSmallPairs0.contains (ix, iy) ||
      allCertHdrs.any (fun h =>
        h.2.1 == ix && h.2.2 == iy && (h.1 == 0 || h.1 == 2))) &&
    (noEpsDep ix iy || splitSmallPairs1.contains (ix, iy) ||
      allCertHdrs.any (fun h =>
        h.2.1 == ix && h.2.2 == iy && (h.1 == 1 || h.1 == 2)))

theorem allCertCovered_ok : allCertCovered = true := by decide +kernel

lemma allCertCells_check : checkShard allCertCells = true := by
  simp only [allCertCells, checkShard, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨shard0_ok, shard1_ok⟩, shard2_ok⟩, shard3_ok⟩, shard4_ok⟩, shard5_ok⟩,
    shard6_ok⟩, shard7_ok⟩

lemma zero_ij_nodeIdx :
    (allNodes.filter (fun ij => ij.1 == 0)).map (fun ij => nodeIdx ij - 2) =
      [0, 1, 3, 6, 10, 15] := by decide +kernel

lemma checkDfs_noEpsDep {ix iy : Nat} (hnd : noEpsDep ix iy = true)
    (ts : List TaggedTree) :
    checkDfs true (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
      (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))
      (listGetD xInfos ix []) (listGetD yInfos iy []) ts =
    checkDfs false (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
      (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))
      (listGetD xInfos ix []) (listGetD yInfos iy []) ts := by
  have hwin : ∀ ij ∈ allNodes, ∀ p : Bool,
      windowExprs ij p true (listGetD xInfos ix []) (listGetD yInfos iy [])
        (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
        (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1)) =
      windowExprs ij p false (listGetD xInfos ix []) (listGetD yInfos iy [])
        (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
        (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1)) := by
    intro ij hij p
    unfold windowExprs
    by_cases h0 : ij.1 = 0
    · have hk : nodeIdx ij - 2 ∈ [0, 1, 3, 6, 10, 15] := by
        rw [← zero_ij_nodeIdx]
        exact List.mem_map.mpr ⟨ij, List.mem_filter.mpr ⟨hij, by simp [h0]⟩, rfl⟩
      have hq := List.all_eq_true.mp hnd (nodeIdx ij - 2) hk
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hq
      have h0b : (ij.1 == 0) = true := beq_iff_eq.mpr h0
      simp only [h0b, ↓reduceIte]
      rcases hq with hq4 | hq3
      · simp [hq4]
      · simp [hq3]
    · have h0b : (ij.1 == 0) = false := beq_false_of_ne h0
      simp only [h0b]
      rfl
  simp only [checkDfs]
  have hmap :
      (allNodes.flatMap fun ij =>
        [(windowExprs ij false true (listGetD xInfos ix []) (listGetD yInfos iy [])
            (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
            (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))).map
          (precomputeWin (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
            (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))),
         (windowExprs ij true true (listGetD xInfos ix []) (listGetD yInfos iy [])
            (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
            (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))).map
          (precomputeWin (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
            (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1)))]) =
      (allNodes.flatMap fun ij =>
        [(windowExprs ij false false (listGetD xInfos ix []) (listGetD yInfos iy [])
            (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
            (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))).map
          (precomputeWin (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
            (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))),
         (windowExprs ij true false (listGetD xInfos ix []) (listGetD yInfos iy [])
            (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
            (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))).map
          (precomputeWin (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
            (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1)))]) := by
    have hfm : ∀ (l : List (Nat × Nat)) (f g : Nat × Nat → List (List PreWin)),
        (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g := by
      intro l f g hfg
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.flatMap_cons, hfg a List.mem_cons_self,
          ih (fun x hx => hfg x (List.mem_cons_of_mem _ hx))]
    exact hfm allNodes _ _ (fun ij hij => by rw [hwin ij hij false, hwin ij hij true])
  rw [hmap]

lemma fastRefute21c_noEpsDep {ix iy : Nat} (hnd : noEpsDep ix iy = true) :
    fastRefute21c true (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
      (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))
      (listGetD xInfos ix []) (listGetD yInfos iy []) =
    fastRefute21c false (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
      (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))
      (listGetD xInfos ix []) (listGetD yInfos iy []) := by
  have hwin : ∀ ij ∈ allNodes, ∀ p : Bool,
      windowExprs ij p true (listGetD xInfos ix []) (listGetD yInfos iy [])
        (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
        (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1)) =
      windowExprs ij p false (listGetD xInfos ix []) (listGetD yInfos iy [])
        (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
        (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1)) := by
    intro ij hij p
    unfold windowExprs
    by_cases h0 : ij.1 = 0
    · have hk : nodeIdx ij - 2 ∈ [0, 1, 3, 6, 10, 15] := by
        rw [← zero_ij_nodeIdx]
        exact List.mem_map.mpr ⟨ij, List.mem_filter.mpr ⟨hij, by simp [h0]⟩, rfl⟩
      have hq := List.all_eq_true.mp hnd (nodeIdx ij - 2) hk
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hq
      have h0b : (ij.1 == 0) = true := beq_iff_eq.mpr h0
      simp only [h0b, ↓reduceIte]
      rcases hq with hq4 | hq3
      · simp [hq4]
      · simp [hq3]
    · have h0b : (ij.1 == 0) = false := beq_false_of_ne h0
      simp only [h0b]
      rfl
  simp only [fastRefute21c]
  have hmap :
      (allNodes.flatMap fun ij =>
        [(windowExprs ij false true (listGetD xInfos ix []) (listGetD yInfos iy [])
            (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
            (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))).map
          (precomputeWin (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
            (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))),
         (windowExprs ij true true (listGetD xInfos ix []) (listGetD yInfos iy [])
            (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
            (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))).map
          (precomputeWin (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
            (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1)))]) =
      (allNodes.flatMap fun ij =>
        [(windowExprs ij false false (listGetD xInfos ix []) (listGetD yInfos iy [])
            (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
            (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))).map
          (precomputeWin (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
            (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))),
         (windowExprs ij true false (listGetD xInfos ix []) (listGetD yInfos iy [])
            (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
            (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1))).map
          (precomputeWin (listGetD xBps ix (0, 1)) (listGetD xBps (ix + 1) (0, 1))
            (listGetD yBps iy (0, 1)) (listGetD yBps (iy + 1) (0, 1)))]) := by
    have hfm : ∀ (l : List (Nat × Nat)) (f g : Nat × Nat → List (List PreWin)),
        (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g := by
      intro l f g hfg
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.flatMap_cons, hfg a List.mem_cons_self,
          ih (fun x hx => hfg x (List.mem_cons_of_mem _ hx))]
    exact hfm allNodes _ _ (fun ij hij => by rw [hwin ij hij false, hwin ij hij true])
  rw [hmap]

lemma cutoffState_exact_spec {eps : Bool} {u : ℚ} (hu : 1 ≤ u) {p : Bool} {z : ℚ}
    {s5 s7 : Bool × ℚ}
    (h5 : Erdos1062Lower.cutoffState true (u / 5) = some s5)
    (h7 : Erdos1062Lower.cutoffState eps (u / 7) = some s7)
    (h : Erdos1062Lower.cutoffState eps u = some (p, z)) :
    (3 / 4 * u ≤ z ∧ z ≤ u) ∧ Erdos1062Lower.hp p z = Erdos1062Lower.kEps eps u ∧
      (if p == s5.1 then (4 : ℚ) else 6) * s5.2 ≤ z ∧
      (if p == s7.1 then (4 : ℚ) else 6) * s7.2 ≤ z ∧
      (p ≠ Erdos1062Lower.aStarParity u →
        Erdos1062Lower.tryParity eps u s5 s7 (Erdos1062Lower.aStarParity u) = none) ∧
      ∃ lam mu, Erdos1062Lower.levelSet p (Erdos1062Lower.kEps eps u) = some (lam, mu) ∧
        lam ≤ z ∧ z < mu ∧
        z = max (3 / 4 * u) (max lam (max
          ((if p == s5.1 then (4 : ℚ) else 6) * s5.2)
          ((if p == s7.1 then (4 : ℚ) else 6) * s7.2))) := by
  rw [Erdos1062Lower.cutoffState, dite_eq_right (not_lt.mpr hu)] at h
  dsimp only at h
  rw [h5, h7] at h
  dsimp only at h
  have htry_ex : ∀ q, Erdos1062Lower.tryParity eps u s5 s7 q = some (p, z) →
      (3 / 4 * u ≤ z ∧ z ≤ u) ∧ Erdos1062Lower.hp p z = Erdos1062Lower.kEps eps u ∧
      (if p == s5.1 then (4 : ℚ) else 6) * s5.2 ≤ z ∧
      (if p == s7.1 then (4 : ℚ) else 6) * s7.2 ≤ z ∧
      ∃ lam mu, Erdos1062Lower.levelSet p (Erdos1062Lower.kEps eps u) = some (lam, mu) ∧
        lam ≤ z ∧ z < mu ∧
        z = max (3 / 4 * u) (max lam (max
          ((if p == s5.1 then (4 : ℚ) else 6) * s5.2)
          ((if p == s7.1 then (4 : ℚ) else 6) * s7.2))) := by
    intro q hq
    have hsp := Erdos1062Lower.tryParity_spec hq
    rw [Erdos1062Lower.tryParity] at hq
    cases hls : Erdos1062Lower.levelSet q (Erdos1062Lower.kEps eps u) with
    | none => rw [hls] at hq; simp at hq
    | some lm =>
      rw [hls] at hq
      dsimp only at hq
      let c5 : ℚ := if q == s5.1 then 4 else 6
      let c7 : ℚ := if q == s7.1 then 4 else 6
      let z0 : ℚ := max (3 / 4 * u) (max lm.1 (max (c5 * s5.2) (c7 * s7.2)))
      change (if z0 ≤ u ∧ z0 < lm.2 then some (q, z0) else none) = some (p, z) at hq
      by_cases hcond : z0 ≤ u ∧ z0 < lm.2
      · rw [ite_eq_left hcond] at hq
        simp only [Option.some.injEq, Prod.mk.injEq] at hq
        rcases hq with ⟨rfl, rfl⟩
        refine ⟨hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2, lm.1, lm.2, hls,
          le_trans (le_max_left _ _) (le_max_right _ _), hcond.2, rfl⟩
      · rw [ite_eq_right hcond] at hq; simp at hq
  cases hpref : Erdos1062Lower.tryParity eps u s5 s7 (Erdos1062Lower.aStarParity u) with
  | some res =>
    rw [hpref] at h
    simp only [Option.some.injEq] at h
    subst h
    have ht := htry_ex _ hpref
    have hp_eq := (Erdos1062Lower.tryParity_spec hpref).1
    exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, fun hne => absurd hp_eq hne, ht.2.2.2.2⟩
  | none =>
    rw [hpref] at h
    dsimp only at h
    have ht := htry_ex _ h
    exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, fun _ => rfl, ht.2.2.2.2⟩

theorem cutoffState_succeeds :
    ∀ (eps : Bool) (u : ℚ), 1 ≤ u → (Erdos1062Lower.cutoffState eps u).isSome = true := by
  intro eps u hu1
  have hind : ∀ (n : ℕ) (eps : Bool) (u : ℚ), ⌊u⌋₊ = n → 1 ≤ u →
      (Erdos1062Lower.cutoffState eps u).isSome = true := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro eps u hfl hu1
      by_cases huT0 : u < (Erdos1062Lower.T0 : ℚ)
      · exact Erdos1062Lower.base_range_succeeds eps u hu1 huT0
      · have hT0_le : (Erdos1062Lower.T0 : ℚ) ≤ u := not_lt.mp huT0
        have hu_pos : 0 < u := by linarith
        have hT0_val : (Erdos1062Lower.T0 : ℚ) = 2 * 7 ^ 7 := by
          simp [Erdos1062Lower.T0]; norm_num
        have hsub_ok : ∀ (ij : Nat × Nat), 1 ≤ ij.1 + ij.2 → ij.1 + ij.2 ≤ 6 →
            ∀ eps', (Erdos1062Lower.cutoffState eps' (u * qVal (vNode ij))).isSome = true := by
          intro ij hge1 hle6 eps'
          have hden_ge2 : (2 : ℚ) ≤ (5 : ℚ) ^ ij.1 * (7 : ℚ) ^ ij.2 := by
            have h1 : 2 ≤ 5 ^ ij.1 * 7 ^ ij.2 := by
              rcases ij with ⟨a, b⟩
              dsimp only at hge1 ⊢
              cases a with
              | zero =>
                have h2 : 1 ≤ b := by omega
                have : 7 ≤ 7 ^ b := Nat.le_self_pow (by omega) 7
                simp; omega
              | succ a =>
                have : 5 ≤ 5 ^ (a + 1) := Nat.le_self_pow (by omega) 5
                have : 1 ≤ 7 ^ b := Nat.one_le_pow _ _ (by norm_num)
                nlinarith
            exact_mod_cast h1
          have hden_le : (5 : ℚ) ^ ij.1 * (7 : ℚ) ^ ij.2 ≤ 7 ^ 6 := by
            have h57 : 5 ^ ij.1 * 7 ^ ij.2 ≤ 7 ^ (ij.1 + ij.2) := by
              rw [pow_add]
              exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
            have h76 : 7 ^ (ij.1 + ij.2) ≤ 7 ^ 6 := Nat.pow_le_pow_right (by norm_num) hle6
            exact_mod_cast le_trans h57 h76
          have hu_sub_ge1 : 1 ≤ u * qVal (vNode ij) := by
            rw [vNode_val, mul_one_div, le_div_iff₀ (by positivity)]
            have : (1 : ℚ) * ((5 : ℚ) ^ ij.1 * (7 : ℚ) ^ ij.2) ≤ 2 * 7 ^ 7 := by linarith
            linarith
          have hfl_lt : ⌊u * qVal (vNode ij)⌋₊ < n := by
            rw [← hfl, vNode_val, mul_one_div]
            exact Erdos1062Lower.floor_div_lt_floor hu1 hden_ge2
          exact ih _ hfl_lt eps' (u * qVal (vNode ij)) rfl hu_sub_ge1
        by_contra hnot
        have hnone : Erdos1062Lower.cutoffState eps u = none := by
          cases hcs : Erdos1062Lower.cutoffState eps u with
          | none => rfl
          | some _ => rw [hcs] at hnot; simp at hnot
        let epsOf : Nat × Nat → Bool := fun ij => if ij.1 == 0 then eps else true
        have hsub_some : ∀ (ij : Nat × Nat) (hge1 : 1 ≤ ij.1 + ij.2) (hle6 : ij.1 + ij.2 ≤ 6),
            ∃ r : Bool × ℚ,
              Erdos1062Lower.cutoffState (epsOf ij) (u * qVal (vNode ij)) = some r := by
          intro ij hge1 hle6
          have hs := hsub_ok ij hge1 hle6 (epsOf ij)
          cases hcs : Erdos1062Lower.cutoffState (epsOf ij) (u * qVal (vNode ij)) with
          | none => rw [hcs] at hs; simp at hs
          | some r => exact ⟨r, rfl⟩
        let pOf : Nat × Nat → Bool := fun ij =>
          if h : 1 ≤ ij.1 + ij.2 ∧ ij.1 + ij.2 ≤ 6 then
            (Erdos1062Lower.cutoffState (epsOf ij) (u * qVal (vNode ij))).get
              (hsub_ok ij h.1 h.2 (epsOf ij)) |>.1
          else false
        let zOf : Nat × Nat → ℚ := fun ij =>
          if h : 1 ≤ ij.1 + ij.2 ∧ ij.1 + ij.2 ≤ 6 then
            (Erdos1062Lower.cutoffState (epsOf ij) (u * qVal (vNode ij))).get
              (hsub_ok ij h.1 h.2 (epsOf ij)) |>.2
          else 0
        have hget_eq : ∀ ij (hge1 : 1 ≤ ij.1 + ij.2) (hle6 : ij.1 + ij.2 ≤ 6),
            Erdos1062Lower.cutoffState (epsOf ij) (u * qVal (vNode ij)) =
              some (pOf ij, zOf ij) := by
          intro ij hge1 hle6
          have h16 : 1 ≤ ij.1 + ij.2 ∧ ij.1 + ij.2 ≤ 6 := ⟨hge1, hle6⟩
          simp only [pOf, zOf, dite_eq_left h16]
          exact (Option.some_get (hsub_ok ij hge1 hle6 (epsOf ij))).symm
        have h5_eq : Erdos1062Lower.cutoffState true (u / 5) = some (pOf (1, 0), zOf (1, 0)) := by
          have := hget_eq (1, 0) (by norm_num) (by norm_num)
          simpa [epsOf, vNode_val, div_eq_mul_inv] using this
        have h7_eq : Erdos1062Lower.cutoffState eps (u / 7) = some (pOf (0, 1), zOf (0, 1)) := by
          have := hget_eq (0, 1) (by norm_num) (by norm_num)
          simpa [epsOf, vNode_val, div_eq_mul_inv] using this
        have hroot : ∀ q : Bool, Erdos1062Lower.tryParity eps u
            (pOf (1, 0), zOf (1, 0)) (pOf (0, 1), zOf (0, 1)) q = none := by
          rw [Erdos1062Lower.cutoffState, dite_eq_right (not_lt.mpr hu1)] at hnone
          dsimp only at hnone
          rw [h5_eq, h7_eq] at hnone
          dsimp only at hnone
          cases hpref : Erdos1062Lower.tryParity eps u (pOf (1, 0), zOf (1, 0))
              (pOf (0, 1), zOf (0, 1)) (Erdos1062Lower.aStarParity u) with
          | some _ => rw [hpref] at hnone; simp at hnone
          | none =>
            rw [hpref] at hnone
            dsimp only at hnone
            intro q
            by_cases hq : q = Erdos1062Lower.aStarParity u
            · rw [hq]; exact hpref
            · have : q = !(Erdos1062Lower.aStarParity u) := by
                cases hq1 : q <;> cases hq2 : Erdos1062Lower.aStarParity u <;>
                  simp [hq1, hq2] at hq ⊢
              rw [this]; exact hnone
        -- Choose k4 = Nat.log 4 ⌊u⌋₊, k3 = Nat.log 3 ⌊u⌋₊
        set k4 := Nat.log 4 ⌊u⌋₊
        set k3 := Nat.log 3 ⌊u⌋₊
        have hk4_lo : 1 / 4 < (4 ^ k4 : ℚ) / u := by
          rw [div_lt_div_iff₀ (by norm_num) hu_pos]
          have hfl_lt : ⌊u⌋₊ < 4 ^ (k4 + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
          have hu_lt : u < 4 ^ (k4 + 1) := lt_of_lt_of_le (Nat.lt_floor_add_one u) (by
            exact_mod_cast hfl_lt)
          rw [pow_succ'] at hu_lt
          linarith
        have hk4_hi : (4 ^ k4 : ℚ) / u ≤ 1 := by
          rw [div_le_one hu_pos]
          have hfl_ge : 4 ^ k4 ≤ ⌊u⌋₊ := Nat.pow_log_le_self 4 (Nat.floor_pos.mpr hu1).ne'
          exact le_trans (by exact_mod_cast hfl_ge) (Nat.floor_le hu_pos.le)
        have hk3_lo : 1 / 3 < (3 ^ k3 : ℚ) / u := by
          rw [div_lt_div_iff₀ (by norm_num) hu_pos]
          have hfl_lt : ⌊u⌋₊ < 3 ^ (k3 + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
          have hu_lt : u < 3 ^ (k3 + 1) := lt_of_lt_of_le (Nat.lt_floor_add_one u) (by
            exact_mod_cast hfl_lt)
          rw [pow_succ'] at hu_lt
          linarith
        have hk3_hi : (3 ^ k3 : ℚ) / u ≤ 1 := by
          rw [div_le_one hu_pos]
          have hfl_ge : 3 ^ k3 ≤ ⌊u⌋₊ := Nat.pow_log_le_self 3 (Nat.floor_pos.mpr hu1).ne'
          exact le_trans (by exact_mod_cast hfl_ge) (Nat.floor_le hu_pos.le)
        have hxi := xInts_ok
        have hyi := yInts_ok
        simp only [xIntsOk, Bool.and_eq_true, beq_iff_eq] at hxi
        simp only [yIntsOk, Bool.and_eq_true, beq_iff_eq] at hyi
        rcases checkChain_mem xBps (1, 4) (1, 1)
            (fun q hq => by
              have h := List.all_eq_true.mp xBps_pos q hq
              simp only [decide_eq_true_eq] at h
              exact h.2)
            (by norm_num) (by norm_num) hxi.1.1.1 ((4 ^ k4 : ℚ) / u)
            (by simpa [qVal] using hk4_lo) (by simpa [qVal] using hk4_hi) with
          ⟨ix, hix_lt, hx_lo, hx_hi⟩
        rcases checkChain_mem yBps (1, 3) (1, 1)
            (fun q hq => by
              have h := List.all_eq_true.mp yBps_pos q hq
              simp only [decide_eq_true_eq] at h
              exact h.2)
            (by norm_num) (by norm_num) hyi.1.1.1 ((3 ^ k3 : ℚ) / u)
            (by simpa [qVal] using hk3_lo) (by simpa [qVal] using hk3_hi) with
          ⟨iy, hiy_lt, hy_lo, hy_hi⟩
        have hix48 : ix < 48 := by omega
        have hiy69 : iy < 69 := by omega
        set xl := listGetD xBps ix (0, 1)
        set xr := listGetD xBps (ix + 1) (0, 1)
        set yl := listGetD yBps iy (0, 1)
        set yr := listGetD yBps (iy + 1) (0, 1)
        set info4 := listGetD xInfos ix []
        set info3 := listGetD yInfos iy []
        have hxl_p : 0 < xl.1 ∧ 0 < xl.2 := by
          have hmem : xl ∈ xBps := by
            rw [show xl = xBps[ix]'(by omega) from listGetD_eq_getElem xBps ix (0, 1) (by omega)]
            exact List.getElem_mem _
          have h := List.all_eq_true.mp xBps_pos xl hmem
          simpa using h
        have hxr_p : 0 < xr.1 ∧ 0 < xr.2 := by
          have hmem : xr ∈ xBps := by
            rw [show xr = xBps[ix + 1]'(by omega) from
              listGetD_eq_getElem xBps (ix + 1) (0, 1) (by omega)]
            exact List.getElem_mem _
          have h := List.all_eq_true.mp xBps_pos xr hmem
          simpa using h
        have hyl_p : 0 < yl.1 ∧ 0 < yl.2 := by
          have hmem : yl ∈ yBps := by
            rw [show yl = yBps[iy]'(by omega) from listGetD_eq_getElem yBps iy (0, 1) (by omega)]
            exact List.getElem_mem _
          have h := List.all_eq_true.mp yBps_pos yl hmem
          simpa using h
        have hyr_p : 0 < yr.1 ∧ 0 < yr.2 := by
          have hmem : yr ∈ yBps := by
            rw [show yr = yBps[iy + 1]'(by omega) from
              listGetD_eq_getElem yBps (iy + 1) (0, 1) (by omega)]
            exact List.getElem_mem _
          have h := List.all_eq_true.mp yBps_pos yr hmem
          simpa using h
        have hchk4 : (List.range 21).all (fun k =>
            checkXIntNode (toNRat xl) (toNRat xr) (listGetD allNodes k (0, 0))
              (listGetD info4 k ⟨0, false, 0, false⟩)) = true := by
          have := List.all_eq_true.mp hxi.2 ix (List.mem_range.mpr hix48)
          simp only [Bool.and_eq_true] at this
          exact this.2
        have hchk3 : (List.range 21).all (fun k =>
            checkYIntNode (toNRat yl) (toNRat yr) (listGetD allNodes k (0, 0))
              (listGetD info3 k ⟨0, false, 0, false⟩)) = true := by
          have := List.all_eq_true.mp hyi.2 iy (List.mem_range.mpr hiy69)
          simp only [Bool.and_eq_true] at this
          exact this.2
        have hnodes : ∀ ij ∈ fullOrder,
            let u_ij := u * qVal (vNode ij)
            let eps_ij := if ij.1 == 0 then eps else true
            (3 / 4 * u_ij ≤ zOf ij ∧ zOf ij ≤ u_ij) ∧
            Erdos1062Lower.hp (pOf ij) (zOf ij) = Erdos1062Lower.kEps eps_ij u_ij ∧
            (ij.1 + ij.2 < 5 →
              (if pOf ij == pOf (ij.1 + 1, ij.2) then (4 : ℚ) else 6) *
                zOf (ij.1 + 1, ij.2) ≤ zOf ij ∧
              (if pOf ij == pOf (ij.1, ij.2 + 1) then (4 : ℚ) else 6) *
                zOf (ij.1, ij.2 + 1) ≤ zOf ij) ∧
            (ij.1 + ij.2 < 5 →
              pOf ij ≠ (listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩).p4 →
              Erdos1062Lower.tryParity eps_ij u_ij
                (pOf (ij.1 + 1, ij.2), zOf (ij.1 + 1, ij.2))
                (pOf (ij.1, ij.2 + 1), zOf (ij.1, ij.2 + 1))
                (listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩).p4 = none) ∧
            (ij.1 + ij.2 < 5 →
              ∃ lam mu, Erdos1062Lower.levelSet (pOf ij) (Erdos1062Lower.kEps eps_ij u_ij) =
                  some (lam, mu) ∧ lam ≤ zOf ij ∧ zOf ij < mu ∧
                zOf ij = max (3 / 4 * u_ij) (max lam (max
                  ((if pOf ij == pOf (ij.1 + 1, ij.2) then (4 : ℚ) else 6) *
                    zOf (ij.1 + 1, ij.2))
                  ((if pOf ij == pOf (ij.1, ij.2 + 1) then (4 : ℚ) else 6) *
                    zOf (ij.1, ij.2 + 1))))) := by
          intro ij hij_full
          have hij_all : ij ∈ allNodes := by
            have h := List.all_eq_true.mp fullOrder_sub_allNodes ij hij_full
            simp only [Bool.and_eq_true, List.contains_iff_mem] at h
            exact h.1
          have hsum : 1 ≤ ij.1 + ij.2 ∧ ij.1 + ij.2 ≤ 5 := by
            have h := List.all_eq_true.mp fullOrder_sum_range ij hij_full
            simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
          have hu_ij_ge10 : 10 ≤ u * qVal (vNode ij) := by
            have hden_le : (5 : ℚ) ^ ij.1 * (7 : ℚ) ^ ij.2 ≤ 7 ^ 5 := by
              have h57 : 5 ^ ij.1 * 7 ^ ij.2 ≤ 7 ^ (ij.1 + ij.2) := by
                rw [pow_add]
                exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
              exact_mod_cast le_trans h57 (Nat.pow_le_pow_right (by norm_num) hsum.2)
            rw [vNode_val, mul_one_div, le_div_iff₀ (by positivity)]
            linarith
          have hu_ij_ge1 : 1 ≤ u * qVal (vNode ij) := by linarith
          have hc5_eq : Erdos1062Lower.cutoffState true (u * qVal (vNode ij) / 5) =
              some (pOf (ij.1 + 1, ij.2), zOf (ij.1 + 1, ij.2)) := by
            have := hget_eq (ij.1 + 1, ij.2) (by omega) (by omega)
            have huv : u * qVal (vNode ij) / 5 = u * qVal (vNode (ij.1 + 1, ij.2)) := by
              simp only [vNode_val, pow_succ']; ring
            simpa [epsOf, huv] using this
          have hc7_eq : Erdos1062Lower.cutoffState (epsOf ij) (u * qVal (vNode ij) / 7) =
              some (pOf (ij.1, ij.2 + 1), zOf (ij.1, ij.2 + 1)) := by
            have := hget_eq (ij.1, ij.2 + 1) (by omega) (by omega)
            have huv : u * qVal (vNode ij) / 7 = u * qVal (vNode (ij.1, ij.2 + 1)) := by
              simp only [vNode_val, pow_succ']; ring
            simpa [epsOf, huv] using this
          have hsp := cutoffState_exact_spec hu_ij_ge1 hc5_eq hc7_eq
            (hget_eq ij hsum.1 (by omega))
          have hp4_eq : (listGetD info4 (nodeIdx ij - 2) ⟨0, false, 0, false⟩).p4 =
              Erdos1062Lower.aStarParity (u * qVal (vNode ij)) := by
            rcases List.mem_iff_getElem.mp hij_all with ⟨k, hk_lt, rfl⟩
            have hk21 : k < 21 := by simpa [allNodes_len] using hk_lt
            have hnidx := List.all_eq_true.mp allNodes_nodeIdx k (List.mem_range.mpr hk21)
            simp only [beq_iff_eq] at hnidx
            have hget : allNodes[k] = listGetD allNodes k (0, 0) :=
              (listGetD_eq_getElem allNodes k (0, 0) hk_lt).symm
            rw [← hget] at hnidx
            have hk_eq : nodeIdx allNodes[k] - 2 = k := by omega
            have hc4 := List.all_eq_true.mp hchk4 k (List.mem_range.mpr hk21)
            rw [← hget] at hc4
            have hp4 := (checkXIntNode_sound hxl_p hxr_p hx_lo hx_hi hu_pos hu_ij_ge10 hc4).2.2.1
            exact (congrArg (fun idx => (listGetD info4 idx ⟨0, false, 0, false⟩).p4) hk_eq).trans
              hp4
          refine ⟨hsp.1, hsp.2.1, fun _ => ⟨hsp.2.2.1, hsp.2.2.2.1⟩, fun _ hne => ?_,
            fun _ => hsp.2.2.2.2.2⟩
          rw [hp4_eq] at hne ⊢
          exact hsp.2.2.2.2.1 hne
        by_cases hcert : certPairs0.contains (ix, iy)
        · have hcov := List.all_eq_true.mp allCertCovered_ok (ix, iy)
            (by simpa [List.contains_iff_mem] using hcert)
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hcov
          have hex0 : ∃ ts, checkDfs false xl xr yl yr info4 info3 ts = true := by
            rcases hcov.1 with (hg | hsp0) | hsmall
            · exact giantCells_ok (ix, iy) (by simpa [List.contains_iff_mem] using hg)
            · exact splitSmall0_ok (ix, iy) (by simpa [List.contains_iff_mem] using hsp0)
            · rw [← allCertCells_map_hdr, List.any_map] at hsmall
              rcases List.any_eq_true.mp hsmall with ⟨c, hc_mem, hc_prop⟩
              simp only [Function.comp_apply, cellHdr, Bool.and_eq_true, Bool.or_eq_true,
                beq_iff_eq] at hc_prop
              rcases hc_prop with ⟨⟨hc_ix, hc_iy⟩, hc_ef⟩
              have hc_chk := List.all_eq_true.mp allCertCells_check c hc_mem
              dsimp only at hc_chk
              rw [hc_ix, hc_iy] at hc_chk
              cases hd : decodeTrees c.2.2.2.1 c.2.2.2.2 with
              | none => rw [hd] at hc_chk; simp at hc_chk
              | some ts =>
                rw [hd] at hc_chk
                refine ⟨ts, ?_⟩
                rcases hc_ef with h0 | h2
                · rw [h0] at hc_chk; simpa using hc_chk
                · rw [h2] at hc_chk
                  simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
                    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc_chk
                  exact hc_chk.1
          cases eps with
          | false =>
            rcases hex0 with ⟨ts, hdfs⟩
            exact checkDfs_sound false xl xr yl yr info4 info3 ts u k4 k3 pOf zOf
              hu_pos hT0_le hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi
              hchk4 hchk3 hnodes hroot hdfs
          | true =>
            have hdfs : ∃ ts, checkDfs true xl xr yl yr info4 info3 ts = true := by
              rcases hcov.2 with (hnd | hsp1) | h12
              · rcases hex0 with ⟨ts, hdfs0⟩
                exact ⟨ts, by rw [checkDfs_noEpsDep hnd ts]; exact hdfs0⟩
              · exact splitSmall1_ok (ix, iy) (by simpa [List.contains_iff_mem] using hsp1)
              · rw [← allCertCells_map_hdr, List.any_map] at h12
                rcases List.any_eq_true.mp h12 with ⟨c, hc_mem, hc_prop⟩
                simp only [Function.comp_apply, cellHdr, Bool.and_eq_true, Bool.or_eq_true,
                  beq_iff_eq] at hc_prop
                rcases hc_prop with ⟨⟨hc_ix, hc_iy⟩, hc_ef⟩
                have hc_chk := List.all_eq_true.mp allCertCells_check c hc_mem
                dsimp only at hc_chk
                rw [hc_ix, hc_iy] at hc_chk
                cases hd : decodeTrees c.2.2.2.1 c.2.2.2.2 with
                | none => rw [hd] at hc_chk; simp at hc_chk
                | some ts =>
                  rw [hd] at hc_chk
                  refine ⟨ts, ?_⟩
                  rcases hc_ef with h1 | h2
                  · rw [h1] at hc_chk; simpa using hc_chk
                  · rw [h2] at hc_chk
                    simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
                      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc_chk
                    exact hc_chk.2
            rcases hdfs with ⟨ts, hts⟩
            exact checkDfs_sound true xl xr yl yr info4 info3 ts u k4 k3 pOf zOf
              hu_pos hT0_le hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi
              hchk4 hchk3 hnodes hroot hts
        · have hfc := fastCells_ok
          simp only [fastCellsOptOk] at hfc
          have h1 := List.all_eq_true.mp hfc ix (List.mem_range.mpr hix48)
          simp only [fastRowOk] at h1
          have h2 := List.all_eq_true.mp h1 iy (List.mem_range.mpr hiy69)
          have hcert_f : certPairs0.contains (ix, iy) = false := Bool.eq_false_iff.mpr hcert
          simp only [hcert_f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            Bool.or_eq_true] at h2
          have hfast : fastRefute21c eps xl xr yl yr info4 info3 = true := by
            cases eps
            · exact h2.1
            · rcases h2.2 with hnd | ht
              · rw [fastRefute21c_noEpsDep hnd]
                exact h2.1
              · exact ht
          exact fastRefuteProp_sound eps xl xr yl yr info4 info3 u k4 k3 pOf zOf
            hu_pos hT0_le hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi
            hchk4 hchk3 hnodes hroot hfast
  exact hind ⌊u⌋₊ eps u rfl hu1

/- ### Section 7: Bridge to `Erdos1062Lower.lemma_4_2` and `Erdos1062Grid` -/

theorem U_val_le_f : ∀ n ≥ 1, Erdos1062Lower.U_val n ≤ Erdos1062Lower.f n :=
  Erdos1062Lower.lemma_4_2 cutoffState_succeeds

lemma f_eq (n : ℕ) : Erdos1062Lower.f n = Erdos1062Grid.f n := rfl

lemma floor_logb_rat {b : ℕ} (hb : 1 < b) {x : ℚ} (hx : 1 ≤ x) :
    ⌊Real.logb (b : ℝ) (x : ℝ)⌋₊ = Nat.log b ⌊x⌋₊ := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  set k := Nat.log b ⌊x⌋₊
  have hfl_ge : b ^ k ≤ ⌊x⌋₊ := Nat.pow_log_le_self b (Nat.floor_pos.mpr hx).ne'
  have hfl_lt : ⌊x⌋₊ < b ^ (k + 1) := Nat.lt_pow_succ_log_self hb _
  have hx_lo : (b : ℝ) ^ k ≤ (x : ℝ) := by
    have : (b ^ k : ℚ) ≤ x := le_trans (by exact_mod_cast hfl_ge) (Nat.floor_le (by linarith))
    exact_mod_cast this
  have hx_hi : (x : ℝ) < (b : ℝ) ^ (k + 1) := by
    have : x < (b ^ (k + 1) : ℚ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hfl_lt)
    exact_mod_cast this
  exact Erdos1062Grid.floor_logb_eq hb1 hx1 hx_lo hx_hi

lemma inE_iff_mem_E {x : ℚ} (hx : 1 ≤ x) :
    Erdos1062Lower.inE x = true ↔ (x : ℝ) ∈ Erdos1062Grid.E := by
  rw [Erdos1062Lower.inE, ite_eq_right (not_lt.mpr hx)]
  simp only [decide_eq_true_eq]
  set j := Nat.log 4 ⌊x⌋₊
  set b := Nat.log 3 ⌊x⌋₊
  have hfl_pos : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hj_lt : (x : ℝ) < (4 : ℝ) ^ (j + 1) := by
    have h : ⌊x⌋₊ < 4 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hq : x < (4 ^ (j + 1) : ℚ) := lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast h)
    exact_mod_cast hq
  have hb_lt : (x : ℝ) < (3 : ℝ) ^ (b + 1) := by
    have h : ⌊x⌋₊ < 3 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hq : x < (3 ^ (b + 1) : ℚ) := lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast h)
    exact_mod_cast hq
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨Set.mem_iUnion.mpr ⟨j, by exact_mod_cast h1, hj_lt⟩,
      Set.mem_iUnion.mpr ⟨b, by exact_mod_cast h2, hb_lt⟩⟩
  · intro ⟨hE4, hE3⟩
    rcases Set.mem_iUnion.mp hE4 with ⟨j', hj'_lo, hj'_hi⟩
    rcases Set.mem_iUnion.mp hE3 with ⟨b', hb'_lo, hb'_hi⟩
    have hj_eq : j' = j := by
      have hj'_fl : 4 ^ j' ≤ ⌊x⌋₊ := Nat.le_floor (by
        have h1 : (4 : ℝ) ^ j' ≤ (x : ℝ) := by
          linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ j' by positivity]
        have h2 : ((4 ^ j' : ℕ) : ℝ) ≤ (x : ℝ) := by push_cast; exact h1
        exact_mod_cast h2)
      have hj'_hi_fl : ⌊x⌋₊ < 4 ^ (j' + 1) := by
        rw [Nat.floor_lt (by linarith)]
        exact_mod_cast hj'_hi
      exact le_antisymm (Nat.le_log_of_pow_le (by norm_num) hj'_fl)
        (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hfl_pos.ne' hj'_hi_fl))
    have hb_eq : b' = b := by
      have hb'_fl : 3 ^ b' ≤ ⌊x⌋₊ := Nat.le_floor (by
        have h1 : (3 : ℝ) ^ b' ≤ (x : ℝ) := by
          linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ b' by positivity]
        have h2 : ((3 ^ b' : ℕ) : ℝ) ≤ (x : ℝ) := by push_cast; exact h1
        exact_mod_cast h2)
      have hb'_hi_fl : ⌊x⌋₊ < 3 ^ (b' + 1) := by
        rw [Nat.floor_lt (by linarith)]
        exact_mod_cast hb'_hi
      exact le_antisymm (Nat.le_log_of_pow_le (by norm_num) hb'_fl)
        (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hfl_pos.ne' hb'_hi_fl))
    subst hj_eq hb_eq
    exact ⟨by exact_mod_cast hj'_lo, by exact_mod_cast hb'_lo⟩

lemma inB_iff_mem_B {x : ℚ} (hx : 1 ≤ x) :
    Erdos1062Lower.inB x = true ↔ (x : ℝ) ∈ Erdos1062Grid.B := by
  by_cases hx10 : x < 10
  · rw [Erdos1062Lower.inB, ite_eq_left hx10]
    simp only [Bool.false_eq_true, false_iff]
    intro ⟨hB3, _⟩
    rcases Set.mem_iUnion.mp hB3 with ⟨b, hb_lo, _⟩
    have : (10 : ℝ) ≤ 10 * (3 : ℝ) ^ b := by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
      linarith
    have : (10 : ℝ) ≤ (x : ℝ) := le_trans this hb_lo
    exact not_lt.mpr (by exact_mod_cast this) hx10
  · have hge10 : 10 ≤ x := not_lt.mp hx10
    rw [Erdos1062Lower.inB, ite_eq_right hx10]
    simp only [decide_eq_true_eq]
    set b := Nat.log 3 ⌊x / 10⌋₊
    set j := Nat.log 4 ⌊x⌋₊
    have hfl10_pos : 0 < ⌊x / 10⌋₊ := Nat.floor_pos.mpr (by linarith)
    have hfl_pos : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
    constructor
    · intro ⟨h1, h2, h3, h4⟩
      have h4r : (x : ℝ) < 5 / 4 * (4 : ℝ) ^ j := by
        have hq : ((x : ℚ) : ℝ) < ((5 / 4 * (4 : ℚ) ^ j : ℚ) : ℝ) := by exact_mod_cast h4
        simpa using hq
      exact ⟨Set.mem_iUnion.mpr ⟨b, by exact_mod_cast h1, by exact_mod_cast h2⟩,
        Set.mem_iUnion.mpr ⟨j, by exact_mod_cast h3, h4r⟩⟩
    · intro ⟨hB3, hB4⟩
      rcases Set.mem_iUnion.mp hB3 with ⟨b', hb'_lo, hb'_hi⟩
      rcases Set.mem_iUnion.mp hB4 with ⟨j', hj'_lo, hj'_hi⟩
      have hb_eq : b' = b := by
        have h1 : 3 ^ b' ≤ ⌊x / 10⌋₊ := Nat.le_floor (by
          have h0 : (3 : ℝ) ^ b' ≤ (x : ℝ) / 10 := by linarith
          have h2 : ((3 ^ b' : ℕ) : ℝ) ≤ ((x / 10 : ℚ) : ℝ) := by push_cast; exact h0
          exact_mod_cast h2)
        have h2 : ⌊x / 10⌋₊ < 3 ^ (b' + 1) := by
          rw [Nat.floor_lt (by linarith)]
          have : (x : ℝ) / 10 < 12 / 10 * (3 : ℝ) ^ b' := by linarith
          have : (x : ℝ) / 10 < (3 : ℝ) ^ (b' + 1) := by
            rw [pow_succ']; linarith [show (0 : ℝ) < (3 : ℝ) ^ b' by positivity]
          exact_mod_cast this
        exact le_antisymm (Nat.le_log_of_pow_le (by norm_num) h1)
          (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hfl10_pos.ne' h2))
      have hj_eq : j' = j := by
        have h1 : 4 ^ j' ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hj'_lo)
        have h2 : ⌊x⌋₊ < 4 ^ (j' + 1) := by
          rw [Nat.floor_lt (by linarith)]
          have : (x : ℝ) < (4 : ℝ) ^ (j' + 1) := by
            rw [pow_succ']; linarith [show (0 : ℝ) < (4 : ℝ) ^ j' by positivity]
          exact_mod_cast this
        exact le_antisymm (Nat.le_log_of_pow_le (by norm_num) h1)
          (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hfl_pos.ne' h2))
      subst hb_eq hj_eq
      have hj4q : x < 5 / 4 * (4 : ℚ) ^ j := by
        have hq : ((x : ℚ) : ℝ) < ((5 / 4 * (4 : ℚ) ^ j : ℚ) : ℝ) := by
          push_cast; exact hj'_hi
        exact_mod_cast hq
      exact ⟨by exact_mod_cast hb'_lo, by exact_mod_cast hb'_hi,
        by exact_mod_cast hj'_lo, hj4q⟩

lemma U_val_eq_U (n : ℕ) : Erdos1062Lower.U_val n = Erdos1062Grid.U n := by
  classical
  simp only [Erdos1062Lower.U_val, Erdos1062Grid.U]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_icc := (Finset.mem_filter.mp hm).1
  rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, hmn⟩
  have hx : (1 : ℚ) ≤ (n : ℚ) / m := by
    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < m))]
    exact_mod_cast (by omega : 1 * m ≤ n)
  have hR : Erdos1062Lower.R_val ((n : ℚ) / m) = Erdos1062Grid.R (((n : ℚ) / m : ℚ) : ℝ) := by
    rw [Erdos1062Lower.R_val, Erdos1062Grid.R, ite_eq_right (not_lt.mpr hx),
      ite_eq_right (not_lt.mpr (by exact_mod_cast hx : (1 : ℝ) ≤ ((n : ℚ) / m : ℚ)))]
    have hl4 := floor_logb_rat (b := 4) (by norm_num) hx
    have hl3 := floor_logb_rat (b := 3) (by norm_num) hx
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h4] at hl4; rw [h3] at hl3
    rw [hl4, hl3]
    congr 1
    by_cases hE : Erdos1062Lower.inE ((n : ℚ) / m) = true
    · rw [ite_eq_left hE, ite_eq_left ((inE_iff_mem_E hx).mp hE)]
    · rw [ite_eq_right hE, ite_eq_right (fun h => hE ((inE_iff_mem_E hx).mpr h))]
  have hB : (if Erdos1062Lower.inB ((n : ℚ) / m) = true then 1 else 0) =
      (if (((n : ℚ) / m : ℚ) : ℝ) ∈ Erdos1062Grid.B then 1 else 0) := by
    by_cases h : Erdos1062Lower.inB ((n : ℚ) / m) = true
    · rw [ite_eq_left h, ite_eq_left ((inB_iff_mem_B hx).mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((inB_iff_mem_B hx).mpr h'))]
  push_cast at hR hB ⊢
  rw [hR, hB]

theorem U_le_f : ∀ n ≥ 1, Erdos1062Grid.U n ≤ Erdos1062Grid.f n := by
  intro n hn
  rw [← U_val_eq_U n, ← f_eq n]
  exact U_val_le_f n hn


end Erdos1062LowerBridge
