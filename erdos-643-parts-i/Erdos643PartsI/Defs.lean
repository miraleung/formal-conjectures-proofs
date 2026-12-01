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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Shared Definitions and Basic API for Erdős Problem 643 (Part i)
-/

@[expose] public section

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- Every edge has exactly `r` vertices. -/
def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

/-- Two distinct disjoint pairs of edges with the same union. -/
def HasRepeatedDisjointUnion (H : Finset (Finset V)) : Prop :=
  ∃ A ∈ H, ∃ B ∈ H, ∃ C ∈ H, ∃ D ∈ H,
    Disjoint A B ∧ Disjoint C D ∧ A ∪ B = C ∪ D ∧
    A ≠ B ∧ C ≠ D ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D

end Finset

namespace Hypergraph

open scoped Classical in
/-- Maximum number of edges among `r`-uniform families satisfying `P` on `n` labeled vertices.
The value is zero if no family is admissible. -/
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

end Hypergraph

namespace Erdos643

open Filter Asymptotics

/-- The least number of edges forcing two distinct disjoint pairs with the same union.
It is one more than the maximum size of an avoiding family. -/
noncomputable def forcingThreshold (n t : ℕ) : ℕ :=
  Hypergraph.extremalNumber n t (fun H ↦ ¬ H.HasRepeatedDisjointUnion) + 1

/-- Closed-form asymptotic answer for `erdos_643.parts.i`:
$n$ for $t = 1$, $\frac{1}{2} n^{3/2}$ for $t = 2$, and $\binom{n}{t - 1}$ for $t \ge 3$. -/
noncomputable def erdos_643.parts.i.answer (t n : ℕ) : ℝ :=
  match t with
  | 1 => (n : ℝ)
  | 2 => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)
  | _ => (n.choose (t - 1) : ℝ)

/-- The largest avoiding family attains the value one below the forcing threshold. -/
theorem exists_avoiding_maximizer (n t : ℕ) :
    ∃ H : Finset (Finset (Fin n)), H.IsUniform t ∧ ¬ H.HasRepeatedDisjointUnion ∧
      H.card + 1 = forcingThreshold n t := by
  classical
  let S := ((Finset.univ : Finset (Fin n)).powersetCard t).powerset.filter
    fun H ↦ ¬ H.HasRepeatedDisjointUnion
  have hne : S.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [S, Finset.HasRepeatedDisjointUnion]
  obtain ⟨H, hH, hmax⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  have hmem := Finset.mem_filter.1 hH
  refine ⟨H, ?_, hmem.2, ?_⟩
  · intro e he
    exact (Finset.mem_powersetCard.1 (Finset.mem_powerset.1 hmem.1 he)).2
  · unfold forcingThreshold
    apply congrArg (fun k : ℕ ↦ k + 1)
    calc
      H.card = S.sup Finset.card := hmax.symm
      _ = Hypergraph.extremalNumber n t (fun H ↦ ¬ H.HasRepeatedDisjointUnion) := by
        unfold Hypergraph.extremalNumber
        congr 1
        ext K
        simp [S]

/-- A bound is at least the forcing threshold exactly when every uniform family with that
many edges contains the forbidden four-edge configuration. -/
theorem forcingThreshold_le_iff (n t m : ℕ) :
    forcingThreshold n t ≤ m ↔
      ∀ H : Finset (Finset (Fin n)), H.IsUniform t →
        m ≤ H.card → H.HasRepeatedDisjointUnion := by
  classical
  constructor
  · intro hm H hHt hcard
    by_contra hfree
    have hmem : H ∈ ((Finset.univ : Finset (Fin n)).powersetCard t).powerset.filter
        (fun H ↦ ¬ H.HasRepeatedDisjointUnion) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, hfree⟩
      intro e he
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hHt e he⟩
    have hmax : H.card < forcingThreshold n t := by
      unfold forcingThreshold
      apply Nat.lt_succ_of_le
      unfold Hypergraph.extremalNumber
      apply Finset.le_sup
      simpa using hmem
    omega
  · intro hm
    obtain ⟨H, hHt, hfree, hmax⟩ := exists_avoiding_maximizer n t
    by_contra hlt
    exact hfree (hm H hHt (by omega))

/-- When no edge of size $t$ fits in the ground set, the threshold is one. -/
theorem forcingThreshold_eq_one_of_lt {n t : ℕ} (h : n < t) :
    forcingThreshold n t = 1 := by
  classical
  have hempty : (Finset.univ : Finset (Fin n)).powersetCard t = ∅ :=
    Finset.powersetCard_eq_empty.2 (by simpa using h)
  simp [forcingThreshold, Hypergraph.extremalNumber, hempty, Finset.HasRepeatedDisjointUnion]

end Erdos643
