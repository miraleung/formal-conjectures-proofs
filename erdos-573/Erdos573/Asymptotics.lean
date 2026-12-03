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

public import Erdos573.Counting
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Erdos573Clean

open Filter Asymptotics SimpleGraph

/-- Surjective `ZMod 659`-linear functional on `GaloisField 659 (h + 1)`. -/
private noncomputable def exists_surj_linear (h : ℕ) :
    { φ : GaloisField 659 (h + 1) →ₗ[ZMod 659] ZMod 659 // Function.Surjective φ } := by
  let K := GaloisField 659 (h + 1)
  let b := Module.Free.chooseBasis (ZMod 659) K
  have hne : Nonempty (Module.Free.ChooseBasisIndex (ZMod 659) K) := b.index_nonempty
  let i₀ := Classical.arbitrary (Module.Free.ChooseBasisIndex (ZMod 659) K)
  refine ⟨b.coord i₀, fun c => ⟨c • b i₀, ?_⟩⟩
  rw [map_smul, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- Transporting a `cycleGraph k`-free graph along a vertex equivalence preserves `Free`. -/
private lemma free_of_equiv {α β : Type*} {G : SimpleGraph α} {k : ℕ}
    (e : α ≃ β) (hfree : (cycleGraph k).Free G) :
    (cycleGraph k).Free (G.map e.toEmbedding) := by
  intro ⟨f⟩
  apply hfree
  refine ⟨⟨⟨fun i => e.symm (f i), ?_⟩, fun i j hij => f.injective (e.symm.injective hij)⟩⟩
  intro u v huv
  have hadj : (G.map e.toEmbedding).Adj (f u) (f v) := f.toHom.map_adj huv
  rw [SimpleGraph.map_adj] at hadj
  rcases hadj with ⟨a, b, hab, ha, hb⟩
  have h1 : e.symm (f u) = a := by simp [← ha]
  have h2 : e.symm (f v) = b := by simp [← hb]
  rw [h1, h2]
  exact hab

/-- Transporting a finite graph along a vertex equivalence preserves `edgeFinset.card`. -/
private lemma card_edgeFinset_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G : SimpleGraph α) [DecidableRel G.Adj]
    (e : α ≃ β) [DecidableRel (G.map e.toEmbedding).Adj] :
    (G.map e.toEmbedding).edgeFinset.card = G.edgeFinset.card := by
  refine Finset.card_bij (fun x _ => Sym2.map e.symm x) ?_ ?_ ?_
  · intro x hx
    induction x using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hx
      rw [SimpleGraph.map_adj] at hx
      rcases hx with ⟨a, b, hab, ha, hb⟩
      have h1 : e.symm u = a := by simp [← ha]
      have h2 : e.symm v = b := by simp [← hb]
      simpa [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, h1, h2] using hab
  · intro x₁ _ x₂ _ h
    have hinj : Function.Injective (Sym2.map e.symm) := Sym2.map.injective e.symm.injective
    exact hinj h
  · intro x hx
    induction x using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hx
      refine ⟨s(e a, e b), ?_, ?_⟩
      · simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        rw [SimpleGraph.map_adj]
        exact ⟨a, b, hx, rfl, rfl⟩
      · simp [Sym2.map_mk]

/-- Lower bound on any `{C_3, C_4}`-free extremal function at `n = (1307 * 659^h - 1) * 659^(h+1)`. -/
lemma extremal_lower_bound (ex : ℕ → ℕ)
    (hex : ∀ n (G : SimpleGraph (Fin n)), ∀ [DecidableRel G.Adj],
      (∀ k ∈ ({3, 4} : Set ℕ), (cycleGraph k).Free G) → G.edgeFinset.card ≤ ex n)
    (h : ℕ) :
    (428875 * (659 ^ h) ^ 2 - 658 * 659 ^ h) * 659 ^ (h + 1) ≤
      ex ((1307 * 659 ^ h - 1) * 659 ^ (h + 1)) := by
  let K := GaloisField 659 (h + 1)
  let : Fintype K := Fintype.ofFinite K
  let : DecidableEq K := Classical.decEq K
  have hKcard : Fintype.card K = 659 ^ (h + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 659 (h + 1) (Nat.succ_ne_zero h)
  obtain ⟨φ, hφ⟩ := exists_surj_linear h
  have hr_eq : (fiber K φ 0).card = 659 ^ h := by
    have h1 : Fintype.card K = 659 * (fiber K φ 0).card := card_eq_659_mul_fiber hφ
    have h2 : 659 ^ (h + 1) = 659 * 659 ^ h := by simp [pow_succ']
    omega
  have hn_eq : Fintype.card (Vertex K φ) = (1307 * 659 ^ h - 1) * 659 ^ (h + 1) := by
    rw [vertex_card hφ, hr_eq, hKcard]
  let e : Vertex K φ ≃ Fin ((1307 * 659 ^ h - 1) * 659 ^ (h + 1)) :=
    Fintype.equivFinOfCardEq hn_eq
  let G : SimpleGraph (Fin ((1307 * 659 ^ h - 1) * 659 ^ (h + 1))) :=
    (affineGraph K φ).map e.toEmbedding
  let : DecidableRel G.Adj := Classical.decRel G.Adj
  have hfree : ∀ k ∈ ({3, 4} : Set ℕ), (cycleGraph k).Free G := by
    intro k hk
    rcases hk with rfl | rfl
    · exact free_of_equiv e affineGraph_free_C3
    · exact free_of_equiv e affineGraph_free_C4
  have hsup : G.edgeFinset.card ≤ ex ((1307 * 659 ^ h - 1) * 659 ^ (h + 1)) :=
    hex _ G hfree
  have hedge : (428875 * (659 ^ h) ^ 2 - 658 * 659 ^ h) * 659 ^ (h + 1) ≤ G.edgeFinset.card := by
    rw [card_edgeFinset_map_equiv (affineGraph K φ) e]
    simpa [hr_eq, hKcard] using edge_card_ge (K := K) (φ := φ) hφ
  exact hedge.trans hsup

/-- Main disproof of Erdős Problem 573, parameterized over any `{C_3, C_4}`-free extremal function. -/
theorem erdos_573_disproof (ex : ℕ → ℕ)
    (hex : ∀ n (G : SimpleGraph (Fin n)), ∀ [DecidableRel G.Adj],
      (∀ k ∈ ({3, 4} : Set ℕ), (cycleGraph k).Free G) → G.edgeFinset.card ≤ ex n) :
    ¬ ((fun n : ℕ ↦ (ex n : ℝ)) ~[atTop]
      fun n : ℕ ↦ ((n : ℝ) / 2) ^ (3 / 2 : ℝ)) := by
  intro hasymp
  have hbound : ∀ᶠ n in atTop,
      (ex n : ℝ) ≤ (100001 / 100000 : ℝ) * ((n : ℝ) / 2) ^ (3 / 2 : ℝ) := by
    have h1 := hasymp.bound (by norm_num : (0 : ℝ) < 1 / 100000)
    filter_upwards [h1] with n hn
    have hnn : (0 : ℝ) ≤ ((n : ℝ) / 2) ^ (3 / 2 : ℝ) := by positivity
    simp only [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [abs_of_nonneg hnn] at hn
    have hsub := sub_le_iff_le_add.mp (le_abs_self _ |>.trans hn)
    linarith
  rw [eventually_atTop] at hbound
  rcases hbound with ⟨N, hN⟩
  let h := N + 1
  let r : ℕ := 659 ^ h
  let q : ℕ := 659 ^ (h + 1)
  let n : ℕ := (1307 * r - 1) * q
  have hr_ge : 658 ≤ r := by
    have : 659 ≤ 659 ^ h := Nat.le_self_pow (by omega) 659
    omega
  have hq_eq : q = 659 * r := by simp [q, r, pow_succ']
  have hn_ge : N ≤ n := by
    have h1 : 1 ≤ 1307 * r - 1 := by omega
    have h2 : N < 659 ^ h :=
      Nat.lt_trans (Nat.lt_succ_self N) (Nat.lt_pow_self (by norm_num : 1 < 659))
    have h3 : r ≤ q := by rw [hq_eq]; omega
    have h4 : q ≤ n := Nat.le_mul_of_pos_left q h1
    omega
  have hup := hN n hn_ge
  have hlow := extremal_lower_bound ex hex h
  have hlow_real : (((428875 * r ^ 2 - 658 * r) * q : ℕ) : ℝ) ≤ (ex n : ℝ) := by
    exact_mod_cast hlow
  have hle : (((428875 * r ^ 2 - 658 * r) * q : ℕ) : ℝ) ≤
      (100001 / 100000 : ℝ) * ((n : ℝ) / 2) ^ (3 / 2 : ℝ) := hlow_real.trans hup
  have hsq : (((428875 * r ^ 2 - 658 * r) * q : ℕ) : ℝ) ^ 2 ≤
      ((100001 / 100000 : ℝ) * ((n : ℝ) / 2) ^ (3 / 2 : ℝ)) ^ 2 := by
    gcongr
  have hrpow : (((n : ℝ) / 2) ^ (3 / 2 : ℝ)) ^ 2 = ((n : ℝ) / 2) ^ 3 := by
    rw [← Real.rpow_natCast (((n : ℝ) / 2) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [mul_pow, hrpow] at hsq
  have he_lb : (428874 * 659 * (r : ℝ) ^ 3) ≤ (((428875 * r ^ 2 - 658 * r) * q : ℕ) : ℝ) := by
    have hsub : 658 * r ≤ 428875 * r ^ 2 := by nlinarith
    rw [Nat.cast_mul, Nat.cast_sub hsub]
    push_cast [hq_eq]
    have hr_real : (658 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
    nlinarith
  have hn_ub : (n : ℝ) ≤ 1307 * 659 * (r : ℝ) ^ 2 := by
    have hsub : 1 ≤ 1307 * r := by omega
    rw [show (n : ℝ) = (((1307 * r - 1 : ℕ) * q : ℕ) : ℝ) by rfl, Nat.cast_mul, Nat.cast_sub hsub]
    push_cast [hq_eq]
    nlinarith
  have hsq_lb : (428874 * 659 * (r : ℝ) ^ 3) ^ 2 ≤
      (100001 / 100000 : ℝ) ^ 2 * ((1307 * 659 * (r : ℝ) ^ 2) / 2) ^ 3 := by
    have hA : (428874 * 659 * (r : ℝ) ^ 3) ^ 2 ≤
        (((428875 * r ^ 2 - 658 * r) * q : ℕ) : ℝ) ^ 2 := by
      gcongr
    have hB : ((n : ℝ) / 2) ^ 3 ≤ ((1307 * 659 * (r : ℝ) ^ 2) / 2) ^ 3 := by
      gcongr
    nlinarith [sq_nonneg (100001 / 100000 : ℝ)]
  have hr_pos : (0 : ℝ) < (r : ℝ) ^ 6 := by positivity
  have hconst : (100001 / 100000 : ℝ) ^ 2 * (1307 * 659 / 2 : ℝ) ^ 3 <
      (428874 * 659 : ℝ) ^ 2 := by norm_num
  have hcontra : (100001 / 100000 : ℝ) ^ 2 * ((1307 * 659 * (r : ℝ) ^ 2) / 2) ^ 3 <
      (428874 * 659 * (r : ℝ) ^ 3) ^ 2 := by
    have hL : (100001 / 100000 : ℝ) ^ 2 * ((1307 * 659 * (r : ℝ) ^ 2) / 2) ^ 3 =
        ((100001 / 100000 : ℝ) ^ 2 * (1307 * 659 / 2 : ℝ) ^ 3) * (r : ℝ) ^ 6 := by ring
    have hR : (428874 * 659 * (r : ℝ) ^ 3) ^ 2 = (428874 * 659 : ℝ) ^ 2 * (r : ℝ) ^ 6 := by ring
    rw [hL, hR]
    exact mul_lt_mul_of_pos_right hconst hr_pos
  linarith

end Erdos573Clean
