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

public import Erdos81.Defs
public import Erdos81.Ws59Dirac
public import Erdos81.Ws59Dual
public import Erdos81.Ws59Clean
public import Erdos81.Ws59Packing

/-!
# Main Assembly for Erdős Problem 81

Combines the fractional stability theorem (`Ws59Dual.theorem_3_3`), the regularity-and-nibble
clique packing theorem (`Ws59Packing.qL_le_qLStar_add`), the near-extremal clean-partition theorem
(`Ws59Clean.lemma_5_1_s0`), and strong induction via low-degree vertex deletion
(`Ws59Dirac.isChordal_comap`) to prove `ws59_erdos_81`.
-/

@[expose] public section

namespace Ws59Main

open SimpleGraph Finset

/-- Deleting a vertex `v` and adding all incident edges as `K₂` cliques lifts a clique edge
partition of `G.comap (Fin.succAboveEmb v)` to a clique edge partition of `G`. -/
private lemma lift_partition_succAbove {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    [DecidableRel G.Adj] (v : Fin (m + 1))
    {P' : Finset (Finset (Fin m))}
    (hP' : (G.comap (Fin.succAboveEmb v)).IsCliqueEdgePartition P') :
    let e := Fin.succAboveEmb v
    let P := P'.image (fun s ↦ s.image e) ∪ (G.neighborFinset v).image (fun u ↦ ({v, u} : Finset _))
    G.IsCliqueEdgePartition P ∧ P.card ≤ P'.card + G.degree v := by
  intro e P
  have hv_not_mem : ∀ s' ∈ P', v ∉ s'.image e := by
    intro s' _ hv
    rcases Finset.mem_image.mp hv with ⟨x, _, hx⟩
    exact Fin.succAbove_ne v x hx
  have hpart : G.IsCliqueEdgePartition P := by
    refine ⟨?_, ?_⟩
    · intro s hs
      rcases Finset.mem_union.mp hs with hs1 | hs2
      · rcases Finset.mem_image.mp hs1 with ⟨s', hs'P, rfl⟩
        have ⟨hcard, hcliq⟩ := hP'.1 s' hs'P
        refine ⟨?_, ?_⟩
        · rw [Finset.card_image_of_injective _ e.injective]
          exact hcard
        · intro a ha b hb hab
          rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
          have hab' : a' ≠ b' := fun h ↦ hab (congrArg e h)
          exact hcliq ha' hb' hab'
      · rcases Finset.mem_image.mp hs2 with ⟨u, hu, rfl⟩
        have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
        refine ⟨?_, ?_⟩
        · rw [Finset.card_pair hadj.ne]
        · intro a ha b hb hab
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · exact hadj
          · exact hadj.symm
          · exact (hab rfl).elim
    · intro a b hab
      by_cases hav : a = v
      · subst hav
        have hb_mem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
        refine ⟨{a, b}, ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb_mem, rfl⟩),
          by simp, by simp⟩, ?_⟩
        rintro s ⟨hsP, has, hbs⟩
        rcases Finset.mem_union.mp hsP with hs1 | hs2
        · rcases Finset.mem_image.mp hs1 with ⟨s', hs'P, rfl⟩
          exact (hv_not_mem s' hs'P has).elim
        · rcases Finset.mem_image.mp hs2 with ⟨u, _, rfl⟩
          have hbu : b = u := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hbs
            exact hbs.resolve_left hab.ne.symm
          rw [hbu]
      · by_cases hbv : b = v
        · subst hbv
          have ha_mem : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
          refine ⟨{b, a}, ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha_mem, rfl⟩),
            by simp, by simp⟩, ?_⟩
          rintro s ⟨hsP, has, hbs⟩
          rcases Finset.mem_union.mp hsP with hs1 | hs2
          · rcases Finset.mem_image.mp hs1 with ⟨s', hs'P, rfl⟩
            exact (hv_not_mem s' hs'P hbs).elim
          · rcases Finset.mem_image.mp hs2 with ⟨u, _, rfl⟩
            have hau : a = u := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at has
              exact has.resolve_left hab.ne
            rw [hau]
        · obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hav
          obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hbv
          have hab' : (G.comap e).Adj a' b' := by
            show G.Adj (v.succAbove a') (v.succAbove b')
            rw [ha', hb']
            exact hab
          obtain ⟨s', ⟨hs'P, ha's', hb's'⟩, huniq⟩ := hP'.2 a' b' hab'
          refine ⟨s'.image e, ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s', hs'P, rfl⟩),
            Finset.mem_image.mpr ⟨a', ha's', ha'⟩,
            Finset.mem_image.mpr ⟨b', hb's', hb'⟩⟩, ?_⟩
          rintro s ⟨hsP, has, hbs⟩
          rcases Finset.mem_union.mp hsP with hs1 | hs2
          · rcases Finset.mem_image.mp hs1 with ⟨t', ht'P, rfl⟩
            have ha't : a' ∈ t' := by
              rcases Finset.mem_image.mp has with ⟨x, hx, hxe⟩
              have : x = a' := e.injective (hxe.trans ha'.symm)
              exact this ▸ hx
            have hb't : b' ∈ t' := by
              rcases Finset.mem_image.mp hbs with ⟨x, hx, hxe⟩
              have : x = b' := e.injective (hxe.trans hb'.symm)
              exact this ▸ hx
            rw [huniq t' ⟨ht'P, ha't, hb't⟩]
          · rcases Finset.mem_image.mp hs2 with ⟨u, _, rfl⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at has hbs
            have hau : a = u := has.resolve_left hav
            have hbu : b = u := hbs.resolve_left hbv
            exact (hab.ne (hau.trans hbu.symm)).elim
  have hcard : P.card ≤ P'.card + G.degree v := by
    calc P.card
        ≤ (P'.image (fun s ↦ s.image e)).card +
            ((G.neighborFinset v).image (fun u ↦ ({v, u} : Finset _))).card :=
          Finset.card_union_le _ _
      _ ≤ P'.card + (G.neighborFinset v).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = P'.card + G.degree v := by rw [G.card_neighborFinset_eq_degree]
  exact ⟨hpart, hcard⟩

/-- Main theorem resolving Erdős Problem 81: every chordal graph on `n` vertices admits a clique
edge partition of size at most `n² / 6 + C * n` for an absolute constant `C`. -/
theorem ws59_erdos_81 :
    ∃ C : ℝ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), G.IsChordal →
      ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧
        (P.card : ℝ) ≤ (n : ℝ) ^ 2 / 6 + C * n := by
  classical
  obtain ⟨L, hL4, η₀, hη₀, n₀, h33⟩ :=
    Ws59Dual.theorem_3_3 (1 / 1000000000000 : ℝ) (by norm_num)
  obtain ⟨N_pack, hpack⟩ := Ws59Packing.qL_le_qLStar_add L (by omega) η₀ hη₀
  let N₀ : ℕ := max 1000000 (max n₀ N_pack)
  let C : ℝ := max (N₀ : ℝ) 2
  have hC_ge2 : (2 : ℝ) ≤ C := le_max_right _ _
  have hC_geN : (N₀ : ℝ) ≤ C := le_max_left _ _
  refine ⟨C, ?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G hG
    by_cases hn_small : n ≤ N₀
    · obtain ⟨P, hP_part, hP_card⟩ := SimpleGraph.exists_isCliqueEdgePartition_card_eq G
      refine ⟨P, hP_part, ?_⟩
      have hedge_le : G.edgeFinset.card ≤ n * n := by
        have h2 : 2 * G.edgeFinset.card = ∑ v : Fin n, G.degree v := by
          rw [G.sum_degrees_eq_twice_card_edges]
        have hsum : ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, n :=
          Finset.sum_le_sum fun v _ ↦ le_trans (G.degree_lt_card_verts v).le (by simp)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
        omega
      have hP_le : (P.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
        rw [hP_card]
        exact_mod_cast hedge_le
      have hn_leC : (n : ℝ) ≤ C := le_trans (by exact_mod_cast hn_small) hC_geN
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hnn : (n : ℝ) * (n : ℝ) ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_right hn_leC hn0
      have hsq0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 6 := by positivity
      linarith only [hP_le, hnn, hsq0]
    · have hN0_lt : N₀ < n := Nat.lt_of_not_ge hn_small
      have hn_big : 1000000 ≤ n := le_trans (le_max_left _ _) hN0_lt.le
      have hn_n0 : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN0_lt.le
      have hn_pack : N_pack ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN0_lt.le
      by_cases hdeg : ∃ v : Fin n, (G.degree v : ℝ) < (n : ℝ) / 3
      · rcases hdeg with ⟨v, hv_deg⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        let e : Fin m ↪ Fin (m + 1) := Fin.succAboveEmb v
        let G' : SimpleGraph (Fin m) := G.comap e
        have hG' : G'.IsChordal := Ws59Dirac.isChordal_comap hG e
        obtain ⟨P', hP'_part, hP'_card⟩ := ih m (Nat.lt_succ_self m) G' hG'
        obtain ⟨hP_part, hP_card⟩ := lift_partition_succAbove G v hP'_part
        refine ⟨_, hP_part, ?_⟩
        have hP_cardR : ((P'.image (fun s ↦ s.image e) ∪
            (G.neighborFinset v).image (fun u ↦ ({v, u} : Finset _))).card : ℝ) ≤
            (P'.card : ℝ) + (G.degree v : ℝ) := by exact_mod_cast hP_card
        have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hm_cast] at hv_deg ⊢
        nlinarith only [hP_cardR, hP'_card, hv_deg, hC_ge2]
      · push Not at hdeg
        by_cases hq : (1 / 6 - η₀) * (n : ℝ) ^ 2 ≤ Ws59Dual.qLStar G L
        · obtain ⟨A, hA_clique, hA_size, hA_def⟩ :=
            h33 n hn_n0 G (Ws59Clean.hasHereditaryPEO_of_isChordal G hG) hq
          obtain ⟨P, hP_part, hP_card⟩ :=
            Ws59Clean.lemma_5_1_s0 G hG hn_big hdeg A hA_clique hA_size hA_def
          refine ⟨P, hP_part, ?_⟩
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          nlinarith only [hP_card, hC_ge2, hn1]
        · push Not at hq
          obtain ⟨P, hP_part, hP_card⟩ := hpack n hn_pack G
          refine ⟨P, hP_part, ?_⟩
          have hCn0 : (0 : ℝ) ≤ C * (n : ℝ) := by
            have : (0 : ℝ) ≤ C := by linarith only [hC_ge2]
            positivity
          linarith only [hP_card, hq, hCn0]

end Ws59Main
