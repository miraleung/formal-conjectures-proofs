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
public import Erdos785.Defs

/-!
# Proof of Chen's conjecture on additive complements (`Erdos785.erdos_785.variants.chen_conjecture`)

Let $A, B \subseteq \mathbb{N}$ be infinite sets of positive integers that form an additive
complement ($A + B$ contains all sufficiently large integers), and let
$A(x) = |A \cap [1, x]|$, $B(x) = |B \cap [1, x]|$. We prove Chen's conjecture:
if $\limsup_{x \to \infty} \frac{A(x) B(x)}{x} < \frac{3}{2}$, then
$A(x) B(x) - x \to \infty$ as $x \to \infty$.

The proof follows Zihan Zhang's discrete convolution argument (`arXiv:2610.29963`):
1. If $A(x) B(x) - x \not\to \infty$, then every sufficiently large integer $n \ge n_0$ has a
   unique representation in $A + B$, and the upper-triangle count $T(X)$ is bounded along an
   infinite sequence of tight thresholds $X$.
2. Uniqueness of large representations forces any non-trivial additive quadruple
   $a + b' = a' + b$ to lie below $n_0$.
3. Tight thresholds together with $\limsup A(x)B(x)/x < 3/2$ yield arbitrarily large consecutive
   elements $x < y$ in one of the sets (without loss of generality $A$) with $y \ge 3x + n_0$.
4. Discrete convolution of the reflected prefix indicator of $A \cap [0, x]$ with $\mathbf{1}_B$
   propagates the gap in $A$ to a gap $B \cap [y - x + n_0, y + x + n_0 - 1] = \emptyset$.
5. Comparing shifted and unshifted convolutions at $x$ yields $A(y + x) \ge 2 A(x) - O(1)$
   alongside $A(x) B(y + x) \ge y - n_0$, contradicting $A(y + x) B(y + x) \le \kappa (y + x)$
   for $\kappa < 3/2$.
-/

@[expose] public section

namespace Erdos785Chen

open Filter Finset Pointwise
open scoped Topology

/-! ### Section 1: Counting functions, representations, and discrete convolution -/

private noncomputable def cnt (A : Set ℕ) (x : ℕ) : ℕ :=
  (@Finset.filter ℕ (· ∈ A) (Classical.decPred _) (Finset.range (x + 1))).card

private noncomputable def ind (S : Set ℕ) (n : ℕ) : ℤ :=
  @ite ℤ (n ∈ S) (Classical.propDecidable _) 1 0

private def conv (u v : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), u j * v (n - j)

private noncomputable def rep (A B : Set ℕ) (n : ℕ) : ℕ :=
  (@Finset.filter ℕ (fun a => a ∈ A ∧ n - a ∈ B) (Classical.decPred _) (Finset.range (n + 1))).card

private noncomputable def upperPairs (A B : Set ℕ) (X : ℕ) : ℕ :=
  (((@Finset.filter ℕ (· ∈ A) (Classical.decPred _) (Finset.range (X + 1))) ×ˢ
    (@Finset.filter ℕ (· ∈ B) (Classical.decPred _) (Finset.range (X + 1)))).filter
      (fun p => X < p.1 + p.2)).card

private lemma ncard_inter_Icc_eq_cnt {A : Set ℕ} (hA₀ : 0 ∉ A) (x : ℕ) :
    (A ∩ Set.Icc 1 x).ncard = cnt A x := by
  classical
  have hset : A ∩ Set.Icc 1 x = ↑((Finset.range (x + 1)).filter (· ∈ A)) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.coe_filter, Finset.mem_range,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hnA, _, hnx⟩
      exact ⟨by omega, hnA⟩
    · rintro ⟨hnx, hnA⟩
      have hne : n ≠ 0 := fun h0 => hA₀ (h0 ▸ hnA)
      exact ⟨hnA, by omega, by omega⟩
  rw [hset, Set.ncard_coe_finset]
  rfl

private lemma cnt_mono (A : Set ℕ) {x y : ℕ} (h : x ≤ y) : cnt A x ≤ cnt A y := by
  classical
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
  exact ⟨by omega, ha.2⟩

private lemma cnt_add_Ioc (A : Set ℕ) {x y : ℕ} (hxy : x ≤ y) :
    cnt A y = cnt A x + (@Finset.filter ℕ (· ∈ A) (Classical.decPred _) (Finset.Ioc x y)).card := by
  classical
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨ha, haA⟩
      by_cases hax : a ≤ x
      · exact Or.inl ⟨by omega, haA⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, haA⟩
    · rintro (⟨ha, haA⟩ | ⟨⟨_, ha⟩, haA⟩)
      · exact ⟨by omega, haA⟩
      · exact ⟨by omega, haA⟩
  · rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at ha₁ ha₂
    omega

private lemma cnt_sub_eq_Ioc (A : Set ℕ) {x y : ℕ} (hxy : x ≤ y) :
    cnt A y - cnt A x = (@Finset.filter ℕ (· ∈ A) (Classical.decPred _) (Finset.Ioc x y)).card := by
  have h := cnt_add_Ioc A hxy
  omega

private lemma cnt_tendsto_atTop {A : Set ℕ} (hA : A.Infinite) :
    Tendsto (cnt A) atTop atTop := by
  classical
  rw [Filter.tendsto_atTop_atTop]
  intro N
  obtain ⟨s, hsA, hscard⟩ := hA.exists_subset_card_eq N
  refine ⟨s.sup id, fun x hx => ?_⟩
  rw [← hscard]
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_range]
  have hle : a ≤ s.sup id := Finset.le_sup (f := id) ha
  exact ⟨by omega, hsA ha⟩

private lemma cnt_eq_of_gap {A : Set ℕ} {x y : ℕ} (hxy : x < y)
    (hconsec : ∀ a ∈ A, a ≤ x ∨ y ≤ a) : cnt A (y - 1) = cnt A x := by
  classical
  have h := cnt_add_Ioc A (show x ≤ y - 1 by omega)
  have hempty : (Finset.Ioc x (y - 1)).filter (· ∈ A) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro a ha haA
    rw [Finset.mem_Ioc] at ha
    rcases hconsec a haA with h1 | h2 <;> omega
  rw [hempty, Finset.card_empty, add_zero] at h
  exact h

private lemma cnt_shift_eq {A : Set ℕ} {x y : ℕ} (hy : 1 ≤ y) :
    cnt A (y + x) = cnt A (y - 1) +
      (@Finset.filter ℕ (fun k => y + k ∈ A) (Classical.decPred _) (Finset.range (x + 1))).card := by
  classical
  rw [cnt_add_Ioc A (show y - 1 ≤ y + x by omega)]
  congr 1
  apply Finset.card_bij (fun a _ => a - y)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at ha ⊢
    refine ⟨by omega, ?_⟩
    have : y + (a - y) = a := by omega
    rw [this]
    exact ha.2
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at ha₁ ha₂
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hk ⊢
    exact ⟨y + k, ⟨⟨by omega, by omega⟩, hk.2⟩, by omega⟩

private lemma conv_comm (u v : ℕ → ℤ) (n : ℕ) : conv u v n = conv v u n := by
  unfold conv
  rw [← Finset.sum_range_reflect (fun j => u j * v (n - j)) (n + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have h1 : n + 1 - 1 - j = n - j := by omega
  have h2 : n - (n - j) = j := by omega
  rw [h1, h2, mul_comm]

private lemma conv_comm_fun (u v : ℕ → ℤ) : conv u v = conv v u :=
  funext (conv_comm u v)

private lemma conv_assoc (u v w : ℕ → ℤ) (n : ℕ) :
    conv (conv u v) w n = conv u (conv v w) n := by
  unfold conv
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hL : ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (a + 1),
      u b * v (a - b) * w (n - a) =
      ∑ p ∈ (Finset.range (n + 1)).sigma (fun a => Finset.range (a + 1)),
        u p.2 * v (p.1 - p.2) * w (n - p.1) :=
    Finset.sum_sigma' (Finset.range (n + 1)) (fun a => Finset.range (a + 1))
      (fun a b => u b * v (a - b) * w (n - a))
  have hR : ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n - b + 1),
      u b * (v c * w (n - b - c)) =
      ∑ q ∈ (Finset.range (n + 1)).sigma (fun b => Finset.range (n - b + 1)),
        u q.1 * (v q.2 * w (n - q.1 - q.2)) :=
    Finset.sum_sigma' (Finset.range (n + 1)) (fun b => Finset.range (n - b + 1))
      (fun b c => u b * (v c * w (n - b - c)))
  rw [hL, hR]
  apply Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩)
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨a₁, b₁⟩
    rcases p₂ with ⟨a₂, b₂⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢
    exact ⟨by omega, by omega⟩
  · intro q hq
    rcases q with ⟨qb, qc⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨qb + qc, qb⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · dsimp only
      have hsub : qb + qc - qb = qc := by omega
      rw [hsub]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hsub : n - p.2 - (p.1 - p.2) = n - p.1 := by omega
    rw [hsub, mul_assoc]

private lemma conv_add_right (u v w : ℕ → ℤ) (n : ℕ) :
    conv u (fun k => v k + w k) n = conv u v n + conv u w n := by
  unfold conv
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

private lemma conv_sub_right (u v w : ℕ → ℤ) (n : ℕ) :
    conv u (fun k => v k - w k) n = conv u v n - conv u w n := by
  unfold conv
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]

private lemma conv_congr_left {u₁ u₂ v : ℕ → ℤ} {N n : ℕ}
    (h : ∀ k ≤ N, u₁ k = u₂ k) (hn : n ≤ N) : conv u₁ v n = conv u₂ v n := by
  unfold conv
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [h j (by omega)]

private lemma conv_congr_right {u v₁ v₂ : ℕ → ℤ} {N n : ℕ}
    (h : ∀ k ≤ N, v₁ k = v₂ k) (hn : n ≤ N) : conv u v₁ n = conv u v₂ n := by
  unfold conv
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [h (n - j) (by omega)]

private lemma conv_ind_eq_rep (A B : Set ℕ) (n : ℕ) :
    conv (ind A) (ind B) n = (rep A B n : ℤ) := by
  classical
  unfold conv ind rep
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ A <;> by_cases hb : n - a ∈ B <;> simp [ha, hb]

private lemma conv_ind_one (A : Set ℕ) (x : ℕ) :
    conv (ind A) (fun _ => 1) x = (cnt A x : ℤ) := by
  classical
  unfold conv ind cnt
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ A <;> simp [ha]

private lemma rep_symm (A B : Set ℕ) (n : ℕ) : rep B A n = rep A B n := by
  have h1 := conv_ind_eq_rep B A n
  have h2 := conv_ind_eq_rep A B n
  rw [conv_comm] at h1
  omega

private lemma upperPairs_symm (A B : Set ℕ) (X : ℕ) : upperPairs B A X = upperPairs A B X := by
  classical
  unfold upperPairs
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
  · intro p₁ _ p₂ _ heq
    cases p₁; cases p₂
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨heq.2, heq.1⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    exact ⟨(q.2, q.1), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; exact ⟨⟨hq.1.2, hq.1.1⟩, by omega⟩, rfl⟩

private lemma rep_pos_iff (A B : Set ℕ) (n : ℕ) : 0 < rep A B n ↔ n ∈ A + B := by
  classical
  unfold rep
  rw [Finset.card_pos, Set.mem_add]
  constructor
  · rintro ⟨a, ha⟩
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    exact ⟨a, ha.2.1, n - a, ha.2.2, by omega⟩
  · rintro ⟨a, haA, b, hbB, hab⟩
    refine ⟨a, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, haA, ?_⟩
    have : n - a = b := by omega
    rw [this]
    exact hbB

private lemma rect_identity (A B : Set ℕ) (X : ℕ) :
    cnt A X * cnt B X = (∑ n ∈ Finset.range (X + 1), rep A B n) + upperPairs A B X := by
  classical
  set S := ((Finset.range (X + 1)).filter (· ∈ A)) ×ˢ ((Finset.range (X + 1)).filter (· ∈ B))
  have hcard : cnt A X * cnt B X = S.card := by
    unfold cnt
    rw [Finset.card_product]
  rw [hcard]
  have hpart : S.card = (S.filter (fun p => p.1 + p.2 ≤ X)).card +
      (S.filter (fun p => X < p.1 + p.2)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        by_cases hle : p.1 + p.2 ≤ X
        · exact Or.inl ⟨hp, hle⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter] at hp₁ hp₂
      omega
  rw [hpart]
  congr 1
  unfold rep
  rw [← Finset.card_sigma]
  apply Finset.card_bij (fun p _ => ⟨p.1 + p.2, p.1⟩)
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_sigma] at hp ⊢
    refine ⟨by omega, by omega, hp.1.1.2, ?_⟩
    have : p.1 + p.2 - p.1 = p.2 := by omega
    rw [this]
    exact hp.1.2.2
  · intro p₁ _ p₂ _ heq
    cases p₁; cases p₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    ext <;> omega
  · intro q hq
    rcases q with ⟨qn, qa⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hq
    refine ⟨(qa, qn - qa), ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨by omega, hq.2.2.1⟩, ⟨by omega, hq.2.2.2⟩⟩, by omega⟩
    · dsimp only
      have hadd : qa + (qn - qa) = qn := by omega
      rw [hadd]

/-! ### Section 2: Uniqueness of large representations and additive quadruples -/

private lemma lem_bounded {A B : Set ℕ} (hcomp : IsAdditiveComplement A B)
    (hnt : ¬ Tendsto (fun x : ℕ => (cnt A x * cnt B x : ℝ) - (x : ℝ)) atTop atTop) :
    ∃ n₀ M₀ K : ℕ, 1 ≤ n₀ ∧ (∀ n ≥ n₀, rep A B n = 1) ∧
      ∃ᶠ X : ℕ in atTop, cnt A X * cnt B X ≤ X + M₀ ∧ upperPairs A B X ≤ K := by
  classical
  rw [Filter.tendsto_atTop] at hnt
  push Not at hnt
  obtain ⟨b, hb⟩ := hnt
  have hfreq_nat : ∃ᶠ X : ℕ in atTop, cnt A X * cnt B X ≤ X + Nat.ceil (max b 0) := by
    refine hb.mono fun X hX => ?_
    have hX' : ((cnt A X * cnt B X : ℕ) : ℝ) < (X : ℝ) + b := by
      push_cast
      linarith
    have hb_le : b ≤ (Nat.ceil (max b 0) : ℝ) :=
      (le_max_left b 0).trans (Nat.le_ceil (max b 0))
    have hle_real : ((cnt A X * cnt B X : ℕ) : ℝ) ≤ ((X + Nat.ceil (max b 0) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hle_real
  set M₀ := Nat.ceil (max b 0)
  rw [IsAdditiveComplement, Filter.eventually_atTop] at hcomp
  obtain ⟨N₁, hN₁⟩ := hcomp
  set N := max N₁ 1
  have hrep_pos : ∀ n ≥ N, 1 ≤ rep A B n := by
    intro n hn
    have hmem : n ∈ A + B := hN₁ n (le_trans (le_max_left _ _) hn)
    exact (rep_pos_iff A B n).mpr hmem
  have hsum_bound : ∀ X ≥ N, cnt A X * cnt B X ≤ X + M₀ →
      ∑ n ∈ Finset.Ico N (X + 1), (rep A B n - 1) ≤ M₀ + N := by
    intro X hXN hleX
    have h1 : (∑ n ∈ Finset.Ico N (X + 1), (rep A B n - 1)) + (X + 1 - N) =
        ∑ n ∈ Finset.Ico N (X + 1), rep A B n := by
      have hcard : ∑ _n ∈ Finset.Ico N (X + 1), 1 = X + 1 - N := by simp
      rw [← hcard, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hpos := hrep_pos n hn.1
      omega
    have h2 : ∑ n ∈ Finset.Ico N (X + 1), rep A B n ≤ ∑ n ∈ Finset.range (X + 1), rep A B n := by
      apply Finset.sum_le_sum_of_subset
      intro n hn
      simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢
      exact hn.2
    have h3 : ∑ n ∈ Finset.range (X + 1), rep A B n ≤ cnt A X * cnt B X := by
      rw [rect_identity A B X]
      omega
    omega
  set S : Set ℕ := {n | N ≤ n ∧ rep A B n ≠ 1}
  have hSfin : S.Finite := by
    by_contra hSinf
    obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hSinf (M₀ + N + 1)
    have hfreq' := hfreq_nat.and_eventually (Filter.eventually_ge_atTop (max N (F.sup id)))
    obtain ⟨X, hleX, hXge⟩ := hfreq'.exists
    have hXN : N ≤ X := le_trans (le_max_left _ _) hXge
    have hFsub : F ⊆ Finset.Ico N (X + 1) := by
      intro n hn
      have hnS : n ∈ S := hFS hn
      have hnle : n ≤ F.sup id := Finset.le_sup (f := id) hn
      have hXsup : F.sup id ≤ X := le_trans (le_max_right _ _) hXge
      exact Finset.mem_Ico.mpr ⟨hnS.1, by omega⟩
    have hFsum : F.card ≤ ∑ n ∈ F, (rep A B n - 1) := by
      calc F.card = ∑ _n ∈ F, 1 := by simp
        _ ≤ ∑ n ∈ F, (rep A B n - 1) := by
          apply Finset.sum_le_sum
          intro n hn
          have hnS : n ∈ S := hFS hn
          have hpos := hrep_pos n hnS.1
          have hne := hnS.2
          omega
    have hFsum2 : ∑ n ∈ F, (rep A B n - 1) ≤ ∑ n ∈ Finset.Ico N (X + 1), (rep A B n - 1) :=
      Finset.sum_le_sum_of_subset hFsub
    have hbd := hsum_bound X hXN hleX
    omega
  set n₀ := max N (hSfin.toFinset.sup id + 1)
  have hn₀_ge : 1 ≤ n₀ := le_trans (le_max_right N₁ 1) (le_max_left _ _)
  have hrep_one : ∀ n ≥ n₀, rep A B n = 1 := by
    intro n hn
    by_contra hne
    have hnS : n ∈ S := ⟨le_trans (le_max_left _ _) hn, hne⟩
    have hmem : n ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr hnS
    have hle : n ≤ hSfin.toFinset.sup id := Finset.le_sup (f := id) hmem
    have : hSfin.toFinset.sup id + 1 ≤ n := le_trans (le_max_right _ _) hn
    omega
  refine ⟨n₀, M₀, M₀ + n₀, hn₀_ge, hrep_one, ?_⟩
  refine (hfreq_nat.and_eventually (Filter.eventually_ge_atTop n₀)).mono ?_
  intro X ⟨hleX, hXn₀⟩
  refine ⟨hleX, ?_⟩
  have hsum_ge : X + 1 - n₀ ≤ ∑ n ∈ Finset.range (X + 1), rep A B n := by
    calc X + 1 - n₀ = (Finset.Ico n₀ (X + 1)).card := by simp
      _ = ∑ _n ∈ Finset.Ico n₀ (X + 1), 1 := by simp
      _ = ∑ n ∈ Finset.Ico n₀ (X + 1), rep A B n := by
        apply Finset.sum_congr rfl
        intro n hn
        exact (hrep_one n (Finset.mem_Ico.mp hn).1).symm
      _ ≤ ∑ n ∈ Finset.range (X + 1), rep A B n := by
        apply Finset.sum_le_sum_of_subset
        intro n hn
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
  have hrect := rect_identity A B X
  omega

private lemma lem_differences {A B : Set ℕ} {n₀ a a' b b' : ℕ}
    (hrep : ∀ n ≥ n₀, rep A B n = 1)
    (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B)
    (hne : a ≠ a') (heq : a + b' = a' + b) :
    a + b' < n₀ := by
  classical
  set m := a + b'
  have h2 : 2 ≤ rep A B m := by
    unfold rep
    have hsub : ({a, a'} : Finset ℕ) ⊆
        @Finset.filter _ (fun u => u ∈ A ∧ m - u ∈ B) (Classical.decPred _) (Finset.range (m + 1)) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [Finset.mem_filter, Finset.mem_range]
      rcases hu with hu | hu
      · rw [hu]
        refine ⟨by omega, ha, ?_⟩
        have : m - a = b' := by omega
        rw [this]
        exact hb'
      · rw [hu]
        refine ⟨by omega, ha', ?_⟩
        have : m - a' = b := by omega
        rw [this]
        exact hb
    calc 2 = ({a, a'} : Finset ℕ).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  by_contra hge
  push Not at hge
  have h1 := hrep m hge
  omega

private lemma cnt_mul_ge_sub {A B : Set ℕ} {n₀ : ℕ} (hrep : ∀ n ≥ n₀, rep A B n = 1) (t : ℕ) :
    t - n₀ ≤ cnt A t * cnt B t := by
  by_cases ht : n₀ ≤ t
  · have hsum_ge : t + 1 - n₀ ≤ ∑ n ∈ Finset.range (t + 1), rep A B n := by
      calc t + 1 - n₀ = (Finset.Ico n₀ (t + 1)).card := by simp
        _ = ∑ _n ∈ Finset.Ico n₀ (t + 1), 1 := by simp
        _ = ∑ n ∈ Finset.Ico n₀ (t + 1), rep A B n := by
          apply Finset.sum_congr rfl
          intro n hn
          exact (hrep n (Finset.mem_Ico.mp hn).1).symm
        _ ≤ ∑ n ∈ Finset.range (t + 1), rep A B n := by
          apply Finset.sum_le_sum_of_subset
          intro n hn
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
    have hrect := rect_identity A B t
    omega
  · omega

/-! ### Section 3: Existence of large gaps in one of the sets -/

private def HasGaps (A : Set ℕ) (n₀ : ℕ) : Prop :=
  ∀ M : ℕ, ∃ x y : ℕ, M ≤ x ∧ x < y ∧ x ∈ A ∧ y ∈ A ∧
    (∀ a ∈ A, a ≤ x ∨ y ≤ a) ∧ 3 * x + n₀ ≤ y

private lemma eventually_small_cnt {A B : Set ℕ} (hB : B.Infinite) (M₀ : ℕ) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, cnt A X * cnt B X ≤ X + M₀ → C * (cnt A X : ℝ) ≤ (X : ℝ) := by
  set N_B : ℕ := Nat.ceil (2 * C)
  have h1 : ∀ᶠ X : ℕ in atTop, N_B ≤ cnt B X :=
    (Filter.tendsto_atTop.mp (cnt_tendsto_atTop hB)) N_B
  have h2 : ∀ᶠ X : ℕ in atTop, M₀ ≤ X := Filter.eventually_ge_atTop M₀
  refine (h1.and h2).mono fun X ⟨hBX, hMX⟩ htight => ?_
  have hC2 : 2 * C ≤ (cnt B X : ℝ) := by
    have : 2 * C ≤ (N_B : ℝ) := Nat.le_ceil (2 * C)
    have : (N_B : ℝ) ≤ (cnt B X : ℝ) := by exact_mod_cast hBX
    linarith
  have hprod : (cnt A X : ℝ) * (cnt B X : ℝ) ≤ 2 * (X : ℝ) := by
    have htight' : ((cnt A X * cnt B X : ℕ) : ℝ) ≤ ((X + M₀ : ℕ) : ℝ) := by exact_mod_cast htight
    have hMX' : (M₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hMX
    push_cast at htight'
    linarith
  have hA_nn : (0 : ℝ) ≤ (cnt A X : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma lem_gaps_of_half {A B : Set ℕ} {n₀ M₀ K : ℕ} {κ : ℝ}
    (hA : A.Infinite) (hB : B.Infinite)
    (hrep : ∀ n ≥ n₀, rep A B n = 1)
    (hκ₁ : 1 < κ) (hκ₂ : κ < 3 / 2)
    (hbound : ∀ᶠ t : ℕ in atTop, (cnt A t * cnt B t : ℝ) ≤ κ * (t : ℝ))
    (hhalf : ∃ᶠ X : ℕ in atTop,
      cnt A X * cnt B X ≤ X + M₀ ∧ upperPairs A B X ≤ K ∧ cnt A X = cnt A (X / 2)) :
    HasGaps A n₀ := by
  classical
  intro M
  obtain ⟨aM, haM, haM_gt⟩ := hA.exists_gt M
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨T₀, hT₀⟩ := hbound
  set δ : ℝ := 3 - 2 * κ
  have hδ : 0 < δ := by linarith
  have hsmall : ∀ᶠ X : ℕ in atTop,
      cnt A X * cnt B X ≤ X + M₀ → (6 * (K : ℝ) / δ) * (cnt A X : ℝ) ≤ (X : ℝ) :=
    eventually_small_cnt hB M₀ (6 * (K : ℝ) / δ)
  set Xmin : ℕ := max (max aM (2 * T₀)) (Nat.ceil ((2 * (3 + κ) * (n₀ : ℝ)) / δ) + 1)
  have hev : ∀ᶠ X : ℕ in atTop,
      Xmin ≤ X ∧ (cnt A X * cnt B X ≤ X + M₀ → (6 * (K : ℝ) / δ) * (cnt A X : ℝ) ≤ (X : ℝ)) :=
    (Filter.eventually_ge_atTop Xmin).and hsmall
  obtain ⟨X, ⟨htight, hT, hcntH⟩, ⟨hXmin, hsmallX⟩⟩ := (hhalf.and_eventually hev).exists
  have hsmall_KA : 3 * (K : ℝ) * (cnt A X : ℝ) ≤ (δ / 2) * (X : ℝ) := by
    have h1 := hsmallX htight
    have hmul : (δ / 2) * ((6 * (K : ℝ) / δ) * (cnt A X : ℝ)) ≤ (δ / 2) * (X : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have hsimp : (δ / 2) * ((6 * (K : ℝ) / δ) * (cnt A X : ℝ)) = 3 * (K : ℝ) * (cnt A X : ℝ) := by
      field_simp
      ring
    linarith
  have hXaM : aM ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hXmin
  have hXT₀ : 2 * T₀ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hXmin
  have hXn₀ : (3 + κ) * (n₀ : ℝ) < (δ / 2) * (X : ℝ) := by
    have h1 : (2 * (3 + κ) * (n₀ : ℝ)) / δ < (X : ℝ) := by
      have hc : (2 * (3 + κ) * (n₀ : ℝ)) / δ ≤ (Nat.ceil ((2 * (3 + κ) * (n₀ : ℝ)) / δ) : ℝ) :=
        Nat.le_ceil _
      have hx : (Nat.ceil ((2 * (3 + κ) * (n₀ : ℝ)) / δ) + 1 : ℕ) ≤ X :=
        le_trans (le_max_right _ _) hXmin
      have hx' : (Nat.ceil ((2 * (3 + κ) * (n₀ : ℝ)) / δ) : ℝ) + 1 ≤ (X : ℝ) := by
        exact_mod_cast hx
      linarith
    have h2 : (δ / 2) * ((2 * (3 + κ) * (n₀ : ℝ)) / δ) < (δ / 2) * (X : ℝ) :=
      mul_lt_mul_of_pos_left h1 (by linarith)
    have hsimp : (δ / 2) * ((2 * (3 + κ) * (n₀ : ℝ)) / δ) = (3 + κ) * (n₀ : ℝ) := by
      field_simp
    linarith
  set SA := (Finset.range (X + 1)).filter (· ∈ A)
  have hSAne : SA.Nonempty := ⟨aM, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), haM⟩⟩
  set x := SA.max' hSAne
  have hxmem : x ∈ SA := Finset.max'_mem SA hSAne
  have hxA : x ∈ A := (Finset.mem_filter.mp hxmem).2
  have hxX : x ≤ X := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hxmem).1
    omega
  have hxM : M ≤ x := by
    have hle : aM ≤ x := Finset.le_max' SA aM (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), haM⟩)
    omega
  have hmax : ∀ a ∈ A, a ≤ X → a ≤ x := by
    intro a haA haX
    exact Finset.le_max' SA a (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), haA⟩)
  have hxH : x ≤ X / 2 := by
    have hIoc := cnt_sub_eq_Ioc A (show X / 2 ≤ X by omega)
    rw [hcntH, Nat.sub_self] at hIoc
    have hempty : (Finset.Ioc (X / 2) X).filter (· ∈ A) = ∅ :=
      Finset.card_eq_zero.mp hIoc.symm
    by_contra hgt
    have : x ∈ (Finset.Ioc (X / 2) X).filter (· ∈ A) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hxX⟩, hxA⟩
    rw [hempty] at this
    exact Finset.notMem_empty x this
  have hcntA_sub : cnt A (X - x) = cnt A X := by
    have h1 : cnt A (X - x) ≤ cnt A X := cnt_mono A (by omega)
    have h2 : cnt A (X / 2) ≤ cnt A (X - x) := cnt_mono A (by omega)
    omega
  have hBdiff : cnt B X - cnt B (X - x) ≤ K := by
    rw [cnt_sub_eq_Ioc B (show X - x ≤ X by omega)]
    calc ((Finset.Ioc (X - x) X).filter (· ∈ B)).card
        ≤ upperPairs A B X := by
          unfold upperPairs
          apply Finset.card_le_card_of_injOn (fun b => (x, b))
          · intro b hb
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_product,
              Finset.mem_range] at hb ⊢
            exact ⟨⟨⟨by omega, hxA⟩, ⟨by omega, hb.2⟩⟩, by omega⟩
          · intro b₁ _ b₂ _ heq
            exact (Prod.mk.inj heq).2
      _ ≤ K := hT
  have hbd_sub : (cnt A (X - x) : ℝ) * (cnt B (X - x) : ℝ) ≤ κ * ((X - x : ℕ) : ℝ) :=
    hT₀ (X - x) (by omega)
  have hprod_ge : (X : ℝ) - (n₀ : ℝ) ≤ (cnt A X : ℝ) * (cnt B X : ℝ) := by
    have hnat := cnt_mul_ge_sub hrep X
    by_cases hle : n₀ ≤ X
    · have h' : ((X - n₀ : ℕ) : ℝ) ≤ ((cnt A X * cnt B X : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hle] at h'
      push_cast at h'
      linarith
    · have : (X : ℝ) - (n₀ : ℝ) ≤ 0 := by
        have : (X : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast (show X ≤ n₀ by omega)
        linarith
      have : (0 : ℝ) ≤ (cnt A X : ℝ) * (cnt B X : ℝ) := by positivity
      linarith
  have hcntB_mono : cnt B (X - x) ≤ cnt B X := cnt_mono B (by omega)
  have hBdiff_real : (cnt B X : ℝ) - (cnt B (X - x) : ℝ) ≤ (K : ℝ) := by
    have h' : ((cnt B X - cnt B (X - x) : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hBdiff
    rw [Nat.cast_sub hcntB_mono] at h'
    exact h'
  have hlower : (X : ℝ) - (n₀ : ℝ) - (K : ℝ) * (cnt A X : ℝ) ≤
      (cnt A (X - x) : ℝ) * (cnt B (X - x) : ℝ) := by
    rw [hcntA_sub]
    have hA_nn : (0 : ℝ) ≤ (cnt A X : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hkey_real : (X : ℝ) - (n₀ : ℝ) - (K : ℝ) * (cnt A X : ℝ) ≤ κ * ((X : ℝ) - (x : ℝ)) := by
    rw [Nat.cast_sub hxX] at hbd_sub
    linarith
  have h3x_real : κ * (3 * (x : ℝ) + (n₀ : ℝ)) < κ * (X : ℝ) := by
    have hstep : 3 * κ * (x : ℝ) ≤ (3 * κ - 3) * (X : ℝ) + 3 * (n₀ : ℝ) + 3 * (K : ℝ) * (cnt A X : ℝ) := by
      linarith
    linarith
  have h3x_lt : 3 * (x : ℝ) + (n₀ : ℝ) < (X : ℝ) := by
    nlinarith
  have h3x_nat : 3 * x + n₀ ≤ X := by
    have : ((3 * x + n₀ : ℕ) : ℝ) < (X : ℝ) := by
      push_cast
      linarith
    have hlt : 3 * x + n₀ < X := by exact_mod_cast this
    omega
  set y := Nat.find (hA.exists_gt X)
  have hy_spec : y ∈ A ∧ X < y := Nat.find_spec (hA.exists_gt X)
  refine ⟨x, y, hxM, by omega, hxA, hy_spec.1, ?_, by omega⟩
  intro a haA
  by_cases haX : a ≤ X
  · exact Or.inl (hmax a haA haX)
  · exact Or.inr (Nat.find_min' (hA.exists_gt X) ⟨haA, by omega⟩)

private lemma lem_gaps_either {A B : Set ℕ} {n₀ M₀ K : ℕ} {κ : ℝ}
    (hA : A.Infinite) (hB : B.Infinite)
    (hrep : ∀ n ≥ n₀, rep A B n = 1)
    (hκ₁ : 1 < κ) (hκ₂ : κ < 3 / 2)
    (hbound : ∀ᶠ t : ℕ in atTop, (cnt A t * cnt B t : ℝ) ≤ κ * (t : ℝ))
    (htight : ∃ᶠ X : ℕ in atTop, cnt A X * cnt B X ≤ X + M₀ ∧ upperPairs A B X ≤ K) :
    HasGaps A n₀ ∨ HasGaps B n₀ := by
  classical
  have hbound' := hbound
  rw [Filter.eventually_atTop] at hbound'
  obtain ⟨T₀, hT₀⟩ := hbound'
  have hsmallA : ∀ᶠ X : ℕ in atTop,
      cnt A X * cnt B X ≤ X + M₀ → (12 * (K : ℝ)) * (cnt A X : ℝ) ≤ (X : ℝ) :=
    eventually_small_cnt hB M₀ (12 * (K : ℝ))
  have hsmallB : ∀ᶠ X : ℕ in atTop,
      cnt B X * cnt A X ≤ X + M₀ → (12 * (K : ℝ)) * (cnt B X : ℝ) ≤ (X : ℝ) :=
    eventually_small_cnt hA M₀ (12 * (K : ℝ))
  have hev : ∀ᶠ X : ℕ in atTop,
      max (2 * T₀) (12 * n₀ + 1) ≤ X ∧
      (cnt A X * cnt B X ≤ X + M₀ → (12 * (K : ℝ)) * (cnt A X : ℝ) ≤ (X : ℝ)) ∧
      (cnt B X * cnt A X ≤ X + M₀ → (12 * (K : ℝ)) * (cnt B X : ℝ) ≤ (X : ℝ)) :=
    (Filter.eventually_ge_atTop (max (2 * T₀) (12 * n₀ + 1))).and (hsmallA.and hsmallB)
  have hdisj : ∃ᶠ X : ℕ in atTop,
      (cnt A X * cnt B X ≤ X + M₀ ∧ upperPairs A B X ≤ K ∧ cnt A X = cnt A (X / 2)) ∨
      (cnt A X * cnt B X ≤ X + M₀ ∧ upperPairs A B X ≤ K ∧ cnt B X = cnt B (X / 2)) := by
    refine (htight.and_eventually hev).mono ?_
    intro X ⟨⟨htX, hTX⟩, ⟨hXge, hsmA, hsmB⟩⟩
    by_cases hAu : cnt A X = cnt A (X / 2)
    · exact Or.inl ⟨htX, hTX, hAu⟩
    · by_cases hBv : cnt B X = cnt B (X / 2)
      · exact Or.inr ⟨htX, hTX, hBv⟩
      · exfalso
        set H := X / 2
        set u := cnt A X - cnt A H
        set v := cnt B X - cnt B H
        have hAm : cnt A H ≤ cnt A X := cnt_mono A (by omega)
        have hBm : cnt B H ≤ cnt B X := cnt_mono B (by omega)
        have hu1 : 1 ≤ u := by omega
        have hv1 : 1 ≤ v := by omega
        have huv : u * v ≤ upperPairs A B X := by
          rw [show u = ((Finset.Ioc H X).filter (· ∈ A)).card from cnt_sub_eq_Ioc A (by omega),
              show v = ((Finset.Ioc H X).filter (· ∈ B)).card from cnt_sub_eq_Ioc B (by omega),
              ← Finset.card_product]
          unfold upperPairs
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc,
            Finset.mem_range] at hp ⊢
          exact ⟨⟨⟨by omega, hp.1.2⟩, ⟨by omega, hp.2.2⟩⟩, by omega⟩
        have huK : u ≤ K := by nlinarith
        have hvK : v ≤ K := by nlinarith
        have hHT₀ : T₀ ≤ H := by
          have : 2 * T₀ ≤ X := le_trans (le_max_left _ _) hXge
          omega
        have hbdH : (cnt A H : ℝ) * (cnt B H : ℝ) ≤ (κ / 2) * (X : ℝ) := by
          have h1 := hT₀ H hHT₀
          have hHle : (H : ℝ) ≤ (X : ℝ) / 2 := by
            have : 2 * H ≤ X := by omega
            have : (2 * H : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
            linarith
          have hκ0 : 0 ≤ κ := by linarith
          nlinarith
        have hprod_ge : (X : ℝ) - (n₀ : ℝ) ≤ (cnt A X : ℝ) * (cnt B X : ℝ) := by
          have hnat := cnt_mul_ge_sub hrep X
          have hXn₀ : n₀ ≤ X := by
            have : 12 * n₀ + 1 ≤ X := le_trans (le_max_right _ _) hXge
            omega
          have h' : ((X - n₀ : ℕ) : ℝ) ≤ ((cnt A X * cnt B X : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub hXn₀] at h'
          push_cast at h'
          linarith
        have hAsub : (cnt A H : ℝ) = (cnt A X : ℝ) - (u : ℝ) := by
          have : cnt A H + u = cnt A X := by omega
          have : (cnt A H : ℝ) + (u : ℝ) = (cnt A X : ℝ) := by exact_mod_cast this
          linarith
        have hBsub : (cnt B H : ℝ) = (cnt B X : ℝ) - (v : ℝ) := by
          have : cnt B H + v = cnt B X := by omega
          have : (cnt B H : ℝ) + (v : ℝ) = (cnt B X : ℝ) := by exact_mod_cast this
          linarith
        have huK' : (u : ℝ) ≤ (K : ℝ) := by exact_mod_cast huK
        have hvK' : (v : ℝ) ≤ (K : ℝ) := by exact_mod_cast hvK
        have hKA : (K : ℝ) * (cnt A X : ℝ) ≤ (X : ℝ) / 12 := by
          have := hsmA htX
          linarith
        have hKB : (K : ℝ) * (cnt B X : ℝ) ≤ (X : ℝ) / 12 := by
          have := hsmB (by rwa [Nat.mul_comm])
          linarith
        have hn₀X : (n₀ : ℝ) < (X : ℝ) / 12 := by
          have : 12 * n₀ + 1 ≤ X := le_trans (le_max_right _ _) hXge
          have : (12 * n₀ + 1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
          linarith
        have hlowH : (cnt A X : ℝ) * (cnt B X : ℝ) - (K : ℝ) * (cnt B X : ℝ) -
            (K : ℝ) * (cnt A X : ℝ) ≤ (cnt A H : ℝ) * (cnt B H : ℝ) := by
          rw [hAsub, hBsub]
          have hA0 : (0 : ℝ) ≤ (cnt A X : ℝ) := Nat.cast_nonneg _
          have hB0 : (0 : ℝ) ≤ (cnt B X : ℝ) := Nat.cast_nonneg _
          have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg _
          have hv0 : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hXpos : (0 : ℝ) < (X : ℝ) := by
          have : 0 < X := by
            have : 12 * n₀ + 1 ≤ X := le_trans (le_max_right _ _) hXge
            omega
          exact_mod_cast this
        nlinarith
  rcases Filter.frequently_or_distrib.mp hdisj with hA_half | hB_half
  · exact Or.inl (lem_gaps_of_half hA hB hrep hκ₁ hκ₂ hbound hA_half)
  · refine Or.inr (lem_gaps_of_half (M₀ := M₀) (K := K) hB hA ?_ hκ₁ hκ₂ ?_ ?_)
    · intro n hn
      rw [rep_symm]
      exact hrep n hn
    · exact hbound.mono fun t ht => by linarith
    · exact hB_half.mono fun X ⟨htX, hTX, hBH⟩ =>
        ⟨by rwa [Nat.mul_comm], by rwa [upperPairs_symm], hBH⟩

/-! ### Section 4: Gap propagation via discrete convolution -/

private lemma lem_gap_propagation {A B : Set ℕ} {n₀ x y : ℕ}
    (hn₀ : 1 ≤ n₀) (hrep : ∀ n ≥ n₀, rep A B n = 1)
    (hxA : x ∈ A) (hyA : y ∈ A) (hxy : x < y)
    (hconsec : ∀ a ∈ A, a ≤ x ∨ y ≤ a)
    (hx_ge : 2 * n₀ ≤ x) (hy_ge : 3 * x + n₀ ≤ y) :
    ∀ b ∈ B, ¬ (y - x + n₀ ≤ b ∧ b ≤ y + x + n₀ - 1) := by
  classical
  let f : ℕ → ℤ := fun k => if k ∈ A ∧ k ≤ x then 1 else 0
  let f_rev : ℕ → ℤ := fun k => if k ≤ x then f (x - k) else 0
  let g : ℕ → ℤ := ind B
  let h : ℕ → ℤ := fun _ => 1
  let δ : ℕ → ℤ := fun k => (rep A B k : ℤ) - 1
  let D : ℕ → ℤ := fun n => 1 - conv f_rev g n
  have hf_eq_ind : ∀ k < y, f k = ind A k := by
    intro k hk
    simp only [f, ind]
    by_cases hkA : k ∈ A
    · have hkx : k ≤ x := by
        rcases hconsec k hkA with h1 | h2
        · exact h1
        · omega
      simp [hkA, hkx]
    · simp [hkA]
  have hconv_fg : ∀ k < y, conv f g k = h k + δ k := by
    intro k hk
    have hc : conv f g k = conv (ind A) (ind B) k :=
      conv_congr_left (fun j hj => hf_eq_ind j (by omega)) le_rfl
    rw [hc, conv_ind_eq_rep]
    simp only [h, δ]
    ring
  have hconv_fh_eq : ∀ n ≥ x, conv f h n = conv f_rev h n := by
    intro n hn
    have h1 : conv f h n = ∑ j ∈ Finset.range (x + 1), f j := by
      unfold conv
      simp only [h, mul_one]
      rw [← Finset.sum_subset (Finset.range_mono (show x + 1 ≤ n + 1 by omega))]
      intro j hj hjx
      simp only [Finset.mem_range] at hj hjx
      simp only [f]
      have : ¬ (j ≤ x) := by omega
      simp [this]
    have h2 : conv f_rev h n = ∑ j ∈ Finset.range (x + 1), f (x - j) := by
      unfold conv
      simp only [h, mul_one]
      rw [← Finset.sum_subset (Finset.range_mono (show x + 1 ≤ n + 1 by omega))]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        simp only [f_rev]
        have : j ≤ x := by omega
        simp [this]
      · intro j hj hjx
        simp only [Finset.mem_range] at hj hjx
        simp only [f_rev]
        have : ¬ (j ≤ x) := by omega
        simp [this]
    rw [h1, h2, ← Finset.sum_range_reflect f (x + 1)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have : x + 1 - 1 - j = x - j := by omega
    rw [this]
  have hconv_frev_delta : ∀ n ≥ x + n₀, conv f_rev δ n = 0 := by
    intro n hn
    unfold conv
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hjx : j ≤ x
    · have hge : n₀ ≤ n - j := by omega
      simp only [δ, hrep (n - j) hge]
      ring
    · simp only [f_rev, hjx, ↓reduceIte, zero_mul]
  have hconv_fD : ∀ n, x + n₀ ≤ n → n < y → conv f D n = 0 := by
    intro n hn₁ hn₂
    have hD_eq : conv f D n = conv f h n - conv f (conv f_rev g) n :=
      conv_sub_right f h (conv f_rev g) n
    have hreassoc : conv f (conv f_rev g) n = conv f_rev (conv f g) n := by
      rw [← conv_assoc, conv_comm_fun f f_rev, conv_assoc]
    have hsub : conv f_rev (conv f g) n = conv f_rev (fun k => h k + δ k) n :=
      conv_congr_right (fun k hk => hconv_fg k (by omega)) le_rfl
    rw [hD_eq, hreassoc, hsub, conv_add_right, hconv_fh_eq n (by omega),
        hconv_frev_delta n hn₁]
    ring
  have hconv_frev_card : ∀ n : ℕ,
      conv f_rev g n = (((Finset.range (x + 1)).filter
        (fun a => a ∈ A ∧ x ≤ n + a ∧ n + a - x ∈ B)).card : ℤ) := by
    intro n
    have hstep1 : conv f_rev g n =
        (((Finset.range (n + 1)).filter (fun j => j ≤ x ∧ x - j ∈ A ∧ n - j ∈ B)).card : ℤ) := by
      unfold conv
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      simp only [f_rev, f, g, ind]
      by_cases hjx : j ≤ x
      · have hsubx : x - j ≤ x := by omega
        by_cases hA' : x - j ∈ A <;> by_cases hB' : n - j ∈ B <;> simp [hjx, hsubx, hA', hB']
      · simp [hjx]
    rw [hstep1]
    congr 1
    apply Finset.card_bij (fun j _ => x - j)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨by omega, hj.2.2.1, by omega, ?_⟩
      have : n + (x - j) - x = n - j := by omega
      rw [this]
      exact hj.2.2.2
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter] at hj₁ hj₂
      omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      refine ⟨x - a, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · have : x - (x - a) = a := by omega
        rw [this]
        exact ha.2.1
      · have : n - (x - a) = n + a - x := by omega
        rw [this]
        exact ha.2.2.2
  have hD_nonneg : ∀ n ≥ x + n₀, 0 ≤ D n := by
    intro n hn
    simp only [D]
    rw [hconv_frev_card n]
    suffices hcard : ((Finset.range (x + 1)).filter
        (fun a => a ∈ A ∧ x ≤ n + a ∧ n + a - x ∈ B)).card ≤ 1 by
      have : (((Finset.range (x + 1)).filter
          (fun a => a ∈ A ∧ x ≤ n + a ∧ n + a - x ∈ B)).card : ℤ) ≤ 1 := by exact_mod_cast hcard
      omega
    by_contra hgt
    push Not at hgt
    obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp hgt
    simp only [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    have heq : a₁ + (n + a₂ - x) = a₂ + (n + a₁ - x) := by omega
    have hlt := lem_differences hrep ha₁.2.1 ha₂.2.1 ha₁.2.2.2 ha₂.2.2.2 hne heq
    omega
  have hD_zero_upper : ∀ u, x + n₀ ≤ u → u ≤ 2 * x + n₀ - 1 → D u = 0 := by
    intro u hu₁ hu₂
    have hsum0 : conv f D (u + x) = 0 := hconv_fD (u + x) (by omega) (by omega)
    unfold conv at hsum0
    have hnonneg : ∀ j ∈ Finset.range (u + x + 1), (0 : ℤ) ≤ f j * D (u + x - j) := by
      intro j hj
      by_cases hjx : j ≤ x
      · have hf_nn : (0 : ℤ) ≤ f j := by
          simp only [f]
          split_ifs <;> norm_num
        exact mul_nonneg hf_nn (hD_nonneg (u + x - j) (by omega))
      · simp only [f, hjx, and_false, ↓reduceIte, zero_mul, le_refl]
    have hx_term := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 x
      (Finset.mem_range.mpr (by omega))
    have hfx : f x = 1 := by simp [f, hxA]
    have hsub : u + x - x = u := by omega
    rw [hfx, hsub, one_mul] at hx_term
    exact hx_term
  have hD_zero_full : ∀ n, n₀ ≤ n → n ≤ 2 * x + n₀ - 1 → D n = 0 := by
    by_contra hbad
    push Not at hbad
    set S := (Finset.Icc n₀ (2 * x + n₀ - 1)).filter (fun n => D n ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨n, hn₁, hn₂, hne⟩ := hbad
      exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn₁, hn₂⟩, hne⟩⟩
    set d := S.max' hSne
    have hdmem : d ∈ S := Finset.max'_mem S hSne
    have hd_lo : n₀ ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdmem).1).1
    have hd_hi : d ≤ 2 * x + n₀ - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdmem).1).2
    have hd_ne : D d ≠ 0 := (Finset.mem_filter.mp hdmem).2
    have hd_lt : d < x + n₀ := by
      by_contra hge
      exact hd_ne (hD_zero_upper d (by omega) hd_hi)
    have hsum0 : conv f D (x + d) = 0 := hconv_fD (x + d) (by omega) (by omega)
    unfold conv at hsum0
    have hsingle : ∑ j ∈ Finset.range (x + d + 1), f j * D (x + d - j) = f x * D (x + d - x) := by
      apply Finset.sum_eq_single x
      · intro j hj hjx
        rw [Finset.mem_range] at hj
        by_cases hgt : x < j
        · simp only [f]
          have : ¬ (j ≤ x) := by omega
          simp [this]
        · have hjlt : j < x := by omega
          have hbig : d < x + d - j := by omega
          have hmem_Icc : x + d - j ∈ Finset.Icc n₀ (2 * x + n₀ - 1) :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hnotS : x + d - j ∉ S := fun hmem =>
            not_lt_of_ge (Finset.le_max' S (x + d - j) hmem) hbig
          have hD0 : D (x + d - j) = 0 := by
            by_contra hne0
            exact hnotS (Finset.mem_filter.mpr ⟨hmem_Icc, hne0⟩)
          rw [hD0, mul_zero]
      · intro hxnot
        exfalso
        exact hxnot (Finset.mem_range.mpr (by omega))
    rw [hsingle] at hsum0
    have hfx : f x = 1 := by simp [f, hxA]
    have hsub : x + d - x = d := by omega
    rw [hfx, hsub, one_mul] at hsum0
    exact hd_ne hsum0
  intro b hbB ⟨hb₁, hb₂⟩
  set n := b + x - y
  have hn₁ : n₀ ≤ n := by omega
  have hn₂ : n ≤ 2 * x + n₀ - 1 := by omega
  have hDn : D n = 0 := hD_zero_full n hn₁ hn₂
  have hcard1 : ((Finset.range (x + 1)).filter
      (fun a => a ∈ A ∧ x ≤ n + a ∧ n + a - x ∈ B)).card = 1 := by
    have h1 : conv f_rev g n = 1 := by
      simp only [D] at hDn
      omega
    rw [hconv_frev_card n] at h1
    exact_mod_cast h1
  have hcard_pos : 0 < ((Finset.range (x + 1)).filter
      (fun a => a ∈ A ∧ x ≤ n + a ∧ n + a - x ∈ B)).card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard_pos
  simp only [Finset.mem_filter, Finset.mem_range] at ha
  have heq : y + (n + a - x) = a + b := by omega
  have hne : y ≠ a := by omega
  have hlt := lem_differences hrep hyA ha.2.1 hbB ha.2.2.2 hne heq
  omega

/-! ### Section 5: Counting relations at `y + x` -/

private noncomputable def excess (A B : Set ℕ) (n₀ : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n₀, Int.natAbs ((rep A B k : ℤ) - 1)

private lemma lem_relations {A B : Set ℕ} {n₀ x y : ℕ}
    (hn₀ : 1 ≤ n₀) (hrep : ∀ n ≥ n₀, rep A B n = 1)
    (hxA : x ∈ A) (hyA : y ∈ A) (hxy : x < y)
    (hconsec : ∀ a ∈ A, a ≤ x ∨ y ≤ a)
    (hx_ge : 2 * n₀ ≤ x) (hy_ge : 3 * x + n₀ ≤ y) :
    y - n₀ ≤ cnt A x * cnt B (y + x) ∧
    (2 : ℤ) * (cnt A x : ℤ) - ((excess A B n₀ + n₀ : ℕ) : ℤ) ≤ (cnt A (y + x) : ℤ) := by
  classical
  have hgap := lem_gap_propagation hn₀ hrep hxA hyA hxy hconsec hx_ge hy_ge
  constructor
  · have hrect := rect_identity A B (y - 1)
    have hsum : y - n₀ ≤ ∑ n ∈ Finset.range (y - 1 + 1), rep A B n := by
      have hy1 : y - 1 + 1 = y := by omega
      rw [hy1]
      calc y - n₀ = (Finset.Ico n₀ y).card := by simp
        _ = ∑ _n ∈ Finset.Ico n₀ y, 1 := by simp
        _ = ∑ n ∈ Finset.Ico n₀ y, rep A B n := by
          apply Finset.sum_congr rfl
          intro n hn
          exact (hrep n (Finset.mem_Ico.mp hn).1).symm
        _ ≤ ∑ n ∈ Finset.range y, rep A B n := by
          apply Finset.sum_le_sum_of_subset
          intro n hn
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
    have hAeq : cnt A (y - 1) = cnt A x := cnt_eq_of_gap hxy hconsec
    have hBle : cnt B (y - 1) ≤ cnt B (y + x) := cnt_mono B (by omega)
    calc y - n₀ ≤ cnt A (y - 1) * cnt B (y - 1) := by omega
      _ = cnt A x * cnt B (y - 1) := by rw [hAeq]
      _ ≤ cnt A x * cnt B (y + x) := Nat.mul_le_mul_left _ hBle
  · let f : ℕ → ℤ := fun k => if k ∈ A ∧ k ≤ x then 1 else 0
    let f_y : ℕ → ℤ := fun k => ind A (y + k)
    let g : ℕ → ℤ := ind B
    let h : ℕ → ℤ := fun _ => 1
    let δ : ℕ → ℤ := fun k => (rep A B k : ℤ) - 1
    let δ_y : ℕ → ℤ := fun n => conv f_y g n - 1
    have hconv_fyg_card : ∀ n : ℕ,
        conv f_y g n = (((Finset.range (n + 1)).filter (fun k => y + k ∈ A ∧ n - k ∈ B)).card : ℤ) := by
      intro n
      unfold conv
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro k _
      simp only [f_y, g, ind]
      by_cases h1 : y + k ∈ A <;> by_cases h2 : n - k ∈ B <;> simp [h1, h2]
    have hδy_bounds : ∀ n : ℕ, -1 ≤ δ_y n ∧ δ_y n ≤ 0 := by
      intro n
      have hcard_le : ((Finset.range (n + 1)).filter (fun k => y + k ∈ A ∧ n - k ∈ B)).card ≤
          rep A B (y + n) := by
        unfold rep
        apply Finset.card_le_card_of_injOn (fun k => y + k)
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢
          refine ⟨by omega, hk.2.1, ?_⟩
          have : y + n - (y + k) = n - k := by omega
          rw [this]
          exact hk.2.2
        · intro k₁ _ k₂ _ heq
          dsimp only at heq
          omega
      have hrep1 : rep A B (y + n) = 1 := hrep (y + n) (by omega)
      have hle1 : conv f_y g n ≤ 1 := by
        rw [hconv_fyg_card n]
        have : (((Finset.range (n + 1)).filter (fun k => y + k ∈ A ∧ n - k ∈ B)).card : ℤ) ≤ 1 := by
          exact_mod_cast (hcard_le.trans_eq hrep1)
        exact this
      have hge0 : 0 ≤ conv f_y g n := by
        rw [hconv_fyg_card n]
        exact Nat.cast_nonneg _
      simp only [δ_y]
      omega
    have hδy_zero : ∀ n, n₀ ≤ n → n ≤ x + n₀ - 1 → δ_y n = 0 := by
      intro n hn₁ hn₂
      have hrep1 : rep A B (y + n) = 1 := hrep (y + n) (by omega)
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < rep A B (y + n) by omega)
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      have hya : y ≤ a := by
        rcases hconsec a ha.2.1 with hax | hya
        · exfalso
          exact hgap (y + n - a) ha.2.2 ⟨by omega, by omega⟩
        · exact hya
      have hmem : a - y ∈ (Finset.range (n + 1)).filter (fun k => y + k ∈ A ∧ n - k ∈ B) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_, ?_⟩
        · have : y + (a - y) = a := by omega
          rw [this]
          exact ha.2.1
        · have : n - (a - y) = y + n - a := by omega
          rw [this]
          exact ha.2.2
      have hge1 : 1 ≤ ((Finset.range (n + 1)).filter (fun k => y + k ∈ A ∧ n - k ∈ B)).card :=
        Finset.card_pos.mpr ⟨a - y, hmem⟩
      have hconv_ge1 : 1 ≤ conv f_y g n := by
        rw [hconv_fyg_card n]
        exact_mod_cast hge1
      have hbd := hδy_bounds n
      simp only [δ_y] at hbd ⊢
      omega
    have hconv_fg : ∀ k ≤ x, conv f g k = h k + δ k := by
      intro k hk
      have hc : conv f g k = conv (ind A) (ind B) k := by
        apply conv_congr_left _ le_rfl
        intro j hj
        simp only [f, ind]
        have hjx : j ≤ x := by omega
        by_cases hjA : j ∈ A <;> simp [hjA, hjx]
      rw [hc, conv_ind_eq_rep]
      simp only [h, δ]
      ring
    have hident : conv f_y h x - conv f h x = conv f δ_y x - conv f_y δ x := by
      have h1 : conv f_y (conv f g) x = conv f (conv f_y g) x := by
        rw [← conv_assoc, conv_comm_fun f_y f, conv_assoc]
      have hL : conv f_y (conv f g) x = conv f_y h x + conv f_y δ x := by
        rw [conv_congr_right (fun k hk => hconv_fg k hk) le_rfl, conv_add_right]
      have hR : conv f (conv f_y g) x = conv f h x + conv f δ_y x := by
        have hstep : ∀ k ≤ x, conv f_y g k = h k + δ_y k := by
          intro k _
          simp only [h, δ_y]
          ring
        rw [conv_congr_right hstep le_rfl, conv_add_right]
      linarith
    have hfh : conv f h x = (cnt A x : ℤ) := by
      rw [conv_congr_left (u₂ := ind A) (fun k hk => by simp [f, ind, hk]) le_rfl, conv_ind_one]
    have hfyh : conv f_y h x = (cnt A (y + x) : ℤ) - (cnt A x : ℤ) := by
      have h1 : conv f_y h x = (((Finset.range (x + 1)).filter (fun k => y + k ∈ A)).card : ℤ) := by
        unfold conv
        rw [Finset.card_filter]
        push_cast
        apply Finset.sum_congr rfl
        intro k _
        simp only [f_y, h, ind, mul_one]
      rw [h1]
      have hsh := cnt_shift_eq (A := A) (x := x) (show 1 ≤ y by omega)
      rw [cnt_eq_of_gap hxy hconsec] at hsh
      omega
    have hbound_δy : -(n₀ : ℤ) ≤ conv f δ_y x := by
      rw [conv_comm]
      unfold conv
      have hsplit : ∑ k ∈ Finset.range (x + 1), δ_y k * f (x - k) =
          ∑ k ∈ Finset.range n₀, δ_y k * f (x - k) := by
        rw [← Finset.sum_subset (Finset.range_mono (show n₀ ≤ x + 1 by omega))]
        intro k hk hkn₀
        simp only [Finset.mem_range] at hk hkn₀
        rw [hδy_zero k (by omega) (by omega), zero_mul]
      rw [hsplit]
      calc -(n₀ : ℤ) = ∑ _k ∈ Finset.range n₀, (-1 : ℤ) := by simp
        _ ≤ ∑ k ∈ Finset.range n₀, δ_y k * f (x - k) := by
          apply Finset.sum_le_sum
          intro k _
          have hbd := hδy_bounds k
          simp only [f]
          split_ifs <;> omega
    have hbound_δ : conv f_y δ x ≤ (excess A B n₀ : ℤ) := by
      rw [conv_comm]
      unfold conv excess
      have hsplit : ∑ k ∈ Finset.range (x + 1), δ k * f_y (x - k) =
          ∑ k ∈ Finset.range n₀, δ k * f_y (x - k) := by
        rw [← Finset.sum_subset (Finset.range_mono (show n₀ ≤ x + 1 by omega))]
        intro k hk hkn₀
        simp only [Finset.mem_range] at hk hkn₀
        simp only [δ, hrep k (by omega)]
        ring
      rw [hsplit]
      push_cast
      apply Finset.sum_le_sum
      intro k _
      have habs : δ k ≤ |((rep A B k : ℤ) - 1)| := le_abs_self _
      simp only [f_y, ind]
      split_ifs
      · linarith
      · rw [mul_zero]
        exact abs_nonneg _
    push_cast
    linarith

/-! ### Section 6: Main theorem -/

private lemma final_contradiction {A B : Set ℕ} {n₀ : ℕ} {κ : ℝ}
    (hA : A.Infinite) (hn₀ : 1 ≤ n₀) (hrep : ∀ n ≥ n₀, rep A B n = 1)
    (hκ₁ : 1 < κ) (hκ₂ : κ < 3 / 2)
    (hbound : ∀ᶠ t : ℕ in atTop, (cnt A t * cnt B t : ℝ) ≤ κ * (t : ℝ))
    (hgaps : HasGaps A n₀) : False := by
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨T₀, hT₀⟩ := hbound
  set C : ℕ := excess A B n₀ + n₀
  set ε : ℝ := 3 / 2 - κ with hε_def
  have hε : 0 < ε := by linarith [hε_def]
  have hA_big : ∃ M₁ : ℕ, ∀ x ≥ M₁,
      0 < cnt A x ∧ 3 * (C : ℝ) < ε * (cnt A x : ℝ) := by
    have h1 := (Filter.tendsto_atTop.mp (cnt_tendsto_atTop hA)) (max 1 (Nat.ceil (3 * (C : ℝ) / ε) + 1))
    rw [Filter.eventually_atTop] at h1
    obtain ⟨M₁, hM₁⟩ := h1
    refine ⟨M₁, fun x hx => ?_⟩
    have hge := hM₁ x hx
    refine ⟨by omega, ?_⟩
    have h2 : 3 * (C : ℝ) / ε < (cnt A x : ℝ) := by
      have hc : 3 * (C : ℝ) / ε ≤ (Nat.ceil (3 * (C : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have hge2 : Nat.ceil (3 * (C : ℝ) / ε) + 1 ≤ cnt A x := le_trans (le_max_right _ _) hge
      have hge2' : (Nat.ceil (3 * (C : ℝ) / ε) : ℝ) + 1 ≤ (cnt A x : ℝ) := by exact_mod_cast hge2
      linarith
    have h3 : ε * (3 * (C : ℝ) / ε) < ε * (cnt A x : ℝ) := mul_lt_mul_of_pos_left h2 hε
    have h4 : ε * (3 * (C : ℝ) / ε) = 3 * (C : ℝ) := by field_simp
    linarith
  obtain ⟨M₁, hM₁⟩ := hA_big
  set M₂ : ℕ := Nat.ceil ((n₀ : ℝ) / ε) + 1
  set M : ℕ := max (max M₁ M₂) (max T₀ (2 * n₀))
  obtain ⟨x, y, hxM, hxy, hxA, hyA, hconsec, hy_ge⟩ := hgaps M
  have hxM₁ : M₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxM
  have hxM₂ : M₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxM
  have hxT₀ : T₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxM
  have hx_ge : 2 * n₀ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxM
  obtain ⟨hAx_pos, hCAx⟩ := hM₁ x hxM₁
  obtain ⟨hrel1, hrel2⟩ := lem_relations hn₀ hrep hxA hyA hxy hconsec hx_ge hy_ge
  have hupper : (cnt A (y + x) : ℝ) * (cnt B (y + x) : ℝ) ≤ κ * ((y + x : ℕ) : ℝ) :=
    hT₀ (y + x) (by omega)
  have hrel1_r : (y : ℝ) - (n₀ : ℝ) ≤ (cnt A x : ℝ) * (cnt B (y + x) : ℝ) := by
    have h' : ((y - n₀ : ℕ) : ℝ) ≤ ((cnt A x * cnt B (y + x) : ℕ) : ℝ) := by exact_mod_cast hrel1
    rw [Nat.cast_sub (by omega)] at h'
    push_cast at h'
    linarith
  have hrel2_r : 2 * (cnt A x : ℝ) - (C : ℝ) ≤ (cnt A (y + x) : ℝ) := by
    have h' : ((2 : ℤ) * (cnt A x : ℤ) - ((C : ℕ) : ℤ) : ℝ) ≤ ((cnt A (y + x) : ℤ) : ℝ) := by
      exact_mod_cast hrel2
    push_cast at h'
    linarith
  have hAx_rpos : (0 : ℝ) < (cnt A x : ℝ) := by exact_mod_cast hAx_pos
  have hy_rpos : (0 : ℝ) < (y : ℝ) := by
    have : 0 < y := by omega
    exact_mod_cast this
  have hyx_rpos : (0 : ℝ) < (y : ℝ) + (x : ℝ) := by positivity
  set u : ℝ := (C : ℝ) / (cnt A x : ℝ)
  set v : ℝ := (n₀ : ℝ) / (y : ℝ)
  have hu_nn : 0 ≤ u := by positivity
  have hv_nn : 0 ≤ v := by positivity
  have hu_lt : u < ε / 3 := by
    rw [div_lt_iff₀ hAx_rpos]
    linarith
  have hv_lt : v < ε / 3 := by
    rw [div_lt_iff₀ hy_rpos]
    have hM2_lt : (n₀ : ℝ) / ε < (M₂ : ℝ) := by
      have hc : (n₀ : ℝ) / ε ≤ (Nat.ceil ((n₀ : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have : (M₂ : ℝ) = (Nat.ceil ((n₀ : ℝ) / ε) : ℝ) + 1 := by simp [M₂]
      linarith
    have h3x_le_y : 3 * (M₂ : ℝ) ≤ (y : ℝ) := by
      have : 3 * M₂ ≤ y := by omega
      exact_mod_cast this
    have hmul : ε * ((n₀ : ℝ) / ε) < ε * (M₂ : ℝ) := mul_lt_mul_of_pos_left hM2_lt hε
    have hsimp : ε * ((n₀ : ℝ) / ε) = (n₀ : ℝ) := by field_simp
    nlinarith
  have h2u_nn : 0 ≤ 2 - u := by linarith [hε_def]
  have h1v_nn : 0 ≤ 1 - v := by linarith [hε_def]
  have hy_ratio : (3 / 4 : ℝ) * ((y : ℝ) + (x : ℝ)) ≤ (y : ℝ) := by
    have : (3 * x : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show 3 * x ≤ y by omega)
    linarith
  have hprod_low : (2 - u) * ((y : ℝ) - (n₀ : ℝ)) ≤ (cnt A (y + x) : ℝ) * (cnt B (y + x) : ℝ) := by
    have h2u_eq : (2 - u) * (cnt A x : ℝ) = 2 * (cnt A x : ℝ) - (C : ℝ) := by
      simp only [u]
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hAx_rpos)]
    have hByx_nn : (0 : ℝ) ≤ (cnt B (y + x) : ℝ) := Nat.cast_nonneg _
    have hstep1 : (2 - u) * ((y : ℝ) - (n₀ : ℝ)) ≤
        (2 - u) * ((cnt A x : ℝ) * (cnt B (y + x) : ℝ)) :=
      mul_le_mul_of_nonneg_left hrel1_r h2u_nn
    have hstep2 : (2 - u) * ((cnt A x : ℝ) * (cnt B (y + x) : ℝ)) =
        (2 * (cnt A x : ℝ) - (C : ℝ)) * (cnt B (y + x) : ℝ) := by
      rw [← mul_assoc, h2u_eq]
    have hstep3 : (2 * (cnt A x : ℝ) - (C : ℝ)) * (cnt B (y + x) : ℝ) ≤
        (cnt A (y + x) : ℝ) * (cnt B (y + x) : ℝ) :=
      mul_le_mul_of_nonneg_right hrel2_r hByx_nn
    linarith
  have hyn0_eq : (y : ℝ) - (n₀ : ℝ) = (1 - v) * (y : ℝ) := by
    simp only [v]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hy_rpos)]
  have hstep_ratio : (2 - u) * (1 - v) * ((3 / 4 : ℝ) * ((y : ℝ) + (x : ℝ))) ≤
      (2 - u) * ((y : ℝ) - (n₀ : ℝ)) := by
    calc (2 - u) * (1 - v) * ((3 / 4 : ℝ) * ((y : ℝ) + (x : ℝ)))
        ≤ (2 - u) * (1 - v) * (y : ℝ) :=
          mul_le_mul_of_nonneg_left hy_ratio (mul_nonneg h2u_nn h1v_nn)
      _ = (2 - u) * ((y : ℝ) - (n₀ : ℝ)) := by rw [hyn0_eq]; ring
  have hstrict : κ * ((y : ℝ) + (x : ℝ)) < (2 - u) * (1 - v) * ((3 / 4 : ℝ) * ((y : ℝ) + (x : ℝ))) := by
    have hcoeff : κ < (2 - u) * (1 - v) * (3 / 4 : ℝ) := by
      have huv_nn : 0 ≤ (3 / 4 : ℝ) * u * v := by positivity
      nlinarith [hε_def]
    have hmul := mul_lt_mul_of_pos_right hcoeff hyx_rpos
    linarith
  push_cast at hupper
  linarith

private lemma extract_kappa {f : ℕ → ℝ}
    (hlim : limsup (fun x : ℕ => (f x : EReal)) atTop < ((3 / 2 : ℝ) : EReal)) :
    ∃ κ : ℝ, 1 < κ ∧ κ < 3 / 2 ∧ ∀ᶠ t : ℕ in atTop, f t < κ := by
  set L := limsup (fun x : ℕ => (f x : EReal)) atTop
  have hlt : ∃ κ : ℝ, 1 < κ ∧ κ < 3 / 2 ∧ L < (κ : EReal) := by
    cases hL : L with
    | bot =>
      exact ⟨5 / 4, by norm_num, by norm_num, by simp⟩
    | coe r =>
      rw [hL] at hlim
      have hrlt : r < 3 / 2 := EReal.coe_lt_coe_iff.mp hlim
      refine ⟨max (5 / 4) ((r + 3 / 2) / 2), ?_, ?_, ?_⟩
      · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      · exact max_lt (by norm_num) (by linarith)
      · exact EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    | top =>
      rw [hL] at hlim
      exact absurd hlim (not_lt_of_ge le_top)
  obtain ⟨κ, hκ₁, hκ₂, hLκ⟩ := hlt
  have hev : ∀ᶠ t : ℕ in atTop, (f t : EReal) < (κ : EReal) :=
    Filter.eventually_lt_of_limsup_lt hLκ
  exact ⟨κ, hκ₁, hκ₂, hev.mono fun t ht => EReal.coe_lt_coe_iff.mp ht⟩

/-- Proof of Chen's conjecture (`Erdos785.erdos_785.variants.chen_conjecture`): if $A, B \subseteq
\mathbb{N}$ are infinite sets of positive integers forming an additive complement with
$\limsup_{x \to \infty} A(x) B(x) / x < 3 / 2$, then $A(x) B(x) - x \to \infty$. -/
theorem chen_conjecture :
    ∀ A B : Set ℕ, A.Infinite → B.Infinite → 0 ∉ A → 0 ∉ B → IsAdditiveComplement A B →
      limsup (fun x : ℕ =>
          (((A ∩ Set.Icc 1 x).ncard * (B ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) : EReal)) atTop
          < ((3 / 2 : ℝ) : EReal) →
        Tendsto (fun x : ℕ =>
            ((A ∩ Set.Icc 1 x).ncard * (B ∩ Set.Icc 1 x).ncard : ℝ) - (x : ℝ)) atTop atTop := by
  intro A B hA hB hA₀ hB₀ hcomp hlim
  have hrewrite :
      (fun x : ℕ => ((A ∩ Set.Icc 1 x).ncard * (B ∩ Set.Icc 1 x).ncard : ℝ) - (x : ℝ)) =
      (fun x : ℕ => (cnt A x * cnt B x : ℝ) - (x : ℝ)) := by
    funext x
    rw [ncard_inter_Icc_eq_cnt hA₀ x, ncard_inter_Icc_eq_cnt hB₀ x]
  have hlim' : limsup (fun x : ℕ => ((cnt A x * cnt B x : ℝ) / (x : ℝ) : EReal)) atTop
      < ((3 / 2 : ℝ) : EReal) := by
    convert hlim using 2
    funext x
    rw [ncard_inter_Icc_eq_cnt hA₀ x, ncard_inter_Icc_eq_cnt hB₀ x]
  rw [hrewrite]
  by_contra hnt
  obtain ⟨κ, hκ₁, hκ₂, hκ_ev⟩ := extract_kappa hlim'
  have hbound : ∀ᶠ t : ℕ in atTop, (cnt A t * cnt B t : ℝ) ≤ κ * (t : ℝ) := by
    refine (hκ_ev.and (Filter.eventually_ge_atTop 1)).mono fun t ⟨hlt, ht1⟩ => ?_
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have := (div_lt_iff₀ ht_pos).mp hlt
    linarith
  obtain ⟨n₀, M₀, K, hn₀, hrep, htight⟩ := lem_bounded hcomp hnt
  rcases lem_gaps_either hA hB hrep hκ₁ hκ₂ hbound htight with hAgaps | hBgaps
  · exact final_contradiction hA hn₀ hrep hκ₁ hκ₂ hbound hAgaps
  · refine final_contradiction (B := A) hB hn₀ ?_ hκ₁ hκ₂ ?_ hBgaps
    · intro n hn
      rw [rep_symm]
      exact hrep n hn
    · exact hbound.mono fun t ht => by linarith

end Erdos785Chen
