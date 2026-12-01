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

public import Mathoverflow235893.Defs
public import Mathlib

/-!
# Proof of Mathoverflow 235893 Disproof

Disproves `Mathoverflow235893.mathoverflow_235893` by constructing a
connectedness-preserving bijection `F : ℝ^2 ≃ ℝ^2` via recurrent tubes whose
inverse sends a connected segment to a Cantor set.
-/

section

namespace Mathoverflow235893

open Set Filter Topology

-- ### Module 1: Axis-aligned bump homeomorphisms and finite point moving

private noncomputable def tent (a c b x : ℝ) : ℝ :=
  max 0 (min ((x - a) / (c - a)) ((b - x) / (b - c)))

private lemma tent_eq_zero_of_le_left {a c b x : ℝ} (hac : a < c) (hx : x ≤ a) :
    tent a c b x = 0 := by
  unfold tent
  have h1 : (x - a) / (c - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left (le_trans (min_le_left _ _) h1)

private lemma tent_eq_zero_of_ge_right {a c b x : ℝ} (hcb : c < b) (hx : b ≤ x) :
    tent a c b x = 0 := by
  unfold tent
  have h1 : (b - x) / (b - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left (le_trans (min_le_right _ _) h1)

private lemma tent_eq_left {a c b x : ℝ} (hac : a < c) (hcb : c < b)
    (hax : a ≤ x) (hxc : x ≤ c) : tent a c b x = (x - a) / (c - a) := by
  unfold tent
  have h1 : 0 ≤ (x - a) / (c - a) := div_nonneg (by linarith) (by linarith)
  have h2 : (x - a) / (c - a) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h3 : 1 ≤ (b - x) / (b - c) := (one_le_div (by linarith)).mpr (by linarith)
  rw [min_eq_left (le_trans h2 h3), max_eq_right h1]

private lemma tent_eq_right {a c b x : ℝ} (hac : a < c) (hcb : c < b)
    (hcx : c ≤ x) (hxb : x ≤ b) : tent a c b x = (b - x) / (b - c) := by
  unfold tent
  have h1 : 0 ≤ (b - x) / (b - c) := div_nonneg (by linarith) (by linarith)
  have h2 : (b - x) / (b - c) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h3 : 1 ≤ (x - a) / (c - a) := (one_le_div (by linarith)).mpr (by linarith)
  rw [min_eq_right (le_trans h2 h3), max_eq_right h1]

private lemma tent_self {a c b : ℝ} (hac : a < c) (hcb : c < b) : tent a c b c = 1 := by
  rw [tent_eq_left hac hcb hac.le le_rfl, div_self (by linarith)]

private noncomputable def pl1d (a c₁ c₂ b x : ℝ) : ℝ :=
  x + (c₂ - c₁) * tent a c₁ b x

private lemma pl1d_invol {a c₁ c₂ b x : ℝ} (ha1 : a < c₁) (h1b : c₁ < b)
    (ha2 : a < c₂) (h2b : c₂ < b) : pl1d a c₂ c₁ b (pl1d a c₁ c₂ b x) = x := by
  unfold pl1d
  by_cases hxa : x ≤ a
  · rw [tent_eq_zero_of_le_left ha1 hxa]; simp [tent_eq_zero_of_le_left ha2 hxa]
  · push Not at hxa
    by_cases hxc : x ≤ c₁
    · rw [tent_eq_left ha1 h1b hxa.le hxc]
      set t := (x - a) / (c₁ - a)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hy : x + (c₂ - c₁) * t = a + (c₂ - a) * t := by
        dsimp [t]; field_simp [show c₁ - a ≠ 0 by linarith]; ring
      have hya : a ≤ x + (c₂ - c₁) * t := by rw [hy]; nlinarith
      have hyc : x + (c₂ - c₁) * t ≤ c₂ := by rw [hy]; nlinarith
      rw [tent_eq_left ha2 h2b hya hyc]
      have hdiv : (x + (c₂ - c₁) * t - a) / (c₂ - a) = t := by
        rw [hy]; field_simp [show c₂ - a ≠ 0 by linarith]; ring
      rw [hdiv]; ring
    · push Not at hxc
      by_cases hxb : x ≤ b
      · rw [tent_eq_right ha1 h1b hxc.le hxb]
        set t := (b - x) / (b - c₁)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
        have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hy : x + (c₂ - c₁) * t = b - (b - c₂) * t := by
          dsimp [t]; field_simp [show b - c₁ ≠ 0 by linarith]; ring
        have hyc : c₂ ≤ x + (c₂ - c₁) * t := by rw [hy]; nlinarith
        have hyb : x + (c₂ - c₁) * t ≤ b := by rw [hy]; nlinarith
        rw [tent_eq_right ha2 h2b hyc hyb]
        have hdiv : (b - (x + (c₂ - c₁) * t)) / (b - c₂) = t := by
          rw [hy]; field_simp [show b - c₂ ≠ 0 by linarith]; ring
        rw [hdiv]; ring
      · push Not at hxb
        rw [tent_eq_zero_of_ge_right h1b hxb.le]
        simp [tent_eq_zero_of_ge_right h2b hxb.le]

private noncomputable def horizBump (a x₀ x₁ b y₀ ε : ℝ)
    (ha0 : a < x₀) (h0b : x₀ < b) (ha1 : a < x₁) (h1b : x₁ < b) (hε : 0 < ε) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := by
  let ψ : ℝ → ℝ := fun y ↦ max 0 (1 - |y - y₀| / ε)
  let m : ℝ → ℝ := fun y ↦ x₀ + ψ y * (x₁ - x₀)
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y ↦ le_max_left _ _
  have hψ1 : ∀ y, ψ y ≤ 1 := fun y ↦ by
    apply max_le (by norm_num)
    have : 0 ≤ |y - y₀| / ε := div_nonneg (abs_nonneg _) hε.le
    linarith
  have ham : ∀ y, a < m y := fun y ↦ by
    have hm_eq : m y - a = (1 - ψ y) * (x₀ - a) + ψ y * (x₁ - a) := by dsimp [m]; ring
    have h1 : 0 ≤ (1 - ψ y) * (x₀ - a) := mul_nonneg (by linarith [hψ1 y]) (by linarith)
    have h2 : 0 ≤ ψ y * (x₁ - a) := mul_nonneg (hψ0 y) (by linarith)
    have hpos : 0 < (1 - ψ y) * (x₀ - a) + ψ y * (x₁ - a) := by
      by_cases h0 : ψ y = 0
      · rw [h0]; linarith
      · have hgt : 0 < ψ y := lt_of_le_of_ne (hψ0 y) (Ne.symm h0)
        linarith [mul_pos hgt (show 0 < x₁ - a by linarith)]
    linarith
  have hmb : ∀ y, m y < b := fun y ↦ by
    have hm_eq : b - m y = (1 - ψ y) * (b - x₀) + ψ y * (b - x₁) := by dsimp [m]; ring
    have h1 : 0 ≤ (1 - ψ y) * (b - x₀) := mul_nonneg (by linarith [hψ1 y]) (by linarith)
    have h2 : 0 ≤ ψ y * (b - x₁) := mul_nonneg (hψ0 y) (by linarith)
    have hpos : 0 < (1 - ψ y) * (b - x₀) + ψ y * (b - x₁) := by
      by_cases h0 : ψ y = 0
      · rw [h0]; linarith
      · have hgt : 0 < ψ y := lt_of_le_of_ne (hψ0 y) (Ne.symm h0)
        linarith [mul_pos hgt (show 0 < b - x₁ by linarith)]
    linarith
  have hψ_cont : Continuous ψ := by dsimp [ψ]; fun_prop
  have hm_cont : Continuous m := by dsimp [m]; fun_prop
  refine
    { toFun := fun p ↦ (pl1d a x₀ (m p.2) b p.1, p.2)
      invFun := fun p ↦ (pl1d a (m p.2) x₀ b p.1, p.2)
      left_inv := fun p ↦ Prod.ext (pl1d_invol ha0 h0b (ham p.2) (hmb p.2)) rfl
      right_inv := fun p ↦ Prod.ext (pl1d_invol (ham p.2) (hmb p.2) ha0 h0b) rfl
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · apply Continuous.prodMk _ continuous_snd
    unfold pl1d tent
    have hc1 : Continuous (fun p : ℝ × ℝ ↦ (p.1 - a) / (x₀ - a)) := by fun_prop
    have hc2 : Continuous (fun p : ℝ × ℝ ↦ (b - p.1) / (b - x₀)) := by fun_prop
    exact continuous_fst.add (((hm_cont.comp continuous_snd).sub continuous_const).mul
      (continuous_const.max (hc1.min hc2)))
  · apply Continuous.prodMk _ continuous_snd
    unfold pl1d tent
    have hd1 : ∀ p : ℝ × ℝ, m p.2 - a ≠ 0 := fun p ↦ by linarith [ham p.2]
    have hd2 : ∀ p : ℝ × ℝ, b - m p.2 ≠ 0 := fun p ↦ by linarith [hmb p.2]
    have hc1 : Continuous (fun p : ℝ × ℝ ↦ (p.1 - a) / (m p.2 - a)) :=
      (continuous_fst.sub continuous_const).div
        ((hm_cont.comp continuous_snd).sub continuous_const) hd1
    have hc2 : Continuous (fun p : ℝ × ℝ ↦ (b - p.1) / (b - m p.2)) :=
      (continuous_const.sub continuous_fst).div
        (continuous_const.sub (hm_cont.comp continuous_snd)) hd2
    exact continuous_fst.add ((continuous_const.sub (hm_cont.comp continuous_snd)).mul
      (continuous_const.max (hc1.min hc2)))

private lemma horizBump_apply_center {a x₀ x₁ b y₀ ε : ℝ}
    (ha0 : a < x₀) (h0b : x₀ < b) (ha1 : a < x₁) (h1b : x₁ < b) (hε : 0 < ε) :
    horizBump a x₀ x₁ b y₀ ε ha0 h0b ha1 h1b hε (x₀, y₀) = (x₁, y₀) := by
  apply Prod.ext
  · change pl1d a x₀ (x₀ + max 0 (1 - |y₀ - y₀| / ε) * (x₁ - x₀)) b x₀ = x₁
    unfold pl1d
    rw [tent_self ha0 h0b]
    simp
  · rfl

private lemma horizBump_eq_self_of_not_mem {a x₀ x₁ b y₀ ε : ℝ}
    (ha0 : a < x₀) (h0b : x₀ < b) (ha1 : a < x₁) (h1b : x₁ < b) (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : p ∉ Ioo a b ×ˢ Ioo (y₀ - ε) (y₀ + ε)) :
    horizBump a x₀ x₁ b y₀ ε ha0 h0b ha1 h1b hε p = p := by
  apply Prod.ext
  · change pl1d a x₀ (x₀ + max 0 (1 - |p.2 - y₀| / ε) * (x₁ - x₀)) b p.1 = p.1
    unfold pl1d
    by_cases hxa : p.1 ≤ a
    · rw [tent_eq_zero_of_le_left ha0 hxa]; ring
    · by_cases hxb : b ≤ p.1
      · rw [tent_eq_zero_of_ge_right h0b hxb]; ring
      · push Not at hxa hxb
        have hy : ¬ (y₀ - ε < p.2 ∧ p.2 < y₀ + ε) := fun h ↦ hp ⟨⟨hxa, hxb⟩, h⟩
        have habs : ε ≤ |p.2 - y₀| := by
          rw [le_abs]; by_contra h; push Not at h; exact hy ⟨by linarith, by linarith⟩
        have hdiv : 1 ≤ |p.2 - y₀| / ε := (one_le_div hε).mpr habs
        have hmax : max 0 (1 - |p.2 - y₀| / ε) = 0 := max_eq_left (by linarith)
        rw [hmax]; ring
  · rfl

private lemma move_horiz_segment {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {x₀ x₁ y₀ : ℝ} (hseg : uIcc x₀ x₁ ×ˢ ({y₀} : Set ℝ) ⊆ Ω) :
    ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), h (x₀, y₀) = (x₁, y₀) ∧ ∀ p, p ∉ Ω → h p = p := by
  have hcomp : IsCompact (uIcc x₀ x₁ ×ˢ ({y₀} : Set ℝ)) :=
    isCompact_uIcc.prod isCompact_singleton
  obtain ⟨δ, hδ, hthick⟩ := hcomp.exists_thickening_subset_open hΩ hseg
  set ε := δ / 2
  have hε : 0 < ε := by positivity
  set a := min x₀ x₁ - ε
  set b := max x₀ x₁ + ε
  have ha0 : a < x₀ := by dsimp [a]; linarith [min_le_left x₀ x₁]
  have h0b : x₀ < b := by dsimp [b]; linarith [le_max_left x₀ x₁]
  have ha1 : a < x₁ := by dsimp [a]; linarith [min_le_right x₀ x₁]
  have h1b : x₁ < b := by dsimp [b]; linarith [le_max_right x₀ x₁]
  refine ⟨horizBump a x₀ x₁ b y₀ ε ha0 h0b ha1 h1b hε,
    horizBump_apply_center ha0 h0b ha1 h1b hε, ?_⟩
  intro p hp
  apply horizBump_eq_self_of_not_mem
  intro hmem
  apply hp
  apply hthick
  rw [Metric.mem_thickening_iff]
  refine ⟨(max (min x₀ x₁) (min p.1 (max x₀ x₁)), y₀), ?_, ?_⟩
  · refine ⟨⟨le_max_left _ _, max_le min_le_max (min_le_right _ _)⟩, rfl⟩
  · rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq, abs_lt]
      have hx1 : a < p.1 := hmem.1.1
      have hx2 : p.1 < b := hmem.1.2
      have hlo : min x₀ x₁ ≤ max x₀ x₁ := min_le_max
      by_cases h1 : p.1 ≤ min x₀ x₁
      · rw [min_eq_left (le_trans h1 hlo), max_eq_left h1]
        dsimp [a, ε] at *; constructor <;> linarith
      · push Not at h1
        by_cases h2 : p.1 ≤ max x₀ x₁
        · rw [min_eq_left h2, max_eq_right h1.le]; constructor <;> linarith
        · push Not at h2
          rw [min_eq_right h2.le, max_eq_right hlo]
          dsimp [b, ε] at *; constructor <;> linarith
    · rw [Real.dist_eq, abs_lt]
      have hy1 : y₀ - ε < p.2 := hmem.2.1
      have hy2 : p.2 < y₀ + ε := hmem.2.2
      dsimp [ε] at *; constructor <;> linarith

private lemma move_vert_segment {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {x₀ y₀ y₁ : ℝ} (hseg : ({x₀} : Set ℝ) ×ˢ uIcc y₀ y₁ ⊆ Ω) :
    ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), h (x₀, y₀) = (x₀, y₁) ∧ ∀ p, p ∉ Ω → h p = p := by
  let sw := Homeomorph.prodComm ℝ ℝ
  have hΩ' : IsOpen (sw ⁻¹' Ω) := hΩ.preimage sw.continuous
  have hseg' : uIcc y₀ y₁ ×ˢ ({x₀} : Set ℝ) ⊆ sw ⁻¹' Ω := by
    rintro ⟨y, x⟩ ⟨hy, rfl⟩; exact hseg ⟨rfl, hy⟩
  obtain ⟨h, hmove, hfix⟩ := move_horiz_segment hΩ' hseg'
  refine ⟨sw.trans (h.trans sw), ?_, ?_⟩
  · simp [sw, hmove]
  · intro p hp
    have h1 : h (sw p) = sw p := hfix (sw p) (by simpa [sw] using hp)
    change sw (h (sw p)) = p
    rw [h1]
    exact Prod.swap_swap p

private lemma exists_avoiding_finset (F : Finset ℝ) {u v : ℝ} (huv : u < v) :
    ∃ x ∈ Ioo u v, x ∉ (F : Set ℝ) := by
  have hinf : (Ioo u v).Infinite := Set.Ioo_infinite huv
  obtain ⟨x, hx1, hx2⟩ := (hinf.sdiff F.finite_toSet).nonempty
  exact ⟨x, hx1, hx2⟩

private lemma move_to_corner {k : ℕ} {F : Finset (ℝ × ℝ)} {R : ℝ}
    (hRk : (k : ℝ) + 2 < R)
    (hRF : ∀ z ∈ F, |z.1| < R ∧ |z.2| < R)
    {p : ℝ × ℝ}
    (hpR : |p.1| < R ∧ |p.2| < R)
    (hp : p ∈ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1) ∪ (F : Set (ℝ × ℝ)))ᶜ) :
    ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), h p = (R, R) ∧
      ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1) ∪ (F : Set (ℝ × ℝ)), h z = z := by
  set B : Set (ℝ × ℝ) :=
    Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1) ∪ (F : Set (ℝ × ℝ))
  have hBclosed : IsClosed B :=
    (isClosed_Icc.prod isClosed_Icc).union F.finite_toSet.isClosed
  have hΩ : IsOpen Bᶜ := hBclosed.isOpen_compl
  have hR1 : (1 : ℝ) < R := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hRpos : 0 ≤ R := by linarith
  have htop : ∀ x, |x| ≤ R → uIcc x R ×ˢ ({R} : Set ℝ) ⊆ Bᶜ := by
    intro x _ q hq hB
    have hq2 : q.2 = R := Set.mem_singleton_iff.mp hq.2
    rcases hB with ⟨_, ⟨_, h2⟩⟩ | hF
    · linarith
    · linarith [(abs_lt.mp (hRF q hF).2).2]
  have hright : ∀ y, |y| ≤ R → ({R} : Set ℝ) ×ˢ uIcc y R ⊆ Bᶜ := by
    intro y _ q hq hB
    have hq1 : q.1 = R := Set.mem_singleton_iff.mp hq.1
    rcases hB with ⟨⟨_, h1⟩, _⟩ | hF
    · linarith
    · linarith [(abs_lt.mp (hRF q hF).1).2]
  have hbot : ∀ x, |x| ≤ R → uIcc x R ×ˢ ({-R} : Set ℝ) ⊆ Bᶜ := by
    intro x _ q hq hB
    have hq2 : q.2 = -R := Set.mem_singleton_iff.mp hq.2
    rcases hB with ⟨_, ⟨h1, _⟩⟩ | hF
    · linarith
    · linarith [(abs_lt.mp (hRF q hF).2).1]
  have hleft : ∀ y, |y| ≤ R → ({-R} : Set ℝ) ×ˢ uIcc y R ⊆ Bᶜ := by
    intro y _ q hq hB
    have hq1 : q.1 = -R := Set.mem_singleton_iff.mp hq.1
    rcases hB with ⟨⟨h1, _⟩, _⟩ | hF
    · linarith
    · linarith [(abs_lt.mp (hRF q hF).1).1]
  have hcompose : ∀ {q₁ q₂ q₃ : ℝ × ℝ},
      (∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), h q₁ = q₂ ∧ ∀ z ∈ B, h z = z) →
      (∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), h q₂ = q₃ ∧ ∀ z ∈ B, h z = z) →
      ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), h q₁ = q₃ ∧ ∀ z ∈ B, h z = z := by
    rintro q₁ q₂ q₃ ⟨h₁, hm₁, hf₁⟩ ⟨h₂, hm₂, hf₂⟩
    exact ⟨h₁.trans h₂, by simp [hm₁, hm₂], fun z hz ↦ by simp [hf₁ z hz, hf₂ z hz]⟩
  have hsegH : ∀ {x₀ x₁ y₀}, uIcc x₀ x₁ ×ˢ ({y₀} : Set ℝ) ⊆ Bᶜ →
      ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), h (x₀, y₀) = (x₁, y₀) ∧ ∀ z ∈ B, h z = z := by
    intro x₀ x₁ y₀ hs
    obtain ⟨h, hm, hf⟩ := move_horiz_segment hΩ hs
    exact ⟨h, hm, fun z hz ↦ hf z (not_not.mpr hz)⟩
  have hsegV : ∀ {x₀ y₀ y₁}, ({x₀} : Set ℝ) ×ˢ uIcc y₀ y₁ ⊆ Bᶜ →
      ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), h (x₀, y₀) = (x₀, y₁) ∧ ∀ z ∈ B, h z = z := by
    intro x₀ y₀ y₁ hs
    obtain ⟨h, hm, hf⟩ := move_vert_segment hΩ hs
    exact ⟨h, hm, fun z hz ↦ hf z (not_not.mpr hz)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ p hp
  set δ := min (ε / 2) ((R - max |p.1| |p.2|) / 2)
  have hδ : 0 < δ := by
    apply lt_min (by positivity)
    have : max |p.1| |p.2| < R := max_lt hpR.1 hpR.2
    linarith
  have hδ_le_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrect : p ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1) := fun h ↦ hp (Or.inl h)
  have hcases : p.1 < -1 ∨ 1 < p.1 ∨ p.2 < 0 ∨ (k : ℝ) + 1 < p.2 := by
    by_contra h; push Not at h
    exact hrect ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
  rcases hcases with hx_lt | hx_gt | hy_lt | hy_gt
  · obtain ⟨y', hy'I, hy'F⟩ :=
      exists_avoiding_finset (F.image Prod.snd) (show p.2 - δ < p.2 + δ by linarith)
    have hy'R : |y'| ≤ R := by
      have h1 : |p.2| < R := hpR.2
      have h2 : δ ≤ (R - max |p.1| |p.2|) / 2 := min_le_right _ _
      have h3 : |p.2| ≤ max |p.1| |p.2| := le_max_right _ _
      rw [abs_le] at *; constructor <;> linarith [hy'I.1, hy'I.2]
    have h1 : ({p.1} : Set ℝ) ×ˢ uIcc p.2 y' ⊆ Bᶜ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hx' : x = p.1 := Set.mem_singleton_iff.mp hx
      subst hx'
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa using hε, ?_⟩
      rw [Real.dist_eq, abs_lt]
      rcases hy with ⟨hlo, hhi⟩
      have hmin : p.2 - δ < min p.2 y' := lt_min (by linarith) hy'I.1
      have hmax : max p.2 y' < p.2 + δ := max_lt (by linarith) hy'I.2
      constructor <;> linarith
    have h2 : uIcc p.1 (-R) ×ˢ ({y'} : Set ℝ) ⊆ Bᶜ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hB
      have hy'' : y = y' := Set.mem_singleton_iff.mp hy
      subst hy''
      rcases hB with ⟨⟨h1', _⟩, _⟩ | hF
      · have hmax : max p.1 (-R) < -1 := max_lt hx_lt (by linarith)
        linarith [hx.2]
      · exact hy'F (Finset.mem_image.mpr ⟨(x, y), hF, rfl⟩)
    exact hcompose (hsegV h1) (hcompose (hsegH h2)
      (hcompose (hsegV (hleft y' hy'R)) (hsegH (htop (-R) (by rw [abs_neg, abs_of_nonneg hRpos])))))
  · obtain ⟨y', hy'I, hy'F⟩ :=
      exists_avoiding_finset (F.image Prod.snd) (show p.2 - δ < p.2 + δ by linarith)
    have hy'R : |y'| ≤ R := by
      have h1 : |p.2| < R := hpR.2
      have h2 : δ ≤ (R - max |p.1| |p.2|) / 2 := min_le_right _ _
      have h3 : |p.2| ≤ max |p.1| |p.2| := le_max_right _ _
      rw [abs_le] at *; constructor <;> linarith [hy'I.1, hy'I.2]
    have h1 : ({p.1} : Set ℝ) ×ˢ uIcc p.2 y' ⊆ Bᶜ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hx' : x = p.1 := Set.mem_singleton_iff.mp hx
      subst hx'
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa using hε, ?_⟩
      rw [Real.dist_eq, abs_lt]
      rcases hy with ⟨hlo, hhi⟩
      have hmin : p.2 - δ < min p.2 y' := lt_min (by linarith) hy'I.1
      have hmax : max p.2 y' < p.2 + δ := max_lt (by linarith) hy'I.2
      constructor <;> linarith
    have h2 : uIcc p.1 R ×ˢ ({y'} : Set ℝ) ⊆ Bᶜ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hB
      have hy'' : y = y' := Set.mem_singleton_iff.mp hy
      subst hy''
      rcases hB with ⟨⟨_, h2'⟩, _⟩ | hF
      · have hmin : 1 < min p.1 R := lt_min hx_gt hR1
        linarith [hx.1]
      · exact hy'F (Finset.mem_image.mpr ⟨(x, y), hF, rfl⟩)
    exact hcompose (hsegV h1) (hcompose (hsegH h2) (hsegV (hright y' hy'R)))
  · obtain ⟨x', hx'I, hx'F⟩ :=
      exists_avoiding_finset (F.image Prod.fst) (show p.1 - δ < p.1 + δ by linarith)
    have hx'R : |x'| ≤ R := by
      have h1 : |p.1| < R := hpR.1
      have h2 : δ ≤ (R - max |p.1| |p.2|) / 2 := min_le_right _ _
      have h3 : |p.1| ≤ max |p.1| |p.2| := le_max_left _ _
      rw [abs_le] at *; constructor <;> linarith [hx'I.1, hx'I.2]
    have h1 : uIcc p.1 x' ×ˢ ({p.2} : Set ℝ) ⊆ Bᶜ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hy' : y = p.2 := Set.mem_singleton_iff.mp hy
      subst hy'
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by simpa using hε⟩
      rw [Real.dist_eq, abs_lt]
      rcases hx with ⟨hlo, hhi⟩
      have hmin : p.1 - δ < min p.1 x' := lt_min (by linarith) hx'I.1
      have hmax : max p.1 x' < p.1 + δ := max_lt (by linarith) hx'I.2
      constructor <;> linarith
    have h2 : ({x'} : Set ℝ) ×ˢ uIcc p.2 (-R) ⊆ Bᶜ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hB
      have hx'' : x = x' := Set.mem_singleton_iff.mp hx
      subst hx''
      rcases hB with ⟨_, ⟨h1', _⟩⟩ | hF
      · have hmax : max p.2 (-R) < 0 := max_lt hy_lt (by linarith)
        linarith [hy.2]
      · exact hx'F (Finset.mem_image.mpr ⟨(x, y), hF, rfl⟩)
    exact hcompose (hsegH h1) (hcompose (hsegV h2)
      (hcompose (hsegH (hbot x' hx'R))
        (hsegV (hright (-R) (by rw [abs_neg, abs_of_nonneg hRpos])))))
  · obtain ⟨x', hx'I, hx'F⟩ :=
      exists_avoiding_finset (F.image Prod.fst) (show p.1 - δ < p.1 + δ by linarith)
    have hx'R : |x'| ≤ R := by
      have h1 : |p.1| < R := hpR.1
      have h2 : δ ≤ (R - max |p.1| |p.2|) / 2 := min_le_right _ _
      have h3 : |p.1| ≤ max |p.1| |p.2| := le_max_left _ _
      rw [abs_le] at *; constructor <;> linarith [hx'I.1, hx'I.2]
    have h1 : uIcc p.1 x' ×ˢ ({p.2} : Set ℝ) ⊆ Bᶜ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hy' : y = p.2 := Set.mem_singleton_iff.mp hy
      subst hy'
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by simpa using hε⟩
      rw [Real.dist_eq, abs_lt]
      rcases hx with ⟨hlo, hhi⟩
      have hmin : p.1 - δ < min p.1 x' := lt_min (by linarith) hx'I.1
      have hmax : max p.1 x' < p.1 + δ := max_lt (by linarith) hx'I.2
      constructor <;> linarith
    have h2 : ({x'} : Set ℝ) ×ˢ uIcc p.2 R ⊆ Bᶜ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hB
      have hx'' : x = x' := Set.mem_singleton_iff.mp hx
      subst hx''
      rcases hB with ⟨_, ⟨_, h2'⟩⟩ | hF
      · have hmin : (k : ℝ) + 1 < min p.2 R := lt_min hy_gt (by linarith)
        linarith [hy.1]
      · exact hx'F (Finset.mem_image.mpr ⟨(x, y), hF, rfl⟩)
    exact hcompose (hsegH h1) (hcompose (hsegV h2) (hsegH (htop x' hx'R)))

private lemma move_one_point {k : ℕ} {F : Finset (ℝ × ℝ)} {p q : ℝ × ℝ}
    (hp : p ∈ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1) ∪ (F : Set (ℝ × ℝ)))ᶜ)
    (hq : q ∈ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1) ∪ (F : Set (ℝ × ℝ)))ᶜ) :
    ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), h p = q ∧
      ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1) ∪ (F : Set (ℝ × ℝ)), h z = z := by
  let fmax : ℝ := F.fold max (0 : ℝ) (fun w : ℝ × ℝ ↦ max |w.1| |w.2|)
  let R : ℝ := max (max ((k : ℝ) + 3) (max |p.1| |p.2| + 1))
    (max (max |q.1| |q.2| + 1) (fmax + 1))
  have hRk : (k : ℝ) + 2 < R := by
    have : (k : ℝ) + 3 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have hpR : |p.1| < R ∧ |p.2| < R := by
    have : max |p.1| |p.2| + 1 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
    exact ⟨by linarith [le_max_left |p.1| |p.2|], by linarith [le_max_right |p.1| |p.2|]⟩
  have hqR : |q.1| < R ∧ |q.2| < R := by
    have : max |q.1| |q.2| + 1 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    exact ⟨by linarith [le_max_left |q.1| |q.2|], by linarith [le_max_right |q.1| |q.2|]⟩
  have hRF : ∀ z ∈ F, |z.1| < R ∧ |z.2| < R := by
    intro z hz
    have hfold : max |z.1| |z.2| ≤ fmax :=
      (Finset.le_fold_max (b := (0 : ℝ)) (f := fun w : ℝ × ℝ ↦ max |w.1| |w.2|)
        (max |z.1| |z.2|)).mpr (Or.inr ⟨z, hz, le_rfl⟩)
    have hle : fmax + 1 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
    exact ⟨by linarith [le_max_left |z.1| |z.2|], by linarith [le_max_right |z.1| |z.2|]⟩
  obtain ⟨h₁, hm₁, hf₁⟩ := move_to_corner hRk hRF hpR hp
  obtain ⟨h₂, hm₂, hf₂⟩ := move_to_corner hRk hRF hqR hq
  refine ⟨h₁.trans h₂.symm, ?_, ?_⟩
  · simp [hm₁, ← hm₂]
  · intro z hz
    simp [hf₁ z hz, h₂.symm_apply_eq.mpr (hf₂ z hz).symm]

private lemma move_fin_points {k : ℕ} :
    ∀ {m : ℕ} (p q : Fin m → ℝ × ℝ),
      Function.Injective p → Function.Injective q →
      (∀ i, p i ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1)) →
      (∀ i, q i ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1)) →
      ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
        (∀ i, h (p i) = q i) ∧
        (∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1), h z = z)
  | 0, _, _, _, _, _, _ => ⟨Homeomorph.refl _, fun i ↦ i.elim0, fun _ _ ↦ rfl⟩
  | m + 1, p, q, hp_inj, hq_inj, hp_out, hq_out => by
    let p' : Fin m → ℝ × ℝ := fun i ↦ p i.castSucc
    let q' : Fin m → ℝ × ℝ := fun i ↦ q i.castSucc
    obtain ⟨h₁, hm₁, hf₁⟩ := move_fin_points p' q'
      (hp_inj.comp (Fin.castSucc_injective m)) (hq_inj.comp (Fin.castSucc_injective m))
      (fun i ↦ hp_out i.castSucc) (fun i ↦ hq_out i.castSucc)
    let F : Finset (ℝ × ℝ) := Finset.univ.image q'
    have hcur_out : h₁ (p (Fin.last m)) ∉
        Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1) ∪ (F : Set (ℝ × ℝ)) := by
      rintro (hrect | hF)
      · have hfix := hf₁ (h₁ (p (Fin.last m))) hrect
        have heq : p (Fin.last m) = h₁ (p (Fin.last m)) := h₁.injective hfix.symm
        exact hp_out (Fin.last m) (heq ▸ hrect)
      · rcases Finset.mem_image.mp hF with ⟨i, _, hi⟩
        have heq : p (Fin.last m) = p i.castSucc := h₁.injective (by rw [← hi, hm₁ i])
        exact Fin.castSucc_ne_last i (hp_inj heq).symm
    have hq_last_out : q (Fin.last m) ∉
        Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1) ∪ (F : Set (ℝ × ℝ)) := by
      rintro (hrect | hF)
      · exact hq_out (Fin.last m) hrect
      · rcases Finset.mem_image.mp hF with ⟨i, _, hi⟩
        exact Fin.castSucc_ne_last i (hq_inj hi)
    obtain ⟨h₂, hm₂, hf₂⟩ := move_one_point (k := k) (F := F) hcur_out hq_last_out
    refine ⟨h₁.trans h₂, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [hm₂]
      · intro j
        have hmem : q' j ∈ (F : Set (ℝ × ℝ)) := Finset.mem_image_of_mem q' (Finset.mem_univ j)
        simp [p', q', hm₁ j, hf₂ (q' j) (Or.inr hmem)]
    · intro z hz
      simp [hf₁ z hz, hf₂ z (Or.inl hz)]

-- ### Module 2: Recurrent tube construction

private noncomputable def widthFun (k : ℕ) (lam t : ℝ) : ℝ :=
  max lam (min 1 (1 - 3 * (1 - lam) * (t - ((k : ℝ) + 1))))

private lemma widthFun_pos {k : ℕ} {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    0 < widthFun k lam t := lt_of_lt_of_le hlam (le_max_left _ _)

private lemma widthFun_eq_one {k : ℕ} {lam t : ℝ} (hlam1 : lam ≤ 1) (ht : t ≤ (k : ℝ) + 1) :
    widthFun k lam t = 1 := by
  unfold widthFun
  have h1 : 1 ≤ 1 - 3 * (1 - lam) * (t - ((k : ℝ) + 1)) := by nlinarith
  rw [min_eq_left h1, max_eq_right hlam1]

private lemma widthFun_eq_lam {k : ℕ} {lam t : ℝ} (hlam1 : lam ≤ 1)
    (ht : (k : ℝ) + 1 + 1 / 3 ≤ t) : widthFun k lam t = lam := by
  unfold widthFun
  have h1 : 1 - 3 * (1 - lam) * (t - ((k : ℝ) + 1)) ≤ lam := by nlinarith
  rw [min_eq_right (le_trans h1 hlam1), max_eq_left h1]

private noncomputable def widthHomeo (k : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := by
  have hw_cont : Continuous (widthFun k lam) := by unfold widthFun; fun_prop
  have hw_ne : ∀ t, widthFun k lam t ≠ 0 := fun t ↦ (widthFun_pos hlam t).ne'
  exact
    { toFun := fun p ↦ (widthFun k lam p.2 * p.1, p.2)
      invFun := fun p ↦ (p.1 / widthFun k lam p.2, p.2)
      left_inv := fun p ↦ Prod.ext (mul_div_cancel_left₀ p.1 (hw_ne p.2)) rfl
      right_inv := fun p ↦ Prod.ext (mul_div_cancel₀ p.1 (hw_ne p.2)) rfl
      continuous_toFun := ((hw_cont.comp continuous_snd).mul continuous_fst).prodMk continuous_snd
      continuous_invFun :=
        (continuous_fst.div (hw_cont.comp continuous_snd) (fun p ↦ hw_ne p.2)).prodMk
          continuous_snd }

private noncomputable def gridIdx (k : ℕ) : Finset (ℤ × ℤ) :=
  let N : ℤ := ((k : ℤ) + 1) * (2 : ℤ) ^ k
  Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N

private def gridBox (k : ℕ) (uv : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Ioo ((uv.1 : ℝ) / (2 : ℝ) ^ k) (((uv.1 : ℝ) + 1) / (2 : ℝ) ^ k) ×ˢ
  Ioo ((uv.2 : ℝ) / (2 : ℝ) ^ k) (((uv.2 : ℝ) + 1) / (2 : ℝ) ^ k)

private def gridBoxCl (k : ℕ) (uv : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Icc ((uv.1 : ℝ) / (2 : ℝ) ^ k) (((uv.1 : ℝ) + 1) / (2 : ℝ) ^ k) ×ˢ
  Icc ((uv.2 : ℝ) / (2 : ℝ) ^ k) (((uv.2 : ℝ) + 1) / (2 : ℝ) ^ k)

private lemma gridBox_disjoint {k : ℕ} {uv₁ uv₂ : ℤ × ℤ} (hne : uv₁ ≠ uv₂) :
    Disjoint (gridBox k uv₁) (gridBox k uv₂) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcoord : ∀ (u₁ u₂ : ℤ) (x : ℝ),
      (u₁ : ℝ) / (2 : ℝ) ^ k < x → x < ((u₁ : ℝ) + 1) / (2 : ℝ) ^ k →
      (u₂ : ℝ) / (2 : ℝ) ^ k < x → x < ((u₂ : ℝ) + 1) / (2 : ℝ) ^ k → u₁ = u₂ := by
    intro u₁ u₂ x h1a h1b h2a h2b
    have hlt1 : (u₁ : ℝ) < (u₂ : ℝ) + 1 := by
      have := lt_trans h1a h2b
      rwa [div_lt_div_iff_of_pos_right h2pos] at this
    have hlt2 : (u₂ : ℝ) < (u₁ : ℝ) + 1 := by
      have := lt_trans h2a h1b
      rwa [div_lt_div_iff_of_pos_right h2pos] at this
    have hi1 : u₁ < u₂ + 1 := by exact_mod_cast hlt1
    have hi2 : u₂ < u₁ + 1 := by exact_mod_cast hlt2
    omega
  exact hne (Prod.ext (hcoord uv₁.1 uv₂.1 p.1 hp1.1.1 hp1.1.2 hp2.1.1 hp2.1.2)
    (hcoord uv₁.2 uv₂.2 p.2 hp1.2.1 hp1.2.2 hp2.2.1 hp2.2.2))

private lemma exists_gridIdx_mem_closure {k : ℕ} {y : ℝ × ℝ}
    (hy1 : |y.1| ≤ (k : ℝ) + 1) (hy2 : |y.2| ≤ (k : ℝ) + 1) :
    ∃ uv ∈ gridIdx k, y ∈ gridBoxCl k uv ∧ y ∈ closure (gridBox k uv) ∧
      ∀ q ∈ gridBoxCl k uv, dist y q ≤ (1 / 2 : ℝ) ^ k := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let u : ℤ := Int.floor (y.1 * (2 : ℝ) ^ k)
  let v : ℤ := Int.floor (y.2 * (2 : ℝ) ^ k)
  have hbound : ∀ {x : ℝ}, |x| ≤ (k : ℝ) + 1 →
      -(((k : ℤ) + 1) * (2 : ℤ) ^ k) ≤ Int.floor (x * (2 : ℝ) ^ k) ∧
      Int.floor (x * (2 : ℝ) ^ k) ≤ ((k : ℤ) + 1) * (2 : ℤ) ^ k := by
    intro x hx
    rw [abs_le] at hx
    constructor
    · rw [Int.le_floor]
      have : -(((k : ℝ) + 1) * (2 : ℝ) ^ k) ≤ x * (2 : ℝ) ^ k := by nlinarith
      exact_mod_cast this
    · rw [Int.floor_le_iff]
      have h1 : x * (2 : ℝ) ^ k ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ k := by nlinarith
      have h2 : ((((k : ℤ) + 1) * (2 : ℤ) ^ k : ℤ) : ℝ) = ((k : ℝ) + 1) * (2 : ℝ) ^ k := by
        push_cast; rfl
      linarith
  have huv : (u, v) ∈ gridIdx k := by
    simp only [gridIdx, Finset.mem_product, Finset.mem_Icc]
    exact ⟨hbound hy1, hbound hy2⟩
  have hy_icc1 : y.1 ∈ Icc ((u : ℝ) / (2 : ℝ) ^ k) (((u : ℝ) + 1) / (2 : ℝ) ^ k) := by
    constructor
    · exact (div_le_iff₀ h2pos).mpr (Int.floor_le (y.1 * (2 : ℝ) ^ k))
    · exact (le_div_iff₀ h2pos).mpr (Int.lt_floor_add_one (y.1 * (2 : ℝ) ^ k)).le
  have hy_icc2 : y.2 ∈ Icc ((v : ℝ) / (2 : ℝ) ^ k) (((v : ℝ) + 1) / (2 : ℝ) ^ k) := by
    constructor
    · exact (div_le_iff₀ h2pos).mpr (Int.floor_le (y.2 * (2 : ℝ) ^ k))
    · exact (le_div_iff₀ h2pos).mpr (Int.lt_floor_add_one (y.2 * (2 : ℝ) ^ k)).le
  refine ⟨(u, v), huv, ⟨hy_icc1, hy_icc2⟩, ?_, ?_⟩
  · have hlt1 : (u : ℝ) / (2 : ℝ) ^ k < ((u : ℝ) + 1) / (2 : ℝ) ^ k :=
      div_lt_div_of_pos_right (by linarith) h2pos
    have hlt2 : (v : ℝ) / (2 : ℝ) ^ k < ((v : ℝ) + 1) / (2 : ℝ) ^ k :=
      div_lt_div_of_pos_right (by linarith) h2pos
    rw [gridBox, closure_prod_eq, closure_Ioo hlt1.ne, closure_Ioo hlt2.ne]
    exact ⟨hy_icc1, hy_icc2⟩
  · intro q hq
    rw [Prod.dist_eq, max_le_iff]
    have h12 : (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by rw [one_div, inv_pow, one_div]
    rw [h12]
    constructor
    · rw [Real.dist_eq, abs_le]
      have hsub : (((u : ℝ) + 1) / (2 : ℝ) ^ k) - ((u : ℝ) / (2 : ℝ) ^ k) = 1 / (2 : ℝ) ^ k := by
        ring
      constructor <;> linarith [hy_icc1.1, hy_icc1.2, hq.1.1, hq.1.2]
    · rw [Real.dist_eq, abs_le]
      have hsub : (((v : ℝ) + 1) / (2 : ℝ) ^ k) - ((v : ℝ) / (2 : ℝ) ^ k) = 1 / (2 : ℝ) ^ k := by
        ring
      constructor <;> linarith [hy_icc2.1, hy_icc2.2, hq.2.1, hq.2.2]

private lemma exists_stageStep (k : ℕ) (Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) :
    ∃ Φ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      (∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1), Φ' p = Φ p) ∧
      (∀ uv ∈ gridIdx k,
        (gridBox k uv ∩ (Φ '' (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1)))ᶜ).Nonempty →
        ∃ t ∈ Ioo ((k : ℝ) + 1 + 1 / 3) ((k : ℝ) + 1 + 2 / 3),
        ∃ q ∈ gridBox k uv,
          ∀ a ∈ Icc (-1 : ℝ) 1, dist (Φ' (a, t)) q < (1 / 2 : ℝ) ^ k) := by
  classical
  set M : Set (ℝ × ℝ) := Φ '' (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1))
  let active : Finset (ℤ × ℤ) :=
    (gridIdx k).filter (fun uv ↦ (gridBox k uv ∩ Mᶜ).Nonempty)
  let eAct : Fin active.card ≃ {uv // uv ∈ active} := active.equivFin.symm
  let q : Fin active.card → ℝ × ℝ :=
    fun i ↦ (Finset.mem_filter.mp (eAct i).2).2.some
  have hq_mem : ∀ i, q i ∈ gridBox k (eAct i).1 ∩ Mᶜ :=
    fun i ↦ (Finset.mem_filter.mp (eAct i).2).2.some_mem
  have hq_inj : Function.Injective q := by
    intro i j hij
    by_contra hne
    have hne' : (eAct i).1 ≠ (eAct j).1 := fun h ↦ hne (eAct.injective (Subtype.ext h))
    exact Set.disjoint_left.mp (gridBox_disjoint hne') (hq_mem i).1 (hij ▸ (hq_mem j).1)
  let q' : Fin active.card → ℝ × ℝ := fun i ↦ Φ.symm (q i)
  have hq'_inj : Function.Injective q' := Φ.symm.injective.comp hq_inj
  have hq'_out : ∀ i, q' i ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1) := by
    intro i hmem
    apply (hq_mem i).2
    exact ⟨q' i, hmem, Φ.apply_symm_apply (q i)⟩
  let tParam : Fin active.card → ℝ :=
    fun i ↦ (k : ℝ) + 1 + 1 / 3 + ((i.1 : ℝ) + 1) / (3 * ((active.card : ℝ) + 1))
  have htParam_mem : ∀ i, tParam i ∈ Ioo ((k : ℝ) + 1 + 1 / 3) ((k : ℝ) + 1 + 2 / 3) := by
    intro i
    have hden : (0 : ℝ) < 3 * ((active.card : ℝ) + 1) := by positivity
    have hnum_pos : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
    have hnum_lt : (i.1 : ℝ) + 1 < (active.card : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.2
    constructor
    · dsimp [tParam]; linarith [div_pos hnum_pos hden]
    · dsimp [tParam]
      have : ((i.1 : ℝ) + 1) / (3 * ((active.card : ℝ) + 1)) < 1 / 3 := by
        rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]; linarith
      linarith
  let p' : Fin active.card → ℝ × ℝ := fun i ↦ (0, tParam i)
  have hp'_inj : Function.Injective p' := by
    intro i j hij
    have h2 : tParam i = tParam j := congrArg Prod.snd hij
    dsimp [tParam] at h2
    have hden : (3 * ((active.card : ℝ) + 1)) ≠ 0 := by positivity
    have hdiv_eq :
        ((i.1 : ℝ) + 1) / (3 * ((active.card : ℝ) + 1)) =
        ((j.1 : ℝ) + 1) / (3 * ((active.card : ℝ) + 1)) := by linarith
    have h3 : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := (div_left_inj' hden).mp hdiv_eq
    exact Fin.ext (by exact_mod_cast (by linarith : (i.1 : ℝ) = (j.1 : ℝ)))
  have hp'_out : ∀ i, p' i ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1) := by
    intro i hmem
    linarith [(htParam_mem i).1, hmem.2.2]
  obtain ⟨hMove, hMove_eq, hMove_fix⟩ :=
    move_fin_points p' q' hp'_inj hq'_inj hp'_out hq'_out
  let G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := hMove.trans Φ
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) :=
    isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn G (Icc (-1 : ℝ) 1 ×ˢ Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) :=
    hK.uniformContinuousOn_of_continuous G.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hdist⟩ := huc ((1 / 2 : ℝ) ^ k) (by positivity)
  set lam := min 1 (δ / 2)
  have hlam_pos : 0 < lam := lt_min zero_lt_one (by positivity)
  have hlam_le1 : lam ≤ 1 := min_le_left _ _
  have hlam_lt : lam < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let Φ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (widthHomeo k lam hlam_pos).trans G
  refine ⟨Φ', ?_, ?_⟩
  · intro p hp
    have hw : widthFun k lam p.2 = 1 := widthFun_eq_one hlam_le1 hp.2.2
    have hW : widthHomeo k lam hlam_pos p = p := by
      apply Prod.ext
      · change widthFun k lam p.2 * p.1 = p.1; rw [hw, one_mul]
      · rfl
    change Φ (hMove (widthHomeo k lam hlam_pos p)) = Φ p
    rw [hW, hMove_fix p hp]
  · intro uv huv hne
    have hmem_act : uv ∈ active := Finset.mem_filter.mpr ⟨huv, hne⟩
    let i : Fin active.card := eAct.symm ⟨uv, hmem_act⟩
    have hi_val : (eAct i).1 = uv := by simp [i]
    refine ⟨tParam i, htParam_mem i, q i, hi_val ▸ (hq_mem i).1, ?_⟩
    intro a ha
    have hw : widthFun k lam (tParam i) = lam :=
      widthFun_eq_lam hlam_le1 (htParam_mem i).1.le
    have hΦ' : Φ' (a, tParam i) = G (lam * a, tParam i) := by
      change G (widthFun k lam (tParam i) * a, tParam i) = _
      rw [hw]
    have hG0 : G (0, tParam i) = q i := by
      change Φ (hMove (p' i)) = q i
      rw [hMove_eq i]; exact Φ.apply_symm_apply (q i)
    rw [hΦ', ← hG0]
    apply hdist
    · refine ⟨⟨?_, ?_⟩, ⟨by linarith [(htParam_mem i).1], by linarith [(htParam_mem i).2]⟩⟩
      · nlinarith [ha.1, ha.2, hlam_pos, hlam_le1]
      · nlinarith [ha.1, ha.2, hlam_pos, hlam_le1]
    · exact ⟨⟨by norm_num, by norm_num⟩,
        ⟨by linarith [(htParam_mem i).1], by linarith [(htParam_mem i).2]⟩⟩
    · rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by simpa using hδ⟩
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hlam_pos]
      have ha_abs : |a| ≤ 1 := abs_le.mpr ha
      nlinarith

private noncomputable def stageHomeo : ℕ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  | 0 => Homeomorph.refl (ℝ × ℝ)
  | k + 1 => Classical.choose (exists_stageStep k (stageHomeo k))

private lemma stageHomeo_agree_succ (k : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1)) :
    stageHomeo (k + 1) p = stageHomeo k p :=
  (Classical.choose_spec (exists_stageStep k (stageHomeo k))).1 p hp

private lemma stageHomeo_agree_le {k m : ℕ} (hkm : k ≤ m) {p : ℝ × ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1)) :
    stageHomeo m p = stageHomeo k p := by
  induction hkm with
  | refl => rfl
  | @step j hkj ih =>
    have hp' : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((j : ℝ) + 1) :=
      ⟨hp.1, hp.2.1, le_trans hp.2.2 (by exact_mod_cast Nat.succ_le_succ hkj)⟩
    rw [stageHomeo_agree_succ j hp', ih]

private lemma stageHomeo_visits (k : ℕ) {uv : ℤ × ℤ} (huv : uv ∈ gridIdx k)
    (hne : (gridBox k uv ∩
      (stageHomeo k '' (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1)))ᶜ).Nonempty) :
    ∃ t ∈ Ioo ((k : ℝ) + 1 + 1 / 3) ((k : ℝ) + 1 + 2 / 3),
    ∃ q ∈ gridBox k uv,
      ∀ a ∈ Icc (-1 : ℝ) 1, dist (stageHomeo (k + 1) (a, t)) q < (1 / 2 : ℝ) ^ k :=
  (Classical.choose_spec (exists_stageStep k (stageHomeo k))).2 uv huv hne

private noncomputable def tubeMap (p : ℝ × ℝ) : ℝ × ℝ :=
  stageHomeo (Nat.floor (max p.2 0)) p

private lemma tubeMap_eq_stageHomeo {k : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1)) :
    tubeMap p = stageHomeo k p := by
  unfold tubeMap
  have hmax : max p.2 0 = p.2 := max_eq_left hp.2.1
  rw [hmax]
  set m := Nat.floor p.2
  rcases le_total m k with hmk | hkm
  · have hpm : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((m : ℝ) + 1) :=
      ⟨hp.1, hp.2.1, (Nat.lt_floor_add_one p.2).le⟩
    exact (stageHomeo_agree_le hmk hpm).symm
  · exact stageHomeo_agree_le hkm hp

private lemma tubeMap_continuousOn :
    ContinuousOn tubeMap (Icc (-1 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := by
  intro p hp
  set k := Nat.floor p.2 + 1
  have hp_lt : p.2 < (k : ℝ) + 1 := by
    have := Nat.lt_floor_add_one p.2
    push_cast [k]; linarith
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Iio ((k : ℝ) + 1)) := isOpen_univ.prod isOpen_Iio
  have hnhds : ((univ : Set ℝ) ×ˢ Iio ((k : ℝ) + 1)) ∈ 𝓝[Icc (-1 : ℝ) 1 ×ˢ Ici (0 : ℝ)] p :=
    nhdsWithin_le_nhds (hopen.mem_nhds ⟨trivial, hp_lt⟩)
  have hcont : ContinuousWithinAt (stageHomeo k) (Icc (-1 : ℝ) 1 ×ˢ Ici (0 : ℝ)) p :=
    (stageHomeo k).continuous.continuousWithinAt
  refine hcont.congr_of_eventuallyEq ?_ (tubeMap_eq_stageHomeo ⟨hp.1, hp.2, hp_lt.le⟩)
  filter_upwards [hnhds, self_mem_nhdsWithin] with q hq1 hq2
  exact tubeMap_eq_stageHomeo ⟨hq2.1, hq2.2, hq1.2.le⟩

private lemma tubeMap_injOn :
    Set.InjOn tubeMap (Icc (-1 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := by
  intro p hp q hq heq
  set k := max (Nat.floor p.2) (Nat.floor q.2)
  have hp' : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1) := by
    refine ⟨hp.1, hp.2, ?_⟩
    have h1 : p.2 < (Nat.floor p.2 : ℝ) + 1 := Nat.lt_floor_add_one p.2
    have h2 : (Nat.floor p.2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left _ _
    linarith
  have hq' : q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1) := by
    refine ⟨hq.1, hq.2, ?_⟩
    have h1 : q.2 < (Nat.floor q.2 : ℝ) + 1 := Nat.lt_floor_add_one q.2
    have h2 : (Nat.floor q.2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right _ _
    linarith
  rw [tubeMap_eq_stageHomeo hp', tubeMap_eq_stageHomeo hq'] at heq
  exact (stageHomeo k).injective heq

private def tubeDom : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ)

private def tubeU : Set (ℝ × ℝ) := tubeMap '' tubeDom

private def tubeL : Set (ℝ × ℝ) := tubeUᶜ

private lemma tubeDom_subset_closed :
    tubeDom ⊆ Icc (-1 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
  fun _ hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, le_of_lt (mem_Ioi.mp hp.2)⟩

private lemma tubeMap_image_open_subset {V : Set (ℝ × ℝ)} (hVopen : IsOpen V)
    (hVsub : V ⊆ tubeDom) : IsOpen (tubeMap '' V) := by
  have heq : tubeMap '' V =
      ⋃ k : ℕ, stageHomeo k '' (V ∩ (univ ×ˢ Iio ((k : ℝ) + 1))) := by
    ext y
    simp only [mem_iUnion, mem_image, mem_inter_iff, mem_prod, mem_univ, true_and, mem_Iio]
    constructor
    · rintro ⟨p, hpV, rfl⟩
      set k := Nat.floor p.2 + 1
      have hlt : p.2 < (k : ℝ) + 1 := by push_cast [k]; linarith [Nat.lt_floor_add_one p.2]
      have hp_cl := tubeDom_subset_closed (hVsub hpV)
      exact ⟨k, p, ⟨hpV, hlt⟩, (tubeMap_eq_stageHomeo ⟨hp_cl.1, hp_cl.2, hlt.le⟩).symm⟩
    · rintro ⟨k, p, ⟨hpV, hlt⟩, rfl⟩
      have hp_cl := tubeDom_subset_closed (hVsub hpV)
      exact ⟨p, hpV, tubeMap_eq_stageHomeo ⟨hp_cl.1, hp_cl.2, hlt.le⟩⟩
  rw [heq]
  exact isOpen_iUnion fun k ↦
    (stageHomeo k).isOpenMap _ (hVopen.inter (isOpen_univ.prod isOpen_Iio))

private lemma tubeU_isOpen : IsOpen tubeU :=
  tubeMap_image_open_subset (isOpen_Ioo.prod isOpen_Ioi) Subset.rfl

private noncomputable def tubeHomeo : tubeDom ≃ₜ tubeU := by
  let e : tubeDom ≃ tubeU :=
    Equiv.ofBijective (fun p : tubeDom ↦ ⟨tubeMap p.1, ⟨p.1, p.2, rfl⟩⟩)
      ⟨fun p q h ↦ Subtype.ext (tubeMap_injOn (tubeDom_subset_closed p.2)
          (tubeDom_subset_closed q.2) (congrArg Subtype.val h)),
       fun ⟨_, p, hp, hEq⟩ ↦ ⟨⟨p, hp⟩, Subtype.ext hEq⟩⟩
  have hcont : Continuous e :=
    (tubeMap_continuousOn.mono tubeDom_subset_closed).domRestrict.subtype_mk _
  have hopen : IsOpenMap e := by
    intro s hs
    rw [isOpen_induced_iff] at hs ⊢
    rcases hs with ⟨W, hWopen, rfl⟩
    refine ⟨tubeMap '' (W ∩ tubeDom),
      tubeMap_image_open_subset (hWopen.inter (isOpen_Ioo.prod isOpen_Ioi)) inter_subset_right, ?_⟩
    ext ⟨y, hy⟩
    simp only [mem_preimage, mem_image, Subtype.exists]
    constructor
    · rintro ⟨p, ⟨hpW, hpD⟩, hpEq⟩
      exact ⟨p, hpD, hpW, Subtype.ext hpEq⟩
    · rintro ⟨p, hpD, hpW, hpEq⟩
      exact ⟨p, ⟨hpW, hpD⟩, congrArg Subtype.val hpEq⟩
  exact e.toHomeomorphOfContinuousOpen hcont hopen

private lemma tubeMap_right_edge_mem_L {t : ℝ} (ht : 0 ≤ t) : tubeMap (1, t) ∈ tubeL := by
  rintro ⟨p, hpD, hpEq⟩
  have h1 : p = (1, t) := tubeMap_injOn (tubeDom_subset_closed hpD)
    ⟨⟨by norm_num, le_rfl⟩, ht⟩ hpEq
  have h2 : p.1 = 1 := congrArg Prod.fst h1
  linarith [hpD.1.2]

private lemma tubeMap_init_seg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tubeMap (1, t) = (1, t) := by
  have h := tubeMap_eq_stageHomeo (k := 0) (p := (1, t))
    ⟨⟨by norm_num, le_rfl⟩, ht.1, by linarith [ht.2]⟩
  simpa [stageHomeo] using h

private lemma tubeRecurrence {p : ℝ × ℝ} (hpL : p ∈ tubeL) {r : ℝ} (hr : 0 < r) (T₀ : ℝ) :
    ∃ t > T₀, 0 < t ∧ ∀ a ∈ Icc (-1 : ℝ) 1, dist (tubeMap (a, t)) p < r := by
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (max T₀ (max |p.1| |p.2|))
  obtain ⟨k₂, hk₂⟩ := exists_pow_lt_of_lt_one (show 0 < r / 3 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set k := max k₁ k₂
  have hk_T : T₀ < (k : ℝ) + 1 := by
    have : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k₁ k₂
    linarith [le_max_left T₀ (max |p.1| |p.2|)]
  have hk_p : max |p.1| |p.2| < (k : ℝ) := by
    have : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k₁ k₂
    linarith [le_max_right T₀ (max |p.1| |p.2|)]
  have hk_r : (1 / 2 : ℝ) ^ k < r / 3 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k₂ :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right k₁ k₂)
      _ < r / 3 := hk₂
  set Rk : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((k : ℝ) + 1)
  set Mk : Set (ℝ × ℝ) := stageHomeo k '' Rk
  have hint_sub : interior Mk ⊆ tubeU := by
    have hint_eq : interior Mk = stageHomeo k '' interior Rk :=
      ((stageHomeo k).image_interior Rk).symm
    rw [hint_eq, interior_prod_eq, interior_Icc, interior_Icc]
    rintro y ⟨x, hx, rfl⟩
    have hx_cl : x ∈ Rk := ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
    exact ⟨x, ⟨hx.1, hx.2.1⟩, tubeMap_eq_stageHomeo hx_cl⟩
  have hp_cl : p ∈ closure Mkᶜ := by
    rw [closure_compl]
    exact fun h ↦ hpL (hint_sub h)
  have hball_pos : 0 < min 1 ((1 / 2 : ℝ) ^ k) := lt_min zero_lt_one (by positivity)
  obtain ⟨y, hy_out, hy_ball⟩ :=
    Metric.mem_closure_iff.mp hp_cl (min 1 ((1 / 2 : ℝ) ^ k)) hball_pos
  have hpy_lt1 : dist p y < 1 := lt_of_lt_of_le hy_ball (min_le_left _ _)
  have hpy_ltr : dist p y < (1 / 2 : ℝ) ^ k := lt_of_lt_of_le hy_ball (min_le_right _ _)
  have hy1 : |y.1| ≤ (k : ℝ) + 1 := by
    have hd : |p.1 - y.1| < 1 := by
      have hmax : max (dist p.1 y.1) (dist p.2 y.2) < 1 := by rwa [← Prod.dist_eq]
      have h1 : dist p.1 y.1 < 1 := lt_of_le_of_lt (le_max_left _ _) hmax
      rwa [Real.dist_eq] at h1
    have hp1 : |p.1| < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk_p
    rw [abs_lt] at hd hp1; rw [abs_le]; constructor <;> linarith
  have hy2 : |y.2| ≤ (k : ℝ) + 1 := by
    have hd : |p.2 - y.2| < 1 := by
      have hmax : max (dist p.1 y.1) (dist p.2 y.2) < 1 := by rwa [← Prod.dist_eq]
      have h2 : dist p.2 y.2 < 1 := lt_of_le_of_lt (le_max_right _ _) hmax
      rwa [Real.dist_eq] at h2
    have hp2 : |p.2| < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk_p
    rw [abs_lt] at hd hp2; rw [abs_le]; constructor <;> linarith
  obtain ⟨uv, huv, _, hy_boxcl, hy_boxdist⟩ := exists_gridIdx_mem_closure hy1 hy2
  have hMk_open : IsOpen Mkᶜ :=
    (((stageHomeo k).isClosed_image (s := Rk)).mpr (isClosed_Icc.prod isClosed_Icc)).isOpen_compl
  have hne : (gridBox k uv ∩ Mkᶜ).Nonempty := by
    have := mem_closure_iff.mp hy_boxcl Mkᶜ hMk_open hy_out
    rwa [inter_comm] at this
  obtain ⟨t, htI, q, hq_box, hq_dist⟩ := stageHomeo_visits k huv hne
  refine ⟨t, by linarith [htI.1], by linarith [htI.1, Nat.cast_nonneg (α := ℝ) k], ?_⟩
  intro a ha
  have hteq : tubeMap (a, t) = stageHomeo (k + 1) (a, t) :=
    tubeMap_eq_stageHomeo (k := k + 1) ⟨ha, by linarith [htI.1, Nat.cast_nonneg (α := ℝ) k],
      by push_cast; linarith [htI.2]⟩
  rw [hteq]
  have hq_cl : q ∈ gridBoxCl k uv :=
    ⟨⟨hq_box.1.1.le, hq_box.1.2.le⟩, ⟨hq_box.2.1.le, hq_box.2.2.le⟩⟩
  calc dist (stageHomeo (k + 1) (a, t)) p
      ≤ dist (stageHomeo (k + 1) (a, t)) q + dist q p := dist_triangle _ _ _
    _ ≤ dist (stageHomeo (k + 1) (a, t)) q + (dist q y + dist y p) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ < (1 / 2 : ℝ) ^ k + ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k) := by
        have h1 := hq_dist a ha
        have h2 : dist q y ≤ (1 / 2 : ℝ) ^ k := by rw [dist_comm]; exact hy_boxdist q hq_cl
        have h3 : dist y p < (1 / 2 : ℝ) ^ k := by rw [dist_comm]; exact hpy_ltr
        linarith
    _ < r := by linarith

-- ### Module 3: Source collapse coordinates and gates

private def rayE : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 0}

private noncomputable def vFunc (p : ℝ × ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - p.1) / 2)

private lemma vFunc_continuous : Continuous vFunc := by
  unfold vFunc; fun_prop

private lemma sqrt_sub_nonneg (x y : ℝ) : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2) - x := by
  have h1 : x ≤ Real.sqrt (x ^ 2) := by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self x
  have h2 : Real.sqrt (x ^ 2) ≤ Real.sqrt (x ^ 2 + y ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  linarith

private lemma vFunc_pos_iff {p : ℝ × ℝ} : 0 < vFunc p ↔ p ∉ rayE := by
  unfold vFunc rayE
  rw [Real.sqrt_pos, div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 2), sub_pos]
  constructor
  · intro h ⟨hx, hy⟩
    rw [hy, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hx] at h
    exact lt_irrefl _ h
  · intro hnot
    by_contra hle
    push Not at hle
    have hge := sqrt_sub_nonneg p.1 p.2
    have heq : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) = p.1 := by linarith
    have hx : 0 ≤ p.1 := heq ▸ Real.sqrt_nonneg _
    have hsq : p.1 ^ 2 + p.2 ^ 2 = p.1 ^ 2 := by
      have := congrArg (· ^ 2) heq
      rwa [Real.sq_sqrt (by positivity)] at this
    have hy : p.2 = 0 := sq_eq_zero_iff.mp (by linarith)
    exact hnot ⟨hx, hy⟩

private lemma vFunc_eq_zero_of_mem {p : ℝ × ℝ} (hp : p ∈ rayE) : vFunc p = 0 := by
  unfold vFunc
  rw [hp.2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hp.1, sub_self, zero_div, Real.sqrt_zero]

private lemma rayE_isClosed : IsClosed rayE :=
  (isClosed_le continuous_const continuous_fst).inter
    (isClosed_eq continuous_snd continuous_const)

private noncomputable def sourceHomeo :
    (rayEᶜ : Set (ℝ × ℝ)) ≃ₜ tubeDom := by
  let fwd : (rayEᶜ : Set (ℝ × ℝ)) → tubeDom := fun z ↦
    let v := vFunc z.1
    let u := z.1.2 / (2 * v)
    ⟨(u / (1 + |u|), v⁻¹), by
      have hv : 0 < v := vFunc_pos_iff.mpr z.2
      have hden : 0 < 1 + |u| := by positivity
      refine ⟨⟨?_, ?_⟩, inv_pos.mpr hv⟩
      · rw [lt_div_iff₀ hden]; linarith [neg_abs_le u]
      · rw [div_lt_iff₀ hden]; linarith [le_abs_self u]⟩
  let inv : tubeDom → (rayEᶜ : Set (ℝ × ℝ)) := fun w ↦
    let u := w.1.1 / (1 - |w.1.1|)
    let v := w.1.2⁻¹
    ⟨(u ^ 2 - v ^ 2, 2 * u * v), by
      have hv : 0 < v := inv_pos.mpr w.2.2
      rintro ⟨hx, hy⟩
      have hu : u = 0 := by
        have h2v : 2 * v ≠ 0 := by positivity
        have : u * (2 * v) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right h2v
      rw [hu] at hx
      nlinarith⟩
  have hleft : Function.LeftInverse inv fwd := by
    intro ⟨⟨x, y⟩, hne⟩
    apply Subtype.ext
    dsimp [fwd, inv]
    set v := vFunc (x, y)
    have hv : 0 < v := vFunc_pos_iff.mpr hne
    set u := y / (2 * v)
    have ha_abs : |u / (1 + |u|)| = |u| / (1 + |u|) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 1 + |u|)]
    have hu_eq : (u / (1 + |u|)) / (1 - |u / (1 + |u|)|) = u := by
      rw [ha_abs]
      have h1 : 1 + |u| ≠ 0 := by positivity
      field_simp [h1]; ring
    rw [hu_eq, inv_inv]
    have hv2 : v ^ 2 = (Real.sqrt (x ^ 2 + y ^ 2) - x) / 2 :=
      Real.sq_sqrt (div_nonneg (sqrt_sub_nonneg x y) (by norm_num))
    have hR2 : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hu2 : u ^ 2 = (Real.sqrt (x ^ 2 + y ^ 2) + x) / 2 := by
      dsimp [u]
      have hv_ne : v ≠ 0 := hv.ne'
      have hprod : 2 * v ^ 2 * (Real.sqrt (x ^ 2 + y ^ 2) + x) = y ^ 2 := by
        calc 2 * v ^ 2 * (Real.sqrt (x ^ 2 + y ^ 2) + x)
            = (Real.sqrt (x ^ 2 + y ^ 2) - x) * (Real.sqrt (x ^ 2 + y ^ 2) + x) := by
              rw [hv2]; ring
          _ = Real.sqrt (x ^ 2 + y ^ 2) ^ 2 - x ^ 2 := by ring
          _ = y ^ 2 := by rw [hR2]; ring
      field_simp [hv_ne]
      linarith
    apply Prod.ext
    · linarith
    · dsimp [u]; field_simp [hv.ne']
  have hright : Function.RightInverse inv fwd := by
    intro ⟨⟨a, t⟩, ha, ht⟩
    apply Subtype.ext
    dsimp [fwd, inv]
    set u := a / (1 - |a|)
    set v := t⁻¹
    have hv : 0 < v := inv_pos.mpr ht
    have h1a : 0 < 1 - |a| := by
      have : |a| < 1 := abs_lt.mpr ha
      linarith
    have hR : Real.sqrt ((u ^ 2 - v ^ 2) ^ 2 + (2 * u * v) ^ 2) = u ^ 2 + v ^ 2 := by
      have heq : (u ^ 2 - v ^ 2) ^ 2 + (2 * u * v) ^ 2 = (u ^ 2 + v ^ 2) ^ 2 := by ring
      rw [heq, Real.sqrt_sq (by positivity)]
    have hv_eq : vFunc (u ^ 2 - v ^ 2, 2 * u * v) = v := by
      unfold vFunc; dsimp
      rw [hR]
      have : (u ^ 2 + v ^ 2 - (u ^ 2 - v ^ 2)) / 2 = v ^ 2 := by ring
      rw [this, Real.sqrt_sq hv.le]
    rw [hv_eq]
    have hu_eq : 2 * u * v / (2 * v) = u := by field_simp [hv.ne']
    rw [hu_eq, inv_inv]
    apply Prod.ext
    · dsimp [u]
      rw [abs_div, abs_of_pos h1a]
      field_simp [h1a.ne']; ring
    · rfl
  have hcont_fwd : Continuous fwd := by
    apply Continuous.subtype_mk
    have hv_cont : Continuous (fun z : (rayEᶜ : Set (ℝ × ℝ)) ↦ vFunc z.1) :=
      vFunc_continuous.comp continuous_subtype_val
    have hv_ne : ∀ z : (rayEᶜ : Set (ℝ × ℝ)), vFunc z.1 ≠ 0 :=
      fun z ↦ (vFunc_pos_iff.mpr z.2).ne'
    have hu_cont : Continuous (fun z : (rayEᶜ : Set (ℝ × ℝ)) ↦ z.1.2 / (2 * vFunc z.1)) :=
      (continuous_snd.comp continuous_subtype_val).div
        (continuous_const.mul hv_cont) (fun z ↦ mul_ne_zero two_ne_zero (hv_ne z))
    refine Continuous.prodMk ?_ (hv_cont.inv₀ hv_ne)
    exact hu_cont.div (continuous_const.add hu_cont.abs) (fun z ↦ by positivity)
  have hcont_inv : Continuous inv := by
    apply Continuous.subtype_mk
    have ha_cont : Continuous (fun w : tubeDom ↦ w.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have ht_cont : Continuous (fun w : tubeDom ↦ w.1.2) :=
      continuous_snd.comp continuous_subtype_val
    have h1a_ne : ∀ w : tubeDom, 1 - |w.1.1| ≠ 0 := by
      intro w; have : |w.1.1| < 1 := abs_lt.mpr w.2.1; linarith
    have hu_cont : Continuous (fun w : tubeDom ↦ w.1.1 / (1 - |w.1.1|)) :=
      ha_cont.div (continuous_const.sub ha_cont.abs) h1a_ne
    have hv_cont : Continuous (fun w : tubeDom ↦ w.1.2⁻¹) :=
      ht_cont.inv₀ (fun w ↦ w.2.2.ne')
    exact ((hu_cont.pow 2).sub (hv_cont.pow 2)).prodMk ((continuous_const.mul hu_cont).mul hv_cont)
  exact
    { toFun := fwd
      invFun := inv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont_fwd
      continuous_invFun := hcont_inv }

private lemma sourceHomeo_snd (z : (rayEᶜ : Set (ℝ × ℝ))) :
    (sourceHomeo z).1.2 = (vFunc z.1)⁻¹ := rfl

private def gateN (T : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | vFunc p < T⁻¹}

private lemma gateN_isOpen (T : ℝ) : IsOpen (gateN T) :=
  isOpen_lt vFunc_continuous continuous_const

private lemma rayE_subset_gateN {T : ℝ} (hT : 0 < T) : rayE ⊆ gateN T := by
  intro p hp
  show vFunc p < T⁻¹
  rw [vFunc_eq_zero_of_mem hp]
  exact inv_pos.mpr hT

private lemma not_mem_closure_gateN {T : ℝ} {z : ℝ × ℝ} (hz : z ∉ rayE)
    (hTz : (vFunc z)⁻¹ < T) : z ∉ closure (gateN T) := by
  have hv : 0 < vFunc z := vFunc_pos_iff.mpr hz
  have hT : 0 < T := lt_trans (inv_pos.mpr hv) hTz
  have hcl : closure (gateN T) ⊆ {p : ℝ × ℝ | vFunc p ≤ T⁻¹} :=
    closure_minimal (fun _ (hp : vFunc _ < T⁻¹) ↦ le_of_lt hp)
      (isClosed_le vFunc_continuous continuous_const)
  intro hmem
  have hle : vFunc z ≤ T⁻¹ := hcl hmem
  have hlt : T⁻¹ < vFunc z := by
    have := inv_strictAnti₀ (inv_pos.mpr hv) hTz
    rwa [inv_inv] at this
  linarith

private lemma frontier_gateN_subset {T : ℝ} (hT : 0 < T) {p : ℝ × ℝ}
    (hp : p ∈ frontier (gateN T)) :
    ∃ hpE : p ∉ rayE, (sourceHomeo ⟨p, hpE⟩).1.2 = T := by
  have hcl : closure (gateN T) ⊆ {q : ℝ × ℝ | vFunc q ≤ T⁻¹} :=
    closure_minimal (fun _ (hq : vFunc _ < T⁻¹) ↦ le_of_lt hq)
      (isClosed_le vFunc_continuous continuous_const)
  have hle : vFunc p ≤ T⁻¹ := hcl hp.1
  have hnotlt : ¬ vFunc p < T⁻¹ := by
    have h := hp.2
    rwa [(gateN_isOpen T).interior_eq] at h
  have hv_eq : vFunc p = T⁻¹ := le_antisymm hle (not_lt.mp hnotlt)
  have hpE : p ∉ rayE := vFunc_pos_iff.mp (hv_eq ▸ inv_pos.mpr hT)
  exact ⟨hpE, by rw [sourceHomeo_snd, hv_eq, inv_inv]⟩

-- ### Module 4: Gate lemma for connectedness preservation

private lemma gate_preserves_connected {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} {E : Set X} (hE_closed : IsClosed E)
    (hcont : ContinuousOn g Eᶜ)
    (hE_conn : ∀ s ⊆ E, IsConnected s → IsConnected (g '' s))
    (hgate : ∀ p ∈ g '' E, ∀ O : Set Y, IsOpen O → p ∈ O → ∀ z ∈ Eᶜ,
      ∃ N : Set X, IsOpen N ∧ E ⊆ N ∧ z ∉ closure N ∧ g '' frontier N ⊆ O)
    {C : Set X} (hC : IsConnected C) : IsConnected (g '' C) := by
  refine ⟨hC.nonempty.image g, ?_⟩
  by_cases hsub : C ⊆ E
  · exact (hE_conn C hsub hC).isPreconnected
  · by_cases hdisj : Disjoint C E
    · exact (hC.image g (hcont.mono hdisj.subset_compl_right)).isPreconnected
    · intro U V hU hV hCUV hCU hCV
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hCE : (C ∩ E).Nonempty := Set.not_disjoint_iff.mp hdisj
      have hCEc : (C \ E).Nonempty := Set.not_subset.mp hsub
      suffices hsep : ∀ {U' V' : Set Y}, IsOpen U' → IsOpen V' →
          g '' C ⊆ U' ∪ V' → g '' C ∩ (U' ∩ V') = ∅ →
          (∃ x ∈ C ∩ E, g x ∈ U') → (∃ z ∈ C \ E, g z ∈ V') → False by
        rcases hCE with ⟨x₀, hx₀C, hx₀E⟩
        rcases hCUV ⟨x₀, hx₀C, rfl⟩ with hx₀U | hx₀V
        · by_cases hzV : ∃ z ∈ C \ E, g z ∈ V
          · exact hsep hU hV hCUV hempty ⟨x₀, ⟨hx₀C, hx₀E⟩, hx₀U⟩ hzV
          · push Not at hzV
            rcases hCV with ⟨y, ⟨w, hwC, rfl⟩, hwV⟩
            have hwE : w ∈ E := by
              by_contra hwNotE; exact hzV w ⟨hwC, hwNotE⟩ hwV
            rcases hCEc with ⟨z, hzC, hzNotE⟩
            have hzU : g z ∈ U :=
              (hCUV ⟨z, hzC, rfl⟩).resolve_right (hzV z ⟨hzC, hzNotE⟩)
            exact hsep hV hU (by rwa [union_comm]) (by rwa [inter_comm V U])
              ⟨w, ⟨hwC, hwE⟩, hwV⟩ ⟨z, ⟨hzC, hzNotE⟩, hzU⟩
        · by_cases hzU : ∃ z ∈ C \ E, g z ∈ U
          · exact hsep hV hU (by rwa [union_comm]) (by rwa [inter_comm V U])
              ⟨x₀, ⟨hx₀C, hx₀E⟩, hx₀V⟩ hzU
          · push Not at hzU
            rcases hCU with ⟨y, ⟨w, hwC, rfl⟩, hwU⟩
            have hwE : w ∈ E := by
              by_contra hwNotE; exact hzU w ⟨hwC, hwNotE⟩ hwU
            rcases hCEc with ⟨z, hzC, hzNotE⟩
            have hzV : g z ∈ V :=
              (hCUV ⟨z, hzC, rfl⟩).resolve_left (hzU z ⟨hzC, hzNotE⟩)
            exact hsep hU hV hCUV hempty ⟨w, ⟨hwC, hwE⟩, hwU⟩ ⟨z, ⟨hzC, hzNotE⟩, hzV⟩
      intro U' V' hU' hV' hsub' hemp' ⟨x, ⟨hxC, hxE⟩, hgxU'⟩ ⟨z, ⟨hzC, hzNotE⟩, hgzV'⟩
      obtain ⟨N, hNopen, hEN, hzNotCl, hfr⟩ :=
        hgate (g x) ⟨x, hxE, rfl⟩ U' hU' hgxU' z hzNotE
      let W₁ : Set X := N ∪ (Eᶜ ∩ g ⁻¹' U')
      let W₂ : Set X := (closure N)ᶜ ∩ (Eᶜ ∩ g ⁻¹' V')
      have hW₁ : IsOpen W₁ :=
        hNopen.union (hcont.isOpen_inter_preimage hE_closed.isOpen_compl hU')
      have hW₂ : IsOpen W₂ :=
        isClosed_closure.isOpen_compl.inter
          (hcont.isOpen_inter_preimage hE_closed.isOpen_compl hV')
      have hCW : C ⊆ W₁ ∪ W₂ := by
        intro c hc
        by_cases hcN : c ∈ N
        · exact Or.inl (Or.inl hcN)
        · have hcNotE : c ∉ E := fun h ↦ hcN (hEN h)
          by_cases hcCl : c ∈ closure N
          · have hcFr : c ∈ frontier N := ⟨hcCl, by rwa [hNopen.interior_eq]⟩
            exact Or.inl (Or.inr ⟨hcNotE, hfr ⟨c, hcFr, rfl⟩⟩)
          · rcases hsub' ⟨c, hc, rfl⟩ with hgcU | hgcV
            · exact Or.inl (Or.inr ⟨hcNotE, hgcU⟩)
            · exact Or.inr ⟨hcCl, hcNotE, hgcV⟩
      have hCW₁ : (C ∩ W₁).Nonempty := ⟨x, hxC, Or.inl (hEN hxE)⟩
      have hCW₂ : (C ∩ W₂).Nonempty := ⟨z, hzC, hzNotCl, hzNotE, hgzV'⟩
      obtain ⟨c, hcC, hcW₁, hcW₂⟩ := hC.isPreconnected W₁ W₂ hW₁ hW₂ hCW hCW₁ hCW₂
      have hcNotN : c ∉ N := fun h ↦ hcW₂.1 (subset_closure h)
      have hgcU : g c ∈ U' := (hcW₁.resolve_left hcNotN).2
      have hgcV : g c ∈ V' := hcW₂.2.2
      have hmem : g c ∈ g '' C ∩ (U' ∩ V') := ⟨⟨c, hcC, rfl⟩, hgcU, hgcV⟩
      rw [hemp'] at hmem
      exact hmem

-- ### Module 5: Dense connected tracks on the lateral boundary

private noncomputable def edgeF (t : ℝ) : ℝ × ℝ := tubeMap (1, max t 0)

private lemma edgeF_continuousOn : ContinuousOn edgeF (Ici (0 : ℝ)) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ ((1 : ℝ), max t 0)) (Ici (0 : ℝ)) :=
    (continuous_const.prodMk (continuous_id.max continuous_const)).continuousOn
  refine tubeMap_continuousOn.comp h1 ?_
  intro t ht
  exact ⟨⟨by norm_num, le_rfl⟩, le_max_right t 0⟩

private lemma edgeF_injOn : InjOn edgeF (Ici (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have h1 : ((1 : ℝ), max t₁ 0) = ((1 : ℝ), max t₂ 0) :=
    tubeMap_injOn (x₁ := ((1 : ℝ), max t₁ 0)) (x₂ := ((1 : ℝ), max t₂ 0))
      ⟨⟨by norm_num, le_rfl⟩, le_max_right t₁ 0⟩
      ⟨⟨by norm_num, le_rfl⟩, le_max_right t₂ 0⟩ heq
  have h2 : max t₁ 0 = max t₂ 0 := congrArg Prod.snd h1
  rwa [max_eq_left ht₁, max_eq_left ht₂] at h2

private lemma edgeF_mem_L {t : ℝ} (ht : 0 ≤ t) : edgeF t ∈ tubeL := by
  unfold edgeF
  rw [max_eq_left ht]
  exact tubeMap_right_edge_mem_L ht

private def segC : Set (ℝ × ℝ) := ({1} : Set ℝ) ×ˢ Icc (0 : ℝ) 1

private lemma edgeF_init_seg : edgeF '' Icc (0 : ℝ) 1 = segC := by
  ext ⟨x, y⟩
  simp only [mem_image, mem_Icc, segC, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, hEq⟩
    have he : edgeF t = (1, t) := by
      unfold edgeF; rw [max_eq_left ht0]; exact tubeMap_init_seg ⟨ht0, ht1⟩
    rw [he] at hEq
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact ⟨rfl, ht0, ht1⟩
  · rintro ⟨rfl, hy0, hy1⟩
    refine ⟨y, ⟨hy0, hy1⟩, ?_⟩
    unfold edgeF; rw [max_eq_left hy0]; exact tubeMap_init_seg ⟨hy0, hy1⟩

private lemma segC_subset_L : segC ⊆ tubeL := by
  rw [← edgeF_init_seg]
  rintro _ ⟨t, ht, rfl⟩
  exact edgeF_mem_L ht.1

private lemma edgeF_tail_dense {p : ℝ × ℝ} (hpL : p ∈ tubeL) {r : ℝ} (hr : 0 < r) (T₀ : ℝ) :
    ∃ t > T₀, 0 ≤ t ∧ dist (edgeF t) p < r := by
  obtain ⟨t, htT, ht0, hdist⟩ := tubeRecurrence hpL hr T₀
  refine ⟨t, htT, ht0.le, ?_⟩
  have h1 : edgeF t = tubeMap (1, t) := by unfold edgeF; rw [max_eq_left ht0.le]
  rw [h1]
  exact hdist 1 ⟨by norm_num, le_rfl⟩

private lemma exists_track_interval (i : ℕ) (prev : ℝ) (_hprev : 1 ≤ prev) :
    ∃ a b : ℝ, prev + 1 ≤ a ∧ a + 1 ≤ b ∧
      ∀ uv ∈ gridIdx i, (gridBoxCl i uv ∩ tubeL).Nonempty →
        ∃ t ∈ Icc a b, ∃ q ∈ gridBoxCl i uv, dist (edgeF t) q < (1 / 2 : ℝ) ^ i := by
  classical
  set a := prev + 1
  let pickT : ℤ × ℤ → ℝ := fun uv ↦
    if h : (gridBoxCl i uv ∩ tubeL).Nonempty then
      Classical.choose (edgeF_tail_dense h.some_mem.2 (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ i) a)
    else a + 1
  set b := (gridIdx i).fold max (a + 1) pickT
  have hab : a + 1 ≤ b :=
    (Finset.le_fold_max (b := a + 1) (f := pickT) (a + 1)).mpr (Or.inl le_rfl)
  refine ⟨a, b, le_rfl, hab, ?_⟩
  intro uv huv hne
  have hspec :=
    Classical.choose_spec
      (edgeF_tail_dense hne.some_mem.2 (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ i) a)
  set t := Classical.choose
    (edgeF_tail_dense hne.some_mem.2 (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ i) a)
  have hpick : pickT uv = t := by dsimp [pickT]; rw [dif_pos hne]
  have htb : t ≤ b := by
    rw [← hpick]
    exact (Finset.le_fold_max (b := a + 1) (f := pickT) (pickT uv)).mpr (Or.inr ⟨uv, huv, le_rfl⟩)
  exact ⟨t, ⟨hspec.1.le, htb⟩, hne.some, hne.some_mem.1, hspec.2.2⟩

private noncomputable def trackEnd : ℕ → ℝ × ℝ
  | 0 =>
      let h := exists_track_interval 0 1 le_rfl
      (Classical.choose h, Classical.choose (Classical.choose_spec h))
  | i + 1 =>
      let prev := (trackEnd i).2
      if hp : 1 ≤ prev then
        let h := exists_track_interval (i + 1) prev hp
        (Classical.choose h, Classical.choose (Classical.choose_spec h))
      else (prev + 1, prev + 2)

private lemma trackEnd_spec : ∀ i : ℕ,
    1 < (trackEnd i).1 ∧ (trackEnd i).1 + 1 ≤ (trackEnd i).2 ∧
    (∀ uv ∈ gridIdx i, (gridBoxCl i uv ∩ tubeL).Nonempty →
      ∃ t ∈ Icc (trackEnd i).1 (trackEnd i).2,
      ∃ q ∈ gridBoxCl i uv, dist (edgeF t) q < (1 / 2 : ℝ) ^ i)
  | 0 => by
      have h := exists_track_interval 0 1 le_rfl
      have hs := Classical.choose_spec (Classical.choose_spec h)
      refine ⟨by dsimp [trackEnd]; linarith [hs.1], hs.2.1, hs.2.2⟩
  | i + 1 => by
      have ih := trackEnd_spec i
      have hp : 1 ≤ (trackEnd i).2 := by linarith [ih.1, ih.2.1]
      have h := exists_track_interval (i + 1) (trackEnd i).2 hp
      have hs := Classical.choose_spec (Classical.choose_spec h)
      have heq : trackEnd (i + 1) =
          (Classical.choose h, Classical.choose (Classical.choose_spec h)) := by
        simp [trackEnd, dif_pos hp]
      rw [heq]
      exact ⟨by linarith [hs.1, hp], hs.2.1, hs.2.2⟩

private lemma trackEnd_step (i : ℕ) : (trackEnd i).2 + 1 ≤ (trackEnd (i + 1)).1 := by
  have ih := trackEnd_spec i
  have hp : 1 ≤ (trackEnd i).2 := by linarith [ih.1, ih.2.1]
  have h := exists_track_interval (i + 1) (trackEnd i).2 hp
  have hs := Classical.choose_spec (Classical.choose_spec h)
  have heq : (trackEnd (i + 1)).1 = Classical.choose h := by simp [trackEnd, dif_pos hp]
  rw [heq]
  exact hs.1

private lemma trackEnd_lt_of_lt {i j : ℕ} (hij : i < j) :
    (trackEnd i).2 < (trackEnd j).1 := by
  induction hij with
  | refl => linarith [trackEnd_step i]
  | @step m _ ih =>
    have h1 := (trackEnd_spec m).2.1
    have h2 := trackEnd_step m
    linarith

private noncomputable def trackA (i : ℕ) : Set (ℝ × ℝ) :=
  edgeF '' Icc (trackEnd i).1 (trackEnd i).2

private lemma trackA_subset_L (i : ℕ) : trackA i ⊆ tubeL := by
  rintro _ ⟨t, ht, rfl⟩
  exact edgeF_mem_L (by linarith [ht.1, (trackEnd_spec i).1])

private lemma trackA_isConnected (i : ℕ) : IsConnected (trackA i) := by
  have hle : (trackEnd i).1 ≤ (trackEnd i).2 := by linarith [(trackEnd_spec i).2.1]
  have hsub : Icc (trackEnd i).1 (trackEnd i).2 ⊆ Ici (0 : ℝ) :=
    fun t ht ↦ show (0 : ℝ) ≤ t by linarith [ht.1, (trackEnd_spec i).1]
  exact (isConnected_Icc hle).image edgeF (edgeF_continuousOn.mono hsub)

private lemma trackA_pairwise_disjoint : Pairwise (Function.onFun Disjoint trackA) := by
  intro i j hne
  rw [Function.onFun, Set.disjoint_left]
  rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
  have ht1_0 : 0 ≤ t₁ := by linarith [ht₁.1, (trackEnd_spec i).1]
  have ht2_0 : 0 ≤ t₂ := by linarith [ht₂.1, (trackEnd_spec j).1]
  have heq : t₁ = t₂ := edgeF_injOn ht1_0 ht2_0 hEq.symm
  subst heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [ht₁.2, ht₂.1, trackEnd_lt_of_lt hlt]
  · linarith [ht₂.2, ht₁.1, trackEnd_lt_of_lt hgt]

private lemma trackA_disjoint_segC (i : ℕ) : Disjoint (trackA i) segC := by
  rw [← edgeF_init_seg, Set.disjoint_left]
  rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
  have ht1_0 : 0 ≤ t₁ := by linarith [ht₁.1, (trackEnd_spec i).1]
  have heq : t₁ = t₂ := edgeF_injOn ht1_0 ht₂.1 hEq.symm
  subst heq
  linarith [ht₁.1, ht₂.2, (trackEnd_spec i).1]

private lemma trackA_eventually_meets {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hne : (V ∩ tubeL).Nonempty) : ∃ N : ℕ, ∀ i ≥ N, (trackA i ∩ V).Nonempty := by
  rcases hne with ⟨p, hpV, hpL⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV p hpV
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max |p.1| |p.2|)
  obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (show 0 < r / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨max N₁ N₂, fun i hi ↦ ?_⟩
  have hi1 : max |p.1| |p.2| ≤ (i : ℝ) + 1 := by
    have : (N₁ : ℝ) ≤ (i : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hi
    linarith
  have hi2 : (1 / 2 : ℝ) ^ i < r / 2 := by
    calc (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ N₂ :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hi)
      _ < r / 2 := hN₂
  have hp1 : |p.1| ≤ (i : ℝ) + 1 := le_trans (le_max_left _ _) hi1
  have hp2 : |p.2| ≤ (i : ℝ) + 1 := le_trans (le_max_right _ _) hi1
  obtain ⟨uv, huv, hp_box, _, hbox_dist⟩ := exists_gridIdx_mem_closure hp1 hp2
  obtain ⟨t, htI, q, hq_box, hdist⟩ := (trackEnd_spec i).2.2 uv huv ⟨p, hp_box, hpL⟩
  refine ⟨edgeF t, ⟨t, htI, rfl⟩, hball ?_⟩
  rw [Metric.mem_ball]
  calc dist (edgeF t) p
      ≤ dist (edgeF t) q + dist q p := dist_triangle _ _ _
    _ < (1 / 2 : ℝ) ^ i + (1 / 2 : ℝ) ^ i := by
        have hqp : dist q p ≤ (1 / 2 : ℝ) ^ i := by rw [dist_comm]; exact hbox_dist q hq_box
        linarith
    _ < r := by linarith

private noncomputable def trackD (m : ℕ) : Set (ℝ × ℝ) :=
  ⋃ (i : ℕ) (_ : (Nat.unpair i).1 = m), trackA i

private lemma trackD_subset_L (m : ℕ) : trackD m ⊆ tubeL := by
  rintro y hy
  simp only [trackD, mem_iUnion] at hy
  rcases hy with ⟨i, _, hi⟩
  exact trackA_subset_L i hi

private lemma trackD_pairwise_disjoint : Pairwise (Function.onFun Disjoint trackD) := by
  intro m₁ m₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy1 hy2
  simp only [trackD, mem_iUnion] at hy1 hy2
  rcases hy1 with ⟨i₁, hi₁, h1⟩
  rcases hy2 with ⟨i₂, hi₂, h2⟩
  have hne_i : i₁ ≠ i₂ := fun h ↦ hne (by rw [← hi₁, ← hi₂, h])
  exact Set.disjoint_left.mp (trackA_pairwise_disjoint hne_i) h1 h2

private lemma trackD_disjoint_segC (m : ℕ) : Disjoint (trackD m) segC := by
  rw [Set.disjoint_left]
  intro y hy hC
  simp only [trackD, mem_iUnion] at hy
  rcases hy with ⟨i, _, hi⟩
  exact Set.disjoint_left.mp (trackA_disjoint_segC i) hi hC

private lemma trackD_dense_in_L (m : ℕ) : tubeL ⊆ closure (trackD m) := by
  intro p hpL
  rw [mem_closure_iff]
  intro V hV hpV
  obtain ⟨N, hN⟩ := trackA_eventually_meets hV ⟨p, hpV, hpL⟩
  set i := Nat.pair m N
  have hiN : N ≤ i := Nat.right_le_pair m N
  have him : (Nat.unpair i).1 = m := by simp [i]
  obtain ⟨y, hyA, hyV⟩ := hN i hiN
  refine ⟨y, hyV, ?_⟩
  simp only [trackD, mem_iUnion]
  exact ⟨i, him, hyA⟩

private lemma trackD_isConnected (m : ℕ) : IsConnected (trackD m) := by
  have hnonempty : (trackD m).Nonempty := by
    obtain ⟨y, hy⟩ := (trackA_isConnected (Nat.pair m 0)).nonempty
    refine ⟨y, ?_⟩
    simp only [trackD, mem_iUnion]
    exact ⟨Nat.pair m 0, by simp, hy⟩
  refine ⟨hnonempty, ?_⟩
  intro U V hU hV hsub hDU hDV
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hpiece : ∀ k : ℕ, trackA (Nat.pair m k) ⊆ U ∨ trackA (Nat.pair m k) ⊆ V := by
    intro k
    set i := Nat.pair m k
    have hi_sub : trackA i ⊆ trackD m := by
      intro y hy; simp only [trackD, mem_iUnion]; exact ⟨i, by simp [i], hy⟩
    by_cases h1 : (trackA i ∩ U).Nonempty
    · by_cases h2 : (trackA i ∩ V).Nonempty
      · obtain ⟨y, hyA, hyUV⟩ :=
          (trackA_isConnected i).isPreconnected U V hU hV (hi_sub.trans hsub) h1 h2
        have : y ∈ trackD m ∩ (U ∩ V) := ⟨hi_sub hyA, hyUV⟩
        rw [hempty] at this; exact this.elim
      · left
        intro y hy
        rcases hsub (hi_sub hy) with hyU | hyV
        · exact hyU
        · exact (h2 ⟨y, hy, hyV⟩).elim
    · right
      intro y hy
      rcases hsub (hi_sub hy) with hyU | hyV
      · exact (h1 ⟨y, hy, hyU⟩).elim
      · exact hyV
  by_cases hinfU : ∀ N : ℕ, ∃ k ≥ N, trackA (Nat.pair m k) ⊆ U
  · rcases hDV with ⟨y, hyD, hyV⟩
    obtain ⟨N, hN⟩ := trackA_eventually_meets hV ⟨y, hyV, trackD_subset_L m hyD⟩
    obtain ⟨k, hkN, hkU⟩ := hinfU N
    have hiN : N ≤ Nat.pair m k := le_trans hkN (Nat.right_le_pair m k)
    obtain ⟨z, hzA, hzV⟩ := hN (Nat.pair m k) hiN
    have hzD : z ∈ trackD m := by
      simp only [trackD, mem_iUnion]; exact ⟨Nat.pair m k, by simp, hzA⟩
    have hzUV : z ∈ trackD m ∩ (U ∩ V) := ⟨hzD, hkU hzA, hzV⟩
    rw [hempty] at hzUV; exact hzUV
  · push Not at hinfU
    rcases hinfU with ⟨N₀, hN₀⟩
    rcases hDU with ⟨y, hyD, hyU⟩
    obtain ⟨N, hN⟩ := trackA_eventually_meets hU ⟨y, hyU, trackD_subset_L m hyD⟩
    set k := max N₀ N
    have hkV : trackA (Nat.pair m k) ⊆ V :=
      (hpiece k).resolve_left (hN₀ k (le_max_left _ _))
    have hiN : N ≤ Nat.pair m k := le_trans (le_max_right _ _) (Nat.right_le_pair m k)
    obtain ⟨z, hzA, hzU⟩ := hN (Nat.pair m k) hiN
    have hzD : z ∈ trackD m := by
      simp only [trackD, mem_iUnion]; exact ⟨Nat.pair m k, by simp, hzA⟩
    have hzUV : z ∈ trackD m ∩ (U ∩ V) := ⟨hzD, hzU, hkV hzA⟩
    rw [hempty] at hzUV; exact hzUV

private lemma card_prod_real : Cardinal.mk (ℝ × ℝ) = Cardinal.continuum := by
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real,
    Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]

private lemma trackD_card (m : ℕ) : Cardinal.mk (trackD m) = Cardinal.continuum := by
  apply le_antisymm
  · calc Cardinal.mk (trackD m) ≤ Cardinal.mk (ℝ × ℝ) := Cardinal.mk_subtype_le _
      _ = Cardinal.continuum := card_prod_real
  · set i := Nat.pair m 0
    have hab : (trackEnd i).1 < (trackEnd i).2 := by linarith [(trackEnd_spec i).2.1]
    have hsub : Icc (trackEnd i).1 (trackEnd i).2 ⊆ Ici (0 : ℝ) :=
      fun t ht ↦ show (0 : ℝ) ≤ t by linarith [ht.1, (trackEnd_spec i).1]
    let f : Icc (trackEnd i).1 (trackEnd i).2 → trackD m := fun t ↦
      ⟨edgeF t.1, by simp only [trackD, mem_iUnion]; exact ⟨i, by simp [i], ⟨t.1, t.2, rfl⟩⟩⟩
    have hf : Function.Injective f := by
      intro t₁ t₂ h
      exact Subtype.ext (edgeF_injOn (hsub t₁.2) (hsub t₂.2) (congrArg Subtype.val h))
    calc Cardinal.continuum = Cardinal.mk (Icc (trackEnd i).1 (trackEnd i).2) :=
          (Cardinal.mk_Icc_real hab).symm
      _ ≤ Cardinal.mk (trackD m) := Cardinal.mk_le_of_injective hf

private lemma segC_card : Cardinal.mk segC = Cardinal.continuum := by
  apply le_antisymm
  · calc Cardinal.mk segC ≤ Cardinal.mk (ℝ × ℝ) := Cardinal.mk_subtype_le _
      _ = Cardinal.continuum := card_prod_real
  · let f : Icc (0 : ℝ) 1 → segC := fun t ↦ ⟨(1, t.1), ⟨rfl, t.2⟩⟩
    have hf : Function.Injective f := fun _ _ h ↦
      Subtype.ext (congrArg (Prod.snd ∘ Subtype.val) h)
    calc Cardinal.continuum = Cardinal.mk (Icc (0 : ℝ) 1) := (Cardinal.mk_Icc_real zero_lt_one).symm
      _ ≤ Cardinal.mk segC := Cardinal.mk_le_of_injective hf

-- ### Module 6: Base-4 Cantor set, ray bijection, and main disproof

private noncomputable def cantorTerm (s : ℕ → Bool) (n : ℕ) : ℝ :=
  (if s n then (1 : ℝ) else 0) * (1 / 4 : ℝ) ^ (n + 1)

private noncomputable def cantorMap (s : ℕ → Bool) : ℝ := ∑' n : ℕ, cantorTerm s n

private lemma cantorTerm_nonneg (s : ℕ → Bool) (n : ℕ) : 0 ≤ cantorTerm s n := by
  unfold cantorTerm; split_ifs <;> positivity

private lemma cantorTerm_le (s : ℕ → Bool) (n : ℕ) :
    cantorTerm s n ≤ (1 / 4 : ℝ) ^ (n + 1) := by
  unfold cantorTerm; split_ifs
  · rw [one_mul]
  · rw [zero_mul]; positivity

private lemma geom_quarter_summable : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + 1)) := by
  have h := summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
  exact (summable_nat_add_iff 1).mpr h

private lemma cantorTerm_summable (s : ℕ → Bool) : Summable (cantorTerm s) :=
  Summable.of_nonneg_of_le (cantorTerm_nonneg s) (cantorTerm_le s) geom_quarter_summable

private lemma tsum_quarter_tail (k : ℕ) :
    (∑' j : ℕ, (1 / 4 : ℝ) ^ (j + k + 1)) = (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ k := by
  have heq : (fun j : ℕ ↦ (1 / 4 : ℝ) ^ (j + k + 1)) =
      fun j : ℕ ↦ ((1 / 4 : ℝ) ^ (k + 1)) * (1 / 4 : ℝ) ^ j := by
    ext j; rw [← pow_add]; congr 1; omega
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

private lemma cantor_tail_le (s : ℕ → Bool) (k : ℕ) :
    (∑' j : ℕ, cantorTerm s (j + k)) ≤ (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ k := by
  rw [← tsum_quarter_tail k]
  exact Summable.tsum_le_tsum (fun j ↦ cantorTerm_le s (j + k))
    ((summable_nat_add_iff k).mpr (cantorTerm_summable s))
    ((summable_nat_add_iff k).mpr geom_quarter_summable)

private lemma cantorMap_injective : Function.Injective cantorMap := by
  intro s t hst
  by_contra hne
  have hex : ∃ n : ℕ, s n ≠ t n := by
    by_contra h; push Not at h; exact hne (funext h)
  classical
  set k := Nat.find hex
  have hk_ne : s k ≠ t k := Nat.find_spec hex
  have hlt_eq : ∀ n < k, s n = t n := fun n hn ↦ by
    by_contra h; exact Nat.find_min hex hn h
  have hsplit : ∀ u : ℕ → Bool,
      cantorMap u = (∑ n ∈ Finset.range k, cantorTerm u n) + cantorTerm u k +
        ∑' j : ℕ, cantorTerm u (j + (k + 1)) := by
    intro u
    have h1 := ((cantorTerm_summable u).sum_add_tsum_nat_add (k + 1)).symm
    rw [Finset.sum_range_succ] at h1
    exact h1
  have hsum_eq : ∑ n ∈ Finset.range k, cantorTerm s n = ∑ n ∈ Finset.range k, cantorTerm t n :=
    Finset.sum_congr rfl (fun n hn ↦ by
      simp [cantorTerm, hlt_eq n (Finset.mem_range.mp hn)])
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 1) := by positivity
  cases hs : s k <;> cases ht : t k
  · exact hk_ne (by rw [hs, ht])
  · have htail_s := cantor_tail_le s (k + 1)
    have htail_t : 0 ≤ ∑' j : ℕ, cantorTerm t (j + (k + 1)) :=
      tsum_nonneg (fun j ↦ cantorTerm_nonneg t _)
    have hcs : cantorTerm s k = 0 := by simp [cantorTerm, hs]
    have hct : cantorTerm t k = (1 / 4 : ℝ) ^ (k + 1) := by simp [cantorTerm, ht]
    rw [hsplit s, hsplit t, hsum_eq, hcs, hct] at hst
    linarith
  · have htail_t := cantor_tail_le t (k + 1)
    have htail_s : 0 ≤ ∑' j : ℕ, cantorTerm s (j + (k + 1)) :=
      tsum_nonneg (fun j ↦ cantorTerm_nonneg s _)
    have hct : cantorTerm t k = 0 := by simp [cantorTerm, ht]
    have hcs : cantorTerm s k = (1 / 4 : ℝ) ^ (k + 1) := by simp [cantorTerm, hs]
    rw [hsplit s, hsplit t, hsum_eq, hcs, hct] at hst
    linarith
  · exact hk_ne (by rw [hs, ht])

private lemma cantorMap_continuous : Continuous cantorMap := by
  refine continuous_tsum (u := fun n ↦ (1 / 4 : ℝ) ^ (n + 1)) ?_ geom_quarter_summable ?_
  · intro n
    have h1 : Continuous (fun s : ℕ → Bool ↦ (if s n then (1 : ℝ) else 0)) :=
      (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (continuous_apply n)
    exact h1.mul continuous_const
  · intro n s
    rw [Real.norm_eq_abs, abs_of_nonneg (cantorTerm_nonneg s n)]
    exact cantorTerm_le s n

private noncomputable def cantorSet : Set ℝ := Set.range cantorMap

private lemma cantorSet_subset_Icc : cantorSet ⊆ Icc (0 : ℝ) (1 / 3) := by
  rintro _ ⟨s, rfl⟩
  refine ⟨tsum_nonneg (cantorTerm_nonneg s), ?_⟩
  have h := cantor_tail_le s 0
  simpa [cantorMap] using h

private lemma cantorSet_isClosed : IsClosed cantorSet :=
  (isCompact_range cantorMap_continuous).isClosed

private lemma cantorSet_interior_empty : interior cantorSet = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  rcases interior_subset hx with ⟨s, rfl⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (1 / 4 : ℝ) < 1 by norm_num)
  set T := ∑ n ∈ Finset.range k, cantorTerm s n
  set z := T + (2 / 3 : ℝ) * (1 / 4 : ℝ) ^ k
  have hz_def : z = T + (2 / 3 : ℝ) * (1 / 4 : ℝ) ^ k := rfl
  have hxs : cantorMap s = T + ∑' j : ℕ, cantorTerm s (j + k) :=
    ((cantorTerm_summable s).sum_add_tsum_nat_add k).symm
  have htail_ge : 0 ≤ ∑' j : ℕ, cantorTerm s (j + k) :=
    tsum_nonneg (fun j ↦ cantorTerm_nonneg s _)
  have htail_le := cantor_tail_le s k
  have hz_mem : z ∈ cantorSet := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    constructor <;> linarith
  rcases hz_mem with ⟨t, ht⟩
  by_cases hagree : ∀ j < k, t j = s j
  · have hT_eq : ∑ n ∈ Finset.range k, cantorTerm t n = T :=
      Finset.sum_congr rfl (fun n hn ↦ by simp [cantorTerm, hagree n (Finset.mem_range.mp hn)])
    have ht_split : cantorMap t = T + ∑' j : ℕ, cantorTerm t (j + k) := by
      rw [← hT_eq]; exact ((cantorTerm_summable t).sum_add_tsum_nat_add k).symm
    have htle := cantor_tail_le t k
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    linarith
  · push Not at hagree
    classical
    set j := Nat.find hagree
    have hj_spec := Nat.find_spec hagree
    have hjk : j < k := hj_spec.1
    have hj_ne : t j ≠ s j := hj_spec.2
    have hlt_eq : ∀ n < j, t n = s n := fun n hn ↦ by
      by_contra hne
      exact Nat.find_min hagree hn ⟨lt_trans hn hjk, hne⟩
    set Tj := ∑ n ∈ Finset.range j, cantorTerm s n
    have hTj_t : ∑ n ∈ Finset.range j, cantorTerm t n = Tj :=
      Finset.sum_congr rfl (fun n hn ↦ by simp [cantorTerm, hlt_eq n (Finset.mem_range.mp hn)])
    have ht_split : cantorMap t = Tj + cantorTerm t j +
        ∑' m : ℕ, cantorTerm t (m + (j + 1)) := by
      rw [← hTj_t]
      have h1 := ((cantorTerm_summable t).sum_add_tsum_nat_add (j + 1)).symm
      rw [Finset.sum_range_succ] at h1; exact h1
    have hT_split : T = Tj + cantorTerm s j +
        ∑ n ∈ Finset.Ico (j + 1) k, cantorTerm s n := by
      have h1 : Finset.range k = Finset.range (j + 1) ∪ Finset.Ico (j + 1) k := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) k) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      dsimp [T]; rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
    have hpos_j : (0 : ℝ) < (1 / 4 : ℝ) ^ (j + 1) := by positivity
    have hpos_k : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    have hpow_le : (1 / 4 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ (j + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hjk)
    cases htj : t j <;> cases hsj : s j
    · exact hj_ne (by rw [htj, hsj])
    · have htail_t := cantor_tail_le t (j + 1)
      have hct : cantorTerm t j = 0 := by simp [cantorTerm, htj]
      have hcs : cantorTerm s j = (1 / 4 : ℝ) ^ (j + 1) := by simp [cantorTerm, hsj]
      have hmid_nn : 0 ≤ ∑ n ∈ Finset.Ico (j + 1) k, cantorTerm s n :=
        Finset.sum_nonneg (fun n _ ↦ cantorTerm_nonneg s n)
      rw [ht_split, hct] at ht
      rw [hT_split, hcs] at hz_def
      linarith
    · have htail_t : 0 ≤ ∑' m : ℕ, cantorTerm t (m + (j + 1)) :=
        tsum_nonneg (fun m ↦ cantorTerm_nonneg t _)
      have hct : cantorTerm t j = (1 / 4 : ℝ) ^ (j + 1) := by simp [cantorTerm, htj]
      have hcs : cantorTerm s j = 0 := by simp [cantorTerm, hsj]
      have hmid_le : ∑ n ∈ Finset.Ico (j + 1) k, cantorTerm s n ≤
          (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) := by
        calc ∑ n ∈ Finset.Ico (j + 1) k, cantorTerm s n
            ≤ ∑' m : ℕ, cantorTerm s (m + (j + 1)) := by
              have hsum_eq : ∑ n ∈ Finset.Ico (j + 1) k, cantorTerm s n =
                  ∑ m ∈ Finset.range (k - (j + 1)), cantorTerm s (m + (j + 1)) := by
                refine Finset.sum_bij (fun n _ ↦ n - (j + 1)) ?_ ?_ ?_ ?_
                · intro n hn; simp only [Finset.mem_Ico] at hn; simp only [Finset.mem_range]; omega
                · intro n₁ hn₁ n₂ hn₂ h
                  simp only [Finset.mem_Ico] at hn₁ hn₂; omega
                · intro m hm; simp only [Finset.mem_range] at hm
                  refine ⟨m + (j + 1), by simp only [Finset.mem_Ico]; omega, by omega⟩
                · intro n hn; simp only [Finset.mem_Ico] at hn; congr 1; omega
              rw [hsum_eq]
              exact Summable.sum_le_tsum _ (fun m _ ↦ cantorTerm_nonneg s _)
                ((summable_nat_add_iff (j + 1)).mpr (cantorTerm_summable s))
          _ ≤ (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) := cantor_tail_le s (j + 1)
      have hmid_tight : ∑ n ∈ Finset.Ico (j + 1) k, cantorTerm s n +
          (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ k ≤ (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) := by
        have h1 : ∑ n ∈ Finset.Ico (j + 1) k, cantorTerm s n ≤
            ∑ n ∈ Finset.Ico (j + 1) k, (1 / 4 : ℝ) ^ (n + 1) :=
          Finset.sum_le_sum (fun n _ ↦ cantorTerm_le s n)
        have h2 : ∑ n ∈ Finset.Ico (j + 1) k, (1 / 4 : ℝ) ^ (n + 1) +
            ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + k + 1) =
            ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + (j + 1) + 1) := by
          have ha := (geom_quarter_summable.sum_add_tsum_nat_add k)
          have hb := (geom_quarter_summable.sum_add_tsum_nat_add (j + 1))
          have hrc : Finset.range k = Finset.range (j + 1) ∪ Finset.Ico (j + 1) k := by
            ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) k) := by
            rw [Finset.disjoint_left]; intro n h1 h2
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
          rw [hrc, Finset.sum_union hdisj] at ha
          linarith
        rw [tsum_quarter_tail k, tsum_quarter_tail (j + 1)] at h2
        linarith
      rw [ht_split, hct] at ht
      rw [hT_split, hcs] at hz_def
      linarith
    · exact hj_ne (by rw [htj, hsj])

private lemma cantorSet_not_connected : ¬ IsConnected cantorSet := by
  intro hconn
  have h0 : (0 : ℝ) ∈ cantorSet := ⟨fun _ ↦ false, by simp [cantorMap, cantorTerm]⟩
  have h14 : (1 / 4 : ℝ) ∈ cantorSet := by
    refine ⟨fun n ↦ n == 0, ?_⟩
    unfold cantorMap
    have h := ((cantorTerm_summable (fun n ↦ n == 0)).sum_add_tsum_nat_add 1).symm
    have htail : (∑' j : ℕ, cantorTerm (fun n ↦ n == 0) (j + 1)) = 0 := by
      simp [cantorTerm]
    rw [h, htail]; simp [cantorTerm]
  have h18 : (1 / 8 : ℝ) ∈ cantorSet :=
    hconn.isPreconnected.ordConnected.out h0 h14 ⟨by norm_num, by norm_num⟩
  rcases h18 with ⟨s, hs⟩
  have hsplit : cantorMap s = cantorTerm s 0 + ∑' j : ℕ, cantorTerm s (j + 1) := by
    unfold cantorMap
    have h := ((cantorTerm_summable s).sum_add_tsum_nat_add 1).symm
    simpa using h
  cases hs0 : s 0
  · have hct : cantorTerm s 0 = 0 := by simp [cantorTerm, hs0]
    have htail := cantor_tail_le s 1
    rw [hsplit, hct] at hs
    norm_num at htail; linarith
  · have hct : cantorTerm s 0 = 1 / 4 := by simp [cantorTerm, hs0]
    have htail : 0 ≤ ∑' j : ℕ, cantorTerm s (j + 1) :=
      tsum_nonneg (fun j ↦ cantorTerm_nonneg s _)
    rw [hsplit, hct] at hs
    linarith

private lemma cantorSet_card : Cardinal.mk cantorSet = Cardinal.continuum := by
  have heq : (ℕ → Bool) ≃ cantorSet := Equiv.ofInjective cantorMap cantorMap_injective
  rw [← Cardinal.mk_congr heq, Cardinal.mk_pi]
  simp only [Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id,
    Cardinal.two_power_aleph0]

private lemma isClosed_interior_empty_union {A B : Set ℝ}
    (hAc : IsClosed A) (hAi : interior A = ∅) (hBi : interior B = ∅) :
    interior (A ∪ B) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hsub : Metric.ball x ε ⊆ A ∪ B := hball.trans interior_subset
  have hnotA : ¬ Metric.ball x ε ⊆ A := by
    intro h
    have : x ∈ interior A := mem_interior.mpr ⟨Metric.ball x ε, h, Metric.isOpen_ball,
      Metric.mem_ball_self hε⟩
    rw [hAi] at this; exact this
  obtain ⟨y, hyB, hyNotA⟩ := Set.not_subset.mp hnotA
  have hopen : IsOpen (Metric.ball x ε ∩ Aᶜ) := Metric.isOpen_ball.inter hAc.isOpen_compl
  have hsubB : Metric.ball x ε ∩ Aᶜ ⊆ B := fun z ⟨hz1, hz2⟩ ↦ (hsub hz1).resolve_left hz2
  have : y ∈ interior B := mem_interior.mpr ⟨Metric.ball x ε ∩ Aᶜ, hsubB, hopen, ⟨hyB, hyNotA⟩⟩
  rw [hBi] at this; exact this

private lemma affine_cantor_props {a b : ℝ} (hb : 0 < b) :
    let S := (fun x : ℝ ↦ a + b * x) '' cantorSet
    IsClosed S ∧ interior S = ∅ ∧ S ⊆ Icc a (a + b) ∧ Cardinal.mk S = Cardinal.continuum := by
  let f : ℝ ≃ₜ ℝ :=
    { toFun := fun x ↦ a + b * x
      invFun := fun y ↦ (y - a) / b
      left_inv := fun x ↦ by field_simp [hb.ne']; ring
      right_inv := fun y ↦ by field_simp [hb.ne']; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (f.isClosed_image (s := cantorSet)).mpr cantorSet_isClosed
  · change interior (f '' cantorSet) = ∅
    rw [← f.image_interior, cantorSet_interior_empty, image_empty]
  · rintro _ ⟨x, hx, rfl⟩
    have hxI := cantorSet_subset_Icc hx
    exact ⟨by nlinarith [hxI.1], by nlinarith [hxI.2]⟩
  · have heq : cantorSet ≃ (fun x : ℝ ↦ a + b * x) '' cantorSet :=
      Equiv.Set.image f cantorSet f.injective
    rw [← Cardinal.mk_congr heq, cantorSet_card]

private def PosRatPair : Type := {p : ℚ × ℚ // (0 : ℚ) < p.1 ∧ p.1 < p.2}

private noncomputable def ratEnum : ℕ → PosRatPair :=
  haveI : Nonempty PosRatPair := ⟨⟨(1, 2), by norm_num, by norm_num⟩⟩
  haveI : Countable PosRatPair := Subtype.countable
  Classical.choose (exists_surjective_nat PosRatPair)

private lemma ratEnum_surjective : Function.Surjective ratEnum :=
  haveI : Nonempty PosRatPair := ⟨⟨(1, 2), by norm_num, by norm_num⟩⟩
  haveI : Countable PosRatPair := Subtype.countable
  Classical.choose_spec (exists_surjective_nat PosRatPair)

private lemma exists_cantor_in_open {u v : ℝ} (huv : u < v) {U : Set ℝ}
    (hUc : IsClosed U) (hUi : interior U = ∅) :
    ∃ a b : ℝ, 0 < b ∧ (fun x : ℝ ↦ a + b * x) '' cantorSet ⊆ Ioo u v \ U := by
  have hnotU : ¬ Ioo u v ⊆ U := by
    intro h
    have hm : (u + v) / 2 ∈ interior U :=
      mem_interior.mpr ⟨Ioo u v, h, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
    rw [hUi] at hm; exact hm
  obtain ⟨c, hcI, hcNotU⟩ := Set.not_subset.mp hnotU
  have hopen : IsOpen (Ioo u v ∩ Uᶜ) := isOpen_Ioo.inter hUc.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen c ⟨hcI, hcNotU⟩
  refine ⟨c - ε / 2, ε / 2, by positivity, ?_⟩
  intro y hy
  have hyI : y ∈ Icc (c - ε / 2) (c - ε / 2 + ε / 2) :=
    (affine_cantor_props (by positivity)).2.2.1 hy
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hyI.1, hyI.2]

private noncomputable def cantorRes : Set ℝ := (fun x : ℝ ↦ 2 + 1 * x) '' cantorSet

private noncomputable def cantorSeqAux : ℕ → List (ℝ × ℝ)
  | 0 => []
  | r + 1 =>
      let prev := cantorSeqAux r
      let U : Set ℝ := cantorSet ∪ cantorRes ∪
        ⋃ ab ∈ prev, (fun x : ℝ ↦ ab.1 + ab.2 * x) '' cantorSet
      let pr := (ratEnum r).1
      letI := Classical.propDecidable (IsClosed U ∧ interior U = ∅)
      if h : IsClosed U ∧ interior U = ∅ then
        let hex := exists_cantor_in_open (by exact_mod_cast (ratEnum r).2.2 : (pr.1 : ℝ) < pr.2)
          h.1 h.2
        prev ++ [(Classical.choose hex, Classical.choose (Classical.choose_spec hex))]
      else prev ++ [(0, 1)]

private lemma cantorSeqAux_length (r : ℕ) : (cantorSeqAux r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [cantorSeqAux]
    split_ifs <;> simp [ih]

private lemma cantorSeqAux_props : ∀ r : ℕ,
    let U : Set ℝ := cantorSet ∪ cantorRes ∪
      ⋃ ab ∈ cantorSeqAux r, (fun x : ℝ ↦ ab.1 + ab.2 * x) '' cantorSet
    IsClosed U ∧ interior U = ∅ ∧
    (∀ (i : Fin (cantorSeqAux r).length),
      let ab := (cantorSeqAux r)[i]
      let pr := (ratEnum i.1).1
      0 < ab.2 ∧
      (fun x : ℝ ↦ ab.1 + ab.2 * x) '' cantorSet ⊆ Ioo (pr.1 : ℝ) (pr.2 : ℝ) ∧
      Disjoint ((fun x : ℝ ↦ ab.1 + ab.2 * x) '' cantorSet) (cantorSet ∪ cantorRes)) ∧
    (∀ (i j : Fin (cantorSeqAux r).length), i < j →
      let abi := (cantorSeqAux r)[i]
      let abj := (cantorSeqAux r)[j]
      Disjoint ((fun x : ℝ ↦ abi.1 + abi.2 * x) '' cantorSet)
        ((fun x : ℝ ↦ abj.1 + abj.2 * x) '' cantorSet))
  | 0 => by
    have hres := affine_cantor_props (a := 2) (b := 1) zero_lt_one
    have hU : (cantorSet ∪ cantorRes ∪
        ⋃ ab ∈ cantorSeqAux 0, (fun x : ℝ ↦ ab.1 + ab.2 * x) '' cantorSet) =
        cantorSet ∪ cantorRes := by simp [cantorSeqAux]
    refine ⟨?_, ?_, fun i ↦ (Nat.not_lt_zero _ i.2).elim, fun i _ _ ↦ (Nat.not_lt_zero _ i.2).elim⟩
    · rw [hU]; exact cantorSet_isClosed.union hres.1
    · rw [hU]
      exact isClosed_interior_empty_union cantorSet_isClosed cantorSet_interior_empty hres.2.1
  | r + 1 => by
    have ih := cantorSeqAux_props r
    set prev := cantorSeqAux r
    set U : Set ℝ := cantorSet ∪ cantorRes ∪
      ⋃ ab ∈ prev, (fun x : ℝ ↦ ab.1 + ab.2 * x) '' cantorSet
    have hU : IsClosed U ∧ interior U = ∅ := ⟨ih.1, ih.2.1⟩
    set pr := (ratEnum r).1
    have hpr : (pr.1 : ℝ) < (pr.2 : ℝ) := by exact_mod_cast (ratEnum r).2.2
    have hex := exists_cantor_in_open hpr hU.1 hU.2
    set a := Classical.choose hex
    set b := Classical.choose (Classical.choose_spec hex)
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    have hb : 0 < b := hspec.1
    have hsub : (fun x : ℝ ↦ a + b * x) '' cantorSet ⊆ Ioo (pr.1 : ℝ) (pr.2 : ℝ) \ U := hspec.2
    have hS := affine_cantor_props (a := a) hb
    have hlist : cantorSeqAux (r + 1) = prev ++ [(a, b)] := by
      unfold cantorSeqAux; dsimp only; rw [dif_pos hU]
    have hU' : (cantorSet ∪ cantorRes ∪
        ⋃ ab ∈ cantorSeqAux (r + 1), (fun x : ℝ ↦ ab.1 + ab.2 * x) '' cantorSet) =
        U ∪ ((fun x : ℝ ↦ a + b * x) '' cantorSet) := by
      rw [hlist]
      ext x
      simp only [U, mem_union, mem_iUnion, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((hx | hx) | ⟨ab, hab | rfl, hx⟩)
        · exact Or.inl (Or.inl (Or.inl hx))
        · exact Or.inl (Or.inl (Or.inr hx))
        · exact Or.inl (Or.inr ⟨ab, hab, hx⟩)
        · exact Or.inr hx
      · rintro (((hx | hx) | ⟨ab, hab, hx⟩) | hx)
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨ab, Or.inl hab, hx⟩
        · exact Or.inr ⟨(a, b), Or.inr rfl, hx⟩
    have hlen : prev.length = r := cantorSeqAux_length r
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hU']; exact hU.1.union hS.1
    · rw [hU']; exact isClosed_interior_empty_union hU.1 hU.2 hS.2.1
    · intro i
      by_cases hi : i.1 < prev.length
      · have hget : (cantorSeqAux (r + 1))[i] = prev[i.1]'hi := by
          simp [hlist, List.getElem_append_left hi]
        rw [hget]
        exact ih.2.2.1 ⟨i.1, hi⟩
      · have hi_eq : i.1 = prev.length := by
          have : i.1 < prev.length + 1 := by simpa [hlist] using i.2
          omega
        have hget : (cantorSeqAux (r + 1))[i] = (a, b) := by
          simp [hlist, hi_eq]
        have hir : i.1 = r := by omega
        rw [hget, hir]
        refine ⟨hb, fun x hx ↦ (hsub hx).1, ?_⟩
        rw [Set.disjoint_left]
        intro x hx hU0
        exact (hsub hx).2 (Or.inl hU0)
    · intro i j hij
      by_cases hj : j.1 < prev.length
      · have hi : i.1 < prev.length := lt_trans hij hj
        have hgi : (cantorSeqAux (r + 1))[i] = prev[i.1]'hi := by
          simp [hlist, List.getElem_append_left hi]
        have hgj : (cantorSeqAux (r + 1))[j] = prev[j.1]'hj := by
          simp [hlist, List.getElem_append_left hj]
        rw [hgi, hgj]
        exact ih.2.2.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
      · have hj_eq : j.1 = prev.length := by
          have : j.1 < prev.length + 1 := by simpa [hlist] using j.2
          omega
        have hi : i.1 < prev.length := by
          have : i.1 < j.1 := hij
          omega
        have hgi : (cantorSeqAux (r + 1))[i] = prev[i.1]'hi := by
          simp [hlist, List.getElem_append_left hi]
        have hgj : (cantorSeqAux (r + 1))[j] = (a, b) := by
          simp [hlist, hj_eq]
        rw [hgi, hgj, Set.disjoint_right]
        intro x hx hxi
        apply (hsub hx).2
        right
        simp only [mem_iUnion]
        exact ⟨prev[i.1], List.getElem_mem hi, hxi⟩

private lemma cantorSeqAux_prefix {r s : ℕ} (hrs : r ≤ s) (i : ℕ) (hi : i < r) :
    (cantorSeqAux s)[i]'(by rw [cantorSeqAux_length]; omega) =
    (cantorSeqAux r)[i]'(by rw [cantorSeqAux_length]; omega) := by
  induction hrs with
  | refl => rfl
  | @step m hrm ih =>
    have him : i < m := lt_of_lt_of_le hi hrm
    have hU : IsClosed (cantorSet ∪ cantorRes ∪
        ⋃ ab ∈ cantorSeqAux m, (fun x : ℝ ↦ ab.1 + ab.2 * x) '' cantorSet) ∧
        interior (cantorSet ∪ cantorRes ∪
        ⋃ ab ∈ cantorSeqAux m, (fun x : ℝ ↦ ab.1 + ab.2 * x) '' cantorSet) = ∅ :=
      ⟨(cantorSeqAux_props m).1, (cantorSeqAux_props m).2.1⟩
    have hlen : i < (cantorSeqAux m).length := by rw [cantorSeqAux_length]; exact him
    have hget : (cantorSeqAux (m + 1))[i]'(by rw [cantorSeqAux_length]; omega) =
        (cantorSeqAux m)[i]'hlen := by
      simp only [cantorSeqAux, dif_pos hU]
      exact List.getElem_append_left hlen
    rw [hget, ih]

private noncomputable def kernelX (r : ℕ) : Set ℝ :=
  let ab := (cantorSeqAux (r + 1))[r]'(by rw [cantorSeqAux_length]; omega)
  (fun x : ℝ ↦ ab.1 + ab.2 * x) '' cantorSet

private lemma kernelX_subset_Ioo (r : ℕ) :
    kernelX r ⊆ Ioo ((ratEnum r).1.1 : ℝ) ((ratEnum r).1.2 : ℝ) :=
  ((cantorSeqAux_props (r + 1)).2.2.1 ⟨r, by rw [cantorSeqAux_length]; omega⟩).2.1

private lemma kernelX_subset_Ici (r : ℕ) : kernelX r ⊆ Ici (0 : ℝ) := by
  intro x hx
  have hx' := kernelX_subset_Ioo r hx
  have hp : (0 : ℝ) < ((ratEnum r).1.1 : ℝ) := by exact_mod_cast (ratEnum r).2.1
  show (0 : ℝ) ≤ x
  linarith [hx'.1]

private lemma kernelX_card (r : ℕ) : Cardinal.mk (kernelX r) = Cardinal.continuum := by
  have hb := ((cantorSeqAux_props (r + 1)).2.2.1 ⟨r, by rw [cantorSeqAux_length]; omega⟩).1
  exact (affine_cantor_props hb).2.2.2

private lemma kernelX_disjoint_base (r : ℕ) : Disjoint (kernelX r) (cantorSet ∪ cantorRes) :=
  ((cantorSeqAux_props (r + 1)).2.2.1 ⟨r, by rw [cantorSeqAux_length]; omega⟩).2.2

private lemma kernelX_pairwise_disjoint : Pairwise (Function.onFun Disjoint kernelX) := by
  intro r s hne
  wlog hlt : r < s generalizing r s
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  have h1 := (cantorSeqAux_props (s + 1)).2.2.2
    ⟨r, by rw [cantorSeqAux_length]; omega⟩ ⟨s, by rw [cantorSeqAux_length]; omega⟩ hlt
  have heq : (cantorSeqAux (s + 1))[r]'(by rw [cantorSeqAux_length]; omega) =
      (cantorSeqAux (r + 1))[r]'(by rw [cantorSeqAux_length]; omega) :=
    cantorSeqAux_prefix
      (Nat.succ_le_of_lt (lt_trans hlt (Nat.lt_succ_self s))) r (Nat.lt_succ_self r)
  dsimp [Function.onFun, kernelX]
  rwa [← heq]

private lemma cantorSet_disjoint_res : Disjoint cantorSet cantorRes := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h1 := cantorSet_subset_Icc hx1
  have h2 := (affine_cantor_props (a := 2) (b := 1) zero_lt_one).2.2.1 hx2
  linarith [h1.2, h2.1]

private lemma exists_equiv_of_countable_pieces {α β : Type*}
    (A : ℕ → Set α) (B : ℕ → Set β)
    (hA : Pairwise (Function.onFun Disjoint A)) (hB : Pairwise (Function.onFun Disjoint B))
    (heq : ∀ n, Nonempty (A n ≃ B n))
    (hrem : Nonempty (((⋃ n, A n)ᶜ : Set α) ≃ ((⋃ n, B n)ᶜ : Set β))) :
    ∃ e : α ≃ β, ∀ n, e '' A n = B n := by
  classical
  let ePiece : ∀ n, A n ≃ B n := fun n ↦ (heq n).some
  let eRem : ((⋃ n, A n)ᶜ : Set α) ≃ ((⋃ n, B n)ᶜ : Set β) := hrem.some
  let fwd : α → β := fun x ↦
    if h : ∃ n, x ∈ A n then (ePiece h.choose ⟨x, h.choose_spec⟩).1
    else (eRem ⟨x, by simpa only [mem_compl_iff, mem_iUnion] using h⟩).1
  let inv : β → α := fun y ↦
    if h : ∃ n, y ∈ B n then ((ePiece h.choose).symm ⟨y, h.choose_spec⟩).1
    else (eRem.symm ⟨y, by simpa only [mem_compl_iff, mem_iUnion] using h⟩).1
  have hA_uniq : ∀ {n m : ℕ} {x : α}, x ∈ A n → x ∈ A m → n = m := by
    intro n m x hn hm
    by_contra hne; exact Set.disjoint_left.mp (hA hne) hn hm
  have hB_uniq : ∀ {n m : ℕ} {y : β}, y ∈ B n → y ∈ B m → n = m := by
    intro n m y hn hm
    by_contra hne; exact Set.disjoint_left.mp (hB hne) hn hm
  have hfwd_mem : ∀ {n : ℕ} {x : α} (hx : x ∈ A n),
      fwd x = (ePiece n ⟨x, hx⟩).1 := by
    intro n x hx
    have hex : ∃ m, x ∈ A m := ⟨n, hx⟩
    dsimp [fwd]; rw [dif_pos hex]
    have hmn : hex.choose = n := hA_uniq hex.choose_spec hx
    subst hmn; rfl
  have hinv_mem : ∀ {n : ℕ} {y : β} (hy : y ∈ B n),
      inv y = ((ePiece n).symm ⟨y, hy⟩).1 := by
    intro n y hy
    have hex : ∃ m, y ∈ B m := ⟨n, hy⟩
    dsimp [inv]; rw [dif_pos hex]
    have hmn : hex.choose = n := hB_uniq hex.choose_spec hy
    subst hmn; rfl
  have hleft : Function.LeftInverse inv fwd := by
    intro x
    by_cases hx : ∃ n, x ∈ A n
    · rcases hx with ⟨n, hxn⟩
      rw [hfwd_mem hxn, hinv_mem (ePiece n ⟨x, hxn⟩).2]
      simp
    · have hxc : x ∈ (⋃ n, A n)ᶜ := by simpa only [mem_compl_iff, mem_iUnion] using hx
      have hfwd_eq : fwd x = (eRem ⟨x, hxc⟩).1 := by dsimp [fwd]; rw [dif_neg hx]
      have hy_not : ¬ ∃ n, (eRem ⟨x, hxc⟩).1 ∈ B n := by
        simpa only [mem_compl_iff, mem_iUnion] using (eRem ⟨x, hxc⟩).2
      rw [hfwd_eq]; dsimp [inv]; rw [dif_neg hy_not]
      exact congrArg Subtype.val (eRem.symm_apply_apply ⟨x, hxc⟩)
  have hright : Function.RightInverse inv fwd := by
    intro y
    by_cases hy : ∃ n, y ∈ B n
    · rcases hy with ⟨n, hyn⟩
      rw [hinv_mem hyn, hfwd_mem ((ePiece n).symm ⟨y, hyn⟩).2]
      simp
    · have hyc : y ∈ (⋃ n, B n)ᶜ := by simpa only [mem_compl_iff, mem_iUnion] using hy
      have hinv_eq : inv y = (eRem.symm ⟨y, hyc⟩).1 := by dsimp [inv]; rw [dif_neg hy]
      have hx_not : ¬ ∃ n, (eRem.symm ⟨y, hyc⟩).1 ∈ A n := by
        simpa only [mem_compl_iff, mem_iUnion] using (eRem.symm ⟨y, hyc⟩).2
      rw [hinv_eq]; dsimp [fwd]; rw [dif_neg hx_not]
      exact congrArg Subtype.val (eRem.apply_symm_apply ⟨y, hyc⟩)
  refine ⟨⟨fwd, inv, hleft, hright⟩, ?_⟩
  intro n
  ext y
  simp only [Equiv.coe_fn_mk, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hfwd_mem hx]
    exact (ePiece n ⟨x, hx⟩).2
  · intro hy
    refine ⟨((ePiece n).symm ⟨y, hy⟩).1, ((ePiece n).symm ⟨y, hy⟩).2, ?_⟩
    rw [hfwd_mem ((ePiece n).symm ⟨y, hy⟩).2]
    simp

private lemma exists_ray_bijection :
    ∃ b : rayE ≃ tubeL,
      (Subtype.val '' (b '' {p : rayE | p.1.1 ∈ cantorSet})) = segC ∧
      (∀ r : ℕ, (Subtype.val '' (b '' {p : rayE | p.1.1 ∈ kernelX r})) = trackD (r + 1)) := by
  let A : ℕ → Set rayE := fun n ↦ match n with
    | 0 => {p : rayE | p.1.1 ∈ cantorSet}
    | r + 1 => {p : rayE | p.1.1 ∈ kernelX r}
  let B : ℕ → Set tubeL := fun n ↦ match n with
    | 0 => {q : tubeL | q.1 ∈ segC}
    | r + 1 => {q : tubeL | q.1 ∈ trackD (r + 1)}
  have hA : Pairwise (Function.onFun Disjoint A) := by
    intro m n hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hm hn
    cases m with
    | zero =>
      cases n with
      | zero => exact hne rfl
      | succ r => exact Set.disjoint_left.mp (kernelX_disjoint_base r) hn (Or.inl hm)
    | succ r =>
      cases n with
      | zero => exact Set.disjoint_left.mp (kernelX_disjoint_base r) hm (Or.inl hn)
      | succ s =>
        exact Set.disjoint_left.mp (kernelX_pairwise_disjoint (fun h ↦ hne (by omega))) hm hn
  have hB : Pairwise (Function.onFun Disjoint B) := by
    intro m n hne
    rw [Function.onFun, Set.disjoint_left]
    intro q hm hn
    cases m with
    | zero =>
      cases n with
      | zero => exact hne rfl
      | succ r => exact Set.disjoint_left.mp (trackD_disjoint_segC (r + 1)) hn hm
    | succ r =>
      cases n with
      | zero => exact Set.disjoint_left.mp (trackD_disjoint_segC (r + 1)) hm hn
      | succ s =>
        exact Set.disjoint_left.mp (trackD_pairwise_disjoint (fun h ↦ hne (by omega))) hm hn
  have hcard_A : ∀ n, Cardinal.mk (A n) = Cardinal.continuum := by
    intro n
    cases n with
    | zero =>
      let e : cantorSet ≃ A 0 :=
        { toFun := fun x ↦ ⟨⟨(x.1, 0), (cantorSet_subset_Icc x.2).1, rfl⟩, x.2⟩
          invFun := fun p ↦ ⟨p.1.1.1, p.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨⟨_, _⟩, _, hy⟩, _⟩ ↦
            Subtype.ext (Subtype.ext (Prod.ext rfl hy.symm)) }
      rw [← Cardinal.mk_congr e, cantorSet_card]
    | succ r =>
      let e : kernelX r ≃ A (r + 1) :=
        { toFun := fun x ↦ ⟨⟨(x.1, 0), kernelX_subset_Ici r x.2, rfl⟩, x.2⟩
          invFun := fun p ↦ ⟨p.1.1.1, p.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨⟨_, _⟩, _, hy⟩, _⟩ ↦
            Subtype.ext (Subtype.ext (Prod.ext rfl hy.symm)) }
      rw [← Cardinal.mk_congr e, kernelX_card r]
  have hcard_B : ∀ n, Cardinal.mk (B n) = Cardinal.continuum := by
    intro n
    cases n with
    | zero =>
      let e : segC ≃ B 0 :=
        { toFun := fun y ↦ ⟨⟨y.1, segC_subset_L y.2⟩, y.2⟩
          invFun := fun q ↦ ⟨q.1.1, q.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Cardinal.mk_congr e, segC_card]
    | succ r =>
      let e : trackD (r + 1) ≃ B (r + 1) :=
        { toFun := fun y ↦ ⟨⟨y.1, trackD_subset_L (r + 1) y.2⟩, y.2⟩
          invFun := fun q ↦ ⟨q.1.1, q.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Cardinal.mk_congr e, trackD_card (r + 1)]
  have hremA : Cardinal.mk ((⋃ n, A n)ᶜ : Set rayE) = Cardinal.continuum := by
    apply le_antisymm
    · calc Cardinal.mk ((⋃ n, A n)ᶜ : Set rayE) ≤ Cardinal.mk rayE := Cardinal.mk_subtype_le _
        _ ≤ Cardinal.mk (ℝ × ℝ) := Cardinal.mk_subtype_le _
        _ = Cardinal.continuum := card_prod_real
    · have hres := affine_cantor_props (a := 2) (b := 1) zero_lt_one
      let f : cantorRes → ((⋃ n, A n)ᶜ : Set rayE) := fun x ↦
        ⟨⟨(x.1, 0), by linarith [(hres.2.2.1 x.2).1], rfl⟩, by
          simp only [mem_compl_iff, mem_iUnion]
          rintro ⟨n, hn⟩
          cases n with
          | zero => exact Set.disjoint_left.mp cantorSet_disjoint_res hn x.2
          | succ r => exact Set.disjoint_left.mp (kernelX_disjoint_base r) hn (Or.inr x.2)⟩
      have hf : Function.Injective f := fun x₁ x₂ h ↦
        Subtype.ext (congrArg (fun z : ((⋃ n, A n)ᶜ : Set rayE) ↦ z.1.1.1) h)
      calc Cardinal.continuum = Cardinal.mk cantorRes := hres.2.2.2.symm
        _ ≤ Cardinal.mk ((⋃ n, A n)ᶜ : Set rayE) := Cardinal.mk_le_of_injective hf
  have hremB : Cardinal.mk ((⋃ n, B n)ᶜ : Set tubeL) = Cardinal.continuum := by
    apply le_antisymm
    · calc Cardinal.mk ((⋃ n, B n)ᶜ : Set tubeL) ≤ Cardinal.mk tubeL := Cardinal.mk_subtype_le _
        _ ≤ Cardinal.mk (ℝ × ℝ) := Cardinal.mk_subtype_le _
        _ = Cardinal.continuum := card_prod_real
    · let f : trackD 0 → ((⋃ n, B n)ᶜ : Set tubeL) := fun y ↦
        ⟨⟨y.1, trackD_subset_L 0 y.2⟩, by
          simp only [mem_compl_iff, mem_iUnion]
          rintro ⟨n, hn⟩
          cases n with
          | zero => exact Set.disjoint_left.mp (trackD_disjoint_segC 0) y.2 hn
          | succ r =>
            exact Set.disjoint_left.mp
              (trackD_pairwise_disjoint (Nat.succ_ne_zero r).symm) y.2 hn⟩
      have hf : Function.Injective f := fun y₁ y₂ h ↦
        Subtype.ext (congrArg (fun z : ((⋃ n, B n)ᶜ : Set tubeL) ↦ z.1.1) h)
      calc Cardinal.continuum = Cardinal.mk (trackD 0) := (trackD_card 0).symm
        _ ≤ Cardinal.mk ((⋃ n, B n)ᶜ : Set tubeL) := Cardinal.mk_le_of_injective hf
  obtain ⟨b, hb⟩ := exists_equiv_of_countable_pieces A B hA hB
    (fun n ↦ Cardinal.eq.mp (by rw [hcard_A n, hcard_B n]))
    (Cardinal.eq.mp (by rw [hremA, hremB]))
  refine ⟨b, ?_, ?_⟩
  · rw [hb 0]
    ext y; simp only [B, mem_image, mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨q, _, hqC, hEq⟩ ↦ hEq ▸ hqC, fun hy ↦ ⟨y, segC_subset_L hy, hy, rfl⟩⟩
  · intro r
    rw [hb (r + 1)]
    ext y; simp only [B, mem_image, mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨q, _, hqD, hEq⟩ ↦ hEq ▸ hqD,
      fun hy ↦ ⟨y, trackD_subset_L (r + 1) hy, hy, rfl⟩⟩

private lemma exists_counterexample_prod :
    ∃ F : (ℝ × ℝ) ≃ (ℝ × ℝ),
      (∀ ⦃s : Set (ℝ × ℝ)⦄, IsConnected s → IsConnected (F '' s)) ∧
      ¬ (∀ ⦃s : Set (ℝ × ℝ)⦄, IsConnected s → IsConnected (F.symm '' s)) := by
  classical
  obtain ⟨b, hb0, hbr⟩ := exists_ray_bijection
  let reg : (rayEᶜ : Set (ℝ × ℝ)) ≃ₜ tubeU := sourceHomeo.trans tubeHomeo
  let fwd : ℝ × ℝ → ℝ × ℝ := fun z ↦
    if h : z ∈ rayE then (b ⟨z, h⟩).1 else (reg ⟨z, h⟩).1
  let inv : ℝ × ℝ → ℝ × ℝ := fun w ↦
    if h : w ∈ tubeL then (b.symm ⟨w, h⟩).1 else (reg.symm ⟨w, not_not.mp h⟩).1
  have hleft : Function.LeftInverse inv fwd := by
    intro z
    by_cases hz : z ∈ rayE
    · have h1 : fwd z = (b ⟨z, hz⟩).1 := dif_pos hz
      rw [h1]; dsimp [inv]; rw [dif_pos (b ⟨z, hz⟩).2]; simp
    · have h1 : fwd z = (reg ⟨z, hz⟩).1 := dif_neg hz
      have hnotL : (reg ⟨z, hz⟩).1 ∉ tubeL := fun h ↦ h (reg ⟨z, hz⟩).2
      rw [h1]; dsimp [inv]; rw [dif_neg hnotL]; simp
  have hright : Function.RightInverse inv fwd := by
    intro w
    by_cases hw : w ∈ tubeL
    · have h1 : inv w = (b.symm ⟨w, hw⟩).1 := dif_pos hw
      rw [h1]; dsimp [fwd]; rw [dif_pos (b.symm ⟨w, hw⟩).2]; simp
    · have h1 : inv w = (reg.symm ⟨w, not_not.mp hw⟩).1 := dif_neg hw
      have hnotE : (reg.symm ⟨w, not_not.mp hw⟩).1 ∉ rayE := (reg.symm ⟨w, not_not.mp hw⟩).2
      rw [h1]; dsimp [fwd]; rw [dif_neg hnotE]; simp
  let F : (ℝ × ℝ) ≃ (ℝ × ℝ) := ⟨fwd, inv, hleft, hright⟩
  have hF_reg : ∀ z (hz : z ∉ rayE), F z = tubeMap (sourceHomeo ⟨z, hz⟩).1 := by
    intro z hz
    change fwd z = _
    dsimp [fwd]; rw [dif_neg hz]; rfl
  have hF_E : ∀ z (hz : z ∈ rayE), F z = (b ⟨z, hz⟩).1 := by
    intro z hz
    change fwd z = _
    dsimp [fwd]; rw [dif_pos hz]
  have hF_cont : ContinuousOn F rayEᶜ := by
    have h1 : ContinuousOn (fun z : ℝ × ℝ ↦
        if h : z ∈ rayE then (0, 0) else (reg ⟨z, h⟩).1) rayEᶜ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : (rayEᶜ : Set (ℝ × ℝ)).domRestrict
          (fun z : ℝ × ℝ ↦ if h : z ∈ rayE then (0, 0) else (reg ⟨z, h⟩).1) =
          Subtype.val ∘ reg := by
        funext ⟨z, hz⟩; simp [Set.domRestrict, dif_neg hz]
      rw [hEq]
      exact continuous_subtype_val.comp reg.continuous
    refine h1.congr ?_
    intro z hz
    change fwd z = _
    simp [fwd, dif_neg hz]
  have hF_E_conn : ∀ s ⊆ rayE, IsConnected s → IsConnected (F '' s) := by
    intro s hsE hsConn
    by_cases hsub : s.Subsingleton
    · obtain ⟨x, hx⟩ := hsConn.nonempty
      have hs_eq : s = {x} :=
        Set.Subset.antisymm (fun y hy ↦ hsub hy hx) (singleton_subset_iff.mpr hx)
      rw [hs_eq, image_singleton]
      exact isConnected_singleton
    · rw [Set.not_subsingleton_iff] at hsub
      rcases hsub with ⟨p₁, hp₁, p₂, hp₂, hne⟩
      have hp1y : p₁.2 = 0 := (hsE hp₁).2
      have hp2y : p₂.2 = 0 := (hsE hp₂).2
      have hne1 : p₁.1 ≠ p₂.1 := fun h ↦ hne (Prod.ext h (hp1y.trans hp2y.symm))
      have hproj : IsConnected (Prod.fst '' s) := hsConn.image Prod.fst continuous_fst.continuousOn
      have hord := hproj.isPreconnected.ordConnected
      set x₁ := min p₁.1 p₂.1
      set x₂ := max p₁.1 p₂.1
      have hx12 : x₁ < x₂ := min_lt_max.mpr hne1
      have hx1_nonneg : 0 ≤ x₁ := le_min (hsE hp₁).1 (hsE hp₂).1
      have hx1_mem : x₁ ∈ Prod.fst '' s := by
        rcases le_total p₁.1 p₂.1 with h | h
        · dsimp [x₁]; rw [min_eq_left h]; exact ⟨p₁, hp₁, rfl⟩
        · dsimp [x₁]; rw [min_eq_right h]; exact ⟨p₂, hp₂, rfl⟩
      have hx2_mem : x₂ ∈ Prod.fst '' s := by
        rcases le_total p₁.1 p₂.1 with h | h
        · dsimp [x₂]; rw [max_eq_right h]; exact ⟨p₂, hp₂, rfl⟩
        · dsimp [x₂]; rw [max_eq_left h]; exact ⟨p₁, hp₁, rfl⟩
      obtain ⟨q₁, hq1_lo, hq1_hi⟩ := exists_rat_btwn hx12
      obtain ⟨q₂, hq2_lo, hq2_hi⟩ := exists_rat_btwn hq1_hi
      have hq1_pos : (0 : ℚ) < q₁ := by exact_mod_cast lt_of_le_of_lt hx1_nonneg hq1_lo
      have hq12 : q₁ < q₂ := by exact_mod_cast hq2_lo
      obtain ⟨r, hr⟩ := ratEnum_surjective ⟨(q₁, q₂), hq1_pos, hq12⟩
      have hsub_D : trackD (r + 1) ⊆ F '' s := by
        rw [← hbr r]
        rintro _ ⟨_, ⟨⟨p, hpE⟩, hpX, rfl⟩, rfl⟩
        have hpX' : p.1 ∈ Ioo (q₁ : ℝ) (q₂ : ℝ) := by
          have := kernelX_subset_Ioo r hpX
          rwa [hr] at this
        have hp_proj : p.1 ∈ Prod.fst '' s :=
          hord.out hx1_mem hx2_mem ⟨by linarith [hpX'.1], by linarith [hpX'.2]⟩
        rcases hp_proj with ⟨z, hzS, hz1⟩
        have hz_eq : z = p := Prod.ext hz1 ((hsE hzS).2.trans hpE.2.symm)
        subst hz_eq
        exact ⟨z, hzS, hF_E z hpE⟩
      have hsub_L : F '' s ⊆ tubeL := by
        rintro _ ⟨z, hzS, rfl⟩
        rw [hF_E z (hsE hzS)]
        exact (b ⟨z, hsE hzS⟩).2
      exact (trackD_isConnected (r + 1)).subset_closure hsub_D
        (hsub_L.trans (trackD_dense_in_L (r + 1)))
  have hF_gate : ∀ p ∈ F '' rayE, ∀ O : Set (ℝ × ℝ), IsOpen O → p ∈ O → ∀ z ∈ rayEᶜ,
      ∃ N : Set (ℝ × ℝ), IsOpen N ∧ rayE ⊆ N ∧ z ∉ closure N ∧ F '' frontier N ⊆ O := by
    intro p hp O hO hpO z hz
    rcases hp with ⟨x, hxE, rfl⟩
    have hpL : F x ∈ tubeL := by rw [hF_E x hxE]; exact (b ⟨x, hxE⟩).2
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO (F x) hpO
    obtain ⟨T, hTz, hTpos, hdist⟩ := tubeRecurrence hpL hr (vFunc z)⁻¹
    refine ⟨gateN T, gateN_isOpen T, rayE_subset_gateN hTpos,
      not_mem_closure_gateN hz hTz, ?_⟩
    rintro _ ⟨w, hwFr, rfl⟩
    obtain ⟨hwE, hwT⟩ := frontier_gateN_subset hTpos hwFr
    rw [hF_reg w hwE]
    have ha : (sourceHomeo ⟨w, hwE⟩).1.1 ∈ Icc (-1 : ℝ) 1 :=
      ⟨(sourceHomeo ⟨w, hwE⟩).2.1.1.le, (sourceHomeo ⟨w, hwE⟩).2.1.2.le⟩
    have heq : (sourceHomeo ⟨w, hwE⟩).1 = ((sourceHomeo ⟨w, hwE⟩).1.1, T) :=
      Prod.ext rfl hwT
    rw [heq]
    apply hball
    rw [Metric.mem_ball]
    exact hdist (sourceHomeo ⟨w, hwE⟩).1.1 ha
  refine ⟨F, ?_, ?_⟩
  · intro s hs
    exact gate_preserves_connected rayE_isClosed hF_cont hF_E_conn hF_gate hs
  · intro hsymm
    have hC_conn : IsConnected segC :=
      isConnected_singleton.prod (isConnected_Icc zero_le_one)
    have hpre_conn : IsConnected (F.symm '' segC) := hsymm hC_conn
    have hpre_eq : Prod.fst '' (F.symm '' segC) = cantorSet := by
      ext x
      simp only [mem_image]
      constructor
      · rintro ⟨z, ⟨w, hwC, rfl⟩, rfl⟩
        have hwL : w ∈ tubeL := segC_subset_L hwC
        have hinv : F.symm w = (b.symm ⟨w, hwL⟩).1 := by
          change inv w = _; dsimp [inv]; rw [dif_pos hwL]
        rw [← hb0] at hwC
        rcases hwC with ⟨q, ⟨p, hpK, rfl⟩, hqEq⟩
        have hq_eq : b p = ⟨w, hwL⟩ := Subtype.ext hqEq
        have hbp : b.symm ⟨w, hwL⟩ = p := by rw [← hq_eq, Equiv.symm_apply_apply]
        rw [hinv, hbp]
        exact hpK
      · intro hxK
        let p : rayE := ⟨(x, 0), (cantorSet_subset_Icc hxK).1, rfl⟩
        have hwC : (b p).1 ∈ segC := by
          rw [← hb0]
          exact ⟨b p, ⟨p, hxK, rfl⟩, rfl⟩
        refine ⟨(x, 0), ⟨(b p).1, hwC, ?_⟩, rfl⟩
        change inv (b p).1 = (x, 0)
        dsimp [inv]
        rw [dif_pos (b p).2, Equiv.symm_apply_apply]
    have hcantor_conn : IsConnected cantorSet := by
      rw [← hpre_eq]
      exact hpre_conn.image Prod.fst continuous_fst.continuousOn
    exact cantorSet_not_connected hcantor_conn

private noncomputable def finTwoHomeo : (Fin 2 → ℝ) ≃ₜ (ℝ × ℝ) :=
  { toFun := fun v ↦ (v 0, v 1)
    invFun := fun p i ↦ if i = 0 then p.1 else p.2
    left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
    continuous_invFun := continuous_pi fun i ↦ by
      fin_cases i <;> [exact continuous_fst; exact continuous_snd] }

end Mathoverflow235893
end

namespace Mathoverflow235893

open scoped EuclideanGeometry

private lemma isConnectedMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : Y → Z} (hf : IsConnectedMap f)
    (hg : IsConnectedMap g) : IsConnectedMap (g ∘ f) := by
  intro s hs
  rw [Set.image_comp]
  exact hg (hf hs)

private lemma isConnectedMap_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : IsConnectedMap h := by
  intro s hs
  exact hs.image h h.continuous.continuousOn

@[expose] public section

theorem mathoverflow_235893_proof :
    ¬ (∀ n > 1, ∀ (f : ℝ^n ≃ ℝ^n), IsConnectedMap f → IsConnectedMap f.symm) := by
  intro hall
  obtain ⟨F, hF_conn, hF_not_symm⟩ := exists_counterexample_prod
  let h : ℝ^2 ≃ₜ (ℝ × ℝ) := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans finTwoHomeo
  let f : ℝ^2 ≃ ℝ^2 := h.toEquiv.trans (F.trans h.symm.toEquiv)
  have hf_conn : IsConnectedMap f := by
    have h1 : IsConnectedMap h := isConnectedMap_homeomorph h
    have h2 : IsConnectedMap F := fun _ hs ↦ hF_conn hs
    have h3 : IsConnectedMap h.symm := isConnectedMap_homeomorph h.symm
    change IsConnectedMap (h.symm ∘ F ∘ h)
    exact isConnectedMap_comp (isConnectedMap_comp h1 h2) h3
  have hf_symm : IsConnectedMap f.symm := hall 2 (by norm_num) f hf_conn
  apply hF_not_symm
  intro s hs
  have hEq : (F.symm : ℝ × ℝ → ℝ × ℝ) = h ∘ f.symm ∘ h.symm := by
    funext x; simp [f]
  rw [hEq]
  exact isConnectedMap_comp (isConnectedMap_comp (isConnectedMap_homeomorph h.symm) hf_symm)
    (isConnectedMap_homeomorph h) hs

end

end Mathoverflow235893
