-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LubricationLaws.Defs
public import LubricationLaws.Proofs.H01Calculus
public import LubricationLaws.Proofs.Thm1_HilbertSphere
public import LubricationLaws.Proofs.Thm3A_StribeckFloor

/-!
# Theorem 3 (Parts 3b, 3c): Order-Sharp 1D and 2D `O(1/r)` Stribeck Collapse

Proves Steps 3.5–3.6 of `manuscript.tex`:
- Theorem 3(3)(b): Constructive 1D incompressible uncavitated three-level slider (`r > 5`) with
  strictly positive pressure `p(x) > p_a` throughout `(0, L)`, solving 1D linear Reynolds, with
  `(F')² / (η_0 U W') = 32/r - 160/r² + O(1/r³) → 0` as `r → ∞`.
- Theorem 3(3)(c): Shrouded circular disk `B_R(0)` (`r ≥ 4`): uniform Stampacchia lower bound
  `p - p_a ≥ -24 η_0 U R / h_min²` a.e., friction bound `F ≤ 10π (η_0 U R² / h_min) / r`,
  load estimate `|W - (4/3)(η_0 U R³ / h_min²)/r| ≤ 58 (η_0 U R³ / h_min²) / r²`, and for
  `r ≥ 88`, `W ≥ (2/3)(η_0 U R³ / h_min²)/r > 0` and `S_{2D} ≤ 150 π^{3/2} / r → 0`.
-/

@[expose] public section

namespace LubricationLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-! ## Private Helpers for Step 3.5 (`thm3_3b_three_level_collapse`) -/

private theorem intervalIntegral_congr_Ioo {u v : ℝ} (huv : u ≤ v) {f₁ f₂ : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo u v, f₁ x = f₂ x) :
    ∫ x in u..v, f₁ x = ∫ x in u..v, f₂ x := by
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private theorem intervalIntegral_mono_Icc {u v : ℝ} (huv : u ≤ v) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IntervalIntegrable f₁ volume u v) (hf₂ : IntervalIntegrable f₂ volume u v)
    (h : ∀ x ∈ Set.Icc u v, f₁ x ≤ f₂ x) :
    ∫ x in u..v, f₁ x ≤ ∫ x in u..v, f₂ x := by
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
  have hi₁ : IntegrableOn f₁ (Set.Ioc u v) := by
    simpa [intervalIntegrable_iff, Set.uIoc_of_le huv] using hf₁
  have hi₂ : IntegrableOn f₂ (Set.Ioc u v) := by
    simpa [intervalIntegrable_iff, Set.uIoc_of_le huv] using hf₂
  exact setIntegral_mono_on hi₁ hi₂ measurableSet_Ioc (fun x hx => h x ⟨hx.1.le, hx.2⟩)

private noncomputable def step3 (x₁ x₂ s₁ s₂ s₃ : ℝ) (x : ℝ) : ℝ :=
  if x < x₁ then s₁ else if x < x₂ then s₂ else s₃

private theorem measurable_step3 (x₁ x₂ s₁ s₂ s₃ : ℝ) :
    Measurable (step3 x₁ x₂ s₁ s₂ s₃) :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem norm_step3_le (x₁ x₂ s₁ s₂ s₃ x : ℝ) :
    ‖step3 x₁ x₂ s₁ s₂ s₃ x‖ ≤ |s₁| + |s₂| + |s₃| := by
  unfold step3
  rw [Real.norm_eq_abs]
  split_ifs <;> linarith [abs_nonneg s₁, abs_nonneg s₂, abs_nonneg s₃]

private theorem intervalIntegrable_mul_step3 {g : ℝ → ℝ} (hg : Continuous g)
    (x₁ x₂ s₁ s₂ s₃ a b : ℝ) :
    IntervalIntegrable (fun x => g x * step3 x₁ x₂ s₁ s₂ s₃ x) volume a b := by
  refine intervalIntegrable_iff.mpr ?_
  have hgi : IntegrableOn g (Set.uIcc a b) := hg.integrableOn_uIcc
  have hm : IntegrableOn (fun x => g x * step3 x₁ x₂ s₁ s₂ s₃ x) (Set.uIcc a b) :=
    hgi.mul_bdd (measurable_step3 x₁ x₂ s₁ s₂ s₃).aestronglyMeasurable
      (Eventually.of_forall fun x => norm_step3_le x₁ x₂ s₁ s₂ s₃ x)
  exact hm.mono_set Set.uIoc_subset_uIcc

private theorem intervalIntegrable_step3 (x₁ x₂ s₁ s₂ s₃ a b : ℝ) :
    IntervalIntegrable (step3 x₁ x₂ s₁ s₂ s₃) volume a b := by
  simpa using intervalIntegrable_mul_step3 (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))
    x₁ x₂ s₁ s₂ s₃ a b

private theorem integral_mul_step3_Ioo {Len x₁ x₂ s₁ s₂ s₃ : ℝ}
    (h01 : 0 < x₁) (h12 : x₁ < x₂) (h2L : x₂ < Len)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x in Set.Ioo 0 Len, g x * step3 x₁ x₂ s₁ s₂ s₃ x =
      s₁ * (∫ x in (0 : ℝ)..x₁, g x) +
      s₂ * (∫ x in x₁..x₂, g x) +
      s₃ * (∫ x in x₂..Len, g x) := by
  have hL : 0 < Len := (h01.trans h12).trans h2L
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
  have hi01 := intervalIntegrable_mul_step3 hg x₁ x₂ s₁ s₂ s₃ 0 x₁
  have hi12 := intervalIntegrable_mul_step3 hg x₁ x₂ s₁ s₂ s₃ x₁ x₂
  have hi2L := intervalIntegrable_mul_step3 hg x₁ x₂ s₁ s₂ s₃ x₂ Len
  have hi02 := intervalIntegrable_mul_step3 hg x₁ x₂ s₁ s₂ s₃ 0 x₂
  rw [← intervalIntegral.integral_add_adjacent_intervals hi02 hi2L,
    ← intervalIntegral.integral_add_adjacent_intervals hi01 hi12]
  have hI1 : ∫ x in (0 : ℝ)..x₁, g x * step3 x₁ x₂ s₁ s₂ s₃ x = s₁ * ∫ x in (0 : ℝ)..x₁, g x := by
    rw [intervalIntegral_congr_Ioo h01.le]
    · rw [← intervalIntegral.integral_const_mul]
    · intro x hx
      unfold step3
      rw [ite_eq_left hx.2]
      ring
  have hI2 : ∫ x in x₁..x₂, g x * step3 x₁ x₂ s₁ s₂ s₃ x = s₂ * ∫ x in x₁..x₂, g x := by
    rw [intervalIntegral_congr_Ioo h12.le]
    · rw [← intervalIntegral.integral_const_mul]
    · intro x hx
      unfold step3
      rw [ite_eq_right (not_lt.mpr hx.1.le), ite_eq_left hx.2]
      ring
  have hI3 : ∫ x in x₂..Len, g x * step3 x₁ x₂ s₁ s₂ s₃ x = s₃ * ∫ x in x₂..Len, g x := by
    rw [intervalIntegral_congr_Ioo h2L.le]
    · rw [← intervalIntegral.integral_const_mul]
    · intro x hx
      unfold step3
      rw [ite_eq_right (not_lt.mpr (h12.le.trans hx.1.le)), ite_eq_right (not_lt.mpr hx.1.le)]
      ring
  rw [hI1, hI2, hI3]

private theorem primitive_step3_pos {Len x₁ x₂ s₁ s₂ s₃ : ℝ}
    (h01 : 0 < x₁) (h12 : x₁ < x₂) (_h2L : x₂ < Len)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₃ : s₃ < 0)
    (hsum : x₁ * s₁ + (x₂ - x₁) * s₂ + (Len - x₂) * s₃ = 0) :
    ∀ x ∈ Set.Ioo 0 Len, 0 < ∫ t in (0 : ℝ)..x, step3 x₁ x₂ s₁ s₂ s₃ t := by
  intro x hx
  rcases le_or_gt x x₁ with hx₁ | hx₁
  · have hEq : ∫ t in (0 : ℝ)..x, step3 x₁ x₂ s₁ s₂ s₃ t = x * s₁ := by
      rw [intervalIntegral_congr_Ioo hx.1.le]
      · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      · intro t ht
        unfold step3
        exact ite_eq_left (ht.2.trans_le hx₁)
    rw [hEq]
    exact mul_pos hx.1 hs₁
  · rcases le_or_gt x x₂ with hx₂ | hx₂
    · have hEq : ∫ t in (0 : ℝ)..x, step3 x₁ x₂ s₁ s₂ s₃ t = x₁ * s₁ + (x - x₁) * s₂ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_step3 x₁ x₂ s₁ s₂ s₃ 0 x₁)
          (intervalIntegrable_step3 x₁ x₂ s₁ s₂ s₃ x₁ x)]
        have hA : ∫ t in (0 : ℝ)..x₁, step3 x₁ x₂ s₁ s₂ s₃ t = x₁ * s₁ := by
          rw [intervalIntegral_congr_Ioo h01.le]
          · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          · intro t ht; unfold step3; exact ite_eq_left ht.2
        have hB : ∫ t in x₁..x, step3 x₁ x₂ s₁ s₂ s₃ t = (x - x₁) * s₂ := by
          rw [intervalIntegral_congr_Ioo hx₁.le]
          · rw [intervalIntegral.integral_const, smul_eq_mul]
          · intro t ht
            unfold step3
            rw [ite_eq_right (not_lt.mpr ht.1.le), ite_eq_left (ht.2.trans_le hx₂)]
        rw [hA, hB]
      rw [hEq]
      nlinarith
    · have hEq : ∫ t in (0 : ℝ)..x, step3 x₁ x₂ s₁ s₂ s₃ t =
          x₁ * s₁ + (x₂ - x₁) * s₂ + (x - x₂) * s₃ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_step3 x₁ x₂ s₁ s₂ s₃ 0 x₂)
          (intervalIntegrable_step3 x₁ x₂ s₁ s₂ s₃ x₂ x),
          ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_step3 x₁ x₂ s₁ s₂ s₃ 0 x₁)
          (intervalIntegrable_step3 x₁ x₂ s₁ s₂ s₃ x₁ x₂)]
        have hA : ∫ t in (0 : ℝ)..x₁, step3 x₁ x₂ s₁ s₂ s₃ t = x₁ * s₁ := by
          rw [intervalIntegral_congr_Ioo h01.le]
          · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          · intro t ht; unfold step3; exact ite_eq_left ht.2
        have hB : ∫ t in x₁..x₂, step3 x₁ x₂ s₁ s₂ s₃ t = (x₂ - x₁) * s₂ := by
          rw [intervalIntegral_congr_Ioo h12.le]
          · rw [intervalIntegral.integral_const, smul_eq_mul]
          · intro t ht; unfold step3; rw [ite_eq_right (not_lt.mpr ht.1.le), ite_eq_left ht.2]
        have hC : ∫ t in x₂..x, step3 x₁ x₂ s₁ s₂ s₃ t = (x - x₂) * s₃ := by
          rw [intervalIntegral_congr_Ioo hx₂.le]
          · rw [intervalIntegral.integral_const, smul_eq_mul]
          · intro t ht
            unfold step3
            rw [ite_eq_right (not_lt.mpr (h12.le.trans ht.1.le)), ite_eq_right (not_lt.mpr ht.1.le)]
        rw [hA, hB, hC]
      rw [hEq]
      have hrem : x₁ * s₁ + (x₂ - x₁) * s₂ + (x - x₂) * s₃ = (Len - x) * (-s₃) := by linarith
      rw [hrem]
      exact mul_pos (sub_pos.mpr hx.2) (neg_pos.mpr hs₃)

private noncomputable def tentDeriv (Len x₀ : ℝ) (x : ℝ) : ℝ :=
  if x < x₀ then 1 / x₀ else -1 / (Len - x₀)

private noncomputable def tentFun (Len x₀ : ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, tentDeriv Len x₀ t

private theorem intervalIntegrable_tentDeriv (Len x₀ a b : ℝ) :
    IntervalIntegrable (tentDeriv Len x₀) volume a b := by
  have h : tentDeriv Len x₀ = step3 x₀ x₀ (1 / x₀) (-1 / (Len - x₀)) (-1 / (Len - x₀)) := by
    ext x; unfold tentDeriv step3; split_ifs <;> rfl
  rw [h]
  exact intervalIntegrable_step3 _ _ _ _ _ a b

private theorem isInH01_1D_tent {Len x₀ : ℝ} (hL : 0 < Len) (hx₀ : x₀ ∈ Set.Ioo 0 Len) :
    IsInH01_1D Len (tentFun Len x₀) (tentDeriv Len x₀) := by
  have hx₀_pos : 0 < x₀ := hx₀.1
  have hx₀_lt : x₀ < Len := hx₀.2
  have hsub_pos : 0 < Len - x₀ := sub_pos.mpr hx₀_lt
  let ε : ℝ := 1 - x₀ / Len
  have hε_pos : 0 < ε := by
    dsimp [ε]
    rw [sub_pos, div_lt_one hL]
    exact hx₀_lt
  have hε_lt : ε < 1 := by
    dsimp [ε]
    linarith [div_pos hx₀_pos hL]
  have htwo := (thm3_3a_two_level_floor_3.2.2.2 Len 1 1 1 2 ε hL
    zero_lt_one zero_lt_one zero_lt_one one_lt_two hε_pos hε_lt).2.1
  let K : ℝ := 6 * ε * (1 - ε) * Len / (1 + 7 * ε)
  have hK_den : 0 < 1 + 7 * ε := by positivity
  have h1mε : 0 < 1 - ε := by linarith
  have hK_pos : 0 < K := by positivity
  have hscaled := htwo.smul K⁻¹
  let h₂ := twoLevelStepH Len 1 2 ε
  let m2 := ε * (1 : ℝ)⁻¹ ^ 2 + (1 - ε) * ((2 : ℝ) * 1)⁻¹ ^ 2
  let m3 := ε * (1 : ℝ)⁻¹ ^ 3 + (1 - ε) * ((2 : ℝ) * 1)⁻¹ ^ 3
  let hstar := m2 / m3
  let p'₂ := fun x => 6 * (1 : ℝ) * 1 * (h₂ x - hstar) / (h₂ x) ^ 3
  have hp' : (fun x => K⁻¹ * p'₂ x) = tentDeriv Len x₀ := by
    ext x
    have hx_cut : (1 - ε) * Len = x₀ := by
      dsimp [ε]
      field_simp [hL.ne']
      ring
    have hLen_sub : ε * Len = Len - x₀ := by
      dsimp [ε]
      field_simp [hL.ne']
    have hm3_eq : m3 = (1 + 7 * ε) / 8 := by dsimp [m3]; ring
    have hm2_eq : m2 = (1 + 3 * ε) / 4 := by dsimp [m2]; ring
    set Kden : ℝ := 1 + 7 * ε with hKden_def
    have hKden_ne : Kden ≠ 0 := hK_den.ne'
    have hhstar_eq : hstar = 2 * (1 + 3 * ε) / Kden := by
      dsimp [hstar]; rw [hm2_eq, hm3_eq]
      rw [div_div_div_eq, div_eq_div_iff (by positivity) hKden_ne]; ring
    have hsub1 : (2 : ℝ) * 1 - 2 * (1 + 3 * ε) / Kden = 8 * ε / Kden := by
      rw [eq_div_iff hKden_ne, sub_mul, div_mul_cancel₀ _ hKden_ne, hKden_def]; ring
    have hsub2 : (1 : ℝ) - 2 * (1 + 3 * ε) / Kden = -(1 - ε) / Kden := by
      rw [eq_div_iff hKden_ne, sub_mul, div_mul_cancel₀ _ hKden_ne, hKden_def]; ring
    dsimp only [p'₂, h₂, twoLevelStepH, tentDeriv]
    rw [hx_cut, hhstar_eq]
    split_ifs with hx
    · rw [← hx_cut, hsub1]; dsimp [K]; rw [← hKden_def]
      field_simp [hL.ne', hε_pos.ne', h1mε.ne', hKden_ne]; ring
    · rw [← hLen_sub, hsub2]; dsimp [K]; rw [← hKden_def]
      field_simp [hL.ne', hε_pos.ne', h1mε.ne', hKden_ne]
  have hp : (fun x => K⁻¹ * ∫ t in (0 : ℝ)..x, p'₂ t) = tentFun Len x₀ := by
    ext x
    rw [← intervalIntegral.integral_const_mul]
    have hpt : ∀ t, K⁻¹ * p'₂ t = tentDeriv Len x₀ t := congr_fun hp'
    simp_rw [hpt]
    rfl
  change IsInH01_1D Len (fun x => K⁻¹ * ∫ t in (0 : ℝ)..x, p'₂ t) (fun x => K⁻¹ * p'₂ x) at hscaled
  rwa [hp, hp'] at hscaled

private theorem isInH01_1D_step3 {Len x₁ x₂ s₁ s₂ s₃ : ℝ}
    (h01 : 0 < x₁) (h12 : x₁ < x₂) (h2L : x₂ < Len)
    (hsum : x₁ * s₁ + (x₂ - x₁) * s₂ + (Len - x₂) * s₃ = 0) :
    IsInH01_1D Len (fun x => ∫ t in (0 : ℝ)..x, step3 x₁ x₂ s₁ s₂ s₃ t)
      (step3 x₁ x₂ s₁ s₂ s₃) := by
  have hL : 0 < Len := (h01.trans h12).trans h2L
  have ht1 := isInH01_1D_tent hL ⟨h01, h12.trans h2L⟩
  have ht2 := isInH01_1D_tent hL ⟨h01.trans h12, h2L⟩
  let α₁ : ℝ := (s₁ - s₂) * x₁ * (Len - x₁) / Len
  let α₂ : ℝ := (s₂ - s₃) * x₂ * (Len - x₂) / Len
  have hcomb := (ht1.smul α₁).add (ht2.smul α₂)
  have hderiv : (fun x => α₁ * tentDeriv Len x₁ x + α₂ * tentDeriv Len x₂ x) =
      step3 x₁ x₂ s₁ s₂ s₃ := by
    ext x
    have hx₁_ne : x₁ ≠ 0 := h01.ne'
    have hx₂_ne : x₂ ≠ 0 := (h01.trans h12).ne'
    have hL₁_ne : Len - x₁ ≠ 0 := (sub_pos.mpr (h12.trans h2L)).ne'
    have hL₂_ne : Len - x₂ ≠ 0 := (sub_pos.mpr h2L).ne'
    have h1a : α₁ * (1 / x₁) = (s₁ - s₂) * (Len - x₁) / Len := by
      dsimp [α₁]; field_simp [hx₁_ne]
    have h1b : α₁ * (-1 / (Len - x₁)) = -(s₁ - s₂) * x₁ / Len := by
      dsimp [α₁]; field_simp [hL₁_ne]
    have h2a : α₂ * (1 / x₂) = (s₂ - s₃) * (Len - x₂) / Len := by
      dsimp [α₂]; field_simp [hx₂_ne]
    have h2b : α₂ * (-1 / (Len - x₂)) = -(s₂ - s₃) * x₂ / Len := by
      dsimp [α₂]; field_simp [hL₂_ne]
    unfold tentDeriv step3
    by_cases h₁ : x < x₁
    · have h₂ : x < x₂ := h₁.trans h12
      simp only [h₁, h₂, ↓reduceIte]
      rw [h1a, h2a, ← add_div, div_eq_iff hL.ne']
      linear_combination -hsum
    · by_cases h₂ : x < x₂
      · simp only [h₁, h₂, ↓reduceIte]
        rw [h1b, h2a, ← add_div, div_eq_iff hL.ne']
        linear_combination -hsum
      · simp only [h₁, h₂, ↓reduceIte]
        rw [h1b, h2b, ← add_div, div_eq_iff hL.ne']
        linear_combination -hsum
  have hfun : (fun x => α₁ * tentFun Len x₁ x + α₂ * tentFun Len x₂ x) =
      (fun x => ∫ t in (0 : ℝ)..x, step3 x₁ x₂ s₁ s₂ s₃ t) := by
    ext x
    dsimp [tentFun]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        ((intervalIntegrable_tentDeriv Len x₁ 0 x).const_mul α₁)
        ((intervalIntegrable_tentDeriv Len x₂ 0 x).const_mul α₂)]
    simp_rw [congr_fun hderiv]
  change IsInH01_1D Len (fun x => α₁ * tentFun Len x₁ x + α₂ * tentFun Len x₂ x)
    (fun x => α₁ * tentDeriv Len x₁ x + α₂ * tentDeriv Len x₂ x) at hcomb
  rwa [hfun, hderiv] at hcomb

/-- **Theorem 3(3)(b) (Order-sharp 1D `O(1/r)` collapse in a 3-level slider, eq. (21b)):**
For `L, η_0, U, h_min > 0` and `r > 5`, the piecewise-linear pressure `p = p_a + threeLevelPressureGauge`
satisfies `p(x) > p_a` strictly on `(0, L)`, solves 1D incompressible uncavitated Reynolds, and
its dimensionless Stribeck ratio `(F')² / (η_0 U W')` obeys the exact `32/r - 160/r² + O(1/r³)`
expansion and tends to `0` as `r → ∞`. -/
theorem thm3_3b_three_level_collapse
    {Len η0 U hMin : ℝ} (hL : 0 < Len) (hη : 0 < η0) (hU : 0 < U) (hh : 0 < hMin) :
    (∀ r : ℝ, 5 < r →
      let h := threeLevelPocketH Len hMin r
      let pGauge := threeLevelPressureGauge Len η0 U hMin r
      let p' := fun x => 6 * η0 * U * (h x - threeLevelHStar hMin r) / (h x) ^ 3
      let W' := load1D Len pGauge
      let F' := runnerFriction1D Len η0 h U (fun _ => 1) p'
      (∀ x ∈ Set.Ioo 0 Len, 0 < pGauge x) ∧
      IsInH01_1D Len pGauge p' ∧
      (∀ (φ φ' : ℝ → ℝ), IsInH01_1D Len φ φ' →
        ∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x * φ' x) =
          6 * η0 * U * ∫ x in Set.Ioo 0 Len, h x * φ' x) ∧
      0 < W' ∧
      F' ^ 2 / (η0 * U * W') ≤ 32 / r) ∧
    Tendsto (fun r : ℝ =>
      let h := threeLevelPocketH Len hMin r
      let pGauge := threeLevelPressureGauge Len η0 U hMin r
      let p' := fun x => 6 * η0 * U * (h x - threeLevelHStar hMin r) / (h x) ^ 3
      (runnerFriction1D Len η0 h U (fun _ => 1) p') ^ 2 / (η0 * U * load1D Len pGauge))
      atTop (𝓝 0) ∧
    (∃ C : ℝ, ∀ r : ℝ, 6 ≤ r →
      let h := threeLevelPocketH Len hMin r
      let pGauge := threeLevelPressureGauge Len η0 U hMin r
      let p' := fun x => 6 * η0 * U * (h x - threeLevelHStar hMin r) / (h x) ^ 3
      |((runnerFriction1D Len η0 h U (fun _ => 1) p') ^ 2 / (η0 * U * load1D Len pGauge)) -
        (32 / r - 160 / r ^ 2)| ≤ C / r ^ 3) := by
  have hcore : ∀ r : ℝ, 5 < r →
      let h := threeLevelPocketH Len hMin r
      let pGauge := threeLevelPressureGauge Len η0 U hMin r
      let p' := fun x => 6 * η0 * U * (h x - threeLevelHStar hMin r) / (h x) ^ 3
      let W' := load1D Len pGauge
      let F' := runnerFriction1D Len η0 h U (fun _ => 1) p'
      (∀ x ∈ Set.Ioo 0 Len, 0 < pGauge x) ∧
      IsInH01_1D Len pGauge p' ∧
      (∀ (φ φ' : ℝ → ℝ), IsInH01_1D Len φ φ' →
        ∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x * φ' x) =
          6 * η0 * U * ∫ x in Set.Ioo 0 Len, h x * φ' x) ∧
      0 < W' ∧
      F' ^ 2 / (η0 * U * W') =
        4 * (12 * r ^ 4 - 42 * r ^ 3 + 73 * r ^ 2 - 70 * r + 25) ^ 2 /
          (3 * r ^ 2 * (3 * r ^ 3 + 2 * r - 10) *
            (2 * r ^ 4 - 4 * r ^ 3 - 12 * r ^ 2 + 41 * r - 30)) ∧
      F' ^ 2 / (η0 * U * W') ≤ 32 / r := by
    intro r hr
    have hr_pos : 0 < r := by linarith
    have ht_pos : 0 < r - 5 := sub_pos.mpr hr
    have hD3_eq : 3 * r ^ 3 + 2 * r - 10 =
        3 * (r - 5) ^ 3 + 45 * (r - 5) ^ 2 + 227 * (r - 5) + 375 := by ring
    have hD3_pos : 0 < 3 * r ^ 3 + 2 * r - 10 := by rw [hD3_eq]; positivity
    have hN1_eq : r ^ 3 - r ^ 2 + 7 * r - 10 =
        (r - 5) ^ 3 + 14 * (r - 5) ^ 2 + 72 * (r - 5) + 125 := by ring
    have hN1_pos : 0 < r ^ 3 - r ^ 2 + 7 * r - 10 := by rw [hN1_eq]; positivity
    have hN2_pos : 0 < 3 * r - 4 := by linarith
    have hN3_eq : r ^ 3 + 2 * r ^ 2 - 12 * r + 10 =
        (r - 5) ^ 3 + 17 * (r - 5) ^ 2 + 83 * (r - 5) + 125 := by ring
    have hN3_pos : 0 < r ^ 3 + 2 * r ^ 2 - 12 * r + 10 := by rw [hN3_eq]; positivity
    have hDW_eq : 2 * r ^ 4 - 4 * r ^ 3 - 12 * r ^ 2 + 41 * r - 30 =
        2 * (r - 5) ^ 4 + 36 * (r - 5) ^ 3 + 228 * (r - 5) ^ 2 + 621 * (r - 5) + 625 := by ring
    have hDW_pos : 0 < 2 * r ^ 4 - 4 * r ^ 3 - 12 * r ^ 2 + 41 * r - 30 := by
      rw [hDW_eq]; positivity
    let x₁ : ℝ := (4 / r) * Len
    let x₂ : ℝ := (1 - 1 / r) * Len
    have hx01 : 0 < x₁ := by dsimp [x₁]; positivity
    have hx12 : x₁ < x₂ := by
      dsimp [x₁, x₂]
      have : 4 / r < 1 - 1 / r := by
        rw [lt_sub_iff_add_lt, ← add_div]
        norm_num
        rwa [div_lt_one hr_pos]
      exact mul_lt_mul_of_pos_right this hL
    have hx2L : x₂ < Len := by
      dsimp [x₂]
      have : 1 - 1 / r < 1 := by linarith [div_pos zero_lt_one hr_pos]
      nlinarith
    have hhstar : threeLevelHStar hMin r =
        hMin * (2 * r * (2 * r ^ 2 + r - 5)) / (3 * r ^ 3 + 2 * r - 10) := by
      unfold threeLevelHStar
      field_simp [hr_pos.ne', hD3_pos.ne']
      ring
    let s₁ : ℝ := 6 * η0 * U * (2 * hMin - threeLevelHStar hMin r) / (2 * hMin) ^ 3
    let s₂ : ℝ := 6 * η0 * U * (r * hMin - threeLevelHStar hMin r) / (r * hMin) ^ 3
    let s₃ : ℝ := 6 * η0 * U * (hMin - threeLevelHStar hMin r) / hMin ^ 3
    have hs₁_val : s₁ = 3 * η0 * U * (r ^ 3 - r ^ 2 + 7 * r - 10) /
        (2 * hMin ^ 2 * (3 * r ^ 3 + 2 * r - 10)) := by
      dsimp [s₁]
      rw [hhstar]
      have hsub : 2 * hMin - hMin * (2 * r * (2 * r ^ 2 + r - 5)) / (3 * r ^ 3 + 2 * r - 10) =
          2 * hMin * (r ^ 3 - r ^ 2 + 7 * r - 10) / (3 * r ^ 3 + 2 * r - 10) := by
        rw [eq_div_iff hD3_pos.ne', sub_mul, div_mul_cancel₀ _ hD3_pos.ne']; ring
      rw [hsub, mul_div_assoc', div_div, div_eq_div_iff (by positivity) (by positivity)]
      ring
    have hs₂_val : s₂ = 6 * η0 * U * (3 * r - 4) /
        (hMin ^ 2 * (3 * r ^ 3 + 2 * r - 10)) := by
      dsimp [s₂]
      rw [hhstar]
      have hsub : r * hMin - hMin * (2 * r * (2 * r ^ 2 + r - 5)) / (3 * r ^ 3 + 2 * r - 10) =
          hMin * r ^ 3 * (3 * r - 4) / (3 * r ^ 3 + 2 * r - 10) := by
        rw [eq_div_iff hD3_pos.ne', sub_mul, div_mul_cancel₀ _ hD3_pos.ne']; ring
      rw [hsub, mul_div_assoc', div_div, div_eq_div_iff (by positivity) (by positivity)]
      ring
    have hs₃_val : s₃ = -6 * η0 * U * (r ^ 3 + 2 * r ^ 2 - 12 * r + 10) /
        (hMin ^ 2 * (3 * r ^ 3 + 2 * r - 10)) := by
      dsimp [s₃]
      rw [hhstar]
      have hsub : hMin - hMin * (2 * r * (2 * r ^ 2 + r - 5)) / (3 * r ^ 3 + 2 * r - 10) =
          -hMin * (r ^ 3 + 2 * r ^ 2 - 12 * r + 10) / (3 * r ^ 3 + 2 * r - 10) := by
        rw [eq_div_iff hD3_pos.ne', sub_mul, div_mul_cancel₀ _ hD3_pos.ne']; ring
      rw [hsub, mul_div_assoc', div_div, div_eq_div_iff (by positivity) (by positivity)]
      ring
    have hs₁_pos : 0 < s₁ := by rw [hs₁_val]; positivity
    have hs₂_pos : 0 < s₂ := by rw [hs₂_val]; positivity
    have hs₃_neg : s₃ < 0 := by
      rw [hs₃_val]
      have hpos : 0 < 6 * η0 * U * (r ^ 3 + 2 * r ^ 2 - 12 * r + 10) := by positivity
      have hnum : -6 * η0 * U * (r ^ 3 + 2 * r ^ 2 - 12 * r + 10) < 0 := by linarith
      exact div_neg_of_neg_of_pos hnum (by positivity)
    have hsum : x₁ * s₁ + (x₂ - x₁) * s₂ + (Len - x₂) * s₃ = 0 := by
      dsimp [x₁, x₂]
      rw [hs₁_val, hs₂_val, hs₃_val]
      set D3 : ℝ := 3 * r ^ 3 + 2 * r - 10
      have hD3ne : D3 ≠ 0 := hD3_pos.ne'
      have hcommon : 0 < 2 * hMin ^ 2 * r * D3 := by positivity
      refine (mul_eq_zero.mp ?_).resolve_left hcommon.ne'
      have h1 : (2 * hMin ^ 2 * r * D3) *
          (4 / r * Len * (3 * η0 * U * (r ^ 3 - r ^ 2 + 7 * r - 10) / (2 * hMin ^ 2 * D3))) =
          12 * Len * η0 * U * (r ^ 3 - r ^ 2 + 7 * r - 10) := by
        field_simp [hr_pos.ne', hh.ne', hD3ne]; ring
      have h2 : (2 * hMin ^ 2 * r * D3) *
          (((1 - 1 / r) * Len - 4 / r * Len) * (6 * η0 * U * (3 * r - 4) / (hMin ^ 2 * D3))) =
          12 * Len * η0 * U * (r - 5) * (3 * r - 4) := by
        field_simp [hr_pos.ne', hh.ne', hD3ne]; ring
      have h3 : (2 * hMin ^ 2 * r * D3) *
          ((Len - (1 - 1 / r) * Len) * (-6 * η0 * U * (r ^ 3 + 2 * r ^ 2 - 12 * r + 10) /
            (hMin ^ 2 * D3))) =
          -12 * Len * η0 * U * (r ^ 3 + 2 * r ^ 2 - 12 * r + 10) := by
        field_simp [hr_pos.ne', hh.ne', hD3ne]; ring
      rw [mul_add, mul_add, h1, h2, h3]
      ring
    let h := threeLevelPocketH Len hMin r
    let pGauge := threeLevelPressureGauge Len η0 U hMin r
    let p' := fun x => 6 * η0 * U * (h x - threeLevelHStar hMin r) / (h x) ^ 3
    have hp'_eq : p' = step3 x₁ x₂ s₁ s₂ s₃ := by
      ext x
      dsimp [p', h, threeLevelPocketH, step3, x₁, x₂, s₁, s₂, s₃]
      split_ifs <;> rfl
    have hpG_eq : pGauge = fun x => ∫ t in (0 : ℝ)..x, step3 x₁ x₂ s₁ s₂ s₃ t := by
      ext x
      unfold pGauge threeLevelPressureGauge
      have hpt : ∀ t, 6 * η0 * U * (threeLevelPocketH Len hMin r t - threeLevelHStar hMin r) /
          threeLevelPocketH Len hMin r t ^ 3 = step3 x₁ x₂ s₁ s₂ s₃ t := congr_fun hp'_eq
      simp_rw [hpt]
    have hpG_pos : ∀ x ∈ Set.Ioo 0 Len, 0 < pGauge x := by
      rw [hpG_eq]
      exact primitive_step3_pos hx01 hx12 hx2L hs₁_pos hs₂_pos hs₃_neg hsum
    have hp_h01 : IsInH01_1D Len pGauge p' := by
      rw [hpG_eq, hp'_eq]
      exact isInH01_1D_step3 hx01 hx12 hx2L hsum
    have hweak : ∀ (φ φ' : ℝ → ℝ), IsInH01_1D Len φ φ' →
        ∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x * φ' x) =
          6 * η0 * U * ∫ x in Set.Ioo 0 Len, h x * φ' x := by
      intro φ φ' hφ
      have hh_pos : ∀ x, 0 < h x := by
        intro x
        dsimp [h, threeLevelPocketH]
        split_ifs <;> positivity
      have hpt : ∀ x, (h x) ^ 3 * (p' x * φ' x) =
          6 * η0 * U * (h x * φ' x) - (6 * η0 * U * threeLevelHStar hMin r) * φ' x := by
        intro x
        dsimp [p']
        have hne : (h x) ^ 3 ≠ 0 := pow_ne_zero 3 (hh_pos x).ne'
        rw [← mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hne]
        ring
      simp_rw [hpt]
      have hφ'_int : IntegrableOn φ' (Set.Ioo 0 Len) := hφ.2.1.integrable one_le_two
      have hh_step : h = step3 x₁ x₂ (2 * hMin) (r * hMin) hMin := rfl
      have hhφ'_int : IntegrableOn (fun x => h x * φ' x) (Set.Ioo 0 Len) := by
        rw [hh_step]
        exact hφ'_int.bdd_mul (measurable_step3 _ _ _ _ _).aestronglyMeasurable
          (Eventually.of_forall fun x => norm_step3_le _ _ _ _ _ x)
      rw [integral_sub (hhφ'_int.const_mul _) (hφ'_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_deriv_1D_eq_zero hL hφ,
        mul_zero, sub_zero]
    let W' := load1D Len pGauge
    let F' := runnerFriction1D Len η0 h U (fun _ => 1) p'
    have hW_val : W' = 3 * Len ^ 2 * η0 * U *
        (2 * r ^ 4 - 4 * r ^ 3 - 12 * r ^ 2 + 41 * r - 30) /
          (hMin ^ 2 * r ^ 2 * (3 * r ^ 3 + 2 * r - 10)) := by
      change ∫ x in Set.Ioo 0 Len, pGauge x = _
      rw [integral_1D_eq_neg_centered_deriv hL hp_h01, hp'_eq]
      rw [integral_mul_step3_Ioo hx01 hx12 hx2L (g := fun x => x - Len / 2)
        (continuous_id.sub continuous_const)]
      have hlin : ∀ a b : ℝ, ∫ x in a..b, (x - Len / 2) =
          ((b - Len / 2) ^ 2 - (a - Len / 2) ^ 2) / 2 := by
        intro a b
        have hd : ∀ x ∈ Set.uIcc a b,
            HasDerivAt (fun t => (t - Len / 2) ^ 2 / 2) (x - Len / 2) x := by
          intro x _
          exact ((((hasDerivAt_id' x).sub (hasDerivAt_const x (Len / 2))).pow 2).div_const 2).congr_deriv
            (by dsimp; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_id.sub continuous_const).intervalIntegrable a b)]
        ring
      rw [hlin, hlin, hlin]
      dsimp [x₁, x₂]
      rw [hs₁_val, hs₂_val, hs₃_val]
      set D3 : ℝ := 3 * r ^ 3 + 2 * r - 10
      have hD3ne : D3 ≠ 0 := hD3_pos.ne'
      have hdenW : 0 < hMin ^ 2 * r ^ 2 * D3 := by positivity
      rw [eq_div_iff hdenW.ne']
      have ht1 : (3 * η0 * U * (r ^ 3 - r ^ 2 + 7 * r - 10) / (2 * hMin ^ 2 * D3)) *
            (((4 / r * Len - Len / 2) ^ 2 - (0 - Len / 2) ^ 2) / 2) *
            (hMin ^ 2 * r ^ 2 * D3) =
          3 * Len ^ 2 * η0 * U * (r ^ 3 - r ^ 2 + 7 * r - 10) * (4 - r) := by
        field_simp [hr_pos.ne', hh.ne', hD3ne]; ring
      have ht2 : (6 * η0 * U * (3 * r - 4) / (hMin ^ 2 * D3)) *
            ((((1 - 1 / r) * Len - Len / 2) ^ 2 - (4 / r * Len - Len / 2) ^ 2) / 2) *
            (hMin ^ 2 * r ^ 2 * D3) =
          9 * Len ^ 2 * η0 * U * (3 * r - 4) * (r - 5) := by
        field_simp [hr_pos.ne', hh.ne', hD3ne]; ring
      have ht3 : (-6 * η0 * U * (r ^ 3 + 2 * r ^ 2 - 12 * r + 10) / (hMin ^ 2 * D3)) *
            (((Len - Len / 2) ^ 2 - ((1 - 1 / r) * Len - Len / 2) ^ 2) / 2) *
            (hMin ^ 2 * r ^ 2 * D3) =
          -3 * Len ^ 2 * η0 * U * (r ^ 3 + 2 * r ^ 2 - 12 * r + 10) * (r - 1) := by
        field_simp [hr_pos.ne', hh.ne', hD3ne]; ring
      rw [neg_mul, add_mul, add_mul, ht1, ht2, ht3]
      ring
    have hF_val : F' = 2 * Len * η0 * U *
        (12 * r ^ 4 - 42 * r ^ 3 + 73 * r ^ 2 - 70 * r + 25) /
          (hMin * r ^ 2 * (3 * r ^ 3 + 2 * r - 10)) := by
      dsimp [F', runnerFriction1D]
      let c₁ : ℝ := η0 * U / (2 * hMin) + (2 * hMin / 2) * s₁
      let c₂ : ℝ := η0 * U / (r * hMin) + (r * hMin / 2) * s₂
      let c₃ : ℝ := η0 * U / hMin + (hMin / 2) * s₃
      have hF_step : (fun x => 1 * (η0 * U / h x) + h x / 2 * p' x) =
          (fun x => (1 : ℝ) * step3 x₁ x₂ c₁ c₂ c₃ x) := by
        ext x
        rw [hp'_eq]
        dsimp [h, threeLevelPocketH, step3, x₁, x₂, c₁, c₂, c₃]
        split_ifs <;> ring
      rw [hF_step, integral_mul_step3_Ioo hx01 hx12 hx2L continuous_const]
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
      dsimp [x₁, x₂, c₁, c₂, c₃]
      rw [hs₁_val, hs₂_val, hs₃_val]
      set D3 : ℝ := 3 * r ^ 3 + 2 * r - 10 with hD3_def
      have hD3ne : D3 ≠ 0 := hD3_pos.ne'
      have hdenF : 0 < hMin * r ^ 2 * D3 := by positivity
      rw [eq_div_iff hdenF.ne']
      have hf1 : (η0 * U / (2 * hMin) + 2 * hMin / 2 *
            (3 * η0 * U * (r ^ 3 - r ^ 2 + 7 * r - 10) / (2 * hMin ^ 2 * D3))) *
            (4 / r * Len) * (hMin * r ^ 2 * D3) =
          2 * Len * η0 * U * r * (D3 + 3 * (r ^ 3 - r ^ 2 + 7 * r - 10)) := by
        field_simp [hr_pos.ne', hh.ne', hD3ne]; ring
      have hf2 : (η0 * U / (r * hMin) + r * hMin / 2 *
            (6 * η0 * U * (3 * r - 4) / (hMin ^ 2 * D3))) *
            ((1 - 1 / r) * Len - 4 / r * Len) * (hMin * r ^ 2 * D3) =
          Len * η0 * U * (r - 5) * (D3 + 3 * r ^ 2 * (3 * r - 4)) := by
        field_simp [hr_pos.ne', hh.ne', hD3ne]; ring
      have hf3 : (η0 * U / hMin + hMin / 2 *
            (-6 * η0 * U * (r ^ 3 + 2 * r ^ 2 - 12 * r + 10) / (hMin ^ 2 * D3))) *
            (Len - (1 - 1 / r) * Len) * (hMin * r ^ 2 * D3) =
          Len * η0 * U * r * (D3 - 3 * (r ^ 3 + 2 * r ^ 2 - 12 * r + 10)) := by
        field_simp [hr_pos.ne', hh.ne', hD3ne]; ring
      rw [add_mul, add_mul, hf1, hf2, hf3, hD3_def]
      ring
    have hW_pos : 0 < W' := by rw [hW_val]; positivity
    have hS_val : F' ^ 2 / (η0 * U * W') =
        4 * (12 * r ^ 4 - 42 * r ^ 3 + 73 * r ^ 2 - 70 * r + 25) ^ 2 /
          (3 * r ^ 2 * (3 * r ^ 3 + 2 * r - 10) *
            (2 * r ^ 4 - 4 * r ^ 3 - 12 * r ^ 2 + 41 * r - 30)) := by
      rw [hF_val, hW_val]
      set D3 : ℝ := 3 * r ^ 3 + 2 * r - 10
      set DW : ℝ := 2 * r ^ 4 - 4 * r ^ 3 - 12 * r ^ 2 + 41 * r - 30
      have hD3ne : D3 ≠ 0 := hD3_pos.ne'
      have hDWne : DW ≠ 0 := hDW_pos.ne'
      field_simp [hL.ne', hη.ne', hU.ne', hh.ne', hr_pos.ne', hD3ne, hDWne]
      ring
    have hS_le : F' ^ 2 / (η0 * U * W') ≤ 32 / r := by
      rw [hS_val]
      have hden : 0 < 3 * r ^ 2 * (3 * r ^ 3 + 2 * r - 10) *
          (2 * r ^ 4 - 4 * r ^ 3 - 12 * r ^ 2 + 41 * r - 30) := by positivity
      rw [div_le_div_iff₀ hden hr_pos]
      have hdiff : 32 * (3 * r ^ 2 * (3 * r ^ 3 + 2 * r - 10) *
            (2 * r ^ 4 - 4 * r ^ 3 - 12 * r ^ 2 + 41 * r - 30)) -
          4 * (12 * r ^ 4 - 42 * r ^ 3 + 73 * r ^ 2 - 70 * r + 25) ^ 2 * r =
          4 * r * (720 * (r - 5) ^ 7 + 20916 * (r - 5) ^ 6 + 259572 * (r - 5) ^ 5 +
            1782215 * (r - 5) ^ 4 + 7308468 * (r - 5) ^ 3 + 17902440 * (r - 5) ^ 2 +
            24270000 * (r - 5) + 14062500) := by ring
      have hnonneg : 0 ≤ 4 * r * (720 * (r - 5) ^ 7 + 20916 * (r - 5) ^ 6 + 259572 * (r - 5) ^ 5 +
            1782215 * (r - 5) ^ 4 + 7308468 * (r - 5) ^ 3 + 17902440 * (r - 5) ^ 2 +
            24270000 * (r - 5) + 14062500) := by positivity
      linarith
    exact ⟨hpG_pos, hp_h01, hweak, hW_pos, hS_val, hS_le⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨h1, h2, h3, h4, _, h6⟩ := hcore r hr
    exact ⟨h1, h2, h3, h4, h6⟩
  · have h32_tendsto : Tendsto (fun r : ℝ => 32 / r) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := (32 : ℝ))).mul tendsto_inv_atTop_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h32_tendsto ?_ ?_
    · filter_upwards [eventually_gt_atTop (5 : ℝ)] with r hr
      obtain ⟨_, _, _, hW_pos, _, _⟩ := hcore r hr
      exact div_nonneg (sq_nonneg _) (by positivity)
    · filter_upwards [eventually_gt_atTop (5 : ℝ)] with r hr
      exact (hcore r hr).2.2.2.2.2
  · refine ⟨700, ?_⟩
    intro r hr6
    have hr5 : 5 < r := by linarith
    have hr_pos : 0 < r := by linarith
    have hu_nn : 0 ≤ r - 6 := sub_nonneg.mpr hr6
    have hD3_pos : 0 < 3 * r ^ 3 + 2 * r - 10 := by
      have : 3 * r ^ 3 + 2 * r - 10 =
          3 * (r - 5) ^ 3 + 45 * (r - 5) ^ 2 + 227 * (r - 5) + 375 := by ring
      rw [this]; have : 0 < r - 5 := sub_pos.mpr hr5; positivity
    have hDW_pos : 0 < 2 * r ^ 4 - 4 * r ^ 3 - 12 * r ^ 2 + 41 * r - 30 := by
      have : 2 * r ^ 4 - 4 * r ^ 3 - 12 * r ^ 2 + 41 * r - 30 =
          2 * (r - 5) ^ 4 + 36 * (r - 5) ^ 3 + 228 * (r - 5) ^ 2 + 621 * (r - 5) + 625 := by ring
      rw [this]; have : 0 < r - 5 := sub_pos.mpr hr5; positivity
    have hS_val := (hcore r hr5).2.2.2.2.1
    dsimp only at hS_val ⊢
    rw [hS_val]
    let rem := 4 * (12 * r ^ 4 - 42 * r ^ 3 + 73 * r ^ 2 - 70 * r + 25) ^ 2 /
        (3 * r ^ 2 * (3 * r ^ 3 + 2 * r - 10) *
          (2 * r ^ 4 - 4 * r ^ 3 - 12 * r ^ 2 + 41 * r - 30)) -
      (32 / r - 160 / r ^ 2)
    change |rem| ≤ 700 / r ^ 3
    have hrem_nn : 0 ≤ rem := by
      dsimp [rem]
      have hden : 0 < 3 * r ^ 2 * (3 * r ^ 3 + 2 * r - 10) *
          (2 * r ^ 4 - 4 * r ^ 3 - 12 * r ^ 2 + 41 * r - 30) := by positivity
      have hsub : 32 / r - 160 / r ^ 2 = (32 * r - 160) / r ^ 2 := by
        field_simp
      rw [hsub, sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos hr_pos) hden]
      have hpoly : 4 * (12 * r ^ 4 - 42 * r ^ 3 + 73 * r ^ 2 - 70 * r + 25) ^ 2 * r ^ 2 -
          (32 * r - 160) * (3 * r ^ 2 * (3 * r ^ 3 + 2 * r - 10) *
            (2 * r ^ 4 - 4 * r ^ 3 - 12 * r ^ 2 + 41 * r - 30)) =
          4 * r ^ 2 * (2844 * (r - 6) ^ 6 + 88452 * (r - 6) ^ 5 + 1142785 * (r - 6) ^ 4 +
            7844152 * (r - 6) ^ 3 + 30166206 * (r - 6) ^ 2 + 61645900 * (r - 6) + 52329169) := by
        ring
      have hpos : 0 ≤ 4 * r ^ 2 * (2844 * (r - 6) ^ 6 + 88452 * (r - 6) ^ 5 + 1142785 * (r - 6) ^ 4 +
            7844152 * (r - 6) ^ 3 + 30166206 * (r - 6) ^ 2 + 61645900 * (r - 6) + 52329169) := by
        positivity
      linarith
    have hrem_le : rem ≤ 700 / r ^ 3 := by
      dsimp [rem]
      have hden : 0 < 3 * r ^ 2 * (3 * r ^ 3 + 2 * r - 10) *
          (2 * r ^ 4 - 4 * r ^ 3 - 12 * r ^ 2 + 41 * r - 30) := by positivity
      have hrhs : (32 / r - 160 / r ^ 2) + 700 / r ^ 3 = (32 * r ^ 2 - 160 * r + 700) / r ^ 3 := by
        field_simp
      rw [sub_le_iff_le_add', hrhs, div_le_div_iff₀ hden (pow_pos hr_pos 3)]
      have hpoly : (32 * r ^ 2 - 160 * r + 700) * (3 * r ^ 2 * (3 * r ^ 3 + 2 * r - 10) *
            (2 * r ^ 4 - 4 * r ^ 3 - 12 * r ^ 2 + 41 * r - 30)) -
          4 * (12 * r ^ 4 - 42 * r ^ 3 + 73 * r ^ 2 - 70 * r + 25) ^ 2 * r ^ 3 =
          r ^ 2 * (1224 * (r - 6) ^ 7 + 81936 * (r - 6) ^ 6 + 1857212 * (r - 6) ^ 5 +
            21028052 * (r - 6) ^ 4 + 134188128 * (r - 6) ^ 3 + 492636056 * (r - 6) ^ 2 +
            974741924 * (r - 6) + 807979944) := by ring
      have hpos : 0 ≤ r ^ 2 * (1224 * (r - 6) ^ 7 + 81936 * (r - 6) ^ 6 + 1857212 * (r - 6) ^ 5 +
            21028052 * (r - 6) ^ 4 + 134188128 * (r - 6) ^ 3 + 492636056 * (r - 6) ^ 2 +
            974741924 * (r - 6) + 807979944) := by positivity
      linarith
    rw [abs_of_nonneg hrem_nn]
    exact hrem_le

/-! ## Private Helpers for Step 3.6 (`thm3_3c_2D_disk_collapse`) -/

private theorem quad_discrim_le {A B C : ℝ} (_hA : 0 ≤ A) (hC : 0 ≤ C)
    (hq : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C) :
    B ^ 2 ≤ A * C := by
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · subst hC0
    have hB0 : B = 0 := by
      by_contra hBne
      have h1 := hq ((A + 1) / (2 * B))
      have h2 : A - 2 * ((A + 1) / (2 * B)) * B + ((A + 1) / (2 * B)) ^ 2 * 0 = -1 := by
        field_simp [hBne]; ring
      linarith
    simp [hB0]
  · have h1 := hq (B / C)
    have h2 : A - 2 * (B / C) * B + (B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
      field_simp [hCpos.ne']; ring
    rw [h2, div_nonneg_iff] at h1
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

private theorem integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  refine quad_discrim_le (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) (fun t => ?_)
  have hEq : ∫ x, (f x - t * g x) ^ 2 ∂μ =
      (∫ x, (f x) ^ 2 ∂μ) - 2 * t * (∫ x, f x * g x ∂μ) + t ^ 2 * (∫ x, (g x) ^ 2 ∂μ) := by
    have hexp : (fun x => (f x - t * g x) ^ 2) =
        fun x => ((f x) ^ 2 - (2 * t) * (f x * g x)) + t ^ 2 * (g x) ^ 2 := by
      ext x; ring
    have h1 : Integrable (fun x => (f x) ^ 2 - (2 * t) * (f x * g x)) μ :=
      hf2.sub (hfg.const_mul (2 * t))
    rw [hexp, integral_add h1 (hg2.const_mul _),
      integral_sub hf2 (hfg.const_mul _), integral_const_mul, integral_const_mul]
  rw [← hEq]
  exact integral_nonneg fun _ => sq_nonneg _

private theorem intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, (f x) ^ 2) * (∫ x in a..b, (g x) ^ 2) := by
  simp only [intervalIntegral.integral_of_le hab]
  exact integral_mul_sq_le (hf.pow 2).integrableOn_Ioc (hg.pow 2).integrableOn_Ioc
    (hf.mul hg).integrableOn_Ioc

private theorem memLp_two_integrable_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ := by
  refine (hf.integrable_sq.add hg.integrable_sq).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x),
    mul_nonneg (abs_nonneg (f x)) (abs_nonneg (g x))]

private theorem memLp_two_bdd_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {b u : α → ℝ} {C : ℝ} (hb_meas : AEStronglyMeasurable b μ)
    (hb_bdd : ∀ᵐ x ∂μ, ‖b x‖ ≤ C) (hu : MemLp u 2 μ) :
    MemLp (fun x => b x * u x) 2 μ := by
  refine (memLp_two_iff_integrable_sq (hb_meas.mul hu.aestronglyMeasurable)).mpr ?_
  have hsq : (fun x => (b x * u x) ^ 2) = fun x => (b x) ^ 2 * (u x) ^ 2 := by ext x; ring
  change Integrable (fun x => (b x * u x) ^ 2) μ
  rw [hsq]
  refine hu.integrable_sq.bdd_mul (c := C ^ 2) (hb_meas.pow 2) (hb_bdd.mono fun x hx => ?_)
  rw [Real.norm_eq_abs] at hx ⊢
  rw [abs_of_nonneg (sq_nonneg (b x)), ← sq_abs]
  have hC' : 0 ≤ C := le_trans (abs_nonneg _) hx
  nlinarith [abs_nonneg (b x)]

private theorem tendsto_zero_of_sq_tendsto_zero {d : ℕ → ℝ}
    (h : Tendsto (fun n => (d n) ^ 2) atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hs : Tendsto (fun n => Real.sqrt ((d n) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.continuousAt).tendsto.comp h
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using hs

private theorem tendsto_integral_mul_of_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {u b : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hu : MemLp u 2 μ) (hb : MemLp b 2 μ)
    (hL2 : Tendsto (fun n => ∫ x, (f n x - u x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, b x * f n x ∂μ) atTop (𝓝 (∫ x, b x * u x ∂μ)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hsub : (fun n => (∫ x, b x * f n x ∂μ) - ∫ x, b x * u x ∂μ) =
      fun n => ∫ x, b x * (f n x - u x) ∂μ := by
    ext n
    rw [← integral_sub (memLp_two_integrable_mul hb (hf n)) (memLp_two_integrable_mul hb hu)]
    congr 1; ext x; ring
  rw [hsub]
  refine tendsto_zero_of_sq_tendsto_zero ?_
  have hupper : Tendsto (fun n => (∫ x, (b x) ^ 2 ∂μ) * (∫ x, (f n x - u x) ^ 2 ∂μ))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := ∫ x, (b x) ^ 2 ∂μ)).mul hL2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun n => ?_)
  exact integral_mul_sq_le hb.integrable_sq ((hf n).sub hu).integrable_sq
    (memLp_two_integrable_mul hb ((hf n).sub hu))

private theorem tendsto_setIntegral_sq_of_L2 {Ω S : Set E2}
    (hS : MeasurableSet S) (hSΩ : S ⊆ Ω)
    {f : ℕ → E2 → ℝ} {u : E2 → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict Ω))
    (hu : MemLp u 2 (volume.restrict Ω))
    (hL2 : Tendsto (fun n => ∫ z in Ω, (f n z - u z) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z in S, (f n z) ^ 2) atTop (𝓝 (∫ z in S, (u z) ^ 2)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  let indS : E2 → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hind_meas : AEStronglyMeasurable indS (volume.restrict Ω) :=
    aestronglyMeasurable_const.indicator hS
  have hind_bdd : ∀ᵐ z ∂(volume.restrict Ω), ‖indS z‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun z => by
      dsimp only [indS]
      by_cases hz : z ∈ S <;> simp [hz]
  have hrew : ∀ g : E2 → ℝ, ∫ z in S, (g z) ^ 2 = ∫ z in Ω, indS z * (g z) ^ 2 := by
    intro g
    have : (fun z => indS z * (g z) ^ 2) = S.indicator (fun z => (g z) ^ 2) := by
      ext z; dsimp only [indS]; by_cases hz : z ∈ S <;> simp [hz]
    rw [this, setIntegral_indicator hS, Set.inter_eq_self_of_subset_right hSΩ]
  have hdecomp : (fun n => (∫ z in S, (f n z) ^ 2) - ∫ z in S, (u z) ^ 2) =
      fun n => (∫ z in Ω, indS z * (f n z - u z) ^ 2) +
        2 * ∫ z in Ω, (indS z * u z) * (f n z - u z) := by
    ext n
    rw [hrew (f n), hrew u]
    have hi_fn : IntegrableOn (fun z => indS z * (f n z) ^ 2) Ω :=
      (hf n).integrable_sq.bdd_mul hind_meas hind_bdd
    have hi_u : IntegrableOn (fun z => indS z * (u z) ^ 2) Ω :=
      hu.integrable_sq.bdd_mul hind_meas hind_bdd
    have hi_d : IntegrableOn (fun z => indS z * (f n z - u z) ^ 2) Ω :=
      ((hf n).sub hu).integrable_sq.bdd_mul hind_meas hind_bdd
    have hbu_L2 : MemLp (fun z => indS z * u z) 2 (volume.restrict Ω) :=
      memLp_two_bdd_mul hind_meas hind_bdd hu
    have hi_cross : IntegrableOn (fun z => (indS z * u z) * (f n z - u z)) Ω :=
      memLp_two_integrable_mul hbu_L2 ((hf n).sub hu)
    rw [← integral_sub hi_fn hi_u, ← integral_const_mul, ← integral_add hi_d (hi_cross.const_mul 2)]
    congr 1; ext z; ring
  rw [hdecomp]
  have ht1 : Tendsto (fun n => ∫ z in Ω, indS z * (f n z - u z) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL2
      (Eventually.of_forall fun n => integral_nonneg fun z => by
        dsimp only [indS]; by_cases hz : z ∈ S <;> simp [hz]; positivity)
      (Eventually.of_forall fun n => ?_)
    have hi_d : IntegrableOn (fun z => indS z * (f n z - u z) ^ 2) Ω :=
      ((hf n).sub hu).integrable_sq.bdd_mul hind_meas hind_bdd
    exact setIntegral_mono hi_d ((hf n).sub hu).integrable_sq (fun z => by
      dsimp only [indS]; by_cases hz : z ∈ S <;> simp [hz, sq_nonneg])
  have ht2 : Tendsto (fun n => ∫ z in Ω, (indS z * u z) * (f n z - u z)) atTop (𝓝 0) := by
    have hbu_L2 : MemLp (fun z => indS z * u z) 2 (volume.restrict Ω) :=
      memLp_two_bdd_mul hind_meas hind_bdd hu
    have hsub_tend := tendsto_integral_mul_of_L2 hf hu hbu_L2 hL2
    rw [← tendsto_sub_nhds_zero_iff] at hsub_tend
    refine hsub_tend.congr fun n => ?_
    rw [← integral_sub (memLp_two_integrable_mul hbu_L2 (hf n))
      (memLp_two_integrable_mul hbu_L2 hu)]
    congr 1; ext z; ring
  simpa using ht1.add (ht2.const_mul 2)

private theorem tendsto_components_of_sqNorm2_L2 {Ω : Set E2}
    {g : ℕ → E2 → E2} {g₀ : E2 → E2}
    (hg1 : ∀ n, MemLp (fun z => (g n z).1) 2 (volume.restrict Ω))
    (hg2 : ∀ n, MemLp (fun z => (g n z).2) 2 (volume.restrict Ω))
    (hg₀1 : MemLp (fun z => (g₀ z).1) 2 (volume.restrict Ω))
    (hg₀2 : MemLp (fun z => (g₀ z).2) 2 (volume.restrict Ω))
    (hL2 : Tendsto (fun n => ∫ z in Ω, sqNorm2 (g n z - g₀ z)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z in Ω, ((g n z).1 - (g₀ z).1) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z in Ω, ((g n z).2 - (g₀ z).2) ^ 2) atTop (𝓝 0) := by
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL2
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
      (Eventually.of_forall fun n => ?_)
    exact setIntegral_mono ((hg1 n).sub hg₀1).integrable_sq
      (((hg1 n).sub hg₀1).integrable_sq.add ((hg2 n).sub hg₀2).integrable_sq)
      (fun z => le_add_of_nonneg_right (sq_nonneg _))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL2
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
      (Eventually.of_forall fun n => ?_)
    exact setIntegral_mono ((hg2 n).sub hg₀2).integrable_sq
      (((hg1 n).sub hg₀1).integrable_sq.add ((hg2 n).sub hg₀2).integrable_sq)
      (fun z => le_add_of_nonneg_left (sq_nonneg _))

/-! ### Disk / Annulus Geometry and Polar Coordinates -/

private def annulus2D (a R : ℝ) : Set E2 :=
  {z : E2 | a ^ 2 ≤ sqNorm2 z ∧ sqNorm2 z < R ^ 2}

private theorem isOpen_openDisk2D (s : ℝ) : IsOpen (openDisk2D s) :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

private theorem measurableSet_openDisk2D (s : ℝ) : MeasurableSet (openDisk2D s) :=
  (isOpen_openDisk2D s).measurableSet

private theorem measurableSet_annulus2D (a R : ℝ) : MeasurableSet (annulus2D a R) :=
  (isClosed_le continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurableSet.inter
    (measurableSet_openDisk2D R)

private theorem openDisk2D_subset_box {s : ℝ} (hs : 0 < s) :
    openDisk2D s ⊆ Set.Icc (-s) s ×ˢ Set.Icc (-s) s := by
  intro z hz
  dsimp [openDisk2D, sqNorm2] at hz
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

private theorem planarPad_openDisk2D {s : ℝ} (hs : 0 < s) : PlanarPad (openDisk2D s) :=
  { isOpen := isOpen_openDisk2D s
    isBounded := ((isCompact_Icc.prod isCompact_Icc).isBounded).subset (openDisk2D_subset_box hs)
    nonempty := ⟨(0, 0), by simp [openDisk2D, sqNorm2, sq_pos_of_pos hs]⟩ }

private theorem openDisk2D_union_annulus2D_of_nonneg {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R) :
    openDisk2D a ∪ annulus2D a R = openDisk2D R := by
  ext z
  simp only [Set.mem_union, openDisk2D, annulus2D, Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact lt_of_lt_of_le h (by nlinarith : a ^ 2 ≤ R ^ 2)
    · exact h
  · intro h
    by_cases hza : sqNorm2 z < a ^ 2
    · exact Or.inl hza
    · exact Or.inr ⟨not_lt.mp hza, h⟩

private theorem disjoint_openDisk2D_annulus2D (a R : ℝ) :
    Disjoint (openDisk2D a) (annulus2D a R) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  exact not_le_of_gt hz1 hz2.1

private theorem sqNorm2_polarCoord_symm (p : ℝ × ℝ) :
    sqNorm2 (polarCoord.symm p) = p.1 ^ 2 := by
  dsimp [sqNorm2]
  rw [polarCoord_symm_apply]
  calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
      = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
    _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private theorem integral_openDisk2D_polar {s : ℝ} (hs : 0 < s) (f : E2 → ℝ) :
    ∫ z in openDisk2D s, f z =
      ∫ p in Set.Ioo (0 : ℝ) s ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * f (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
  rw [← integral_indicator (measurableSet_openDisk2D s), ← integral_comp_polarCoord_symm]
  let T : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) s ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hT_meas : MeasurableSet T := measurableSet_Ioo.prod measurableSet_Ioo
  have hT_sub : T ⊆ polarCoord.target := by
    intro p hp
    exact ⟨hp.1.1, hp.2⟩
  have hcongr : EqOn (fun p => p.1 • (openDisk2D s).indicator f (polarCoord.symm p))
      (T.indicator fun p => p.1 * f (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) polarCoord.target := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hp2 : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hp.2
    have hmem : polarCoord.symm p ∈ openDisk2D s ↔ p ∈ T := by
      simp only [openDisk2D, Set.mem_ofPred_eq, sqNorm2_polarCoord_symm, T,
        Set.mem_prod, Set.mem_Ioo, hp1, hp2, true_and, and_true]
      constructor <;> intro h <;> nlinarith
    dsimp only
    by_cases h : p ∈ T
    · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h, smul_eq_mul,
        polarCoord_symm_apply]
    · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h, smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setIntegral_indicator hT_meas, Set.inter_eq_self_of_subset_right hT_sub]

private theorem integral_annulus2D_polar {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) (f : E2 → ℝ) :
    ∫ z in annulus2D a R, f z =
      ∫ p in Set.Ico a R ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * f (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
  rw [← integral_indicator (measurableSet_annulus2D a R), ← integral_comp_polarCoord_symm]
  let T : Set (ℝ × ℝ) := Set.Ico a R ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hT_meas : MeasurableSet T := measurableSet_Ico.prod measurableSet_Ioo
  have hT_sub : T ⊆ polarCoord.target := by
    intro p hp
    exact ⟨lt_of_lt_of_le ha hp.1.1, hp.2⟩
  have hcongr : EqOn (fun p => p.1 • (annulus2D a R).indicator f (polarCoord.symm p))
      (T.indicator fun p => p.1 * f (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) polarCoord.target := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hp2 : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hp.2
    have hmem : polarCoord.symm p ∈ annulus2D a R ↔ p ∈ T := by
      simp only [annulus2D, Set.mem_ofPred_eq, sqNorm2_polarCoord_symm, T,
        Set.mem_prod, Set.mem_Ico, hp2, and_true]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩ <;> nlinarith
      · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩ <;> nlinarith
    dsimp only
    by_cases h : p ∈ T
    · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h, smul_eq_mul,
        polarCoord_symm_apply]
    · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h, smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setIntegral_indicator hT_meas, Set.inter_eq_self_of_subset_right hT_sub]

private theorem integral_Ioo_id {a b : ℝ} (hab : a ≤ b) :
    ∫ ρ in Set.Ioo a b, ρ = (b ^ 2 - a ^ 2) / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
    intro x _
    convert ((hasDerivAt_id' x).pow 2).div_const 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable a b)]
  ring

private theorem area2_openDisk2D {s : ℝ} (hs : 0 < s) :
    area2 (openDisk2D s) = Real.pi * s ^ 2 := by
  have h1 : ∫ _ in openDisk2D s, (1 : ℝ) = area2 (openDisk2D s) := by
    rw [setIntegral_const]; unfold area2; simp
  rw [← h1, integral_openDisk2D_polar hs]
  have hmul : (fun p : ℝ × ℝ => p.1 * (1 : ℝ)) = fun p => p.1 * (fun _ : ℝ => (1 : ℝ)) p.2 := rfl
  rw [hmul, Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul (fun r : ℝ => r) (fun _ : ℝ => (1 : ℝ)), integral_Ioo_id hs.le,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

private theorem area2_annulus2D {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∫ _ in annulus2D u v, (1 : ℝ) = Real.pi * (v ^ 2 - u ^ 2) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hunion : openDisk2D v = openDisk2D u ∪ annulus2D u v :=
    (openDisk2D_union_annulus2D_of_nonneg hu.le huv).symm
  have hconst : IntegrableOn (fun _ : E2 => (1 : ℝ)) (openDisk2D v) :=
    integrableOn_const (planarPad_openDisk2D hv).measure_lt_top.ne
  have htotal : ∫ _ in openDisk2D v, (1 : ℝ) =
      (∫ _ in openDisk2D u, (1 : ℝ)) + (∫ _ in annulus2D u v, (1 : ℝ)) := by
    conv_lhs => rw [hunion]
    exact setIntegral_union (disjoint_openDisk2D_annulus2D u v) (measurableSet_annulus2D u v)
      (hconst.mono_set (by rw [hunion]; exact Set.subset_union_left))
      (hconst.mono_set (by rw [hunion]; exact Set.subset_union_right))
  have hdu : ∫ _ in openDisk2D u, (1 : ℝ) = Real.pi * u ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, ← area2, area2_openDisk2D hu]
  have hdv : ∫ _ in openDisk2D v, (1 : ℝ) = Real.pi * v ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, ← area2, area2_openDisk2D hv]
  linarith

/-! ### Angular Profile `angG` and Shrouded Film Bounds -/

private noncomputable def angG (θ : ℝ) : ℝ :=
  if Real.cos θ < 0 then 2 else 1

private theorem measurable_angG : Measurable angG :=
  Measurable.ite (isOpen_lt Real.continuous_cos continuous_const).measurableSet
    measurable_const measurable_const

private theorem angG_eq_on_left {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) (-(Real.pi / 2))) :
    angG θ = 2 := by
  unfold angG
  have hneg : Real.cos θ < 0 := by
    rw [← Real.cos_neg]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hθ.2])
      (by linarith [hθ.1, Real.pi_pos])
  exact ite_eq_left hneg

private theorem angG_eq_on_mid {θ : ℝ} (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    angG θ = 1 := by
  unfold angG
  exact ite_eq_right (not_lt.mpr (Real.cos_pos_of_mem_Ioo hθ).le)

private theorem angG_eq_on_right {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi) :
    angG θ = 2 := by
  unfold angG
  have hneg : Real.cos θ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2, Real.pi_pos])
  exact ite_eq_left hneg

private theorem intervalIntegrable_comp_angG {Φ : ℝ → ℝ} (hΦ_meas : Measurable Φ)
    {M : ℝ} (hΦ_bdd : ∀ x, x ∈ ({1, 2} : Set ℝ) → ‖Φ x‖ ≤ M) (a b : ℝ) :
    IntervalIntegrable (fun θ => Φ (angG θ)) volume a b := by
  refine intervalIntegrable_iff.mpr ?_
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.uIcc a b) := continuous_const.integrableOn_uIcc
  have hrew : (fun θ => Φ (angG θ)) = fun θ => (1 : ℝ) * Φ (angG θ) := by ext θ; ring
  rw [hrew]
  have hm : IntegrableOn (fun θ => (1 : ℝ) * Φ (angG θ)) (Set.uIcc a b) := by
    refine hc.mul_bdd (c := M) (hΦ_meas.comp measurable_angG).aestronglyMeasurable
      (Eventually.of_forall fun θ => ?_)
    unfold angG
    split_ifs
    · exact hΦ_bdd 2 (by simp)
    · exact hΦ_bdd 1 (by simp)
  exact hm.mono_set Set.uIoc_subset_uIcc

private theorem integral_comp_angG {Φ : ℝ → ℝ} (hΦ_meas : Measurable Φ)
    {M : ℝ} (hΦ_bdd : ∀ x, x ∈ ({1, 2} : Set ℝ) → ‖Φ x‖ ≤ M) :
    ∫ θ in (-Real.pi)..Real.pi, Φ (angG θ) = Real.pi * Φ 2 + Real.pi * Φ 1 := by
  have h1 : -Real.pi ≤ -(Real.pi / 2) := by linarith [Real.pi_pos]
  have h2 : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have h3 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_comp_angG hΦ_meas hΦ_bdd (-Real.pi) (Real.pi / 2))
    (intervalIntegrable_comp_angG hΦ_meas hΦ_bdd (Real.pi / 2) Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_comp_angG hΦ_meas hΦ_bdd (-Real.pi) (-(Real.pi / 2)))
    (intervalIntegrable_comp_angG hΦ_meas hΦ_bdd (-(Real.pi / 2)) (Real.pi / 2))]
  rw [intervalIntegral_congr_Ioo h1 (fun θ hθ => by rw [angG_eq_on_left hθ]),
    intervalIntegral_congr_Ioo h2 (fun θ hθ => by rw [angG_eq_on_mid hθ]),
    intervalIntegral_congr_Ioo h3 (fun θ hθ => by rw [angG_eq_on_right hθ])]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem integral_angG_inv :
    ∫ θ in (-Real.pi)..Real.pi, (angG θ)⁻¹ = (3 / 2) * Real.pi := by
  rw [integral_comp_angG measurable_inv (M := 1) (by
    rintro _ (rfl | rfl) <;> norm_num)]
  ring

private theorem integral_angG_pow3 :
    ∫ θ in (-Real.pi)..Real.pi, (angG θ) ^ 3 = 9 * Real.pi := by
  rw [integral_comp_angG (Φ := fun x => x ^ 3) (measurable_id.pow_const 3) (M := 8) (by
    rintro _ (rfl | rfl) <;> norm_num)]
  ring

private theorem integral_angG_pow6 :
    ∫ θ in (-Real.pi)..Real.pi, (angG θ) ^ 6 = 65 * Real.pi := by
  rw [integral_comp_angG (Φ := fun x => x ^ 6) (measurable_id.pow_const 6) (M := 64) (by
    rintro _ (rfl | rfl) <;> norm_num)]
  ring

private theorem integral_angG_mul_cos :
    ∫ θ in (-Real.pi)..Real.pi, angG θ * Real.cos θ = -2 := by
  have hi : ∀ u v : ℝ, IntervalIntegrable (fun θ => angG θ * Real.cos θ) volume u v := by
    intro u v
    refine intervalIntegrable_iff.mpr ?_
    have hm : IntegrableOn (fun θ => angG θ * Real.cos θ) (Set.uIcc u v) :=
      (Real.continuous_cos.integrableOn_uIcc).bdd_mul (c := 2) measurable_angG.aestronglyMeasurable
        (Eventually.of_forall fun θ => by
          unfold angG; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    exact hm.mono_set Set.uIoc_subset_uIcc
  have h1 : -Real.pi ≤ -(Real.pi / 2) := by linarith [Real.pi_pos]
  have h2 : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have h3 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) (Real.pi / 2))
    (hi (Real.pi / 2) Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) (-(Real.pi / 2)))
    (hi (-(Real.pi / 2)) (Real.pi / 2))]
  rw [intervalIntegral_congr_Ioo h1 (fun θ hθ => by rw [angG_eq_on_left hθ]),
    intervalIntegral_congr_Ioo h2 (fun θ hθ => by rw [angG_eq_on_mid hθ]),
    intervalIntegral_congr_Ioo h3 (fun θ hθ => by rw [angG_eq_on_right hθ])]
  have hcos : ∀ u v : ℝ, ∫ θ in u..v, Real.cos θ = Real.sin v - Real.sin u := by
    intro u v
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => Real.hasDerivAt_sin θ) (Real.continuous_cos.intervalIntegrable u v)
  simp only [intervalIntegral.integral_const_mul, one_mul, hcos, Real.sin_neg,
    Real.sin_pi, Real.sin_pi_div_two]
  ring

private theorem measurable_shroudedDiskH (R hMin r : ℝ) :
    Measurable (shroudedDiskH R hMin r) := by
  unfold shroudedDiskH
  exact Measurable.ite
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
    measurable_const
    (Measurable.ite (isOpen_lt continuous_fst continuous_const).measurableSet
      measurable_const measurable_const)

private theorem shroudedDiskH_bounds {R hMin r : ℝ} (hh : 0 < hMin) (hr : 4 ≤ r) (z : E2) :
    hMin ≤ shroudedDiskH R hMin r z ∧ shroudedDiskH R hMin r z ≤ r * hMin := by
  unfold shroudedDiskH
  dsimp only
  split_ifs <;> constructor <;> nlinarith

/-! ### Block 3.6.B: Stampacchia Dyadic Uniform Lower Bound -/

private theorem stampacchia_lower_bound
    {R η0 U hMin r : ℝ} (hR : 0 < R) (hη : 0 < η0) (hU : 0 < U) (hh : 0 < hMin) (hr : 4 ≤ r)
    {p_tilde : E2 → ℝ} {gp_tilde : E2 → E2}
    (hLIN : IsLinearReynolds (openDisk2D R) η0 (shroudedDiskH R hMin r) U p_tilde gp_tilde)
    (hTrunc : HasStampacchiaTrunc (openDisk2D R))
    (hFR : HasFlemingRishel2D (openDisk2D R)) :
    ∀ᵐ z ∂(volume.restrict (openDisk2D R)), -24 * η0 * U * R / hMin ^ 2 ≤ p_tilde z := by
  let Ω := openDisk2D R
  let h := shroudedDiskH R hMin r
  have hΩ : PlanarPad Ω := planarPad_openDisk2D hR
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  let S : ℝ → Set E2 := fun k => {z : E2 | k < -p_tilde z}
  let ind : ℝ → E2 → ℝ := fun k => (S k).indicator (fun _ => (1 : ℝ))
  have hS_null : ∀ k : ℝ, NullMeasurableSet (S k) (volume.restrict Ω) := fun k =>
    hLIN.h01.1.aestronglyMeasurable.neg.aemeasurable.nullMeasurable measurableSet_Ioi
  have hind_meas : ∀ k : ℝ, AEStronglyMeasurable (ind k) (volume.restrict Ω) := fun k =>
    AEStronglyMeasurable.indicator₀ aestronglyMeasurable_const (hS_null k)
  have hind_int : ∀ k : ℝ, Integrable (ind k) (volume.restrict Ω) := fun k =>
    (integrable_const (1 : ℝ)).mono' (hind_meas k) (Eventually.of_forall fun z => by
      simp only [ind, Set.indicator_apply, Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hh_meas : AEStronglyMeasurable h (volume.restrict Ω) :=
    (measurable_shroudedDiskH R hMin r).aestronglyMeasurable
  let K0sq : ℝ := 9 * η0 ^ 2 * U ^ 2 / (Real.pi * hMin ^ 4)
  have hK0sq_pos : 0 < K0sq := by dsimp [K0sq]; positivity
  have hcheb : ∀ k ℓ : ℝ, 0 ≤ k → k < ℓ →
      (ℓ - k) ^ 2 * (∫ z in Ω, ind ℓ z) ≤ K0sq * (∫ z in Ω, ind k z) ^ 2 := by
    intro k ℓ hk hkℓ
    let φk : E2 → ℝ := fun z => max (-p_tilde z - k) 0
    let gφk : E2 → E2 := fun z => if k < -p_tilde z then -gp_tilde z else (0, 0)
    have hφk : IsInH01 Ω φk gφk := hTrunc _ _ k hLIN.h01.neg hk
    have hweak := hLIN.weak_eq φk gφk hφk
    have hlhs : (fun z => (h z) ^ 3 * dot2 (gp_tilde z) (gφk z)) =
        fun z => -((h z) ^ 3 * sqNorm2 (gφk z)) := by
      ext z
      dsimp [gφk, dot2, sqNorm2]
      split_ifs <;> simp; ring
    rw [hlhs, integral_neg] at hweak
    have henergy_eq : ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gφk z) =
        ∫ z in Ω, -(6 * η0 * U * (h z * (gφk z).1)) := by
      have hneg : ∫ z in Ω, -(6 * η0 * U * (h z * (gφk z).1)) =
          -(6 * η0 * U * ∫ z in Ω, h z * (gφk z).1) := by
        rw [integral_neg, integral_const_mul]
      linarith
    have hsq_int : IntegrableOn (fun z => sqNorm2 (gφk z)) Ω :=
      hφk.2.1.integrable_sq.add hφk.2.2.1.integrable_sq
    have hh3_int : IntegrableOn (fun z => (h z) ^ 3 * sqNorm2 (gφk z)) Ω :=
      hsq_int.bdd_mul (hh_meas.pow 3) (Eventually.of_forall fun z => by
        have hhz_pos : 0 < h z := lt_of_lt_of_le hh (shroudedDiskH_bounds hh hr z).1
        rw [Real.norm_eq_abs, abs_of_pos (pow_pos hhz_pos 3)]
        exact pow_le_pow_left₀ hhz_pos.le (shroudedDiskH_bounds hh hr z).2 3)
    have hrhs_int : IntegrableOn (fun z => -(6 * η0 * U * (h z * (gφk z).1))) Ω :=
      (((hφk.2.1.integrable one_le_two).bdd_mul hh_meas (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hh (shroudedDiskH_bounds hh hr z).1)]
        exact (shroudedDiskH_bounds hh hr z).2)).const_mul (6 * η0 * U)).neg
    have hpt_young : ∀ z, -(6 * η0 * U * (h z * (gφk z).1)) ≤
        (1 / 2) * ((h z) ^ 3 * sqNorm2 (gφk z)) + (18 * η0 ^ 2 * U ^ 2 / hMin) * ind k z := by
      intro z
      have hhz : hMin ≤ h z := (shroudedDiskH_bounds hh hr z).1
      have hhz_pos : 0 < h z := lt_of_lt_of_le hh hhz
      dsimp [gφk, ind, S, sqNorm2]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with hcond
      · simp only [Prod.fst_neg, Prod.snd_neg]
        have h1 : -(6 * η0 * U * (h z * -(gp_tilde z).1)) ≤
            (1 / 2) * (h z) ^ 3 * ((gp_tilde z).1) ^ 2 + 18 * η0 ^ 2 * U ^ 2 / h z := by
          have hsq0 : 0 ≤ ((h z) ^ 2 * (gp_tilde z).1 - 6 * η0 * U) ^ 2 / (2 * h z) := by
            positivity
          have hid : ((h z) ^ 2 * (gp_tilde z).1 - 6 * η0 * U) ^ 2 / (2 * h z) =
              (1 / 2) * (h z) ^ 3 * ((gp_tilde z).1) ^ 2 -
                6 * η0 * U * (h z * (gp_tilde z).1) + 18 * η0 ^ 2 * U ^ 2 / h z := by
            field_simp [hhz_pos.ne']; ring
          linarith
        have h2 : 18 * η0 ^ 2 * U ^ 2 / h z ≤ 18 * η0 ^ 2 * U ^ 2 / hMin :=
          div_le_div_of_nonneg_left (by positivity) hh hhz
        have h3 : 0 ≤ (1 / 2) * (h z) ^ 3 * (gp_tilde z).2 ^ 2 := by positivity
        linarith
      · simp
    have hbd1 : ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gφk z) ≤
        (1 / 2) * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gφk z)) +
          (18 * η0 ^ 2 * U ^ 2 / hMin) * (∫ z in Ω, ind k z) := by
      conv_lhs => rw [henergy_eq]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hh3_int.const_mul _) ((hind_int k).const_mul _)]
      exact setIntegral_mono hrhs_int ((hh3_int.const_mul _).add ((hind_int k).const_mul _))
        hpt_young
    have hbd2 : hMin ^ 3 * ∫ z in Ω, sqNorm2 (gφk z) ≤
        ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gφk z) := by
      rw [← integral_const_mul]
      exact setIntegral_mono (hsq_int.const_mul _) hh3_int fun z =>
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hh.le (shroudedDiskH_bounds hh hr z).1 3)
          (by dsimp [sqNorm2]; positivity)
    have hgrad_bd : ∫ z in Ω, sqNorm2 (gφk z) ≤
        (36 * η0 ^ 2 * U ^ 2 / hMin ^ 4) * (∫ z in Ω, ind k z) := by
      have hh3_pos : 0 < hMin ^ 3 := pow_pos hh 3
      have h36 : ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gφk z) ≤
          (36 * η0 ^ 2 * U ^ 2 / hMin) * (∫ z in Ω, ind k z) := by
        have h2eq : 2 * ((18 * η0 ^ 2 * U ^ 2 / hMin) * (∫ z in Ω, ind k z)) =
            (36 * η0 ^ 2 * U ^ 2 / hMin) * (∫ z in Ω, ind k z) := by ring
        linarith
      rw [show 36 * η0 ^ 2 * U ^ 2 / hMin ^ 4 * (∫ z in Ω, ind k z) =
        ((36 * η0 ^ 2 * U ^ 2 / hMin) * (∫ z in Ω, ind k z)) / hMin ^ 3 by
        field_simp [hh.ne']]
      exact (le_div_iff₀ hh3_pos).mpr (by linarith [hbd2.trans h36])
    have hfr_k := hFR φk gφk hφk
    have hnorm_meas : AEStronglyMeasurable (fun z => norm2 (gφk z)) (volume.restrict Ω) := by
      unfold norm2 sqNorm2
      exact Real.continuous_sqrt.comp_aestronglyMeasurable
        ((hφk.2.1.aestronglyMeasurable.pow 2).add (hφk.2.2.1.aestronglyMeasurable.pow 2))
    have hnorm_int : IntegrableOn (fun z => norm2 (gφk z)) Ω := by
      refine (hsq_int.add (integrable_const (1 : ℝ))).mono' hnorm_meas
        (Eventually.of_forall fun z => ?_)
      have hnn : 0 ≤ sqNorm2 (gφk z) := by dsimp [sqNorm2]; positivity
      have hn_nn : 0 ≤ norm2 (gφk z) := Real.sqrt_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hn_nn]
      have hsq_n : (norm2 (gφk z)) ^ 2 = sqNorm2 (gφk z) := Real.sq_sqrt hnn
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (norm2 (gφk z) - 1)]
    have hL1_sq : (∫ z in Ω, norm2 (gφk z)) ^ 2 ≤
        (∫ z in Ω, ind k z) * (∫ z in Ω, sqNorm2 (gφk z)) := by
      have hprod : (fun z => norm2 (gφk z)) = fun z => ind k z * norm2 (gφk z) := by
        ext z
        dsimp [ind, S, gφk, norm2, sqNorm2]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> simp
      have hind_sq : (fun z => (ind k z) ^ 2) = ind k := by
        ext z; dsimp [ind]; simp only [Set.indicator_apply]; split_ifs <;> norm_num
      have hnorm_sq : (fun z => (norm2 (gφk z)) ^ 2) = fun z => sqNorm2 (gφk z) := by
        ext z; exact Real.sq_sqrt (by dsimp [sqNorm2]; positivity)
      have hcs := integral_mul_sq_le (μ := volume.restrict Ω)
        (f := ind k) (g := fun z => norm2 (gφk z))
        (by rw [hind_sq]; exact hind_int k)
        (by rw [hnorm_sq]; exact hsq_int)
        (by rw [← hprod]; exact hnorm_int)
      simpa only [← hprod, hind_sq, hnorm_sq] using hcs
    have hind_nn : 0 ≤ ∫ z in Ω, ind k z := integral_nonneg fun z => by
      dsimp [ind]; simp only [Set.indicator_apply]; split_ifs <;> norm_num
    have hφ_bd : ∫ z in Ω, (φk z) ^ 2 ≤ K0sq * (∫ z in Ω, ind k z) ^ 2 := by
      have h1 : (1 / (4 * Real.pi)) * (∫ z in Ω, norm2 (gφk z)) ^ 2 ≤
          (1 / (4 * Real.pi)) * ((∫ z in Ω, ind k z) *
            ((36 * η0 ^ 2 * U ^ 2 / hMin ^ 4) * (∫ z in Ω, ind k z))) := by
        have hstep : (∫ z in Ω, ind k z) * (∫ z in Ω, sqNorm2 (gφk z)) ≤
            (∫ z in Ω, ind k z) * ((36 * η0 ^ 2 * U ^ 2 / hMin ^ 4) * (∫ z in Ω, ind k z)) :=
          mul_le_mul_of_nonneg_left hgrad_bd hind_nn
        exact mul_le_mul_of_nonneg_left (hL1_sq.trans hstep) (by positivity)
      calc ∫ z in Ω, (φk z) ^ 2
          ≤ (1 / (4 * Real.pi)) * (∫ z in Ω, norm2 (gφk z)) ^ 2 := hfr_k
        _ ≤ (1 / (4 * Real.pi)) * ((∫ z in Ω, ind k z) *
              ((36 * η0 ^ 2 * U ^ 2 / hMin ^ 4) * (∫ z in Ω, ind k z))) := h1
        _ = K0sq * (∫ z in Ω, ind k z) ^ 2 := by
            dsimp [K0sq]; field_simp [Real.pi_pos.ne', hh.ne']; ring
    have hcheb_pt : ∀ z, (ℓ - k) ^ 2 * ind ℓ z ≤ (φk z) ^ 2 := by
      intro z
      dsimp [ind, S, φk]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with hℓ
      · have hpos : 0 < ℓ - k := sub_pos.mpr hkℓ
        have hle : ℓ - k ≤ max (-p_tilde z - k) 0 :=
          le_trans (by linarith : ℓ - k ≤ -p_tilde z - k) (le_max_left _ _)
        nlinarith
      · simp
    calc (ℓ - k) ^ 2 * (∫ z in Ω, ind ℓ z)
        = ∫ z in Ω, (ℓ - k) ^ 2 * ind ℓ z := (integral_const_mul _ _).symm
      _ ≤ ∫ z in Ω, (φk z) ^ 2 :=
          setIntegral_mono ((hind_int ℓ).const_mul _) hφk.1.integrable_sq hcheb_pt
      _ ≤ K0sq * (∫ z in Ω, ind k z) ^ 2 := hφ_bd
  let M : ℝ := 24 * η0 * U * R / hMin ^ 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hM_sq : M ^ 2 = 64 * K0sq * (Real.pi * R ^ 2) := by
    dsimp [M, K0sq]
    field_simp [Real.pi_pos.ne', hh.ne']
    ring
  let kj : ℕ → ℝ := fun j => M * (1 - (1 / 2 : ℝ) ^ j)
  have hdyadic : ∀ j : ℕ, ∫ z in Ω, ind (kj j) z ≤ (Real.pi * R ^ 2) / (16 : ℝ) ^ j := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, div_one]
      rw [← area2_openDisk2D hR]
      have h1 : area2 Ω = ∫ _ in Ω, (1 : ℝ) := by rw [setIntegral_const]; unfold area2; simp
      rw [h1]
      exact setIntegral_mono (hind_int (kj 0)) (integrable_const (1 : ℝ)) fun z => by
        dsimp [ind]; simp only [Set.indicator_apply]; split_ifs <;> norm_num
    | succ j ih =>
      have hkj_nn : 0 ≤ kj j := by
        dsimp [kj]
        have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact mul_nonneg hM_pos.le (sub_nonneg.mpr this)
      have hkj_step : kj (j + 1) - kj j = M * (1 / 2 : ℝ) ^ (j + 1) := by
        dsimp [kj]; ring
      have hkj_lt : kj j < kj (j + 1) := by
        have : 0 < kj (j + 1) - kj j := by rw [hkj_step]; positivity
        linarith
      have hstep := hcheb (kj j) (kj (j + 1)) hkj_nn hkj_lt
      have hind_nn : 0 ≤ ∫ z in Ω, ind (kj j) z := integral_nonneg fun z => by
        dsimp [ind]; simp only [Set.indicator_apply]; split_ifs <;> norm_num
      have hsq_ih : (∫ z in Ω, ind (kj j) z) ^ 2 ≤ ((Real.pi * R ^ 2) / (16 : ℝ) ^ j) ^ 2 := by
        nlinarith
      have hdiff_sq : (kj (j + 1) - kj j) ^ 2 =
          64 * K0sq * (Real.pi * R ^ 2) / (4 : ℝ) ^ (j + 1) := by
        rw [hkj_step, mul_pow, hM_sq]
        have : ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 = 1 / (4 : ℝ) ^ (j + 1) := by
          rw [← pow_mul, mul_comm, pow_mul, show ((1 / 2 : ℝ) ^ 2) = (4 : ℝ)⁻¹ by norm_num,
            inv_pow, one_div]
        rw [this]; ring
      have hdiff_pos : 0 < (kj (j + 1) - kj j) ^ 2 := by rw [hdiff_sq]; positivity
      rw [← le_div_iff₀' hdiff_pos] at hstep
      refine hstep.trans ?_
      have h1 : K0sq * (∫ z in Ω, ind (kj j) z) ^ 2 / (kj (j + 1) - kj j) ^ 2 ≤
          K0sq * ((Real.pi * R ^ 2) / (16 : ℝ) ^ j) ^ 2 /
            (64 * K0sq * (Real.pi * R ^ 2) / (4 : ℝ) ^ (j + 1)) := by
        rw [hdiff_sq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_ih hK0sq_pos.le)
          (by positivity)
      refine h1.trans ?_
      have h4_le_16 : (4 : ℝ) ^ j ≤ (16 : ℝ) ^ j := by gcongr; norm_num
      have hsimpl : K0sq * ((Real.pi * R ^ 2) / (16 : ℝ) ^ j) ^ 2 /
          (64 * K0sq * (Real.pi * R ^ 2) / (4 : ℝ) ^ (j + 1)) =
          ((Real.pi * R ^ 2) / (16 : ℝ) ^ (j + 1)) * ((4 : ℝ) ^ j / (16 : ℝ) ^ j) := by
        rw [pow_succ (4 : ℝ) j, pow_succ (16 : ℝ) j]
        field_simp [hK0sq_pos.ne', Real.pi_pos.ne', hR.ne']
        ring
      rw [hsimpl]
      have hrat_le : (4 : ℝ) ^ j / (16 : ℝ) ^ j ≤ 1 := (div_le_one (by positivity)).mpr h4_le_16
      exact mul_le_of_le_one_right (by positivity) hrat_le
  have hM_le : ∀ j : ℕ, ∫ z in Ω, ind M z ≤ (Real.pi * R ^ 2) / (16 : ℝ) ^ j := by
    intro j
    have hkj_lt_M : kj j < M := by
      dsimp [kj]
      have : 0 < (1 / 2 : ℝ) ^ j := by positivity
      nlinarith
    refine (setIntegral_mono (hind_int M) (hind_int (kj j)) fun z => ?_).trans (hdyadic j)
    dsimp [ind, S]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h1 h2
    · norm_num
    · exfalso; exact h2 (lt_trans hkj_lt_M h1)
    · norm_num
    · norm_num
  have htend_rhs : Tendsto (fun j : ℕ => (Real.pi * R ^ 2) / (16 : ℝ) ^ j) atTop (𝓝 0) := by
    have hpow : Tendsto (fun j : ℕ => ((1 / 16 : ℝ)) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hrew : (fun j : ℕ => (Real.pi * R ^ 2) / (16 : ℝ) ^ j) =
        fun j : ℕ => (Real.pi * R ^ 2) * (1 / 16 : ℝ) ^ j := by
      ext j; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hrew]
    simpa only [mul_zero] using (tendsto_const_nhds (x := Real.pi * R ^ 2)).mul hpow
  have hindM_le_zero : ∫ z in Ω, ind M z ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend_rhs hM_le
  have hindM_nn : ∀ z, 0 ≤ ind M z := fun z => by
    dsimp [ind]; simp only [Set.indicator_apply]; split_ifs <;> norm_num
  have hindM_zero : ∫ z in Ω, ind M z = 0 :=
    le_antisymm hindM_le_zero (integral_nonneg hindM_nn)
  have hae_zero : ind M =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hindM_nn) (hind_int M)).mp hindM_zero
  filter_upwards [hae_zero] with z hz
  dsimp [ind, S] at hz
  simp only [Set.indicator_apply, Set.mem_ofPred_eq] at hz
  by_cases hlt : M < -p_tilde z
  · rw [ite_eq_left hlt] at hz; norm_num at hz
  · have hge : -M ≤ p_tilde z := by linarith
    have hMeq : -M = -24 * η0 * U * R / hMin ^ 2 := by dsimp [M]; ring
    linarith

/-! ### Block 3.6.C: Friction Bound and Energy / Gradient `L²` Estimates -/

private theorem shrouded_friction_and_energy
    {R η0 U hMin r : ℝ} (hR : 0 < R) (hη : 0 < η0) (hU : 0 < U) (hh : 0 < hMin) (hr : 4 ≤ r)
    {p_tilde : E2 → ℝ} {gp_tilde : E2 → E2}
    (hLIN : IsLinearReynolds (openDisk2D R) η0 (shroudedDiskH R hMin r) U p_tilde gp_tilde) :
    let h := shroudedDiskH R hMin r
    let a := (1 - 1 / r) * R
    let F := runnerFriction2D (openDisk2D R) η0 h U (fun _ => 1) gp_tilde
    0 ≤ F ∧
    F ≤ 10 * Real.pi * (η0 * U * R ^ 2 / hMin) / r ∧
    (∫ z in openDisk2D a, sqNorm2 (gp_tilde z)) ≤
      90 * Real.pi * (η0 ^ 2 * U ^ 2 * R ^ 2 / hMin ^ 4) / r ^ 4 ∧
    (∫ z in annulus2D a R, sqNorm2 (gp_tilde z)) ≤
      90 * Real.pi * (η0 ^ 2 * U ^ 2 * R ^ 2 / hMin ^ 4) / r := by
  let Ω := openDisk2D R
  let h := shroudedDiskH R hMin r
  let a := (1 - 1 / r) * R
  have hr_pos : 0 < r := by linarith
  have ha_pos : 0 < a := by
    dsimp [a]
    have : 0 < 1 - 1 / r := by rw [sub_pos, div_lt_one hr_pos]; linarith
    exact mul_pos this hR
  have ha_le_R : a ≤ R := by
    dsimp [a]
    have : 1 - 1 / r ≤ 1 := by linarith [div_pos zero_lt_one hr_pos]
    nlinarith
  have hΩ : PlanarPad Ω := planarPad_openDisk2D hR
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hh_meas : Measurable h := measurable_shroudedDiskH R hMin r
  have hhinv_int : IntegrableOn (fun z => (h z)⁻¹) Ω := by
    refine (integrable_const (hMin⁻¹)).mono' hh_meas.inv.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have hhz : hMin ≤ h z := (shroudedDiskH_bounds hh hr z).1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hh hhz))]
    exact inv_anti₀ hh hhz
  have hhinv_val : ∫ z in Ω, (h z)⁻¹ =
      (Real.pi * R ^ 2 / hMin) * (5 / (2 * r) - 11 / (4 * r ^ 2) + 1 / r ^ 3) := by
    have hunion : Ω = openDisk2D a ∪ annulus2D a R :=
      (openDisk2D_union_annulus2D_of_nonneg ha_pos.le ha_le_R).symm
    have hsub1 : openDisk2D a ⊆ Ω := by rw [hunion]; exact Set.subset_union_left
    have hsub2 : annulus2D a R ⊆ Ω := by rw [hunion]; exact Set.subset_union_right
    rw [hunion, setIntegral_union (disjoint_openDisk2D_annulus2D a R)
      (measurableSet_annulus2D a R)
      (hhinv_int.mono_set hsub1) (hhinv_int.mono_set hsub2)]
    have hB : ∫ z in openDisk2D a, (h z)⁻¹ = Real.pi * a ^ 2 / (r * hMin) := by
      have hcg : EqOn (fun z => (h z)⁻¹) (fun _ => (r * hMin)⁻¹) (openDisk2D a) := by
        intro z hz
        dsimp [h, shroudedDiskH, a, openDisk2D] at hz ⊢
        rw [ite_eq_left hz]
      rw [setIntegral_congr_fun (measurableSet_openDisk2D a) hcg,
        setIntegral_const, smul_eq_mul, ← area2, area2_openDisk2D ha_pos]
      ring
    have hA : ∫ z in annulus2D a R, (h z)⁻¹ =
        ((R ^ 2 - a ^ 2) / 2) * ((3 / 2) * Real.pi / hMin) := by
      rw [integral_annulus2D_polar ha_pos ha_le_R]
      have hcongr : EqOn (fun p : ℝ × ℝ => p.1 * (h (p.1 * Real.cos p.2, p.1 * Real.sin p.2))⁻¹)
          (fun p : ℝ × ℝ => p.1 * (hMin⁻¹ * (angG p.2)⁻¹))
          (Set.Ico a R ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
        intro p hp
        have hp1_ge : a ≤ p.1 := hp.1.1
        have hp1_pos : 0 < p.1 := lt_of_lt_of_le ha_pos hp1_ge
        have hsq : ¬ (sqNorm2 (p.1 * Real.cos p.2, p.1 * Real.sin p.2) < a ^ 2) := by
          have : sqNorm2 (p.1 * Real.cos p.2, p.1 * Real.sin p.2) = p.1 ^ 2 := by
            simpa [polarCoord_symm_apply] using sqNorm2_polarCoord_symm p
          rw [this]; exact not_lt.mpr (by nlinarith)
        dsimp [h, shroudedDiskH, angG]
        rw [ite_eq_right hsq]
        have hcos_iff : p.1 * Real.cos p.2 < 0 ↔ Real.cos p.2 < 0 :=
          ⟨fun hlt => by nlinarith, fun hc => mul_neg_of_pos_of_neg hp1_pos hc⟩
        by_cases hc : Real.cos p.2 < 0
        · rw [ite_eq_left (hcos_iff.mpr hc), ite_eq_left hc]; ring
        · rw [ite_eq_right (mt hcos_iff.mp hc), ite_eq_right hc]; ring
      rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) hcongr,
        Measure.volume_eq_prod ℝ ℝ,
        setIntegral_prod_mul (fun r : ℝ => r) (fun θ : ℝ => hMin⁻¹ * (angG θ)⁻¹),
        integral_Ico_eq_integral_Ioo, integral_Ioo_id ha_le_R,
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
        intervalIntegral.integral_const_mul, integral_angG_inv]
      field_simp [hh.ne']
    rw [hB, hA]
    dsimp [a]
    field_simp [hr_pos.ne', hh.ne']
    ring
  have hhinv_le : ∫ z in Ω, (h z)⁻¹ ≤ (5 / 2) * Real.pi * R ^ 2 / (hMin * r) := by
    rw [hhinv_val]
    have hdiff : (5 / 2) * Real.pi * R ^ 2 / (hMin * r) -
        (Real.pi * R ^ 2 / hMin) * (5 / (2 * r) - 11 / (4 * r ^ 2) + 1 / r ^ 3) =
        Real.pi * R ^ 2 * (11 * r - 4) / (4 * hMin * r ^ 3) := by
      field_simp [hr_pos.ne', hh.ne']; ring
    have hnn : 0 ≤ (5 / 2) * Real.pi * R ^ 2 / (hMin * r) -
        (Real.pi * R ^ 2 / hMin) * (5 / (2 * r) - 11 / (4 * r ^ 2) + 1 / r ^ 3) := by
      rw [hdiff]
      have : 0 ≤ 11 * r - 4 := by linarith
      positivity
    linarith
  have hweak := hLIN.weak_eq p_tilde gp_tilde hLIN.h01
  have hdot_self : (fun z => (h z) ^ 3 * dot2 (gp_tilde z) (gp_tilde z)) =
      fun z => (h z) ^ 3 * sqNorm2 (gp_tilde z) := by
    ext z; dsimp [dot2, sqNorm2]; ring
  rw [hdot_self] at hweak
  have hsq_int : IntegrableOn (fun z => sqNorm2 (gp_tilde z)) Ω :=
    hLIN.h01.2.1.integrable_sq.add hLIN.h01.2.2.1.integrable_sq
  have hh3_int : IntegrableOn (fun z => (h z) ^ 3 * sqNorm2 (gp_tilde z)) Ω :=
    hsq_int.bdd_mul (hh_meas.pow_const 3).aestronglyMeasurable (Eventually.of_forall fun z => by
      have hhz_pos : 0 < h z := lt_of_lt_of_le hh (shroudedDiskH_bounds hh hr z).1
      rw [Real.norm_eq_abs, abs_of_pos (pow_pos hhz_pos 3)]
      exact pow_le_pow_left₀ hhz_pos.le (shroudedDiskH_bounds hh hr z).2 3)
  have hhgx_int : IntegrableOn (fun z => h z * (gp_tilde z).1) Ω :=
    (hLIN.h01.2.1.integrable one_le_two).bdd_mul hh_meas.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hh (shroudedDiskH_bounds hh hr z).1)]
        exact (shroudedDiskH_bounds hh hr z).2)
  have hyoung : ∀ z, 6 * η0 * U * (h z * (gp_tilde z).1) ≤
      (1 / 2) * ((h z) ^ 3 * sqNorm2 (gp_tilde z)) + 18 * η0 ^ 2 * U ^ 2 * (h z)⁻¹ := by
    intro z
    have hhz_pos : 0 < h z := lt_of_lt_of_le hh (shroudedDiskH_bounds hh hr z).1
    have hsq0 : 0 ≤ ((h z) ^ 2 * (gp_tilde z).1 - 6 * η0 * U) ^ 2 / (2 * h z) := by positivity
    have hid : ((h z) ^ 2 * (gp_tilde z).1 - 6 * η0 * U) ^ 2 / (2 * h z) =
        (1 / 2) * (h z) ^ 3 * ((gp_tilde z).1) ^ 2 -
          6 * η0 * U * (h z * (gp_tilde z).1) + 18 * η0 ^ 2 * U ^ 2 * (h z)⁻¹ := by
      field_simp [hhz_pos.ne']; ring
    dsimp [sqNorm2]
    have hhz3 : 0 ≤ (1 / 2) * (h z) ^ 3 * (gp_tilde z).2 ^ 2 := by positivity
    linarith
  have henergy_half : ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_tilde z) ≤
      (1 / 2) * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_tilde z)) +
        18 * η0 ^ 2 * U ^ 2 * (∫ z in Ω, (h z)⁻¹) := by
    conv_lhs => rw [hweak]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hh3_int.const_mul _) (hhinv_int.const_mul _)]
    exact setIntegral_mono (hhgx_int.const_mul _)
      ((hh3_int.const_mul _).add (hhinv_int.const_mul _)) hyoung
  have henergy_le_couette : ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_tilde z) ≤
      36 * η0 ^ 2 * U ^ 2 * (∫ z in Ω, (h z)⁻¹) := by linarith
  have henergy_bd : ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_tilde z) ≤
      90 * Real.pi * (η0 ^ 2 * U ^ 2 * R ^ 2 / hMin) / r := by
    calc ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_tilde z)
        ≤ 36 * η0 ^ 2 * U ^ 2 * ((5 / 2) * Real.pi * R ^ 2 / (hMin * r)) :=
          henergy_le_couette.trans (mul_le_mul_of_nonneg_left hhinv_le (by positivity))
      _ = 90 * Real.pi * (η0 ^ 2 * U ^ 2 * R ^ 2 / hMin) / r := by
          field_simp [hr_pos.ne', hh.ne']; ring
  let F := runnerFriction2D Ω η0 h U (fun _ => 1) gp_tilde
  have hF_eq : F = η0 * U * (∫ z in Ω, (h z)⁻¹) +
      (1 / (12 * η0 * U)) * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_tilde z)) := by
    dsimp [F, runnerFriction2D]
    have hpt : (fun z => 1 * (η0 * U / h z) + h z / 2 * (gp_tilde z).1) =
        fun z => (η0 * U) * (h z)⁻¹ + (1 / 2) * (h z * (gp_tilde z).1) := by
      ext z; ring
    rw [hpt, integral_add (hhinv_int.const_mul _) (hhgx_int.const_mul _),
      integral_const_mul, integral_const_mul, hweak]
    field_simp [hη.ne', hU.ne']; ring
  have hF_nn : 0 ≤ F := by
    rw [hF_eq]
    have h1 : 0 ≤ ∫ z in Ω, (h z)⁻¹ :=
      integral_nonneg fun z => inv_nonneg.mpr (lt_of_lt_of_le hh (shroudedDiskH_bounds hh hr z).1).le
    have h2 : 0 ≤ ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_tilde z) :=
      integral_nonneg fun z => mul_nonneg
        (pow_nonneg (lt_of_lt_of_le hh (shroudedDiskH_bounds hh hr z).1).le 3)
        (by dsimp [sqNorm2]; positivity)
    positivity
  have hF_le : F ≤ 10 * Real.pi * (η0 * U * R ^ 2 / hMin) / r := by
    rw [hF_eq]
    have h1 : (1 / (12 * η0 * U)) * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_tilde z)) ≤
        3 * η0 * U * (∫ z in Ω, (h z)⁻¹) := by
      calc (1 / (12 * η0 * U)) * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_tilde z))
          ≤ (1 / (12 * η0 * U)) * (36 * η0 ^ 2 * U ^ 2 * (∫ z in Ω, (h z)⁻¹)) :=
            mul_le_mul_of_nonneg_left henergy_le_couette (by positivity)
        _ = 3 * η0 * U * (∫ z in Ω, (h z)⁻¹) := by field_simp [hη.ne', hU.ne']; ring
    calc η0 * U * (∫ z in Ω, (h z)⁻¹) +
          (1 / (12 * η0 * U)) * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_tilde z))
        ≤ 4 * η0 * U * (∫ z in Ω, (h z)⁻¹) := by linarith
      _ ≤ 4 * η0 * U * ((5 / 2) * Real.pi * R ^ 2 / (hMin * r)) :=
          mul_le_mul_of_nonneg_left hhinv_le (by positivity)
      _ = 10 * Real.pi * (η0 * U * R ^ 2 / hMin) / r := by field_simp [hr_pos.ne', hh.ne']; ring
  have hsub_Ba : openDisk2D a ⊆ Ω := by
    dsimp only [Ω]
    rw [← openDisk2D_union_annulus2D_of_nonneg ha_pos.le ha_le_R]
    exact Set.subset_union_left
  have hsub_A : annulus2D a R ⊆ Ω := by
    dsimp only [Ω]
    rw [← openDisk2D_union_annulus2D_of_nonneg ha_pos.le ha_le_R]
    exact Set.subset_union_right
  have hh3_nn : 0 ≤ᵐ[volume.restrict Ω] fun z => (h z) ^ 3 * sqNorm2 (gp_tilde z) :=
    Eventually.of_forall fun z => mul_nonneg
      (pow_nonneg (lt_of_lt_of_le hh (shroudedDiskH_bounds hh hr z).1).le 3)
      (by dsimp [sqNorm2]; positivity)
  have hgrad_Ba : (∫ z in openDisk2D a, sqNorm2 (gp_tilde z)) ≤
      90 * Real.pi * (η0 ^ 2 * U ^ 2 * R ^ 2 / hMin ^ 4) / r ^ 4 := by
    have heq_Ba : (r * hMin) ^ 3 * (∫ z in openDisk2D a, sqNorm2 (gp_tilde z)) =
        ∫ z in openDisk2D a, (h z) ^ 3 * sqNorm2 (gp_tilde z) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_openDisk2D a) fun z hz => ?_
      dsimp [h, shroudedDiskH, a, openDisk2D] at hz ⊢
      rw [ite_eq_left hz]
    have hle_Ba : (r * hMin) ^ 3 * (∫ z in openDisk2D a, sqNorm2 (gp_tilde z)) ≤
        90 * Real.pi * (η0 ^ 2 * U ^ 2 * R ^ 2 / hMin) / r := by
      rw [heq_Ba]
      exact (setIntegral_mono_set hh3_int hh3_nn (Eventually.of_forall hsub_Ba)).trans henergy_bd
    have hrh3_pos : 0 < (r * hMin) ^ 3 := by positivity
    rw [← le_div_iff₀' hrh3_pos] at hle_Ba
    refine hle_Ba.trans_eq ?_
    field_simp [hr_pos.ne', hh.ne']
  have hgrad_A : (∫ z in annulus2D a R, sqNorm2 (gp_tilde z)) ≤
      90 * Real.pi * (η0 ^ 2 * U ^ 2 * R ^ 2 / hMin ^ 4) / r := by
    have hle1 : hMin ^ 3 * (∫ z in annulus2D a R, sqNorm2 (gp_tilde z)) ≤
        ∫ z in annulus2D a R, (h z) ^ 3 * sqNorm2 (gp_tilde z) := by
      rw [← integral_const_mul]
      exact setIntegral_mono ((hsq_int.mono_set hsub_A).const_mul _)
        (hh3_int.mono_set hsub_A) fun z =>
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hh.le (shroudedDiskH_bounds hh hr z).1 3)
          (by dsimp [sqNorm2]; positivity)
    have hle2 : hMin ^ 3 * (∫ z in annulus2D a R, sqNorm2 (gp_tilde z)) ≤
        90 * Real.pi * (η0 ^ 2 * U ^ 2 * R ^ 2 / hMin) / r :=
      (hle1.trans (setIntegral_mono_set hh3_int hh3_nn (Eventually.of_forall hsub_A))).trans henergy_bd
    have hh3_pos : 0 < hMin ^ 3 := pow_pos hh 3
    rw [← le_div_iff₀' hh3_pos] at hle2
    refine hle2.trans_eq ?_
    field_simp [hr_pos.ne', hh.ne']
  exact ⟨hF_nn, hF_le, hgrad_Ba, hgrad_A⟩

/-! ### Block 3.6.D1: Smooth Chain Rule, 1D Wirtinger, and Sharp Disk Trace–Poincaré -/

private theorem fderiv_e2_basis {ψ : E2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z : E2) :
    (grad2 ψ z).1 = fderiv ℝ ψ z (1, 0) ∧ (grad2 ψ z).2 = fderiv ℝ ψ z (0, 1) := by
  have hdiff : Differentiable ℝ ψ := (contDiff_infty_iff_fderiv.mp hψ).1
  have hz : HasFDerivAt ψ (fderiv ℝ ψ z) z := (hdiff z).hasFDerivAt
  have hx : HasDerivAt (fun x : ℝ => (x, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
  have hy : HasDerivAt (fun y : ℝ => (z.1, y)) ((0 : ℝ), (1 : ℝ)) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
  exact ⟨(hz.comp_hasDerivAt z.1 hx).deriv, (hz.comp_hasDerivAt z.2 hy).deriv⟩

private theorem continuous_grad2_fst {ψ : E2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (fun z => (grad2 ψ z).1) := by
  have hEq : (fun z => (grad2 ψ z).1) = fun z => fderiv ℝ ψ z (1, 0) := by
    ext z; exact (fderiv_e2_basis hψ z).1
  rw [hEq]
  exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem continuous_grad2_snd {ψ : E2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (fun z => (grad2 ψ z).2) := by
  have hEq : (fun z => (grad2 ψ z).2) = fun z => fderiv ℝ ψ z (0, 1) := by
    ext z; exact (fderiv_e2_basis hψ z).2
  rw [hEq]
  exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem hasDerivAt_comp_e2 {ψ : E2 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {γ₁ γ₂ : ℝ → ℝ} {v₁ v₂ t : ℝ}
    (h₁ : HasDerivAt γ₁ v₁ t) (h₂ : HasDerivAt γ₂ v₂ t) :
    HasDerivAt (fun s => ψ (γ₁ s, γ₂ s))
      (v₁ * (grad2 ψ (γ₁ t, γ₂ t)).1 + v₂ * (grad2 ψ (γ₁ t, γ₂ t)).2) t := by
  let z : E2 := (γ₁ t, γ₂ t)
  have hdiff : Differentiable ℝ ψ := (contDiff_infty_iff_fderiv.mp hψ).1
  have hz : HasFDerivAt ψ (fderiv ℝ ψ z) z := (hdiff z).hasFDerivAt
  have hc : HasDerivAt (fun s => ψ (γ₁ s, γ₂ s)) (fderiv ℝ ψ z (v₁, v₂)) t :=
    hz.comp_hasDerivAt t (h₁.prodMk h₂)
  have hv : ((v₁, v₂) : E2) = v₁ • ((1 : ℝ), (0 : ℝ)) + v₂ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← (fderiv_e2_basis hψ z).1, ← (fderiv_e2_basis hψ z).2] at hc
  exact hc

private theorem wirtinger_neg_pi_pi {w w' : ℝ → ℝ}
    (hw_cont : Continuous w) (hw'_cont : Continuous w')
    (hderiv : ∀ θ : ℝ, HasDerivAt w (w' θ) θ)
    (hper : w Real.pi = w (-Real.pi))
    (hmean : ∫ θ in (-Real.pi)..Real.pi, w θ = 0) :
    ∫ θ in (-Real.pi)..Real.pi, (w θ) ^ 2 ≤ ∫ θ in (-Real.pi)..Real.pi, (w' θ) ^ 2 := by
  have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  let f : ℝ → ℂ := fun θ => (w θ : ℂ)
  let f' : ℝ → ℂ := fun θ => (w' θ : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp hw_cont
  have hf'_cont : Continuous f' := Complex.continuous_ofReal.comp hw'_cont
  have hf_L2 : MemLp f 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mpr
      (hf_cont.norm.pow 2).integrableOn_Ioc
  have hf'_L2 : MemLp f' 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    (memLp_two_iff_integrable_sq_norm hf'_cont.aestronglyMeasurable).mpr
      (hf'_cont.norm.pow 2).integrableOn_Ioc
  have hsum_f := AddCircle.hasSum_sq_fourierCoeffOn hab hf_L2
  have hsum_f' := AddCircle.hasSum_sq_fourierCoeffOn hab hf'_L2
  have hterm_le : ∀ n : ℤ, ‖AddCircle.fourierCoeffOn hab f n‖ ^ 2 ≤ ‖AddCircle.fourierCoeffOn hab f' n‖ ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have hc0 : AddCircle.fourierCoeffOn hab f 0 = 0 := by
        rw [AddCircle.fourierCoeffOn_eq_integral]
        simp [f, intervalIntegral.integral_ofReal, hmean]
      rw [hc0]; simp
    · have hfd := AddCircle.fourierCoeffOn_of_hasDerivAt hab hn
        (fun θ _ => (hderiv θ).ofReal_comp) (hf'_cont.intervalIntegrable _ _)
      have hsub0 : f Real.pi - f (-Real.pi) = 0 := by
        dsimp [f]; rw [hper, sub_self]
      change AddCircle.fourierCoeffOn hab f n = _ at hfd
      rw [hsub0, mul_zero, zero_sub] at hfd
      have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by norm_num [Real.pi_pos.ne']
      have hn_c : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hsimpl : AddCircle.fourierCoeffOn hab f n =
          (Complex.I * (n : ℂ))⁻¹ * AddCircle.fourierCoeffOn hab f' n := by
        rw [hfd]
        have hlen : (Real.pi : ℂ) - ((-Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; ring
        rw [hlen]
        change 1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
            -(2 * (Real.pi : ℂ) * AddCircle.fourierCoeffOn hab f' n) =
          (Complex.I * (n : ℂ))⁻¹ * AddCircle.fourierCoeffOn hab f' n
        field_simp [hpi_ne, Complex.I_ne_zero, hn_c]
      rw [hsimpl, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul]
      have hcn : ‖(n : ℂ)‖ = |(n : ℝ)| := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      rw [hcn]
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
        exact_mod_cast this
      have hinv_le : (|(n : ℝ)|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
      have hle_norm : (|(n : ℝ)|)⁻¹ * ‖AddCircle.fourierCoeffOn hab f' n‖ ≤ 1 * ‖AddCircle.fourierCoeffOn hab f' n‖ :=
        mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
      rw [one_mul] at hle_norm
      have hnn : 0 ≤ (|(n : ℝ)|)⁻¹ * ‖AddCircle.fourierCoeffOn hab f' n‖ := by positivity
      nlinarith
  have hle_sum := hasSum_le hterm_le hsum_f hsum_f'
  have hnorm_f : (fun θ => ‖f θ‖ ^ 2) = fun θ => (w θ) ^ 2 := by
    ext θ; simp [f, Complex.norm_real, sq_abs]
  have hnorm_f' : (fun θ => ‖f' θ‖ ^ 2) = fun θ => (w' θ) ^ 2 := by
    ext θ; simp [f', Complex.norm_real, sq_abs]
  simp only [hnorm_f, hnorm_f', smul_eq_mul] at hle_sum
  have h2pi_pos : 0 < (Real.pi - -Real.pi)⁻¹ := by
    have : 0 < Real.pi - -Real.pi := by linarith [Real.pi_pos]
    positivity
  exact le_of_mul_le_mul_left hle_sum h2pi_pos

private theorem trace_poincare_disk {a : ℝ} (ha : 0 < a) {ψ : E2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    let ψ_bar := (1 / (Real.pi * a ^ 2)) * ∫ z in openDisk2D a, ψ z
    ∫ θ in (-Real.pi)..Real.pi, (ψ (a * Real.cos θ, a * Real.sin θ) - ψ_bar) ^ 2 ≤
      ∫ z in openDisk2D a, sqNorm2 (grad2 ψ z) := by
  intro ψ_bar
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hab : -Real.pi ≤ Real.pi := by linarith
  let Ψ : ℝ → ℝ → ℝ := fun s θ => ψ (s * Real.cos θ, s * Real.sin θ)
  let gr : ℝ → ℝ → ℝ := fun s θ =>
    Real.cos θ * (grad2 ψ (s * Real.cos θ, s * Real.sin θ)).1 +
      Real.sin θ * (grad2 ψ (s * Real.cos θ, s * Real.sin θ)).2
  let gθ : ℝ → ℝ → ℝ := fun s θ =>
    -Real.sin θ * (grad2 ψ (s * Real.cos θ, s * Real.sin θ)).1 +
      Real.cos θ * (grad2 ψ (s * Real.cos θ, s * Real.sin θ)).2
  have hΨ_cont : Continuous Ψ.uncurry := by
    dsimp [Function.uncurry, Ψ]
    exact hψ.continuous.comp ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
      (continuous_fst.mul (Real.continuous_sin.comp continuous_snd)))
  have hgr_cont : Continuous gr.uncurry := by
    dsimp [Function.uncurry, gr]
    have hmap : Continuous (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
      (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
        (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
    exact ((Real.continuous_cos.comp continuous_snd).mul ((continuous_grad2_fst hψ).comp hmap)).add
      ((Real.continuous_sin.comp continuous_snd).mul ((continuous_grad2_snd hψ).comp hmap))
  have hgθ_cont : Continuous gθ.uncurry := by
    dsimp [Function.uncurry, gθ]
    have hmap : Continuous (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
      (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
        (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
    exact ((Real.continuous_sin.comp continuous_snd).neg.mul ((continuous_grad2_fst hψ).comp hmap)).add
      ((Real.continuous_cos.comp continuous_snd).mul ((continuous_grad2_snd hψ).comp hmap))
  have hΨ_ds : ∀ s θ : ℝ, HasDerivAt (fun t => Ψ t θ) (gr s θ) s := by
    intro s θ
    exact hasDerivAt_comp_e2 hψ
      (((hasDerivAt_id' s).mul_const (Real.cos θ)).congr_deriv (one_mul _))
      (((hasDerivAt_id' s).mul_const (Real.sin θ)).congr_deriv (one_mul _))
  have hΨ_dθ : ∀ s θ : ℝ, HasDerivAt (fun α => Ψ s α) (s * gθ s θ) θ := by
    intro s θ
    have hc1 : HasDerivAt (fun α => s * Real.cos α) (s * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul s
    have hc2 : HasDerivAt (fun α => s * Real.sin α) (s * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul s
    convert hasDerivAt_comp_e2 hψ hc1 hc2 using 1
    dsimp [gθ]; ring
  let ψ0 : ℝ → ℝ := fun s => (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Ψ s θ
  let gr_bar : ℝ → ℝ := fun s => (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, gr s θ
  have hψ0_cont : Continuous ψ0 :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hΨ_cont _ _)
  have hgr_bar_cont : Continuous gr_bar :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgr_cont _ _)
  have hψ0_ftc : ∀ s : ℝ, ψ0 s = ψ0 0 + ∫ t in (0 : ℝ)..s, gr_bar t := by
    intro s
    dsimp [ψ0, gr_bar]
    rw [intervalIntegral.integral_const_mul]
    have hswap : ∫ t in (0 : ℝ)..s, ∫ θ in (-Real.pi)..Real.pi, gr t θ =
        ∫ θ in (-Real.pi)..Real.pi, ∫ t in (0 : ℝ)..s, gr t θ := by
      refine intervalIntegral_intervalIntegral_swap ?_
      exact (hgr_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    rw [hswap]
    have hinner : ∀ θ : ℝ, ∫ t in (0 : ℝ)..s, gr t θ = Ψ s θ - Ψ 0 θ := by
      intro θ
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hΨ_ds t θ)
        ((hgr_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 s)
    simp_rw [hinner]
    have hΨs : Continuous (fun θ => Ψ s θ) := hΨ_cont.comp (continuous_const.prodMk continuous_id)
    have hΨ0 : Continuous (fun θ => Ψ 0 θ) := hΨ_cont.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_sub (hΨs.intervalIntegrable _ _) (hΨ0.intervalIntegrable _ _)]
    ring
  have hψ0_deriv : ∀ s : ℝ, HasDerivAt ψ0 (gr_bar s) s := by
    intro s
    have hEq : ψ0 = fun u => ψ0 0 + ∫ t in (0 : ℝ)..u, gr_bar t := funext hψ0_ftc
    rw [hEq]
    exact (intervalIntegral.integral_hasDerivAt_right (hgr_bar_cont.intervalIntegrable 0 s)
      hgr_bar_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hgr_bar_cont.continuousAt).const_add (ψ0 0)
  have hdisk_iter : ∀ {F : E2 → ℝ} (hF : Continuous F),
      ∫ z in openDisk2D a, F z =
        ∫ s in (0 : ℝ)..a, ∫ θ in (-Real.pi)..Real.pi,
          s * F (s * Real.cos θ, s * Real.sin θ) := by
    intro F hF
    rw [integral_openDisk2D_polar ha]
    have hint : IntegrableOn
        (fun p : ℝ × ℝ => p.1 * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
        (Set.Ioo 0 a ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
      have hc : Continuous (fun p : ℝ × ℝ => p.1 * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
        continuous_fst.mul (hF.comp
          ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
            (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))))
      exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ hint, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ha.le]
    refine intervalIntegral_congr_Ioo ha.le fun s _ => ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hψ_bar_eq : ψ_bar = (2 / a ^ 2) * ∫ s in (0 : ℝ)..a, s * ψ0 s := by
    dsimp [ψ_bar, ψ0, Ψ]
    rw [hdisk_iter hψ.continuous]
    have hpull : ∀ s : ℝ, ∫ θ in (-Real.pi)..Real.pi, s * ψ (s * Real.cos θ, s * Real.sin θ) =
        s * ∫ θ in (-Real.pi)..Real.pi, ψ (s * Real.cos θ, s * Real.sin θ) :=
      fun s => intervalIntegral.integral_const_mul _ _
    simp_rw [hpull]
    have hpull2 : (fun s => s * ((1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi, ψ (s * Real.cos θ, s * Real.sin θ))) =
        fun s => (1 / (2 * Real.pi)) *
          (s * ∫ θ in (-Real.pi)..Real.pi, ψ (s * Real.cos θ, s * Real.sin θ)) := by
      ext s; ring
    rw [hpull2, intervalIntegral.integral_const_mul]
    field_simp [hpi_pos.ne', ha.ne']
  have hmode0 : 2 * Real.pi * (ψ0 a - ψ_bar) ^ 2 ≤
      2 * Real.pi * ∫ s in (0 : ℝ)..a, s * (gr_bar s) ^ 2 := by
    have hibp : a ^ 2 * (ψ0 a - ψ_bar) = ∫ s in (0 : ℝ)..a, s ^ 2 * gr_bar s := by
      have hftc0 : ∫ s in (0 : ℝ)..a, (2 * s * (ψ0 s - ψ0 a) + s ^ 2 * gr_bar s) = 0 := by
        have hd : ∀ s ∈ Set.uIcc 0 a,
            HasDerivAt (fun t => t ^ 2 * (ψ0 t - ψ0 a))
              (2 * s * (ψ0 s - ψ0 a) + s ^ 2 * gr_bar s) s := by
          intro s _
          have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s ^ (2 - 1) * 1) s := (hasDerivAt_id' s).pow 2
          have h2 : HasDerivAt (fun t => ψ0 t - ψ0 a) (gr_bar s - 0) s :=
            (hψ0_deriv s).sub (hasDerivAt_const s (ψ0 a))
          convert h1.mul h2 using 1; ring
        have hcont_i : Continuous (fun s => 2 * s * (ψ0 s - ψ0 a) + s ^ 2 * gr_bar s) :=
          ((continuous_const.mul continuous_id).mul (hψ0_cont.sub continuous_const)).add
            ((continuous_id.pow 2).mul hgr_bar_cont)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_i.intervalIntegrable 0 a)]
        ring
      have hi1 : IntervalIntegrable (fun s => 2 * s * (ψ0 s - ψ0 a)) volume 0 a :=
        (((continuous_const.mul continuous_id).mul (hψ0_cont.sub continuous_const))).intervalIntegrable 0 a
      have hi2 : IntervalIntegrable (fun s => s ^ 2 * gr_bar s) volume 0 a :=
        ((continuous_id.pow 2).mul hgr_bar_cont).intervalIntegrable 0 a
      rw [intervalIntegral.integral_add hi1 hi2] at hftc0
      have hsplit : ∫ s in (0 : ℝ)..a, 2 * s * (ψ0 s - ψ0 a) =
          2 * (∫ s in (0 : ℝ)..a, s * ψ0 s) - (2 * ψ0 a) * (∫ s in (0 : ℝ)..a, s) := by
        have hpt : (fun s => 2 * s * (ψ0 s - ψ0 a)) =
            fun s => 2 * (s * ψ0 s) - (2 * ψ0 a) * s := by ext s; ring
        have hi_a : IntervalIntegrable (fun s => 2 * (s * ψ0 s)) volume 0 a :=
          (continuous_const.mul (continuous_id.mul hψ0_cont)).intervalIntegrable 0 a
        have hi_b : IntervalIntegrable (fun s => (2 * ψ0 a) * s) volume 0 a :=
          (continuous_const.mul continuous_id).intervalIntegrable 0 a
        rw [hpt, intervalIntegral.integral_sub hi_a hi_b,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hid_int : ∫ s in (0 : ℝ)..a, s = a ^ 2 / 2 := by
        rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo, integral_Ioo_id ha.le]
        ring
      rw [hsplit, hid_int] at hftc0
      rw [hψ_bar_eq]
      have : a ^ 2 * (2 / a ^ 2 * ∫ s in (0 : ℝ)..a, s * ψ0 s) =
          2 * ∫ s in (0 : ℝ)..a, s * ψ0 s := by field_simp [ha.ne']
      linarith
    have hcs0 : (∫ s in (0 : ℝ)..a, s ^ 2 * gr_bar s) ^ 2 ≤
        (∫ s in (0 : ℝ)..a, s ^ 3) * (∫ s in (0 : ℝ)..a, s * (gr_bar s) ^ 2) := by
      have hi_s3 : IntervalIntegrable (fun s : ℝ => s ^ 3) volume 0 a :=
        (continuous_id.pow 3).intervalIntegrable 0 a
      have hi_sg : IntervalIntegrable (fun s => s ^ 2 * gr_bar s) volume 0 a :=
        ((continuous_id.pow 2).mul hgr_bar_cont).intervalIntegrable 0 a
      have hi_g2 : IntervalIntegrable (fun s => s * (gr_bar s) ^ 2) volume 0 a :=
        (continuous_id.mul (hgr_bar_cont.pow 2)).intervalIntegrable 0 a
      have hs3_nn : 0 ≤ ∫ s in (0 : ℝ)..a, s ^ 3 := by
        simpa using intervalIntegral_mono_Icc ha.le (continuous_const.intervalIntegrable 0 a) hi_s3
          (fun s hs => pow_nonneg hs.1 3)
      have hg2_nn : 0 ≤ ∫ s in (0 : ℝ)..a, s * (gr_bar s) ^ 2 := by
        simpa using intervalIntegral_mono_Icc ha.le (continuous_const.intervalIntegrable 0 a) hi_g2
          (fun s hs => mul_nonneg hs.1 (sq_nonneg _))
      refine quad_discrim_le hs3_nn hg2_nn (fun t => ?_)
      have hexp : (fun s => s * (s - t * gr_bar s) ^ 2) =
          fun s => (s ^ 3 - (2 * t) * (s ^ 2 * gr_bar s)) + t ^ 2 * (s * (gr_bar s) ^ 2) := by
        ext s; ring
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..a, s * (s - t * gr_bar s) ^ 2 := by
        have hi_q : IntervalIntegrable (fun s => s * (s - t * gr_bar s) ^ 2) volume 0 a :=
          (continuous_id.mul ((continuous_id.sub (continuous_const.mul hgr_bar_cont)).pow 2)).intervalIntegrable 0 a
        simpa using intervalIntegral_mono_Icc ha.le (continuous_const.intervalIntegrable 0 a) hi_q
          (fun s hs => mul_nonneg hs.1 (sq_nonneg _))
      rw [hexp, intervalIntegral.integral_add (hi_s3.sub (hi_sg.const_mul _)) (hi_g2.const_mul _),
        intervalIntegral.integral_sub hi_s3 (hi_sg.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
      exact hnn
    have hs3_val : ∫ s in (0 : ℝ)..a, s ^ 3 = a ^ 4 / 4 := by
      have hd : ∀ s ∈ Set.uIcc 0 a, HasDerivAt (fun t : ℝ => t ^ 4 / 4) (s ^ 3) s := by
        intro s _
        convert ((hasDerivAt_id' s).pow 4).div_const 4 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.pow 3).intervalIntegrable 0 a)]
      ring
    rw [← hibp, hs3_val] at hcs0
    have h1 : (ψ0 a - ψ_bar) ^ 2 ≤ (1 / 4) * ∫ s in (0 : ℝ)..a, s * (gr_bar s) ^ 2 := by
      have ha4_pos : 0 < a ^ 4 := pow_pos ha 4
      have : a ^ 4 * (ψ0 a - ψ_bar) ^ 2 ≤ a ^ 4 * ((1 / 4) * ∫ s in (0 : ℝ)..a, s * (gr_bar s) ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left this ha4_pos
    have hg2_nn : 0 ≤ ∫ s in (0 : ℝ)..a, s * (gr_bar s) ^ 2 := by
      have hi_g2 : IntervalIntegrable (fun s => s * (gr_bar s) ^ 2) volume 0 a :=
        (continuous_id.mul (hgr_bar_cont.pow 2)).intervalIntegrable 0 a
      simpa using intervalIntegral_mono_Icc ha.le (continuous_const.intervalIntegrable 0 a) hi_g2
        (fun s hs => mul_nonneg hs.1 (sq_nonneg _))
    nlinarith
  let w : ℝ → ℝ → ℝ := fun s θ => Ψ s θ - ψ0 s
  let ws : ℝ → ℝ → ℝ := fun s θ => gr s θ - gr_bar s
  have hw_cont : Continuous w.uncurry :=
    hΨ_cont.sub (hψ0_cont.comp continuous_fst)
  have hws_cont : Continuous ws.uncurry :=
    hgr_cont.sub (hgr_bar_cont.comp continuous_fst)
  have hw_zero_mean : ∀ s : ℝ, ∫ θ in (-Real.pi)..Real.pi, w s θ = 0 := by
    intro s
    dsimp [w]
    have hΨs : Continuous (fun θ => Ψ s θ) := hΨ_cont.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_sub (hΨs.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    dsimp [ψ0]
    field_simp [hpi_pos.ne']; ring
  have hw_wirt : ∀ s : ℝ,
      ∫ θ in (-Real.pi)..Real.pi, (w s θ) ^ 2 ≤
        s ^ 2 * ∫ θ in (-Real.pi)..Real.pi, (gθ s θ) ^ 2 := by
    intro s
    have h1 := wirtinger_neg_pi_pi (w := fun θ => w s θ) (w' := fun θ => s * gθ s θ)
      (hw_cont.comp (continuous_const.prodMk continuous_id))
      (continuous_const.mul (hgθ_cont.comp (continuous_const.prodMk continuous_id)))
      (fun θ => ((hΨ_dθ s θ).sub (hasDerivAt_const θ (ψ0 s))).congr_deriv (by ring))
      (by simp [w, Ψ, Real.cos_neg, Real.sin_neg, Real.sin_pi])
      (hw_zero_mean s)
    have h2 : (fun θ => (s * gθ s θ) ^ 2) = fun θ => s ^ 2 * (gθ s θ) ^ 2 := by ext θ; ring
    rwa [h2, intervalIntegral.integral_const_mul] at h1
  have hmodes_nz : ∫ θ in (-Real.pi)..Real.pi, (w a θ) ^ 2 ≤
      ∫ s in (0 : ℝ)..a, s * ((∫ θ in (-Real.pi)..Real.pi, (gθ s θ) ^ 2) +
        (∫ θ in (-Real.pi)..Real.pi, (ws s θ) ^ 2)) := by
    have hftc_w : ∫ θ in (-Real.pi)..Real.pi, (w a θ) ^ 2 =
        ∫ s in (0 : ℝ)..a, (2 * ∫ θ in (-Real.pi)..Real.pi, w s θ * ws s θ) := by
      have hw0 : ∀ θ : ℝ, w 0 θ = 0 := by
        intro θ
        dsimp [w, ψ0, Ψ]
        simp only [zero_mul, intervalIntegral.integral_const, smul_eq_mul]
        field_simp [hpi_pos.ne']; ring
      have h1d : ∀ θ : ℝ, (w a θ) ^ 2 = ∫ s in (0 : ℝ)..a, 2 * w s θ * ws s θ := by
        intro θ
        have hd : ∀ s ∈ Set.uIcc 0 a,
            HasDerivAt (fun t => (w t θ) ^ 2) (2 * w s θ * ws s θ) s := by
          intro s _
          convert (((hΨ_ds s θ).sub (hψ0_deriv s)).pow 2) using 1
          dsimp [w, ws]; ring
        have hc : Continuous (fun s => 2 * w s θ * ws s θ) :=
          (continuous_const.mul (hw_cont.comp (continuous_id.prodMk continuous_const))).mul
            (hws_cont.comp (continuous_id.prodMk continuous_const))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 a),
          hw0 θ]
        ring
      simp_rw [h1d]
      have hswap : ∫ θ in (-Real.pi)..Real.pi, ∫ s in (0 : ℝ)..a, 2 * w s θ * ws s θ =
          ∫ s in (0 : ℝ)..a, ∫ θ in (-Real.pi)..Real.pi, 2 * w s θ * ws s θ := by
        refine intervalIntegral_intervalIntegral_swap ?_
        have hc : Continuous (fun p : ℝ × ℝ => 2 * w p.2 p.1 * ws p.2 p.1) :=
          (continuous_const.mul (hw_cont.comp (continuous_snd.prodMk continuous_fst))).mul
            (hws_cont.comp (continuous_snd.prodMk continuous_fst))
        exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
      rw [hswap]
      refine intervalIntegral_congr_Ioo ha.le fun s _ => ?_
      have : (fun θ => 2 * w s θ * ws s θ) = fun θ => 2 * (w s θ * ws s θ) := by ext θ; ring
      rw [this, intervalIntegral.integral_const_mul]
    rw [hftc_w]
    have hi_lhs : IntervalIntegrable
        (fun s => 2 * ∫ θ in (-Real.pi)..Real.pi, w s θ * ws s θ) volume 0 a := by
      have hc : Continuous (fun s => 2 * ∫ θ in (-Real.pi)..Real.pi, w s θ * ws s θ) :=
        continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hw_cont.mul hws_cont) _ _)
      exact hc.intervalIntegrable 0 a
    have hi_rhs : IntervalIntegrable
        (fun s => s * ((∫ θ in (-Real.pi)..Real.pi, (gθ s θ) ^ 2) +
          (∫ θ in (-Real.pi)..Real.pi, (ws s θ) ^ 2))) volume 0 a := by
      have hc1 : Continuous (fun s => ∫ θ in (-Real.pi)..Real.pi, (gθ s θ) ^ 2) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hgθ_cont.pow 2) _ _
      have hc2 : Continuous (fun s => ∫ θ in (-Real.pi)..Real.pi, (ws s θ) ^ 2) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hws_cont.pow 2) _ _
      exact (continuous_id.mul (hc1.add hc2)).intervalIntegrable 0 a
    refine intervalIntegral_mono_Icc ha.le hi_lhs hi_rhs fun s hs => ?_
    let As := ∫ θ in (-Real.pi)..Real.pi, (gθ s θ) ^ 2
    let Bs := ∫ θ in (-Real.pi)..Real.pi, (ws s θ) ^ 2
    let Ws := ∫ θ in (-Real.pi)..Real.pi, (w s θ) ^ 2
    let Is := ∫ θ in (-Real.pi)..Real.pi, w s θ * ws s θ
    change 2 * Is ≤ s * (As + Bs)
    have hAs_nn : 0 ≤ As := by
      have hc : Continuous (fun θ => (gθ s θ) ^ 2) :=
        (hgθ_cont.comp (continuous_const.prodMk continuous_id)).pow 2
      simpa using intervalIntegral_mono_Icc hab (continuous_const.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _) (fun _ _ => sq_nonneg _)
    have hBs_nn : 0 ≤ Bs := by
      have hc : Continuous (fun θ => (ws s θ) ^ 2) :=
        (hws_cont.comp (continuous_const.prodMk continuous_id)).pow 2
      simpa using intervalIntegral_mono_Icc hab (continuous_const.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _) (fun _ _ => sq_nonneg _)
    have hcs_s : Is ^ 2 ≤ Ws * Bs :=
      intervalIntegral_mul_sq_le hab
        (hw_cont.comp (continuous_const.prodMk continuous_id))
        (hws_cont.comp (continuous_const.prodMk continuous_id))
    have hWs_le : Ws ≤ s ^ 2 * As := hw_wirt s
    have hsq_bd : (2 * Is) ^ 2 ≤ (s * (As + Bs)) ^ 2 := by
      have h1 : Is ^ 2 ≤ s ^ 2 * As * Bs := by
        calc Is ^ 2 ≤ Ws * Bs := hcs_s
          _ ≤ (s ^ 2 * As) * Bs := mul_le_mul_of_nonneg_right hWs_le hBs_nn
          _ = s ^ 2 * As * Bs := by ring
      nlinarith [sq_nonneg (s * (As - Bs))]
    have hrhs_nn : 0 ≤ s * (As + Bs) := mul_nonneg hs.1 (add_nonneg hAs_nn hBs_nn)
    nlinarith
  have horth_a : ∫ θ in (-Real.pi)..Real.pi, (Ψ a θ - ψ_bar) ^ 2 =
      2 * Real.pi * (ψ0 a - ψ_bar) ^ 2 + ∫ θ in (-Real.pi)..Real.pi, (w a θ) ^ 2 := by
    have hexp : (fun θ => (Ψ a θ - ψ_bar) ^ 2) =
        fun θ => ((ψ0 a - ψ_bar) ^ 2 + 2 * (ψ0 a - ψ_bar) * w a θ) + (w a θ) ^ 2 := by
      ext θ; dsimp [w]; ring
    have hwc : Continuous (fun θ => w a θ) :=
      hw_cont.comp (continuous_const.prodMk continuous_id)
    have hlin_c : Continuous (fun θ => (ψ0 a - ψ_bar) ^ 2 + 2 * (ψ0 a - ψ_bar) * w a θ) :=
      continuous_const.add (continuous_const.mul hwc)
    have hmid_c : Continuous (fun θ => 2 * (ψ0 a - ψ_bar) * w a θ) :=
      continuous_const.mul hwc
    have hsq_c : Continuous (fun θ => (w a θ) ^ 2) := hwc.pow 2
    rw [hexp, intervalIntegral.integral_add (hlin_c.intervalIntegrable _ _) (hsq_c.intervalIntegrable _ _),
      intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hmid_c.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hw_zero_mean a, mul_zero, add_zero]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have horth_gr : ∀ s : ℝ, ∫ θ in (-Real.pi)..Real.pi, (gr s θ) ^ 2 =
      2 * Real.pi * (gr_bar s) ^ 2 + ∫ θ in (-Real.pi)..Real.pi, (ws s θ) ^ 2 := by
    intro s
    have hgrs : Continuous (fun θ => gr s θ) := hgr_cont.comp (continuous_const.prodMk continuous_id)
    have hws_mean : ∫ θ in (-Real.pi)..Real.pi, ws s θ = 0 := by
      dsimp [ws]
      rw [intervalIntegral.integral_sub (hgrs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)]
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      dsimp [gr_bar]; field_simp [hpi_pos.ne']; ring
    have hexp : (fun θ => (gr s θ) ^ 2) =
        fun θ => ((gr_bar s) ^ 2 + 2 * gr_bar s * ws s θ) + (ws s θ) ^ 2 := by
      ext θ; dsimp [ws]; ring
    have hwsc : Continuous (fun θ => ws s θ) :=
      hws_cont.comp (continuous_const.prodMk continuous_id)
    have hlin_c : Continuous (fun θ => (gr_bar s) ^ 2 + 2 * gr_bar s * ws s θ) :=
      continuous_const.add (continuous_const.mul hwsc)
    have hmid_c : Continuous (fun θ => 2 * gr_bar s * ws s θ) :=
      continuous_const.mul hwsc
    have hsq_c : Continuous (fun θ => (ws s θ) ^ 2) := hwsc.pow 2
    rw [hexp, intervalIntegral.integral_add (hlin_c.intervalIntegrable _ _) (hsq_c.intervalIntegrable _ _),
      intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hmid_c.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hws_mean, mul_zero, add_zero]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hgrad_polar : ∫ z in openDisk2D a, sqNorm2 (grad2 ψ z) =
      (2 * Real.pi * ∫ s in (0 : ℝ)..a, s * (gr_bar s) ^ 2) +
        ∫ s in (0 : ℝ)..a, s * ((∫ θ in (-Real.pi)..Real.pi, (gθ s θ) ^ 2) +
          (∫ θ in (-Real.pi)..Real.pi, (ws s θ) ^ 2)) := by
    have hsq_cont : Continuous (fun z => sqNorm2 (grad2 ψ z)) :=
      ((continuous_grad2_fst hψ).pow 2).add ((continuous_grad2_snd hψ).pow 2)
    rw [hdisk_iter hsq_cont]
    have hpyth : ∀ s θ : ℝ, sqNorm2 (grad2 ψ (s * Real.cos θ, s * Real.sin θ)) =
        (gr s θ) ^ 2 + (gθ s θ) ^ 2 := by
      intro s θ
      dsimp [sqNorm2, gr, gθ]
      calc ((grad2 ψ (s * Real.cos θ, s * Real.sin θ)).1 ^ 2 +
              (grad2 ψ (s * Real.cos θ, s * Real.sin θ)).2 ^ 2)
          = ((grad2 ψ (s * Real.cos θ, s * Real.sin θ)).1 ^ 2 +
              (grad2 ψ (s * Real.cos θ, s * Real.sin θ)).2 ^ 2) *
              (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = _ := by ring
    have hinner : ∀ s : ℝ,
        ∫ θ in (-Real.pi)..Real.pi, s * sqNorm2 (grad2 ψ (s * Real.cos θ, s * Real.sin θ)) =
          (2 * Real.pi) * (s * (gr_bar s) ^ 2) +
            s * ((∫ θ in (-Real.pi)..Real.pi, (gθ s θ) ^ 2) +
              (∫ θ in (-Real.pi)..Real.pi, (ws s θ) ^ 2)) := by
      intro s
      simp_rw [hpyth s]
      have hgr2 : Continuous (fun θ => (gr s θ) ^ 2) :=
        (hgr_cont.comp (continuous_const.prodMk continuous_id)).pow 2
      have hgθ2 : Continuous (fun θ => (gθ s θ) ^ 2) :=
        (hgθ_cont.comp (continuous_const.prodMk continuous_id)).pow 2
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hgr2.intervalIntegrable _ _) (hgθ2.intervalIntegrable _ _),
        horth_gr s]
      ring
    simp_rw [hinner]
    have hc1 : Continuous (fun s => (2 * Real.pi) * (s * (gr_bar s) ^ 2)) :=
      continuous_const.mul (continuous_id.mul (hgr_bar_cont.pow 2))
    have hc2 : Continuous (fun s => s * ((∫ θ in (-Real.pi)..Real.pi, (gθ s θ) ^ 2) +
        (∫ θ in (-Real.pi)..Real.pi, (ws s θ) ^ 2))) :=
      continuous_id.mul
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hgθ_cont.pow 2) _ _).add
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hws_cont.pow 2) _ _))
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 a) (hc2.intervalIntegrable 0 a),
      intervalIntegral.integral_const_mul]
  dsimp only [Ψ] at horth_a
  rw [horth_a, hgrad_polar]
  exact add_le_add hmode0 hmodes_nz

/-! ### Block 3.6.D2: Smooth Radial Test Family `radPhi` and Load Estimate -/

private noncomputable def radDenom (a : ℝ) (t : ℝ) : ℝ :=
  a ^ 2 / 2 + (t - a ^ 2 / 2) * Real.smoothTransition ((t - a ^ 2 / 2) / (a ^ 2 / 2))

private theorem contDiff_radDenom (a : ℝ) : ContDiff ℝ ∞ (radDenom a) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

private theorem radDenom_ge {a : ℝ} (ha : 0 < a) (t : ℝ) :
    a ^ 2 / 2 ≤ radDenom a t := by
  unfold radDenom
  have ha2 : 0 < a ^ 2 / 2 := by positivity
  rcases le_or_gt t (a ^ 2 / 2) with ht | ht
  · have hnp : (t - a ^ 2 / 2) / (a ^ 2 / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) ha2.le
    rw [Real.smoothTransition.zero_of_nonpos hnp, mul_zero, add_zero]
  · have hnn : 0 ≤ (t - a ^ 2 / 2) * Real.smoothTransition ((t - a ^ 2 / 2) / (a ^ 2 / 2)) :=
      mul_nonneg (sub_nonneg.mpr ht.le) (Real.smoothTransition.nonneg _)
    linarith

private theorem radDenom_eq_self {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : a ^ 2 ≤ t) :
    radDenom a t = t := by
  unfold radDenom
  have ha2 : 0 < a ^ 2 / 2 := by positivity
  have h1 : 1 ≤ (t - a ^ 2 / 2) / (a ^ 2 / 2) :=
    (one_le_div ha2).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le h1]
  ring

private noncomputable def radChi (a R ε : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a ^ 2) / ε) * Real.smoothTransition ((R ^ 2 - ε - t) / ε)

private theorem contDiff_radChi (a R ε : ℝ) : ContDiff ℝ ∞ (radChi a R ε) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

private theorem radChi_bounds (a R ε t : ℝ) :
    0 ≤ radChi a R ε t ∧ radChi a R ε t ≤ 1 := by
  unfold radChi
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  calc Real.smoothTransition ((t - a ^ 2) / ε) * Real.smoothTransition ((R ^ 2 - ε - t) / ε)
      ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem radChi_eq_zero_left {a R ε t : ℝ} (hε : 0 < ε) (ht : t ≤ a ^ 2) :
    radChi a R ε t = 0 := by
  unfold radChi
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hε.le),
    zero_mul]

private theorem radChi_eq_zero_right {a R ε t : ℝ} (hε : 0 < ε) (ht : R ^ 2 - ε ≤ t) :
    radChi a R ε t = 0 := by
  unfold radChi
  rw [Real.smoothTransition.zero_of_nonpos (x := (R ^ 2 - ε - t) / ε)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), mul_zero]

private theorem radChi_eq_one_mid {a R ε t : ℝ} (hε : 0 < ε)
    (ht1 : a ^ 2 + ε ≤ t) (ht2 : t ≤ R ^ 2 - 2 * ε) :
    radChi a R ε t = 1 := by
  unfold radChi
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith)), one_mul]

private noncomputable def radW (a R ε : ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * (radChi a R ε t / radDenom a t)

private theorem contDiff_radW {a : ℝ} (ha : 0 < a) (R ε : ℝ) :
    ContDiff ℝ ∞ (radW a R ε) := by
  unfold radW
  refine contDiff_const.mul ((contDiff_radChi a R ε).div (contDiff_radDenom a) fun t => ?_)
  have : 0 < a ^ 2 / 2 := by positivity
  exact (lt_of_lt_of_le this (radDenom_ge ha t)).ne'

private noncomputable def radF (a R ε : ℝ) (t : ℝ) : ℝ :=
  ∫ u in t..(R ^ 2), radW a R ε u

private theorem hasDerivAt_radF {a : ℝ} (ha : 0 < a) (R ε t : ℝ) :
    HasDerivAt (radF a R ε) (-radW a R ε t) t := by
  have hwc : Continuous (radW a R ε) := (contDiff_radW ha R ε).continuous
  exact intervalIntegral.integral_hasDerivAt_left (hwc.intervalIntegrable t (R ^ 2))
    hwc.aestronglyMeasurable.stronglyMeasurableAtFilter hwc.continuousAt

private theorem contDiff_radF {a : ℝ} (ha : 0 < a) (R ε : ℝ) :
    ContDiff ℝ ∞ (radF a R ε) := by
  rw [contDiff_infty_iff_deriv]
  have hd : ∀ t, HasDerivAt (radF a R ε) (-radW a R ε t) t := hasDerivAt_radF ha R ε
  refine ⟨fun t => (hd t).differentiableAt, ?_⟩
  have hEq : deriv (radF a R ε) = fun t => -radW a R ε t := funext fun t => (hd t).deriv
  rw [hEq]
  exact (contDiff_radW ha R ε).neg

private theorem radF_eq_zero_of_ge {a R ε t : ℝ} (hε : 0 < ε) (ht : R ^ 2 - ε ≤ t) :
    radF a R ε t = 0 := by
  unfold radF
  rcases le_or_gt t (R ^ 2) with htR | htR
  · rw [intervalIntegral_congr_Ioo htR (f₂ := fun _ => (0 : ℝ)) (fun u hu => by
      simp [radW, radChi_eq_zero_right hε (le_trans ht hu.1.le)])]
    exact intervalIntegral.integral_zero
  · rw [intervalIntegral.integral_symm, neg_eq_zero,
      intervalIntegral_congr_Ioo htR.le (f₂ := fun _ => (0 : ℝ)) (fun u hu => by
        have hle : R ^ 2 - ε ≤ u := by linarith [hε, hu.1]
        simp [radW, radChi_eq_zero_right hε hle])]
    exact intervalIntegral.integral_zero

private noncomputable def radPhi (a R ε : ℝ) (z : E2) : ℝ :=
  radF a R ε (sqNorm2 z)

private theorem isTestFun_radPhi {a R ε : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hε : 0 < ε) (_hεR : ε < R ^ 2) :
    IsTestFun (openDisk2D R) (radPhi a R ε) := by
  have hcd : ContDiff ℝ ∞ (radPhi a R ε) :=
    (contDiff_radF ha R ε).comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
  let K : Set E2 := {z : E2 | sqNorm2 z ≤ R ^ 2 - ε}
  have hK_closed : IsClosed K :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hK_sub_box : K ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
    intro z hz
    dsimp [K, sqNorm2] at hz
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub_box
  have hz_zero : ∀ z, z ∉ K → radPhi a R ε z = 0 := by
    intro z hz
    have hgt : R ^ 2 - ε < sqNorm2 z := not_le.mp hz
    exact radF_eq_zero_of_ge hε hgt.le
  have hcs : HasCompactSupport (radPhi a R ε) := HasCompactSupport.intro hK_compact hz_zero
  have htsub : tsupport (radPhi a R ε) ⊆ openDisk2D R := by
    calc tsupport (radPhi a R ε)
        = closure (Function.support (radPhi a R ε)) := rfl
      _ ⊆ closure K := closure_mono (Function.support_subset_iff'.mpr hz_zero)
      _ = K := hK_closed.closure_eq
      _ ⊆ openDisk2D R := fun z hz => by dsimp [K, openDisk2D] at hz ⊢; linarith
  exact ⟨hcd, hcs, htsub⟩

private theorem grad2_radPhi {a : ℝ} (ha : 0 < a) (R ε : ℝ) (z : E2) :
    grad2 (radPhi a R ε) z =
      (-2 * z.1 * radW a R ε (sqNorm2 z), -2 * z.2 * radW a R ε (sqNorm2 z)) := by
  dsimp [grad2, radPhi, sqNorm2]
  have hx1 : HasDerivAt (fun x : ℝ => x ^ 2 + z.2 ^ 2) (2 * z.1) z.1 := by
    convert ((hasDerivAt_id' z.1).pow 2).add (hasDerivAt_const z.1 (z.2 ^ 2)) using 1; ring
  have hy1 : HasDerivAt (fun y : ℝ => z.1 ^ 2 + y ^ 2) (2 * z.2) z.2 := by
    convert (hasDerivAt_const z.2 (z.1 ^ 2)).add ((hasDerivAt_id' z.2).pow 2) using 1; ring
  have hx := ((hasDerivAt_radF ha R ε (z.1 ^ 2 + z.2 ^ 2)).comp z.1 hx1).deriv
  have hy := ((hasDerivAt_radF ha R ε (z.1 ^ 2 + z.2 ^ 2)).comp z.2 hy1).deriv
  change (deriv (radF a R ε ∘ fun x : ℝ => x ^ 2 + z.2 ^ 2) z.1,
      deriv (radF a R ε ∘ fun y : ℝ => z.1 ^ 2 + y ^ 2) z.2) = _
  rw [hx, hy]
  ext <;> dsimp <;> ring

private noncomputable def radG (a : ℝ) (z : E2) : E2 :=
  if a ^ 2 ≤ sqNorm2 z then (-z.1 / sqNorm2 z, -z.2 / sqNorm2 z) else (0, 0)

private theorem measurable_radG_fst (a : ℝ) : Measurable (fun z => (radG a z).1) := by
  have hEq : (fun z => (radG a z).1) =
      fun z => if a ^ 2 ≤ sqNorm2 z then -z.1 / sqNorm2 z else 0 := by
    ext z; unfold radG; split_ifs <;> rfl
  rw [hEq]
  exact Measurable.ite
    (isClosed_le continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurableSet
    (measurable_fst.neg.div ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)))
    measurable_const

private theorem measurable_radG_snd (a : ℝ) : Measurable (fun z => (radG a z).2) := by
  have hEq : (fun z => (radG a z).2) =
      fun z => if a ^ 2 ≤ sqNorm2 z then -z.2 / sqNorm2 z else 0 := by
    ext z; unfold radG; split_ifs <;> rfl
  rw [hEq]
  exact Measurable.ite
    (isClosed_le continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurableSet
    (measurable_snd.neg.div ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)))
    measurable_const

private theorem sqNorm2_radG_le {a : ℝ} (ha : 0 < a) (z : E2) :
    sqNorm2 (radG a z) ≤ 1 / a ^ 2 := by
  unfold radG
  split_ifs with hza
  · have hpos : 0 < sqNorm2 z := lt_of_lt_of_le (pow_pos ha 2) hza
    have heq : sqNorm2 (-z.1 / sqNorm2 z, -z.2 / sqNorm2 z) = 1 / sqNorm2 z := by
      dsimp [sqNorm2]
      field_simp [hpos.ne']
    rw [heq]
    exact one_div_le_one_div_of_le (pow_pos ha 2) hza
  · simp [sqNorm2]; positivity

private theorem testFun_openDisk2D_eq_zero_of_ge {R : ℝ} {ψ : E2 → ℝ}
    (hψ : IsTestFun (openDisk2D R) ψ) {z : E2} (hz : R ^ 2 ≤ sqNorm2 z) :
    ψ z = 0 := by
  by_contra hne
  have hmem : z ∈ openDisk2D R := hψ.2.2 (subset_closure hne)
  dsimp [openDisk2D] at hmem
  linarith

private theorem shrouded_annulus_ibp_bound
    {R r : ℝ} (hR : 0 < R) (hr : 4 ≤ r)
    {ψ : E2 → ℝ} (hψ : IsTestFun (openDisk2D R) ψ) :
    let a := (1 - 1 / r) * R
    (∫ z in annulus2D a R, ψ z) ^ 2 ≤
      ((2 / 3) * Real.pi * R ^ 4 / r ^ 3) *
        (∫ z in annulus2D a R, sqNorm2 (grad2 ψ z)) := by
  intro a
  have hr_pos : 0 < r := by linarith
  have ha_pos : 0 < a := by
    dsimp [a]
    have : 0 < 1 - 1 / r := by rw [sub_pos, div_lt_one hr_pos]; linarith
    exact mul_pos this hR
  have ha_lt_R : a < R := by
    dsimp [a]
    have : 1 - 1 / r < 1 := by linarith [div_pos zero_lt_one hr_pos]
    nlinarith
  let T : Set (ℝ × ℝ) := Set.Ico a R ×ˢ Set.Ioo (-Real.pi) Real.pi
  let gr_n : ℝ → ℝ → ℝ := fun ρ θ =>
    Real.cos θ * (grad2 ψ (ρ * Real.cos θ, ρ * Real.sin θ)).1 +
      Real.sin θ * (grad2 ψ (ρ * Real.cos θ, ρ * Real.sin θ)).2
  have hgr_c : Continuous gr_n.uncurry := by
    dsimp [Function.uncurry, gr_n]
    have hmap : Continuous (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
      (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
        (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
    exact ((Real.continuous_cos.comp continuous_snd).mul
        ((continuous_grad2_fst hψ.1).comp hmap)).add
      ((Real.continuous_sin.comp continuous_snd).mul
        ((continuous_grad2_snd hψ.1).comp hmap))
  have hab_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hAnn_ibp : ∫ z in annulus2D a R, ψ z =
      ∫ p in T, -(((p.1 ^ 2 - a ^ 2) / 2) * gr_n p.1 p.2) := by
    rw [integral_annulus2D_polar ha_pos ha_lt_R.le]
    have hc1 : Continuous (fun p : ℝ × ℝ => p.1 * ψ (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
      continuous_fst.mul (hψ.1.continuous.comp
        ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
          (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))))
    have hc2 : Continuous (fun p : ℝ × ℝ => -(((p.1 ^ 2 - a ^ 2) / 2) * gr_n p.1 p.2)) :=
      ((((continuous_fst.pow 2).sub continuous_const).div_const 2).mul hgr_c).neg
    have hi1 : IntegrableOn (fun p : ℝ × ℝ => p.1 * ψ (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) T :=
      (hc1.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ico_subset_Icc_self Set.Ioo_subset_Icc_self)
    have hi2 : IntegrableOn (fun p : ℝ × ℝ => -(((p.1 ^ 2 - a ^ 2) / 2) * gr_n p.1 p.2)) T :=
      (hc2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ico_subset_Icc_self Set.Ioo_subset_Icc_self)
    rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ hi1, setIntegral_prod _ hi2,
      integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha_lt_R.le,
      ← intervalIntegral.integral_of_le ha_lt_R.le]
    have hrw1 : ∀ ρ ∈ Set.Ioo a R,
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ * ψ (ρ * Real.cos θ, ρ * Real.sin θ) =
          ∫ θ in (-Real.pi)..Real.pi, ρ * ψ (ρ * Real.cos θ, ρ * Real.sin θ) := by
      intro ρ _; rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab_pi]
    have hrw2 : ∀ ρ ∈ Set.Ioo a R,
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, -(((ρ ^ 2 - a ^ 2) / 2) * gr_n ρ θ) =
          ∫ θ in (-Real.pi)..Real.pi, -(((ρ ^ 2 - a ^ 2) / 2) * gr_n ρ θ) := by
      intro ρ _; rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab_pi]
    rw [intervalIntegral_congr_Ioo ha_lt_R.le hrw1, intervalIntegral_congr_Ioo ha_lt_R.le hrw2]
    have hswap1 : ∫ ρ in a..R, ∫ θ in (-Real.pi)..Real.pi,
          ρ * ψ (ρ * Real.cos θ, ρ * Real.sin θ) =
        ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a..R,
          ρ * ψ (ρ * Real.cos θ, ρ * Real.sin θ) :=
      intervalIntegral_intervalIntegral_swap
        ((hc1.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
    have hswap2 : ∫ ρ in a..R, ∫ θ in (-Real.pi)..Real.pi,
          -(((ρ ^ 2 - a ^ 2) / 2) * gr_n ρ θ) =
        ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a..R,
          -(((ρ ^ 2 - a ^ 2) / 2) * gr_n ρ θ) :=
      intervalIntegral_intervalIntegral_swap
        ((hc2.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
    rw [hswap1, hswap2]
    refine intervalIntegral_congr_Ioo hab_pi fun θ _ => ?_
    have hc1_θ : Continuous (fun ρ => ρ * ψ (ρ * Real.cos θ, ρ * Real.sin θ)) :=
      hc1.comp (continuous_id.prodMk continuous_const)
    have hc2_θ : Continuous (fun ρ => ((ρ ^ 2 - a ^ 2) / 2) * gr_n ρ θ) :=
      (((continuous_id.pow 2).sub continuous_const).div_const 2).mul
        (hgr_c.comp (continuous_id.prodMk continuous_const))
    have hftc0 : ∫ ρ in a..R,
        (ρ * ψ (ρ * Real.cos θ, ρ * Real.sin θ) + ((ρ ^ 2 - a ^ 2) / 2) * gr_n ρ θ) = 0 := by
      have hd : ∀ ρ ∈ Set.uIcc a R,
          HasDerivAt (fun t => ((t ^ 2 - a ^ 2) / 2) * ψ (t * Real.cos θ, t * Real.sin θ))
            (ρ * ψ (ρ * Real.cos θ, ρ * Real.sin θ) + ((ρ ^ 2 - a ^ 2) / 2) * gr_n ρ θ) ρ := by
        intro ρ _
        have hd1 : HasDerivAt (fun t : ℝ => (t ^ 2 - a ^ 2) / 2) ρ ρ := by
          convert (((hasDerivAt_id' ρ).pow 2).sub (hasDerivAt_const ρ (a ^ 2))).div_const 2 using 1
          ring
        have hd2 : HasDerivAt (fun t => ψ (t * Real.cos θ, t * Real.sin θ)) (gr_n ρ θ) ρ :=
          hasDerivAt_comp_e2 hψ.1
            (((hasDerivAt_id' ρ).mul_const (Real.cos θ)).congr_deriv (one_mul _))
            (((hasDerivAt_id' ρ).mul_const (Real.sin θ)).congr_deriv (one_mul _))
        convert hd1.mul hd2 using 1
      have hci : Continuous
          (fun ρ => ρ * ψ (ρ * Real.cos θ, ρ * Real.sin θ) + ((ρ ^ 2 - a ^ 2) / 2) * gr_n ρ θ) :=
        hc1_θ.add hc2_θ
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hci.intervalIntegrable a R)]
      have hR0 : ψ (R * Real.cos θ, R * Real.sin θ) = 0 := by
        refine testFun_openDisk2D_eq_zero_of_ge hψ ?_
        have : sqNorm2 (R * Real.cos θ, R * Real.sin θ) = R ^ 2 := by
          simpa [polarCoord_symm_apply] using sqNorm2_polarCoord_symm (R, θ)
        linarith
      rw [hR0]; ring
    rw [intervalIntegral.integral_add (hc1_θ.intervalIntegrable a R) (hc2_θ.intervalIntegrable a R)] at hftc0
    rw [intervalIntegral.integral_neg]
    linarith
  rw [hAnn_ibp]
  let f1 : ℝ × ℝ → ℝ := fun p => Real.sqrt p.1 * ((p.1 ^ 2 - a ^ 2) / (2 * max p.1 a))
  let f2 : ℝ × ℝ → ℝ := fun p => -Real.sqrt p.1 * gr_n p.1 p.2
  have hf1_c : Continuous f1 := by
    dsimp [f1]
    refine (Real.continuous_sqrt.comp continuous_fst).mul
      (((continuous_fst.pow 2).sub continuous_const).div
        (continuous_const.mul (continuous_fst.max continuous_const)) fun p => ?_)
    have : 0 < max p.1 a := lt_of_lt_of_le ha_pos (le_max_right _ _)
    linarith
  have hf2_c : Continuous f2 :=
    ((Real.continuous_sqrt.comp continuous_fst).neg).mul hgr_c
  have hprod_eq : EqOn (fun p : ℝ × ℝ => -(((p.1 ^ 2 - a ^ 2) / 2) * gr_n p.1 p.2))
      (fun p => f1 p * f2 p) T := by
    intro p hp
    have hp1_ge : a ≤ p.1 := hp.1.1
    have hp1_pos : 0 < p.1 := lt_of_lt_of_le ha_pos hp1_ge
    dsimp [f1, f2]
    rw [max_eq_left hp1_ge]
    have hsq : Real.sqrt p.1 * Real.sqrt p.1 = p.1 := Real.mul_self_sqrt hp1_pos.le
    calc -(((p.1 ^ 2 - a ^ 2) / 2) * gr_n p.1 p.2)
        = -(p.1 * ((p.1 ^ 2 - a ^ 2) / (2 * p.1)) * gr_n p.1 p.2) := by
            field_simp [hp1_pos.ne']
      _ = -(Real.sqrt p.1 * Real.sqrt p.1 * ((p.1 ^ 2 - a ^ 2) / (2 * p.1)) * gr_n p.1 p.2) := by
            rw [hsq]
      _ = _ := by ring
  rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) hprod_eq]
  have hcs_T := integral_mul_sq_le (μ := volume.restrict T)
    ((hf1_c.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ioo_subset_Icc_self))
    ((hf2_c.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ioo_subset_Icc_self))
    ((hf1_c.mul hf2_c).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ioo_subset_Icc_self))
  have hf1_bd : ∫ p in T, (f1 p) ^ 2 ≤ (2 / 3) * Real.pi * R ^ 4 / r ^ 3 := by
    have hle_pt : ∀ p ∈ T, (f1 p) ^ 2 ≤ (R * (p.1 - a) ^ 2) * (1 : ℝ) := by
      intro p hp
      have hp1_ge : a ≤ p.1 := hp.1.1
      have hp1_lt : p.1 < R := hp.1.2
      have hp1_pos : 0 < p.1 := lt_of_lt_of_le ha_pos hp1_ge
      dsimp [f1]
      rw [max_eq_left hp1_ge]
      have hsq_p : (Real.sqrt p.1) ^ 2 = p.1 := Real.sq_sqrt hp1_pos.le
      have hsimpl : (Real.sqrt p.1 * ((p.1 ^ 2 - a ^ 2) / (2 * p.1))) ^ 2 =
          (p.1 - a) ^ 2 * ((p.1 + a) ^ 2 / (4 * p.1)) := by
        rw [mul_pow, hsq_p]; field_simp [hp1_pos.ne']; ring
      rw [hsimpl, mul_one, mul_comm R]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [div_le_iff₀ (by positivity)]
      have : p.1 + a ≤ 2 * p.1 := by linarith
      have : (p.1 + a) ^ 2 ≤ 4 * p.1 ^ 2 := by nlinarith
      nlinarith
    have hmono : ∫ p in T, (f1 p) ^ 2 ≤ ∫ p in T, (R * (p.1 - a) ^ 2) * (1 : ℝ) :=
      setIntegral_mono_on (μ := volume)
        ((hf1_c.pow 2).continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc) |>.mono_set
          (Set.prod_mono Set.Ico_subset_Icc_self Set.Ioo_subset_Icc_self))
        (((continuous_const.mul ((continuous_fst.sub continuous_const).pow 2)).mul continuous_const).continuousOn.integrableOn_compact
          (μ := volume) (isCompact_Icc.prod isCompact_Icc) |>.mono_set
          (Set.prod_mono Set.Ico_subset_Icc_self Set.Ioo_subset_Icc_self))
        (measurableSet_Ico.prod measurableSet_Ioo) hle_pt
    refine hmono.trans_eq ?_
    rw [Measure.volume_eq_prod ℝ ℝ,
      setIntegral_prod_mul (fun ρ : ℝ => R * (ρ - a) ^ 2) (fun _ : ℝ => (1 : ℝ)),
      integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha_lt_R.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab_pi]
    have hcube : ∫ ρ in a..R, R * (ρ - a) ^ 2 = R * (R - a) ^ 3 / 3 := by
      have hd : ∀ ρ ∈ Set.uIcc a R,
          HasDerivAt (fun t => R * (t - a) ^ 3 / 3) (R * (ρ - a) ^ 2) ρ := by
        intro ρ _
        exact (((((hasDerivAt_id' ρ).sub (hasDerivAt_const ρ a)).pow 3).const_mul R).div_const 3).congr_deriv
          (by dsimp; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable a R)]
      ring
    rw [hcube]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    dsimp [a]
    field_simp [hr_pos.ne']; ring
  have hf2_bd : ∫ p in T, (f2 p) ^ 2 ≤ ∫ z in annulus2D a R, sqNorm2 (grad2 ψ z) := by
    rw [integral_annulus2D_polar ha_pos ha_lt_R.le]
    have hgrad_c : Continuous
        (fun p : ℝ × ℝ => p.1 * sqNorm2 (grad2 ψ (p.1 * Real.cos p.2, p.1 * Real.sin p.2))) :=
      continuous_fst.mul
        ((((continuous_grad2_fst hψ.1).pow 2).add
          ((continuous_grad2_snd hψ.1).pow 2)).comp
          ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
            (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))))
    refine setIntegral_mono_on
      ((hf2_c.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
        (Set.prod_mono Set.Ico_subset_Icc_self Set.Ioo_subset_Icc_self))
      (hgrad_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
        (Set.prod_mono Set.Ico_subset_Icc_self Set.Ioo_subset_Icc_self))
      (measurableSet_Ico.prod measurableSet_Ioo) fun p hp => ?_
    have hp1_pos : 0 < p.1 := lt_of_lt_of_le ha_pos hp.1.1
    dsimp [f2]
    have hsq_p : (-Real.sqrt p.1 * gr_n p.1 p.2) ^ 2 = p.1 * (gr_n p.1 p.2) ^ 2 := by
      calc (-Real.sqrt p.1 * gr_n p.1 p.2) ^ 2
          = (Real.sqrt p.1) ^ 2 * (gr_n p.1 p.2) ^ 2 := by ring
        _ = p.1 * (gr_n p.1 p.2) ^ 2 := by rw [Real.sq_sqrt hp1_pos.le]
    rw [hsq_p]
    refine mul_le_mul_of_nonneg_left ?_ hp1_pos.le
    let gx := (grad2 ψ (p.1 * Real.cos p.2, p.1 * Real.sin p.2)).1
    let gy := (grad2 ψ (p.1 * Real.cos p.2, p.1 * Real.sin p.2)).2
    change (Real.cos p.2 * gx + Real.sin p.2 * gy) ^ 2 ≤ gx ^ 2 + gy ^ 2
    calc (Real.cos p.2 * gx + Real.sin p.2 * gy) ^ 2
        ≤ (Real.cos p.2 * gx + Real.sin p.2 * gy) ^ 2 +
            (-Real.sin p.2 * gx + Real.cos p.2 * gy) ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg _)
      _ = (gx ^ 2 + gy ^ 2) * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
      _ = gx ^ 2 + gy ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  exact hcs_T.trans (mul_le_mul hf1_bd hf2_bd
    (integral_nonneg fun _ => sq_nonneg _) (by positivity))

set_option maxHeartbeats 400000 in
private theorem shrouded_load_estimate
    {R η0 U hMin r : ℝ} (hR : 0 < R) (hη : 0 < η0) (hU : 0 < U) (hh : 0 < hMin) (hr : 4 ≤ r)
    {p_tilde : E2 → ℝ} {gp_tilde : E2 → E2}
    (hLIN : IsLinearReynolds (openDisk2D R) η0 (shroudedDiskH R hMin r) U p_tilde gp_tilde)
    (hgrad_Ba : (∫ z in openDisk2D ((1 - 1 / r) * R), sqNorm2 (gp_tilde z)) ≤
      90 * Real.pi * (η0 ^ 2 * U ^ 2 * R ^ 2 / hMin ^ 4) / r ^ 4)
    (hgrad_A : (∫ z in annulus2D ((1 - 1 / r) * R) R, sqNorm2 (gp_tilde z)) ≤
      90 * Real.pi * (η0 ^ 2 * U ^ 2 * R ^ 2 / hMin ^ 4) / r) :
    |load2D (openDisk2D R) p_tilde - (4 / 3) * (η0 * U * R ^ 3 / hMin ^ 2) / r| ≤
      58 * (η0 * U * R ^ 3 / hMin ^ 2) / r ^ 2 := by
  let Ω := openDisk2D R
  let h := shroudedDiskH R hMin r
  let a := (1 - 1 / r) * R
  have hr_pos : 0 < r := by linarith
  have ha_pos : 0 < a := by
    dsimp [a]
    have : 0 < 1 - 1 / r := by rw [sub_pos, div_lt_one hr_pos]; linarith
    exact mul_pos this hR
  have ha_lt_R : a < R := by
    dsimp [a]
    have : 1 - 1 / r < 1 := by linarith [div_pos zero_lt_one hr_pos]
    nlinarith
  have hΩ : PlanarPad Ω := planarPad_openDisk2D hR
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hh_meas : Measurable h := measurable_shroudedDiskH R hMin r
  have h1_L2 : MemLp (fun _ : E2 => (1 : ℝ)) 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_const).mpr
      (by simp)
  have hG1_bdd : ∀ᵐ z ∂(volume.restrict Ω), ‖(radG a z).1‖ ≤ 1 / a :=
    Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      have hsq := sqNorm2_radG_le ha_pos z
      dsimp [sqNorm2] at hsq
      have : |(radG a z).1| ^ 2 ≤ (1 / a) ^ 2 := by
        rw [sq_abs]
        calc ((radG a z).1) ^ 2 ≤ ((radG a z).1) ^ 2 + ((radG a z).2) ^ 2 :=
              le_add_of_nonneg_right (sq_nonneg _)
          _ ≤ 1 / a ^ 2 := hsq
          _ = (1 / a) ^ 2 := (one_div_pow a 2).symm
      have ha_inv : 0 ≤ 1 / a := by positivity
      nlinarith [abs_nonneg (radG a z).1]
  have hG2_bdd : ∀ᵐ z ∂(volume.restrict Ω), ‖(radG a z).2‖ ≤ 1 / a :=
    Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      have hsq := sqNorm2_radG_le ha_pos z
      dsimp [sqNorm2] at hsq
      have : |(radG a z).2| ^ 2 ≤ (1 / a) ^ 2 := by
        rw [sq_abs]
        calc ((radG a z).2) ^ 2 ≤ ((radG a z).1) ^ 2 + ((radG a z).2) ^ 2 :=
              le_add_of_nonneg_left (sq_nonneg _)
          _ ≤ 1 / a ^ 2 := hsq
          _ = (1 / a) ^ 2 := (one_div_pow a 2).symm
      have ha_inv : 0 ≤ 1 / a := by positivity
      nlinarith [abs_nonneg (radG a z).2]
  have hG1_L2 : MemLp (fun z => (radG a z).1) 2 (volume.restrict Ω) := by
    simpa only [mul_one] using
      memLp_two_bdd_mul (measurable_radG_fst a).aestronglyMeasurable hG1_bdd h1_L2
  have hG2_L2 : MemLp (fun z => (radG a z).2) 2 (volume.restrict Ω) := by
    simpa only [mul_one] using
      memLp_two_bdd_mul (measurable_radG_snd a).aestronglyMeasurable hG2_bdd h1_L2
  -- Step 1: Test hLIN with radPhi a R (εseq m) and pass m → ∞ to radG a
  let εseq : ℕ → ℝ := fun m => (R ^ 2 - a ^ 2) / (4 * ((m : ℝ) + 2))
  have hR2_sub_pos : 0 < R ^ 2 - a ^ 2 := by nlinarith
  have hε_pos : ∀ m, 0 < εseq m := fun m => by dsimp [εseq]; positivity
  have hε_small : ∀ m, 3 * εseq m < R ^ 2 - a ^ 2 := by
    intro m
    dsimp [εseq]
    have hm : (8 : ℝ) ≤ 4 * ((m : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  have hε_lt_R2 : ∀ m, εseq m < R ^ 2 := fun m => by linarith [hε_pos m, hε_small m, sq_nonneg a]
  have hε_tendsto : Tendsto εseq atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrew : εseq = fun m : ℕ => ((R ^ 2 - a ^ 2) / 4) * ((m : ℝ) + 2)⁻¹ := by
      ext m; dsimp [εseq]; field_simp
    rw [hrew]
    simpa only [mul_zero] using (tendsto_const_nhds (x := (R ^ 2 - a ^ 2) / 4)).mul h1
  have hradPhi_test : ∀ m, IsTestFun Ω (radPhi a R (εseq m)) := fun m =>
    isTestFun_radPhi ha_pos hR (hε_pos m) (hε_lt_R2 m)
  have hradPhi_h01 : ∀ m, IsInH01 Ω (radPhi a R (εseq m)) (grad2 (radPhi a R (εseq m))) :=
    fun m => IsInH01.of_testFun (hradPhi_test m)
  have hradPhi_L2_G : Tendsto
      (fun m => ∫ z in Ω, sqNorm2 (grad2 (radPhi a R (εseq m)) z - radG a z)) atTop (𝓝 0) := by
    have hbd_m : ∀ m, ∫ z in Ω, sqNorm2 (grad2 (radPhi a R (εseq m)) z - radG a z) ≤
        (3 * Real.pi / a ^ 2) * εseq m := by
      intro m
      let ε := εseq m
      have hεp : 0 < ε := hε_pos m
      have hεs : 3 * ε < R ^ 2 - a ^ 2 := hε_small m
      let r1 := Real.sqrt (a ^ 2 + ε)
      let r2 := Real.sqrt (R ^ 2 - 2 * ε)
      have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr (by positivity)
      have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by linarith [pow_pos ha_pos 2])
      have hr1_sq : r1 ^ 2 = a ^ 2 + ε := Real.sq_sqrt (by positivity)
      have hr2_sq : r2 ^ 2 = R ^ 2 - 2 * ε := Real.sq_sqrt (by linarith [pow_pos ha_pos 2])
      have ha_le_r1 : a ≤ r1 := by nlinarith [hr1_pos]
      have hr1_le_R : r1 ≤ R := by nlinarith [hr1_pos, hR]
      have hr2_le_R : r2 ≤ R := by nlinarith [hr2_pos, hR]
      let dom : E2 → ℝ := fun z =>
        (annulus2D a r1).indicator (fun _ => 1 / a ^ 2) z +
          (annulus2D r2 R).indicator (fun _ => 1 / a ^ 2) z
      have hpt_le : ∀ z ∈ Ω,
          sqNorm2 (grad2 (radPhi a R ε) z - radG a z) ≤ dom z := by
        intro z hz
        dsimp [Ω, openDisk2D] at hz
        rw [grad2_radPhi ha_pos R ε z]
        dsimp [dom, annulus2D]
        rw [hr1_sq, hr2_sq]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        unfold radG
        have hnn1 : 0 ≤ (if a ^ 2 ≤ sqNorm2 z ∧ sqNorm2 z < a ^ 2 + ε then 1 / a ^ 2 else 0) := by
          split_ifs <;> positivity
        have hnn2 : 0 ≤ (if R ^ 2 - 2 * ε ≤ sqNorm2 z ∧ sqNorm2 z < R ^ 2 then 1 / a ^ 2 else 0) := by
          split_ifs <;> positivity
        by_cases hza : a ^ 2 ≤ sqNorm2 z
        · rw [ite_eq_left hza]
          have hsq_pos : 0 < sqNorm2 z := lt_of_lt_of_le (pow_pos ha_pos 2) hza
          have hw_eq : 2 * radW a R ε (sqNorm2 z) = radChi a R ε (sqNorm2 z) / sqNorm2 z := by
            dsimp [radW]; rw [radDenom_eq_self ha_pos hza]; field_simp [hsq_pos.ne']
          have hdiff_sq : sqNorm2 ((-2 * z.1 * radW a R ε (sqNorm2 z),
                -2 * z.2 * radW a R ε (sqNorm2 z)) -
              (-z.1 / sqNorm2 z, -z.2 / sqNorm2 z)) =
              (1 - radChi a R ε (sqNorm2 z)) ^ 2 / sqNorm2 z := by
            dsimp [sqNorm2] at hw_eq ⊢
            have h1 : -2 * z.1 * radW a R ε (z.1 ^ 2 + z.2 ^ 2) - -z.1 / (z.1 ^ 2 + z.2 ^ 2) =
                (1 - radChi a R ε (z.1 ^ 2 + z.2 ^ 2)) * z.1 / (z.1 ^ 2 + z.2 ^ 2) := by
              calc -2 * z.1 * radW a R ε (z.1 ^ 2 + z.2 ^ 2) - -z.1 / (z.1 ^ 2 + z.2 ^ 2)
                  = -z.1 * (2 * radW a R ε (z.1 ^ 2 + z.2 ^ 2)) + z.1 / (z.1 ^ 2 + z.2 ^ 2) := by ring
                _ = -z.1 * (radChi a R ε (z.1 ^ 2 + z.2 ^ 2) / (z.1 ^ 2 + z.2 ^ 2)) +
                      z.1 / (z.1 ^ 2 + z.2 ^ 2) := by rw [hw_eq]
                _ = _ := by field_simp [hsq_pos.ne']; ring
            have h2 : -2 * z.2 * radW a R ε (z.1 ^ 2 + z.2 ^ 2) - -z.2 / (z.1 ^ 2 + z.2 ^ 2) =
                (1 - radChi a R ε (z.1 ^ 2 + z.2 ^ 2)) * z.2 / (z.1 ^ 2 + z.2 ^ 2) := by
              calc -2 * z.2 * radW a R ε (z.1 ^ 2 + z.2 ^ 2) - -z.2 / (z.1 ^ 2 + z.2 ^ 2)
                  = -z.2 * (2 * radW a R ε (z.1 ^ 2 + z.2 ^ 2)) + z.2 / (z.1 ^ 2 + z.2 ^ 2) := by ring
                _ = -z.2 * (radChi a R ε (z.1 ^ 2 + z.2 ^ 2) / (z.1 ^ 2 + z.2 ^ 2)) +
                      z.2 / (z.1 ^ 2 + z.2 ^ 2) := by rw [hw_eq]
                _ = _ := by field_simp [hsq_pos.ne']; ring
            change (-2 * z.1 * radW a R ε (z.1 ^ 2 + z.2 ^ 2) - -z.1 / (z.1 ^ 2 + z.2 ^ 2)) ^ 2 +
              (-2 * z.2 * radW a R ε (z.1 ^ 2 + z.2 ^ 2) - -z.2 / (z.1 ^ 2 + z.2 ^ 2)) ^ 2 =
              (1 - radChi a R ε (z.1 ^ 2 + z.2 ^ 2)) ^ 2 / (z.1 ^ 2 + z.2 ^ 2)
            rw [h1, h2]
            field_simp [hsq_pos.ne']
          rw [hdiff_sq]
          have hchi_bd := radChi_bounds a R ε (sqNorm2 z)
          have hle_inv : (1 - radChi a R ε (sqNorm2 z)) ^ 2 / sqNorm2 z ≤ 1 / a ^ 2 := by
            have h1 : (1 - radChi a R ε (sqNorm2 z)) ^ 2 ≤ 1 := by nlinarith
            calc (1 - radChi a R ε (sqNorm2 z)) ^ 2 / sqNorm2 z
                ≤ 1 / sqNorm2 z := div_le_div_of_nonneg_right h1 hsq_pos.le
              _ ≤ 1 / a ^ 2 := one_div_le_one_div_of_le (pow_pos ha_pos 2) hza
          by_cases hleft : sqNorm2 z < a ^ 2 + ε
          · rw [ite_eq_left ⟨hza, hleft⟩]; linarith
          · by_cases hright : R ^ 2 - 2 * ε < sqNorm2 z
            · rw [ite_eq_right (fun h => hleft h.2), ite_eq_left ⟨hright.le, hz⟩]; linarith
            · rw [radChi_eq_one_mid hεp (not_lt.mp hleft) (not_lt.mp hright)]
              have : (1 - (1 : ℝ)) ^ 2 / sqNorm2 z = 0 := by norm_num
              linarith
        · rw [ite_eq_right hza]
          have hlt : sqNorm2 z < a ^ 2 := not_le.mp hza
          have hw0 : radW a R ε (sqNorm2 z) = 0 := by
            dsimp [radW]; rw [radChi_eq_zero_left hεp hlt.le]; ring
          have hz0 : sqNorm2 ((-2 * z.1 * radW a R ε (sqNorm2 z),
              -2 * z.2 * radW a R ε (sqNorm2 z)) - (0, 0)) = 0 := by
            rw [hw0]; dsimp [sqNorm2]; norm_num
          rw [hz0]; linarith
      have hi1 : IntegrableOn ((annulus2D a r1).indicator (fun _ => 1 / a ^ 2)) Ω :=
        (integrable_const (1 / a ^ 2)).indicator (measurableSet_annulus2D a r1)
      have hi2 : IntegrableOn ((annulus2D r2 R).indicator (fun _ => 1 / a ^ 2)) Ω :=
        (integrable_const (1 / a ^ 2)).indicator (measurableSet_annulus2D r2 R)
      have hlhs_int : IntegrableOn
          (fun z => sqNorm2 (grad2 (radPhi a R ε) z - radG a z)) Ω :=
        (((hradPhi_h01 m).2.1.sub hG1_L2).integrable_sq).add
          (((hradPhi_h01 m).2.2.1.sub hG2_L2).integrable_sq)
      have hmono : ∫ z in Ω, sqNorm2 (grad2 (radPhi a R ε) z - radG a z) ≤ ∫ z in Ω, dom z :=
        setIntegral_mono_on hlhs_int (hi1.add hi2) (measurableSet_openDisk2D R) hpt_le
      have hsub1 : annulus2D a r1 ⊆ Ω := by
        intro z hz
        exact lt_of_lt_of_le hz.2 (by nlinarith : r1 ^ 2 ≤ R ^ 2)
      have hsub2 : annulus2D r2 R ⊆ Ω := fun _ hz => hz.2
      have hint_dom : ∫ z in Ω, dom z = (3 * Real.pi / a ^ 2) * ε := by
        dsimp [dom]
        rw [integral_add hi1 hi2,
          setIntegral_indicator (measurableSet_annulus2D a r1),
          Set.inter_eq_self_of_subset_right hsub1,
          setIntegral_indicator (measurableSet_annulus2D r2 R),
          Set.inter_eq_self_of_subset_right hsub2]
        have hconst_a : ∀ s : Set E2, ∫ _ in s, (1 / a ^ 2 : ℝ) = (1 / a ^ 2) * ∫ _ in s, (1 : ℝ) := by
          intro s; simp [mul_comm]
        rw [hconst_a, hconst_a, area2_annulus2D ha_pos ha_le_r1,
          area2_annulus2D hr2_pos hr2_le_R, hr1_sq, hr2_sq]
        field_simp [ha_pos.ne']; ring
      rwa [hint_dom] at hmono
    have hrhs0 : Tendsto (fun m => (3 * Real.pi / a ^ 2) * εseq m) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := 3 * Real.pi / a ^ 2)).mul hε_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs0
      (Eventually.of_forall fun _ => integral_nonneg fun z => by dsimp [sqNorm2]; positivity)
      (Eventually.of_forall hbd_m)
  -- Pass m → ∞ in hLIN.weak_eq (radPhi a R (εseq m))
  obtain ⟨hPhi1_L2, hPhi2_L2⟩ := tendsto_components_of_sqNorm2_L2
    (fun m => (hradPhi_h01 m).2.1) (fun m => (hradPhi_h01 m).2.2.1)
    hG1_L2 hG2_L2 hradPhi_L2_G
  have hh_bdd : ∀ᵐ z ∂(volume.restrict Ω), ‖h z‖ ≤ r * hMin :=
    Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hh (shroudedDiskH_bounds hh hr z).1)]
      exact (shroudedDiskH_bounds hh hr z).2
  have hh3_bdd : ∀ᵐ z ∂(volume.restrict Ω), ‖(h z) ^ 3‖ ≤ (r * hMin) ^ 3 :=
    Eventually.of_forall fun z => by
      have hhz_pos : 0 < h z := lt_of_lt_of_le hh (shroudedDiskH_bounds hh hr z).1
      rw [Real.norm_eq_abs, abs_of_pos (pow_pos hhz_pos 3)]
      exact pow_le_pow_left₀ hhz_pos.le (shroudedDiskH_bounds hh hr z).2 3
  have hb1_gp : MemLp (fun z => (h z) ^ 3 * (gp_tilde z).1) 2 (volume.restrict Ω) :=
    memLp_two_bdd_mul (hh_meas.pow_const 3).aestronglyMeasurable hh3_bdd hLIN.h01.2.1
  have hb2_gp : MemLp (fun z => (h z) ^ 3 * (gp_tilde z).2) 2 (volume.restrict Ω) :=
    memLp_two_bdd_mul (hh_meas.pow_const 3).aestronglyMeasurable hh3_bdd hLIN.h01.2.2.1
  have hh_L2 : MemLp h 2 (volume.restrict Ω) := by
    simpa only [mul_one] using memLp_two_bdd_mul hh_meas.aestronglyMeasurable hh_bdd h1_L2
  have hG_weak : ∫ z in Ω, (h z) ^ 3 * dot2 (gp_tilde z) (radG a z) =
      6 * η0 * U * ∫ z in Ω, h z * (radG a z).1 := by
    have hlhs_t : Tendsto
        (fun m => ∫ z in Ω, (h z) ^ 3 * dot2 (gp_tilde z) (grad2 (radPhi a R (εseq m)) z))
        atTop (𝓝 (∫ z in Ω, (h z) ^ 3 * dot2 (gp_tilde z) (radG a z))) := by
      have ht1 := tendsto_integral_mul_of_L2 (fun m => (hradPhi_h01 m).2.1) hG1_L2 hb1_gp hPhi1_L2
      have ht2 := tendsto_integral_mul_of_L2 (fun m => (hradPhi_h01 m).2.2.1) hG2_L2 hb2_gp hPhi2_L2
      have hsum_t := ht1.add ht2
      have hrew_lim : (∫ z in Ω, ((h z) ^ 3 * (gp_tilde z).1) * (radG a z).1) +
          (∫ z in Ω, ((h z) ^ 3 * (gp_tilde z).2) * (radG a z).2) =
          ∫ z in Ω, (h z) ^ 3 * dot2 (gp_tilde z) (radG a z) := by
        rw [← integral_add (memLp_two_integrable_mul hb1_gp hG1_L2)
          (memLp_two_integrable_mul hb2_gp hG2_L2)]
        congr 1; ext z; dsimp [dot2]; ring
      rw [hrew_lim] at hsum_t
      refine hsum_t.congr fun m => ?_
      rw [← integral_add (memLp_two_integrable_mul hb1_gp (hradPhi_h01 m).2.1)
        (memLp_two_integrable_mul hb2_gp (hradPhi_h01 m).2.2.1)]
      congr 1; ext z; dsimp [dot2]; ring
    have hrhs_t : Tendsto
        (fun m => 6 * η0 * U * ∫ z in Ω, h z * (grad2 (radPhi a R (εseq m)) z).1)
        atTop (𝓝 (6 * η0 * U * ∫ z in Ω, h z * (radG a z).1)) :=
      (tendsto_integral_mul_of_L2 (fun m => (hradPhi_h01 m).2.1) hG1_L2 hh_L2 hPhi1_L2).const_mul _
    have heq_m : ∀ m, ∫ z in Ω, (h z) ^ 3 * dot2 (gp_tilde z) (grad2 (radPhi a R (εseq m)) z) =
        6 * η0 * U * ∫ z in Ω, h z * (grad2 (radPhi a R (εseq m)) z).1 :=
      fun m => hLIN.weak_eq _ _ (hradPhi_h01 m)
    exact tendsto_nhds_unique hlhs_t (hrhs_t.congr fun m => (heq_m m).symm)
  -- Direct polar calculation of 6 * η0 * U * ∫_{B_R} h * (radG a).1
  have hG_rhs_val : 6 * η0 * U * (∫ z in Ω, h z * (radG a z).1) =
      12 * η0 * U * hMin * R / r := by
    have hi_hG : IntegrableOn (fun z => h z * (radG a z).1) Ω :=
      memLp_two_integrable_mul hh_L2 hG1_L2
    have hunion : Ω = openDisk2D a ∪ annulus2D a R :=
      (openDisk2D_union_annulus2D_of_nonneg ha_pos.le ha_lt_R.le).symm
    have hsplit : ∫ z in Ω, h z * (radG a z).1 =
        (∫ z in openDisk2D a, h z * (radG a z).1) +
          (∫ z in annulus2D a R, h z * (radG a z).1) := by
      conv_lhs => rw [hunion]
      exact setIntegral_union (disjoint_openDisk2D_annulus2D a R) (measurableSet_annulus2D a R)
        (hi_hG.mono_set (by rw [hunion]; exact Set.subset_union_left))
        (hi_hG.mono_set (by rw [hunion]; exact Set.subset_union_right))
    have hBa0 : ∫ z in openDisk2D a, h z * (radG a z).1 = 0 := by
      have hcg : EqOn (fun z => h z * (radG a z).1) (fun _ => (0 : ℝ)) (openDisk2D a) := by
        intro z hz
        dsimp [radG, openDisk2D] at hz ⊢
        rw [ite_eq_right (not_le.mpr hz)]; simp
      rw [setIntegral_congr_fun (measurableSet_openDisk2D a) hcg, integral_zero]
    have hAnn : ∫ z in annulus2D a R, h z * (radG a z).1 = 2 * hMin * (R - a) := by
      rw [integral_annulus2D_polar ha_pos ha_lt_R.le]
      have hcongr : EqOn
          (fun p : ℝ × ℝ => p.1 * (h (p.1 * Real.cos p.2, p.1 * Real.sin p.2) *
            (radG a (p.1 * Real.cos p.2, p.1 * Real.sin p.2)).1))
          (fun p : ℝ × ℝ => (1 : ℝ) * (-hMin * (angG p.2 * Real.cos p.2)))
          (Set.Ico a R ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
        intro p hp
        dsimp only
        have hp1_ge : a ≤ p.1 := hp.1.1
        have hp1_pos : 0 < p.1 := lt_of_lt_of_le ha_pos hp1_ge
        have hsq_eq : sqNorm2 (p.1 * Real.cos p.2, p.1 * Real.sin p.2) = p.1 ^ 2 := by
          simpa [polarCoord_symm_apply] using sqNorm2_polarCoord_symm p
        have hge_a2 : a ^ 2 ≤ sqNorm2 (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
          rw [hsq_eq]; nlinarith
        have hnot_lt : ¬ (sqNorm2 (p.1 * Real.cos p.2, p.1 * Real.sin p.2) < a ^ 2) :=
          not_lt.mpr hge_a2
        have hG_x : (radG a (p.1 * Real.cos p.2, p.1 * Real.sin p.2)).1 =
            -(p.1 * Real.cos p.2) / p.1 ^ 2 := by
          unfold radG; rw [ite_eq_left hge_a2]; dsimp; rw [hsq_eq]
        rw [hG_x]
        dsimp [h, shroudedDiskH, angG]
        rw [ite_eq_right hnot_lt]
        have hcos_iff : p.1 * Real.cos p.2 < 0 ↔ Real.cos p.2 < 0 :=
          ⟨fun hlt => by nlinarith, fun hc => mul_neg_of_pos_of_neg hp1_pos hc⟩
        by_cases hc : Real.cos p.2 < 0
        · rw [ite_eq_left (hcos_iff.mpr hc), ite_eq_left hc]; field_simp [hp1_pos.ne']
        · rw [ite_eq_right (mt hcos_iff.mp hc), ite_eq_right hc]; field_simp [hp1_pos.ne']
      rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) hcongr,
        Measure.volume_eq_prod ℝ ℝ,
        setIntegral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun θ : ℝ => -hMin * (angG θ * Real.cos θ)),
        integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ha_lt_R.le,
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one,
        intervalIntegral.integral_const_mul, integral_angG_mul_cos]
      ring
    rw [hsplit, hBa0, zero_add, hAnn]
    dsimp [a]
    field_simp [hr_pos.ne']; ring
  rw [hG_rhs_val] at hG_weak
  -- Step 2: Smooth approximation ψ_n → p_tilde in H_0^1(Ω)
  obtain ⟨ψ, hψ_test, hψ_L2, hgψ_L2⟩ := hLIN.h01.2.2.2
  have hψ_h01 : ∀ n, IsInH01 Ω (ψ n) (grad2 (ψ n)) := fun n => IsInH01.of_testFun (hψ_test n)
  obtain ⟨hgψ1_L2, hgψ2_L2⟩ := tendsto_components_of_sqNorm2_L2
    (fun n => (hψ_h01 n).2.1) (fun n => (hψ_h01 n).2.2.1)
    hLIN.h01.2.1 hLIN.h01.2.2.1 hgψ_L2
  -- Polar FTC for each smooth test function ψ n against radG a
  have hψ_polar_ftc : ∀ n : ℕ,
      ∫ z in Ω, (h z) ^ 3 * dot2 (grad2 (ψ n) z) (radG a z) =
        hMin ^ 3 * ∫ θ in (-Real.pi)..Real.pi,
          (angG θ) ^ 3 * ψ n (a * Real.cos θ, a * Real.sin θ) := by
    intro n
    have hbG1 : MemLp (fun z => (h z) ^ 3 * (radG a z).1) 2 (volume.restrict Ω) :=
      memLp_two_bdd_mul (hh_meas.pow_const 3).aestronglyMeasurable hh3_bdd hG1_L2
    have hbG2 : MemLp (fun z => (h z) ^ 3 * (radG a z).2) 2 (volume.restrict Ω) :=
      memLp_two_bdd_mul (hh_meas.pow_const 3).aestronglyMeasurable hh3_bdd hG2_L2
    have hi_n : IntegrableOn (fun z => (h z) ^ 3 * dot2 (grad2 (ψ n) z) (radG a z)) Ω := by
      have hEq : (fun z => (h z) ^ 3 * dot2 (grad2 (ψ n) z) (radG a z)) =
          fun z => ((h z) ^ 3 * (radG a z).1) * (grad2 (ψ n) z).1 +
            ((h z) ^ 3 * (radG a z).2) * (grad2 (ψ n) z).2 := by
        ext z; dsimp [dot2]; ring
      rw [hEq]
      exact (memLp_two_integrable_mul hbG1 (hψ_h01 n).2.1).add
        (memLp_two_integrable_mul hbG2 (hψ_h01 n).2.2.1)
    have hunion : Ω = openDisk2D a ∪ annulus2D a R :=
      (openDisk2D_union_annulus2D_of_nonneg ha_pos.le ha_lt_R.le).symm
    have hsplit : ∫ z in Ω, (h z) ^ 3 * dot2 (grad2 (ψ n) z) (radG a z) =
        (∫ z in openDisk2D a, (h z) ^ 3 * dot2 (grad2 (ψ n) z) (radG a z)) +
          (∫ z in annulus2D a R, (h z) ^ 3 * dot2 (grad2 (ψ n) z) (radG a z)) := by
      conv_lhs => rw [hunion]
      exact setIntegral_union (disjoint_openDisk2D_annulus2D a R) (measurableSet_annulus2D a R)
        (hi_n.mono_set (by rw [hunion]; exact Set.subset_union_left))
        (hi_n.mono_set (by rw [hunion]; exact Set.subset_union_right))
    have hBa0 : ∫ z in openDisk2D a, (h z) ^ 3 * dot2 (grad2 (ψ n) z) (radG a z) = 0 := by
      have hcg : EqOn (fun z => (h z) ^ 3 * dot2 (grad2 (ψ n) z) (radG a z))
          (fun _ => (0 : ℝ)) (openDisk2D a) := by
        intro z hz
        dsimp [radG, openDisk2D] at hz ⊢
        rw [ite_eq_right (not_le.mpr hz)]; dsimp [dot2]; ring
      rw [setIntegral_congr_fun (measurableSet_openDisk2D a) hcg, integral_zero]
    rw [hsplit, hBa0, zero_add, integral_annulus2D_polar ha_pos ha_lt_R.le]
    let gr_n : ℝ → ℝ → ℝ := fun ρ θ =>
      Real.cos θ * (grad2 (ψ n) (ρ * Real.cos θ, ρ * Real.sin θ)).1 +
        Real.sin θ * (grad2 (ψ n) (ρ * Real.cos θ, ρ * Real.sin θ)).2
    have hgr_c : Continuous gr_n.uncurry := by
      dsimp [Function.uncurry, gr_n]
      have hmap : Continuous (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
        (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
          (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
      exact ((Real.continuous_cos.comp continuous_snd).mul
          ((continuous_grad2_fst (hψ_test n).1).comp hmap)).add
        ((Real.continuous_sin.comp continuous_snd).mul
          ((continuous_grad2_snd (hψ_test n).1).comp hmap))
    have hcongr : EqOn
        (fun p : ℝ × ℝ => p.1 * ((h (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) ^ 3 *
          dot2 (grad2 (ψ n) (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
            (radG a (p.1 * Real.cos p.2, p.1 * Real.sin p.2))))
        (fun p : ℝ × ℝ => (hMin ^ 3 * (angG p.2) ^ 3) * (-gr_n p.1 p.2))
        (Set.Ico a R ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
      intro p hp
      dsimp only
      have hp1_ge : a ≤ p.1 := hp.1.1
      have hp1_pos : 0 < p.1 := lt_of_lt_of_le ha_pos hp1_ge
      have hsq_eq : sqNorm2 (p.1 * Real.cos p.2, p.1 * Real.sin p.2) = p.1 ^ 2 := by
        simpa [polarCoord_symm_apply] using sqNorm2_polarCoord_symm p
      have hge_a2 : a ^ 2 ≤ sqNorm2 (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
        rw [hsq_eq]; nlinarith
      have hnot_lt : ¬ (sqNorm2 (p.1 * Real.cos p.2, p.1 * Real.sin p.2) < a ^ 2) :=
        not_lt.mpr hge_a2
      have hG_p : radG a (p.1 * Real.cos p.2, p.1 * Real.sin p.2) =
          (-(p.1 * Real.cos p.2) / p.1 ^ 2, -(p.1 * Real.sin p.2) / p.1 ^ 2) := by
        unfold radG; rw [ite_eq_left hge_a2]; rw [hsq_eq]
      rw [hG_p]
      have hh_p : h (p.1 * Real.cos p.2, p.1 * Real.sin p.2) = hMin * angG p.2 := by
        dsimp [h, shroudedDiskH, angG]
        rw [ite_eq_right hnot_lt]
        have hcos_iff : p.1 * Real.cos p.2 < 0 ↔ Real.cos p.2 < 0 :=
          ⟨fun hlt => by nlinarith, fun hc => mul_neg_of_pos_of_neg hp1_pos hc⟩
        by_cases hc : Real.cos p.2 < 0
        · rw [ite_eq_left (hcos_iff.mpr hc), ite_eq_left hc]; ring
        · rw [ite_eq_right (mt hcos_iff.mp hc), ite_eq_right hc]; ring
      rw [hh_p]
      dsimp [dot2, gr_n]
      field_simp [hp1_pos.ne']; ring
    rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) hcongr]
    have hint_box : IntegrableOn
        (fun p : ℝ × ℝ => (hMin ^ 3 * (angG p.2) ^ 3) * (-gr_n p.1 p.2))
        (Set.Icc a R ×ˢ Set.Icc (-Real.pi) Real.pi) := by
      have hgr_box : IntegrableOn (fun p : ℝ × ℝ => -gr_n p.1 p.2)
          (Set.Icc a R ×ˢ Set.Icc (-Real.pi) Real.pi) :=
        hgr_c.neg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      exact hgr_box.bdd_mul (c := 8 * hMin ^ 3)
        (measurable_const.mul ((measurable_angG.pow_const 3).comp measurable_snd)).aestronglyMeasurable
        (Eventually.of_forall fun p => by
          dsimp [angG]
          split_ifs <;> rw [abs_of_pos (by positivity)] <;> nlinarith [pow_pos hh 3])
    have hint_Ico : IntegrableOn
        (fun p : ℝ × ℝ => (hMin ^ 3 * (angG p.2) ^ 3) * (-gr_n p.1 p.2))
        (Set.Ico a R ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      hint_box.mono_set (Set.prod_mono Set.Ico_subset_Icc_self Set.Ioo_subset_Icc_self)
    have hab_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ hint_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha_lt_R.le]
    have hinner_Ioo : ∀ ρ ∈ Set.Ioo a R,
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, (hMin ^ 3 * (angG θ) ^ 3) * (-gr_n ρ θ) =
          ∫ θ in (-Real.pi)..Real.pi, (hMin ^ 3 * (angG θ) ^ 3) * (-gr_n ρ θ) := by
      intro ρ _
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab_pi]
    rw [intervalIntegral_congr_Ioo ha_lt_R.le hinner_Ioo]
    have hswap : ∫ ρ in a..R, ∫ θ in (-Real.pi)..Real.pi,
          (hMin ^ 3 * (angG θ) ^ 3) * (-gr_n ρ θ) =
        ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a..R,
          (hMin ^ 3 * (angG θ) ^ 3) * (-gr_n ρ θ) := by
      refine intervalIntegral_intervalIntegral_swap ?_
      rw [Set.uIoc_of_le ha_lt_R.le, Set.uIoc_of_le hab_pi]
      exact hint_box.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [hswap]
    have hftc_ρ : ∀ θ : ℝ,
        ∫ ρ in a..R, (hMin ^ 3 * (angG θ) ^ 3) * (-gr_n ρ θ) =
          hMin ^ 3 * ((angG θ) ^ 3 * ψ n (a * Real.cos θ, a * Real.sin θ)) := by
      intro θ
      rw [intervalIntegral.integral_const_mul]
      have hd : ∀ ρ ∈ Set.uIcc a R,
          HasDerivAt (fun t => -ψ n (t * Real.cos θ, t * Real.sin θ)) (-gr_n ρ θ) ρ := by
        intro ρ _
        exact (hasDerivAt_comp_e2 (hψ_test n).1
          (((hasDerivAt_id' ρ).mul_const (Real.cos θ)).congr_deriv (one_mul _))
          (((hasDerivAt_id' ρ).mul_const (Real.sin θ)).congr_deriv (one_mul _))).neg
      have hc : Continuous (fun ρ => -gr_n ρ θ) :=
        (hgr_c.comp (continuous_id.prodMk continuous_const)).neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a R)]
      have hR0 : ψ n (R * Real.cos θ, R * Real.sin θ) = 0 := by
        refine testFun_openDisk2D_eq_zero_of_ge (hψ_test n) ?_
        have : sqNorm2 (R * Real.cos θ, R * Real.sin θ) = R ^ 2 := by
          simpa [polarCoord_symm_apply] using sqNorm2_polarCoord_symm (R, θ)
        linarith
      rw [hR0]; ring
    simp_rw [hftc_ρ, intervalIntegral.integral_const_mul]
  -- Pass n → ∞ in the boundary trace integral
  let Ib : ℕ → ℝ := fun n =>
    ∫ θ in (-Real.pi)..Real.pi, (angG θ) ^ 3 * ψ n (a * Real.cos θ, a * Real.sin θ)
  have hIb_tendsto : Tendsto Ib atTop (𝓝 (12 * η0 * U * R / (hMin ^ 2 * r))) := by
    have hbG1 : MemLp (fun z => (h z) ^ 3 * (radG a z).1) 2 (volume.restrict Ω) :=
      memLp_two_bdd_mul (hh_meas.pow_const 3).aestronglyMeasurable hh3_bdd hG1_L2
    have hbG2 : MemLp (fun z => (h z) ^ 3 * (radG a z).2) 2 (volume.restrict Ω) :=
      memLp_two_bdd_mul (hh_meas.pow_const 3).aestronglyMeasurable hh3_bdd hG2_L2
    have ht1 := tendsto_integral_mul_of_L2 (fun n => (hψ_h01 n).2.1) hLIN.h01.2.1 hbG1 hgψ1_L2
    have ht2 := tendsto_integral_mul_of_L2 (fun n => (hψ_h01 n).2.2.1) hLIN.h01.2.2.1 hbG2 hgψ2_L2
    have hsum_t := ht1.add ht2
    have hlim_eq : (∫ z in Ω, ((h z) ^ 3 * (radG a z).1) * (gp_tilde z).1) +
        (∫ z in Ω, ((h z) ^ 3 * (radG a z).2) * (gp_tilde z).2) =
        12 * η0 * U * hMin * R / r := by
      rw [← integral_add (memLp_two_integrable_mul hbG1 hLIN.h01.2.1)
        (memLp_two_integrable_mul hbG2 hLIN.h01.2.2.1), ← hG_weak]
      congr 1; ext z; dsimp [dot2]; ring
    rw [hlim_eq] at hsum_t
    have hseq_eq : (fun n => (∫ z in Ω, ((h z) ^ 3 * (radG a z).1) * (grad2 (ψ n) z).1) +
        (∫ z in Ω, ((h z) ^ 3 * (radG a z).2) * (grad2 (ψ n) z).2)) =
        fun n => hMin ^ 3 * Ib n := by
      ext n
      rw [← integral_add (memLp_two_integrable_mul hbG1 (hψ_h01 n).2.1)
        (memLp_two_integrable_mul hbG2 (hψ_h01 n).2.2.1), ← hψ_polar_ftc n]
      congr 1; ext z; dsimp [dot2]; ring
    rw [hseq_eq] at hsum_t
    have hdiv := hsum_t.const_mul (hMin ^ 3)⁻¹
    have hval : (hMin ^ 3)⁻¹ * (12 * η0 * U * hMin * R / r) =
        12 * η0 * U * R / (hMin ^ 2 * r) := by field_simp [hh.ne']
    rw [hval] at hdiv
    refine hdiv.congr fun n => ?_
    field_simp [hh.ne']
  -- Step 3: Sharp Trace-Poincaré estimate on B_a
  let ψ_bar : ℕ → ℝ := fun n => (1 / (Real.pi * a ^ 2)) * ∫ z in openDisk2D a, ψ n z
  let p_bar_a : ℝ := (1 / (Real.pi * a ^ 2)) * ∫ z in openDisk2D a, p_tilde z
  have hsub_Ba : openDisk2D a ⊆ Ω := by
    dsimp only [Ω]
    rw [← openDisk2D_union_annulus2D_of_nonneg ha_pos.le ha_lt_R.le]
    exact Set.subset_union_left
  have hsub_A : annulus2D a R ⊆ Ω := by
    dsimp only [Ω]
    rw [← openDisk2D_union_annulus2D_of_nonneg ha_pos.le ha_lt_R.le]
    exact Set.subset_union_right
  have hψ_tendsto_set : ∀ {S : Set E2} (hS : MeasurableSet S) (hSΩ : S ⊆ Ω),
      Tendsto (fun n => ∫ z in S, ψ n z) atTop (𝓝 (∫ z in S, p_tilde z)) := by
    intro S hS hSΩ
    let indS : E2 → ℝ := S.indicator (fun _ => (1 : ℝ))
    have hind_L2 : MemLp indS 2 (volume.restrict Ω) := by
      simpa only [mul_one] using memLp_two_bdd_mul (C := 1)
        (aestronglyMeasurable_const.indicator hS)
        (Eventually.of_forall fun z => by
          by_cases hz : z ∈ S <;> simp [hz])
        h1_L2
    have ht := tendsto_integral_mul_of_L2 (fun n => (hψ_h01 n).1) hLIN.h01.1 hind_L2 hψ_L2
    have hrew : ∀ f : E2 → ℝ, ∫ z in Ω, indS z * f z = ∫ z in S, f z := by
      intro f
      have : (fun z => indS z * f z) = S.indicator f := by
        ext z; by_cases hz : z ∈ S <;> simp [indS, hz]
      rw [this, setIntegral_indicator hS, Set.inter_eq_self_of_subset_right hSΩ]
    simpa only [hrew] using ht
  have hψ_bar_tendsto : Tendsto ψ_bar atTop (𝓝 p_bar_a) :=
    (hψ_tendsto_set (measurableSet_openDisk2D a) hsub_Ba).const_mul _
  have hgrad_set_tendsto : ∀ {S : Set E2} (hS : MeasurableSet S) (hSΩ : S ⊆ Ω),
      Tendsto (fun n => ∫ z in S, sqNorm2 (grad2 (ψ n) z))
        atTop (𝓝 (∫ z in S, sqNorm2 (gp_tilde z))) := by
    intro S hS hSΩ
    have ht1 := tendsto_setIntegral_sq_of_L2 hS hSΩ
      (fun n => (hψ_h01 n).2.1) hLIN.h01.2.1 hgψ1_L2
    have ht2 := tendsto_setIntegral_sq_of_L2 hS hSΩ
      (fun n => (hψ_h01 n).2.2.1) hLIN.h01.2.2.1 hgψ2_L2
    have hsum := ht1.add ht2
    have hlim : (∫ z in S, ((gp_tilde z).1) ^ 2) + (∫ z in S, ((gp_tilde z).2) ^ 2) =
        ∫ z in S, sqNorm2 (gp_tilde z) :=
      (integral_add (IntegrableOn.mono_set hLIN.h01.2.1.integrable_sq hSΩ)
        (IntegrableOn.mono_set hLIN.h01.2.2.1.integrable_sq hSΩ)).symm
    rw [hlim] at hsum
    refine hsum.congr fun n => ?_
    exact (integral_add (IntegrableOn.mono_set (hψ_h01 n).2.1.integrable_sq hSΩ)
      (IntegrableOn.mono_set (hψ_h01 n).2.2.1.integrable_sq hSΩ)).symm
  have htrace_n : ∀ n : ℕ,
      (Ib n - 9 * Real.pi * ψ_bar n) ^ 2 ≤
        (65 * Real.pi) * (∫ z in openDisk2D a, sqNorm2 (grad2 (ψ n) z)) := by
    intro n
    have hab_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    have hψa_c : Continuous (fun θ => ψ n (a * Real.cos θ, a * Real.sin θ) - ψ_bar n) :=
      ((hψ_test n).1.continuous.comp
        ((continuous_const.mul Real.continuous_cos).prodMk
          (continuous_const.mul Real.continuous_sin))).sub continuous_const
    have hang3_int : IntervalIntegrable (fun θ => (angG θ) ^ 3) volume (-Real.pi) Real.pi :=
      intervalIntegrable_comp_angG (Φ := fun x => x ^ 3) (measurable_id.pow_const 3)
        (M := 8) (by rintro _ (rfl | rfl) <;> norm_num) _ _
    have hprod_int : IntervalIntegrable
        (fun θ => (angG θ) ^ 3 * ψ n (a * Real.cos θ, a * Real.sin θ)) volume (-Real.pi) Real.pi := by
      refine intervalIntegrable_iff.mpr ?_
      have hc : Continuous (fun θ => ψ n (a * Real.cos θ, a * Real.sin θ)) :=
        (hψ_test n).1.continuous.comp
          ((continuous_const.mul Real.continuous_cos).prodMk
            (continuous_const.mul Real.continuous_sin))
      have hm : IntegrableOn (fun θ => (angG θ) ^ 3 * ψ n (a * Real.cos θ, a * Real.sin θ))
          (Set.uIcc (-Real.pi) Real.pi) :=
        hc.integrableOn_uIcc.bdd_mul (c := 8) (measurable_angG.pow_const 3).aestronglyMeasurable
          (Eventually.of_forall fun θ => by
            unfold angG; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
      exact hm.mono_set Set.uIoc_subset_uIcc
    have hdiff_eq : Ib n - 9 * Real.pi * ψ_bar n =
        ∫ θ in (-Real.pi)..Real.pi,
          (angG θ) ^ 3 * (ψ n (a * Real.cos θ, a * Real.sin θ) - ψ_bar n) := by
      dsimp [Ib]
      rw [← integral_angG_pow3,
        show (∫ θ in (-Real.pi)..Real.pi, (angG θ) ^ 3) * ψ_bar n =
          ∫ θ in (-Real.pi)..Real.pi, (angG θ) ^ 3 * ψ_bar n from
          (intervalIntegral.integral_mul_const _ _).symm,
        ← intervalIntegral.integral_sub hprod_int (hang3_int.mul_const _)]
      congr 1; ext θ; ring
    rw [hdiff_eq]
    have hcs : (∫ θ in (-Real.pi)..Real.pi,
          (angG θ) ^ 3 * (ψ n (a * Real.cos θ, a * Real.sin θ) - ψ_bar n)) ^ 2 ≤
        (∫ θ in (-Real.pi)..Real.pi, (angG θ) ^ 6) *
          (∫ θ in (-Real.pi)..Real.pi, (ψ n (a * Real.cos θ, a * Real.sin θ) - ψ_bar n) ^ 2) := by
      simp only [intervalIntegral.integral_of_le hab_pi]
      have hf2 : IntegrableOn (fun θ => ((angG θ) ^ 3) ^ 2) (Set.Ioc (-Real.pi) Real.pi) := by
        have h1 : IntervalIntegrable (fun θ => (angG θ) ^ 6) volume (-Real.pi) Real.pi :=
          intervalIntegrable_comp_angG (Φ := fun x => x ^ 6) (measurable_id.pow_const 6)
            (M := 64) (by rintro _ (rfl | rfl) <;> norm_num) _ _
        have hEq : (fun θ => ((angG θ) ^ 3) ^ 2) = fun θ => (angG θ) ^ 6 := by ext θ; ring
        rw [hEq]
        simpa [intervalIntegrable_iff, Set.uIoc_of_le hab_pi] using h1
      have hg2 : IntegrableOn
          (fun θ => (ψ n (a * Real.cos θ, a * Real.sin θ) - ψ_bar n) ^ 2)
          (Set.Ioc (-Real.pi) Real.pi) := (hψa_c.pow 2).integrableOn_Ioc
      have hfg : IntegrableOn
          (fun θ => (angG θ) ^ 3 * (ψ n (a * Real.cos θ, a * Real.sin θ) - ψ_bar n))
          (Set.Ioc (-Real.pi) Real.pi) :=
        hψa_c.integrableOn_Ioc.bdd_mul (c := 8) (measurable_angG.pow_const 3).aestronglyMeasurable
          (Eventually.of_forall fun θ => by
            unfold angG; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
      have hraw := integral_mul_sq_le hf2 hg2 hfg
      have hEq : (fun θ => ((angG θ) ^ 3) ^ 2) = fun θ => (angG θ) ^ 6 := by ext θ; ring
      rwa [hEq] at hraw
    rw [integral_angG_pow6] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (trace_poincare_disk ha_pos (hψ_test n).1) (by positivity))
  have htrace_lim : (12 * η0 * U * R / (hMin ^ 2 * r) - 9 * Real.pi * p_bar_a) ^ 2 ≤
      (65 * Real.pi) * (∫ z in openDisk2D a, sqNorm2 (gp_tilde z)) := by
    refine le_of_tendsto_of_tendsto'
      ((hIb_tendsto.sub (hψ_bar_tendsto.const_mul (9 * Real.pi))).pow 2)
      ((hgrad_set_tendsto (measurableSet_openDisk2D a) hsub_Ba).const_mul (65 * Real.pi))
      htrace_n
  have hpbar_err : |9 * Real.pi * p_bar_a - 12 * η0 * U * R / (hMin ^ 2 * r)| ≤
      (153 / 2) * Real.pi * (η0 * U * R / hMin ^ 2) / r ^ 2 := by
    have hsq1 : (9 * Real.pi * p_bar_a - 12 * η0 * U * R / (hMin ^ 2 * r)) ^ 2 ≤
        ((153 / 2) * Real.pi * (η0 * U * R / hMin ^ 2) / r ^ 2) ^ 2 := by
      have h1 : (9 * Real.pi * p_bar_a - 12 * η0 * U * R / (hMin ^ 2 * r)) ^ 2 ≤
          (65 * Real.pi) * (90 * Real.pi * (η0 ^ 2 * U ^ 2 * R ^ 2 / hMin ^ 4) / r ^ 4) := by
        have : (9 * Real.pi * p_bar_a - 12 * η0 * U * R / (hMin ^ 2 * r)) ^ 2 =
            (12 * η0 * U * R / (hMin ^ 2 * r) - 9 * Real.pi * p_bar_a) ^ 2 := by ring
        rw [this]
        exact htrace_lim.trans (mul_le_mul_of_nonneg_left hgrad_Ba (by positivity))
      refine h1.trans ?_
      have hdiff : ((153 / 2) * Real.pi * (η0 * U * R / hMin ^ 2) / r ^ 2) ^ 2 -
          (65 * Real.pi) * (90 * Real.pi * (η0 ^ 2 * U ^ 2 * R ^ 2 / hMin ^ 4) / r ^ 4) =
          (9 / 4) * (Real.pi * η0 * U * R) ^ 2 / (hMin ^ 4 * r ^ 4) := by
        field_simp [hh.ne', hr_pos.ne']; ring
      have : 0 ≤ (9 / 4) * (Real.pi * η0 * U * R) ^ 2 / (hMin ^ 4 * r ^ 4) := by positivity
      linarith
    have hrhs_nn : 0 ≤ (153 / 2) * Real.pi * (η0 * U * R / hMin ^ 2) / r ^ 2 := by positivity
    rw [← sq_abs] at hsq1
    nlinarith [abs_nonneg (9 * Real.pi * p_bar_a - 12 * η0 * U * R / (hMin ^ 2 * r))]
  have hBa_load_err :
      |(∫ z in openDisk2D a, p_tilde z) -
        (4 / 3) * (1 - 1 / r) ^ 2 * (η0 * U * R ^ 3 / hMin ^ 2) / r| ≤
        (17 / 2) * Real.pi * (η0 * U * R ^ 3 / hMin ^ 2) / r ^ 2 := by
    have hrew : (∫ z in openDisk2D a, p_tilde z) -
        (4 / 3) * (1 - 1 / r) ^ 2 * (η0 * U * R ^ 3 / hMin ^ 2) / r =
        (a ^ 2 / 9) * (9 * Real.pi * p_bar_a - 12 * η0 * U * R / (hMin ^ 2 * r)) := by
      have ha_eq : (4 / 3) * (1 - 1 / r) ^ 2 * (η0 * U * R ^ 3 / hMin ^ 2) / r =
          (a ^ 2 / 9) * (12 * η0 * U * R / (hMin ^ 2 * r)) := by
        dsimp only [a]; field_simp [hh.ne', hr_pos.ne']; ring
      have hp_eq : (a ^ 2 / 9) * (9 * Real.pi * p_bar_a) = ∫ z in openDisk2D a, p_tilde z := by
        dsimp only [p_bar_a]; field_simp [Real.pi_pos.ne', ha_pos.ne']
      rw [mul_sub, hp_eq, ha_eq]
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < a ^ 2 / 9)]
    have ha2_le : a ^ 2 / 9 ≤ R ^ 2 / 9 := by nlinarith
    calc (a ^ 2 / 9) * |9 * Real.pi * p_bar_a - 12 * η0 * U * R / (hMin ^ 2 * r)|
        ≤ (R ^ 2 / 9) * ((153 / 2) * Real.pi * (η0 * U * R / hMin ^ 2) / r ^ 2) :=
          mul_le_mul ha2_le hpbar_err (abs_nonneg _) (by positivity)
      _ = (17 / 2) * Real.pi * (η0 * U * R ^ 3 / hMin ^ 2) / r ^ 2 := by
          field_simp [hh.ne', hr_pos.ne']; ring
  -- Step 4: Annulus load bound |∫_{A_δ} p_tilde| ≤ 8π (η0 U R³ / hMin²) / r²
  have hAnn_n : ∀ n : ℕ,
      (∫ z in annulus2D a R, ψ n z) ^ 2 ≤
        ((2 / 3) * Real.pi * R ^ 4 / r ^ 3) *
          (∫ z in annulus2D a R, sqNorm2 (grad2 (ψ n) z)) :=
    fun n => shrouded_annulus_ibp_bound hR hr (hψ_test n)
  have hAnn_lim : (∫ z in annulus2D a R, p_tilde z) ^ 2 ≤
      ((2 / 3) * Real.pi * R ^ 4 / r ^ 3) *
        (∫ z in annulus2D a R, sqNorm2 (gp_tilde z)) :=
    le_of_tendsto_of_tendsto'
      ((hψ_tendsto_set (measurableSet_annulus2D a R) hsub_A).pow 2)
      ((hgrad_set_tendsto (measurableSet_annulus2D a R) hsub_A).const_mul _)
      hAnn_n
  have hAnn_err : |∫ z in annulus2D a R, p_tilde z| ≤
      8 * Real.pi * (η0 * U * R ^ 3 / hMin ^ 2) / r ^ 2 := by
    have hsq1 : (∫ z in annulus2D a R, p_tilde z) ^ 2 ≤
        (8 * Real.pi * (η0 * U * R ^ 3 / hMin ^ 2) / r ^ 2) ^ 2 := by
      have h1 := hAnn_lim.trans (mul_le_mul_of_nonneg_left hgrad_A (by positivity))
      refine h1.trans ?_
      have hdiff : (8 * Real.pi * (η0 * U * R ^ 3 / hMin ^ 2) / r ^ 2) ^ 2 -
          ((2 / 3) * Real.pi * R ^ 4 / r ^ 3) *
            (90 * Real.pi * (η0 ^ 2 * U ^ 2 * R ^ 2 / hMin ^ 4) / r) =
          4 * (Real.pi * η0 * U * R ^ 3) ^ 2 / (hMin ^ 4 * r ^ 4) := by
        field_simp [hh.ne', hr_pos.ne']; ring
      have : 0 ≤ 4 * (Real.pi * η0 * U * R ^ 3) ^ 2 / (hMin ^ 4 * r ^ 4) := by positivity
      linarith
    have hrhs_nn : 0 ≤ 8 * Real.pi * (η0 * U * R ^ 3 / hMin ^ 2) / r ^ 2 := by positivity
    rw [← sq_abs] at hsq1
    nlinarith [abs_nonneg (∫ z in annulus2D a R, p_tilde z)]
  -- Step 5: Combine inner disk and annulus load estimates
  have hp_int : IntegrableOn p_tilde Ω := hLIN.h01.1.integrable one_le_two
  have hW_split : load2D Ω p_tilde =
      (∫ z in openDisk2D a, p_tilde z) + (∫ z in annulus2D a R, p_tilde z) := by
    unfold load2D
    have hunion : Ω = openDisk2D a ∪ annulus2D a R :=
      (openDisk2D_union_annulus2D_of_nonneg ha_pos.le ha_lt_R.le).symm
    conv_lhs => rw [hunion]
    exact setIntegral_union (disjoint_openDisk2D_annulus2D a R) (measurableSet_annulus2D a R)
      (hp_int.mono_set hsub_Ba) (hp_int.mono_set hsub_A)
  let C0 : ℝ := (η0 * U * R ^ 3 / hMin ^ 2) / r ^ 2
  have hC0_pos : 0 < C0 := by dsimp [C0]; positivity
  have hmid_err : |(4 / 3) * (1 - 1 / r) ^ 2 * (η0 * U * R ^ 3 / hMin ^ 2) / r -
      (4 / 3) * (η0 * U * R ^ 3 / hMin ^ 2) / r| ≤ (8 / 3) * C0 := by
    have hEq : (4 / 3) * (1 - 1 / r) ^ 2 * (η0 * U * R ^ 3 / hMin ^ 2) / r -
        (4 / 3) * (η0 * U * R ^ 3 / hMin ^ 2) / r =
        -((4 / 3) * ((2 * r - 1) / r) * C0) := by
      dsimp [C0]; field_simp [hh.ne', hr_pos.ne']; ring
    rw [hEq, abs_neg]
    have hpos_f : 0 < (2 * r - 1) / r := div_pos (by linarith) hr_pos
    rw [abs_of_pos (by positivity)]
    have hle2 : (2 * r - 1) / r ≤ 2 := (div_le_iff₀ hr_pos).mpr (by linarith)
    nlinarith
  have htri : |load2D Ω p_tilde - (4 / 3) * (η0 * U * R ^ 3 / hMin ^ 2) / r| ≤
      |(∫ z in openDisk2D a, p_tilde z) -
        (4 / 3) * (1 - 1 / r) ^ 2 * (η0 * U * R ^ 3 / hMin ^ 2) / r| +
      |(4 / 3) * (1 - 1 / r) ^ 2 * (η0 * U * R ^ 3 / hMin ^ 2) / r -
        (4 / 3) * (η0 * U * R ^ 3 / hMin ^ 2) / r| +
      |∫ z in annulus2D a R, p_tilde z| := by
    rw [hW_split]
    have h1 := abs_add_le
      (((∫ z in openDisk2D a, p_tilde z) -
          (4 / 3) * (1 - 1 / r) ^ 2 * (η0 * U * R ^ 3 / hMin ^ 2) / r) +
        ((4 / 3) * (1 - 1 / r) ^ 2 * (η0 * U * R ^ 3 / hMin ^ 2) / r -
          (4 / 3) * (η0 * U * R ^ 3 / hMin ^ 2) / r))
      (∫ z in annulus2D a R, p_tilde z)
    have h2 := abs_add_le
      ((∫ z in openDisk2D a, p_tilde z) -
        (4 / 3) * (1 - 1 / r) ^ 2 * (η0 * U * R ^ 3 / hMin ^ 2) / r)
      ((4 / 3) * (1 - 1 / r) ^ 2 * (η0 * U * R ^ 3 / hMin ^ 2) / r -
        (4 / 3) * (η0 * U * R ^ 3 / hMin ^ 2) / r)
    have hEq : ((∫ z in openDisk2D a, p_tilde z) + (∫ z in annulus2D a R, p_tilde z)) -
        (4 / 3) * (η0 * U * R ^ 3 / hMin ^ 2) / r =
        (((∫ z in openDisk2D a, p_tilde z) -
            (4 / 3) * (1 - 1 / r) ^ 2 * (η0 * U * R ^ 3 / hMin ^ 2) / r) +
          ((4 / 3) * (1 - 1 / r) ^ 2 * (η0 * U * R ^ 3 / hMin ^ 2) / r -
            (4 / 3) * (η0 * U * R ^ 3 / hMin ^ 2) / r)) +
        (∫ z in annulus2D a R, p_tilde z) := by ring
    rw [hEq]
    linarith
  have hpi315 : Real.pi < (315 : ℝ) / 100 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    exact this
  have hcoeff : ((17 / 2) * Real.pi + (8 / 3) + 8 * Real.pi) * C0 ≤ 58 * C0 := by
    have : (17 / 2) * Real.pi + (8 / 3) + 8 * Real.pi ≤ 58 := by linarith
    exact mul_le_mul_of_nonneg_right this hC0_pos.le
  have hsum_bd : |(∫ z in openDisk2D a, p_tilde z) -
        (4 / 3) * (1 - 1 / r) ^ 2 * (η0 * U * R ^ 3 / hMin ^ 2) / r| +
      |(4 / 3) * (1 - 1 / r) ^ 2 * (η0 * U * R ^ 3 / hMin ^ 2) / r -
        (4 / 3) * (η0 * U * R ^ 3 / hMin ^ 2) / r| +
      |∫ z in annulus2D a R, p_tilde z| ≤
      ((17 / 2) * Real.pi + (8 / 3) + 8 * Real.pi) * C0 := by
    have h1 : (17 / 2) * Real.pi * (η0 * U * R ^ 3 / hMin ^ 2) / r ^ 2 =
        (17 / 2) * Real.pi * C0 := by dsimp [C0]; ring
    have h2 : 8 * Real.pi * (η0 * U * R ^ 3 / hMin ^ 2) / r ^ 2 =
        8 * Real.pi * C0 := by dsimp [C0]; ring
    rw [h1] at hBa_load_err
    rw [h2] at hAnn_err
    linarith
  have hfinal : 58 * C0 = 58 * (η0 * U * R ^ 3 / hMin ^ 2) / r ^ 2 := by dsimp [C0]; ring
  linarith

/-- **Theorem 3(3)(c) (Order-sharp 2D Stribeck collapse on a circular disk, eqs. (22)–(23)):**
On `B_R(0)` with the shrouded deep-pocket texture `shroudedDiskH R hMin r` (`r ≥ 4`), any
linear incompressible solution `p̃ = p - p_a ∈ H_0^1(B_R)` satisfies:
1. Uniform lower bound `p̃ ≥ -24 η_0 U R / h_min²` a.e. in `B_R`;
2. Friction bound `F ≤ 10π (η_0 U R² / h_min) / r`;
3. Load estimate `|W - (4/3)(η_0 U R³ / h_min²)/r| ≤ 58 (η_0 U R³ / h_min²) / r²`;
4. For `r ≥ 88`: `W ≥ (2/3)(η_0 U R³ / h_min²)/r > 0` and
   `S_{2D} = F² / (η_0 U √(π R²) W) ≤ 150 π^{3/2} / r`. -/
theorem thm3_3c_2D_disk_collapse
    {R η0 U hMin r : ℝ} (hR : 0 < R) (hη : 0 < η0) (hU : 0 < U) (hh : 0 < hMin) (hr : 4 ≤ r)
    {p_tilde : E2 → ℝ} {gp_tilde : E2 → E2}
    (hLIN : IsLinearReynolds (openDisk2D R) η0 (shroudedDiskH R hMin r) U p_tilde gp_tilde)
    (hTrunc : HasStampacchiaTrunc (openDisk2D R))
    (hFR : HasFlemingRishel2D (openDisk2D R)) :
    let h := shroudedDiskH R hMin r
    let F := runnerFriction2D (openDisk2D R) η0 h U (fun _ => 1) gp_tilde
    let W := load2D (openDisk2D R) p_tilde
    (∀ᵐ z ∂(volume.restrict (openDisk2D R)), -24 * η0 * U * R / hMin ^ 2 ≤ p_tilde z) ∧
    F ≤ 10 * Real.pi * (η0 * U * R ^ 2 / hMin) / r ∧
    |W - (4 / 3) * (η0 * U * R ^ 3 / hMin ^ 2) / r| ≤
      58 * (η0 * U * R ^ 3 / hMin ^ 2) / r ^ 2 ∧
    (88 ≤ r →
      (2 / 3) * (η0 * U * R ^ 3 / hMin ^ 2) / r ≤ W ∧
      0 < W ∧
      F ^ 2 / (η0 * U * Real.sqrt (area2 (openDisk2D R)) * W) ≤
        150 * Real.pi ^ ((3 : ℝ) / 2) / r) := by
  have hlow := stampacchia_lower_bound hR hη hU hh hr hLIN hTrunc hFR
  obtain ⟨hF_nn, hF_le, hgrad_Ba, hgrad_A⟩ :=
    shrouded_friction_and_energy hR hη hU hh hr hLIN
  have hW_est := shrouded_load_estimate hR hη hU hh hr hLIN hgrad_Ba hgrad_A
  refine ⟨hlow, hF_le, hW_est, ?_⟩
  intro hr88
  have hr_pos : 0 < r := by linarith
  let K : ℝ := η0 * U * R ^ 3 / hMin ^ 2
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let W := load2D (openDisk2D R) p_tilde
  let F := runnerFriction2D (openDisk2D R) η0 (shroudedDiskH R hMin r) U (fun _ => 1) gp_tilde
  have hW_lower : (2 / 3) * K / r ≤ W := by
    have h1 : -(58 * K / r ^ 2) ≤ W - (4 / 3) * K / r := (abs_le.mp hW_est).1
    have hdiff : (4 / 3) * K / r - 58 * K / r ^ 2 - (2 / 3) * K / r =
        K * (2 * r - 174) / (3 * r ^ 2) := by
      field_simp [hr_pos.ne']; ring
    have hnn : 0 ≤ K * (2 * r - 174) / (3 * r ^ 2) := by
      have : 0 ≤ 2 * r - 174 := by linarith
      positivity
    linarith
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_lower
  refine ⟨hW_lower, hW_pos, ?_⟩
  have harea_sqrt : Real.sqrt (area2 (openDisk2D R)) = Real.sqrt Real.pi * R := by
    rw [area2_openDisk2D hR, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hR.le]
  rw [harea_sqrt]
  have hF_sq : F ^ 2 ≤ (10 * Real.pi * (η0 * U * R ^ 2 / hMin) / r) ^ 2 := by
    nlinarith
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hden_le : η0 * U * (Real.sqrt Real.pi * R) * ((2 / 3) * K / r) ≤
      η0 * U * (Real.sqrt Real.pi * R) * W :=
    mul_le_mul_of_nonneg_left hW_lower (by positivity)
  have hden_pos : 0 < η0 * U * (Real.sqrt Real.pi * R) * ((2 / 3) * K / r) := by positivity
  have hpi32 : Real.pi ^ 2 / Real.sqrt Real.pi = Real.pi ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast Real.pi 2, Real.sqrt_eq_rpow, ← Real.rpow_sub Real.pi_pos]
    norm_num
  calc F ^ 2 / (η0 * U * (Real.sqrt Real.pi * R) * W)
      ≤ (10 * Real.pi * (η0 * U * R ^ 2 / hMin) / r) ^ 2 /
          (η0 * U * (Real.sqrt Real.pi * R) * W) :=
        div_le_div_of_nonneg_right hF_sq (by positivity)
    _ ≤ (10 * Real.pi * (η0 * U * R ^ 2 / hMin) / r) ^ 2 /
          (η0 * U * (Real.sqrt Real.pi * R) * ((2 / 3) * K / r)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
    _ = 150 * (Real.pi ^ 2 / Real.sqrt Real.pi) / r := by
        dsimp [K]
        field_simp [hη.ne', hU.ne', hR.ne', hh.ne', hr_pos.ne', hsqrt_pi_pos.ne']
        ring
    _ = 150 * Real.pi ^ ((3 : ℝ) / 2) / r := by rw [hpi32]

end LubricationLaws
