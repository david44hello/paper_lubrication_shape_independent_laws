-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LubricationLaws.Defs
public import LubricationLaws.Proofs.H01Calculus
public import LubricationLaws.Proofs.Thm1_HilbertSphere
public import LubricationLaws.Proofs.Thm2_LoadCeiling

/-!
# Theorem 3 (Parts 1, 2, 3a): Weighted Squeeze Isoperimetry, 2D/1D Stribeck `1/r` Floors, and Exact 1D Two-Level Floor `3`

Proves Steps 3.1–3.4 of `manuscript.tex`:
- Theorem 3(1): `T_h(Ω) ≤ (A / (4π)) ∫_Ω h⁻³ dA` and `W_sq ≤ (3 η_0 V A / π) ∫_Ω h⁻³ dA`.
- Theorem 3(2): Cubic chord-moment factor `C(r) ∈ [1, r²)` (`r > 1`) and explicit 2D Stribeck
  floor `|W| ≤ (κ(r, θ_min) / θ_min^{3/2}) F² / (η_0 U √A)`, ratio form, and full-film `r ≥ 2`
  floor `16 √π / (9 √C(r)) > 16 √π / (9 r)` (giving `≥ 2.652` at `r = 2`).
- Theorem 3(3)(a): 1D universal `1/r` Stribeck floor, exact 1D two-level SOS floor `3`
  uniquely attained at `(r = 5/2, ε = 2/27)`, and large-`r` global minimum asymptote `→ 4`.
-/

@[expose] public section

namespace LubricationLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-! ### Private Measure-Theoretic and Algebraic Helpers -/

private theorem integral_mul_sq_le_sq_mul_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ) (hg2 : Integrable (fun x => (g x) ^ 2) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  have hfg : Integrable (fun x => f x * g x) μ := by
    refine (hf2.fun_add hg2).mono'
      (hf_meas.mul hg_meas : AEStronglyMeasurable (fun x => f x * g x) μ)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x),
      mul_nonneg (abs_nonneg (f x)) (abs_nonneg (g x))]
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, (g x) ^ 2 ∂μ
  have hC_nn : 0 ≤ C := integral_nonneg (fun x => sq_nonneg (g x))
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    intro t
    have h2t : Integrable (fun x => (2 * t) * (f x * g x)) μ := hfg.const_mul (2 * t)
    have h1 : Integrable (fun x => (f x) ^ 2 - (2 * t) * (f x * g x)) μ := hf2.sub' h2t
    have h2 : Integrable (fun x => t ^ 2 * (g x) ^ 2) μ := hg2.const_mul (t ^ 2)
    have heq : (fun x => (f x - t * g x) ^ 2) =
        (fun x => ((f x) ^ 2 - (2 * t) * (f x * g x)) + t ^ 2 * (g x) ^ 2) := by
      ext x; ring
    have h0 : 0 ≤ ∫ x, (f x - t * g x) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
    rw [heq, integral_add h1 h2, integral_sub hf2 h2t, integral_const_mul,
      integral_const_mul] at h0
    linarith
  by_cases hC0 : C = 0
  · by_cases hB0 : B = 0
    · rw [hB0, hC0]; norm_num
    · exfalso
      have hsub := hquad ((A + 1) / (2 * B))
      rw [hC0, mul_zero, add_zero] at hsub
      have hsimp : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by
        field_simp [hB0]
      linarith
  · have hmul : 0 ≤ (A - 2 * (B / C) * B + (B / C) ^ 2 * C) * C :=
      mul_nonneg (hquad (B / C)) hC_nn
    have hid : (A - 2 * (B / C) * B + (B / C) ^ 2 * C) * C = A * C - B ^ 2 := by
      field_simp [hC0]; ring
    linarith

private theorem weighted_cauchy_schwarz {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {h G : α → ℝ} {hMin r : ℝ}
    (hh_pos : 0 < hMin) (_hr : 1 ≤ r)
    (hh_meas : AEStronglyMeasurable h μ)
    (hh_bounds : ∀ᵐ x ∂μ, hMin ≤ h x ∧ h x ≤ r * hMin)
    (hG_meas : AEStronglyMeasurable G μ)
    (hG2 : Integrable (fun x => (G x) ^ 2) μ) :
    Integrable (fun x => (h x) ^ 3 * (G x) ^ 2) μ ∧
    (∫ x, G x ∂μ) ^ 2 ≤ (∫ x, (h x) ^ 3 * (G x) ^ 2 ∂μ) * (∫ x, (h x)⁻¹ ^ 3 ∂μ) := by
  have hh3G2_int : Integrable (fun x => (h x) ^ 3 * (G x) ^ 2) μ := by
    refine (hG2.const_mul ((r * hMin) ^ 3)).mono'
      ((hh_meas.pow 3).mul (hG_meas.pow 2) : AEStronglyMeasurable (fun x => (h x) ^ 3 * (G x) ^ 2) μ)
      ?_
    filter_upwards [hh_bounds] with x hx
    have hx_pos : 0 < h x := lt_of_lt_of_le hh_pos hx.1
    have hnn : 0 ≤ (h x) ^ 3 * (G x) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx_pos.le hx.2 3) (sq_nonneg (G x))
  have hinv3_int : Integrable (fun x => (h x)⁻¹ ^ 3) μ := by
    refine (integrable_const (hMin⁻¹ ^ 3)).mono' (hh_meas.inv₀.pow 3) ?_
    filter_upwards [hh_bounds] with x hx
    have hx_pos : 0 < h x := lt_of_lt_of_le hh_pos hx.1
    have hinv_le : (h x)⁻¹ ≤ hMin⁻¹ := inv_anti₀ hh_pos hx.1
    have hinv_nn : 0 ≤ (h x)⁻¹ := inv_nonneg.mpr hx_pos.le
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hinv_nn 3)]
    exact pow_le_pow_left₀ hinv_nn hinv_le 3
  refine ⟨hh3G2_int, ?_⟩
  set f : α → ℝ := fun x => Real.sqrt ((h x) ^ 3) * G x
  set g : α → ℝ := fun x => Real.sqrt ((h x)⁻¹ ^ 3)
  have hf_meas : AEStronglyMeasurable f μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable (hh_meas.pow 3)).mul hG_meas
  have hg_meas : AEStronglyMeasurable g μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (hh_meas.inv₀.pow 3)
  have hf2_ae : (fun x => (h x) ^ 3 * (G x) ^ 2) =ᵐ[μ] (fun x => (f x) ^ 2) := by
    filter_upwards [hh_bounds] with x hx
    have hx_pos : 0 < h x := lt_of_lt_of_le hh_pos hx.1
    dsimp only [f]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hg2_ae : (fun x => (h x)⁻¹ ^ 3) =ᵐ[μ] (fun x => (g x) ^ 2) := by
    filter_upwards [hh_bounds] with x hx
    have hx_pos : 0 < h x := lt_of_lt_of_le hh_pos hx.1
    dsimp only [g]
    rw [Real.sq_sqrt (by positivity)]
  have hfg_ae : G =ᵐ[μ] (fun x => f x * g x) := by
    filter_upwards [hh_bounds] with x hx
    have hx_pos : 0 < h x := lt_of_lt_of_le hh_pos hx.1
    have hx_ne : h x ≠ 0 := hx_pos.ne'
    dsimp only [f, g]
    have hmul1 : (h x) ^ 3 * (h x)⁻¹ ^ 3 = 1 := by
      field_simp [hx_ne]
    calc G x = 1 * G x := (one_mul _).symm
      _ = Real.sqrt ((h x) ^ 3 * (h x)⁻¹ ^ 3) * G x := by rw [hmul1, Real.sqrt_one]
      _ = (Real.sqrt ((h x) ^ 3) * Real.sqrt ((h x)⁻¹ ^ 3)) * G x := by
          rw [Real.sqrt_mul (by positivity)]
      _ = Real.sqrt ((h x) ^ 3) * G x * Real.sqrt ((h x)⁻¹ ^ 3) := by ring
  have hf2_int : Integrable (fun x => (f x) ^ 2) μ := hh3G2_int.congr hf2_ae
  have hg2_int : Integrable (fun x => (g x) ^ 2) μ := hinv3_int.congr hg2_ae
  have hcs := integral_mul_sq_le_sq_mul_sq hf_meas hg_meas hf2_int hg2_int
  rwa [← integral_congr_ae hfg_ae, ← integral_congr_ae hf2_ae, ← integral_congr_ae hg2_ae] at hcs

/-- **Theorem 3(1) (Weighted 2D Fleming–Rishel squeeze-film isoperimetry, eq. (17)):**
Under `HasFlemingRishel2D Ω`, `T_h(Ω) ≤ (A / (4π)) ∫_Ω h⁻³ dA` and
`W_sq ≤ (3 η_0 V A / π) ∫_Ω h⁻³ dA` for `V > 0, η_0 > 0`. -/
theorem thm3_1_weighted_squeeze
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {h : E2 → ℝ} {hMin r η0 V : ℝ}
    (hh : FilmBounds Ω h hMin r) (hη : 0 < η0) (hV : 0 < V)
    {ψ_h : E2 → ℝ} {gψ_h : E2 → E2}
    (hSQ : IsSqueezeTorsion Ω h ψ_h gψ_h)
    (hFR : HasFlemingRishel2D Ω) :
    weightedTorsion Ω ψ_h ≤ (area2 Ω / (4 * Real.pi)) * (∫ z in Ω, (h z)⁻¹ ^ 3) ∧
    squeezeLoad Ω η0 V ψ_h ≤ (3 * η0 * V * area2 Ω / Real.pi) * (∫ z in Ω, (h z)⁻¹ ^ 3) := by
  have : Fact (volume Ω < ⊤) := ⟨hΩ.measure_lt_top⟩
  have hweak := hSQ.weak_eq ψ_h gψ_h hSQ.h01
  have hT_eq : weightedTorsion Ω ψ_h = ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gψ_h z) := by
    unfold weightedTorsion
    rw [← hweak]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    unfold dot2 sqNorm2; ring
  have hT_nn : 0 ≤ weightedTorsion Ω ψ_h := by
    rw [hT_eq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hh.ae_bounds] with z hz
    have hz_pos : 0 < h z := lt_of_lt_of_le hh.hMin_pos hz.1
    have hsq_nn : 0 ≤ sqNorm2 (gψ_h z) := by unfold sqNorm2; positivity
    positivity
  have hinv3_nn : 0 ≤ ∫ z in Ω, (h z)⁻¹ ^ 3 := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hh.ae_bounds] with z hz
    have hz_pos : 0 < h z := lt_of_lt_of_le hh.hMin_pos hz.1
    positivity
  have hA_pos : 0 < area2 Ω := hΩ.area_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hψ2_nn : 0 ≤ ∫ z in Ω, (ψ_h z) ^ 2 := integral_nonneg (fun z => sq_nonneg _)
  have hT_le1 : weightedTorsion Ω ψ_h ≤
      Real.sqrt (area2 Ω) * Real.sqrt (∫ z in Ω, (ψ_h z) ^ 2) := by
    calc weightedTorsion Ω ψ_h
        ≤ |weightedTorsion Ω ψ_h| := le_abs_self _
      _ ≤ ∫ z in Ω, |ψ_h z| := abs_integral_le_integral_abs
      _ ≤ Real.sqrt ((volume.restrict Ω).real Set.univ) *
            Real.sqrt (∫ z in Ω, (ψ_h z) ^ 2) :=
          integral_abs_le_sqrt_mul_sqrt_sq hSQ.h01.1
      _ = Real.sqrt (area2 Ω) * Real.sqrt (∫ z in Ω, (ψ_h z) ^ 2) := by
          rw [measureReal_restrict_apply_univ]; rfl
  have hT_sq : (weightedTorsion Ω ψ_h) ^ 2 ≤ area2 Ω * (∫ z in Ω, (ψ_h z) ^ 2) := by
    calc (weightedTorsion Ω ψ_h) ^ 2
        ≤ (Real.sqrt (area2 Ω) * Real.sqrt (∫ z in Ω, (ψ_h z) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ hT_nn hT_le1 2
      _ = (Real.sqrt (area2 Ω)) ^ 2 * (Real.sqrt (∫ z in Ω, (ψ_h z) ^ 2)) ^ 2 := by ring
      _ = area2 Ω * (∫ z in Ω, (ψ_h z) ^ 2) := by
          rw [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hψ2_nn]
  have hfr := hFR ψ_h gψ_h hSQ.h01
  have hG_meas : AEStronglyMeasurable (fun z => norm2 (gψ_h z)) (volume.restrict Ω) := by
    unfold norm2 sqNorm2
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      ((hSQ.h01.2.1.aestronglyMeasurable.pow 2).add (hSQ.h01.2.2.1.aestronglyMeasurable.pow 2))
  have hG2_eq : (fun z => (norm2 (gψ_h z)) ^ 2) = (fun z => sqNorm2 (gψ_h z)) := by
    ext z; unfold norm2
    exact Real.sq_sqrt (by unfold sqNorm2; positivity)
  have hG2_int : Integrable (fun z => (norm2 (gψ_h z)) ^ 2) (volume.restrict Ω) := by
    rw [hG2_eq]
    exact hSQ.h01.2.1.integrable_sq.fun_add hSQ.h01.2.2.1.integrable_sq
  have hcs := (weighted_cauchy_schwarz hh.hMin_pos hh.r_ge_one hh.aestronglyMeasurable
    hh.ae_bounds hG_meas hG2_int).2
  simp_rw [congr_fun hG2_eq] at hcs
  rw [← hT_eq] at hcs
  have hT_sq2 : (weightedTorsion Ω ψ_h) ^ 2 ≤
      ((area2 Ω / (4 * Real.pi)) * (∫ z in Ω, (h z)⁻¹ ^ 3)) * weightedTorsion Ω ψ_h := by
    calc (weightedTorsion Ω ψ_h) ^ 2
        ≤ area2 Ω * (∫ z in Ω, (ψ_h z) ^ 2) := hT_sq
      _ ≤ area2 Ω * ((1 / (4 * Real.pi)) * (∫ z in Ω, norm2 (gψ_h z)) ^ 2) :=
          mul_le_mul_of_nonneg_left hfr hA_pos.le
      _ ≤ area2 Ω * ((1 / (4 * Real.pi)) *
            (weightedTorsion Ω ψ_h * (∫ z in Ω, (h z)⁻¹ ^ 3))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcs (by positivity)) hA_pos.le
      _ = ((area2 Ω / (4 * Real.pi)) * (∫ z in Ω, (h z)⁻¹ ^ 3)) * weightedTorsion Ω ψ_h := by
          ring
  have hT_bound : weightedTorsion Ω ψ_h ≤
      (area2 Ω / (4 * Real.pi)) * (∫ z in Ω, (h z)⁻¹ ^ 3) := by
    by_cases hT0 : weightedTorsion Ω ψ_h = 0
    · rw [hT0]; positivity
    · have hT_pos : 0 < weightedTorsion Ω ψ_h := lt_of_le_of_ne hT_nn (Ne.symm hT0)
      nlinarith
  refine ⟨hT_bound, ?_⟩
  unfold squeezeLoad
  calc 12 * η0 * V * weightedTorsion Ω ψ_h
      ≤ 12 * η0 * V * ((area2 Ω / (4 * Real.pi)) * (∫ z in Ω, (h z)⁻¹ ^ 3)) :=
        mul_le_mul_of_nonneg_left hT_bound (by positivity)
    _ = (3 * η0 * V * area2 Ω / Real.pi) * (∫ z in Ω, (h z)⁻¹ ^ 3) := by ring

/-- Cubic chord-moment factor bounds: `1 ≤ C(r)` for `r ≥ 1`, `C(r) < r²` for `r > 1`, and
`∫_Ω h⁻³ ≤ (C(r) / A²) (∫_Ω h⁻¹)³`. -/
theorem cubicChordC_bounds {r : ℝ} (hr : 1 ≤ r) :
    1 ≤ cubicChordC r ∧ (1 < r → cubicChordC r < r ^ 2) := by
  have hr0 : 0 < r := by linarith
  have hden : 0 < 27 * r ^ 2 * (r + 1) ^ 2 := by positivity
  constructor
  · unfold cubicChordC
    rw [le_div_iff₀ hden]
    have hid : 4 * (r ^ 2 + r + 1) ^ 3 - 1 * (27 * r ^ 2 * (r + 1) ^ 2) =
        (r - 1) ^ 2 * (4 * r ^ 4 + 20 * r ^ 3 + 33 * r ^ 2 + 20 * r + 4) := by ring
    have hpos : 0 ≤ (r - 1) ^ 2 * (4 * r ^ 4 + 20 * r ^ 3 + 33 * r ^ 2 + 20 * r + 4) := by
      positivity
    linarith
  · intro hr1
    unfold cubicChordC
    rw [div_lt_iff₀ hden]
    have hid : r ^ 2 * (27 * r ^ 2 * (r + 1) ^ 2) - 4 * (r ^ 2 + r + 1) ^ 3 =
        (r - 1) * (23 * r ^ 5 + 65 * r ^ 4 + 68 * r ^ 3 + 40 * r ^ 2 + 16 * r + 4) := by ring
    have hsub : 0 < r - 1 := by linarith
    have hpoly : 0 < 23 * r ^ 5 + 65 * r ^ 4 + 68 * r ^ 3 + 40 * r ^ 2 + 16 * r + 4 := by
      positivity
    have hpos : 0 < (r - 1) * (23 * r ^ 5 + 65 * r ^ 4 + 68 * r ^ 3 + 40 * r ^ 2 + 16 * r + 4) :=
      mul_pos hsub hpoly
    linarith

private theorem integral_inv_cube_le_cubicChordC {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    (hμ : 0 < μ.real Set.univ)
    {h : α → ℝ} {hMin r : ℝ}
    (hh_pos : 0 < hMin) (hr : 1 ≤ r)
    (hh_meas : AEStronglyMeasurable h μ)
    (hh_bounds : ∀ᵐ x ∂μ, hMin ≤ h x ∧ h x ≤ r * hMin) :
    ∫ x, (h x)⁻¹ ^ 3 ∂μ ≤
      (cubicChordC r / (μ.real Set.univ) ^ 2) * (∫ x, (h x)⁻¹ ∂μ) ^ 3 := by
  have hr_pos : 0 < r := by linarith
  set a : ℝ := (r * hMin)⁻¹
  set b : ℝ := hMin⁻¹
  have ha_pos : 0 < a := by positivity
  have hb_eq : b = r * a := by
    dsimp only [a, b]
    field_simp [hh_pos.ne', hr_pos.ne']
  have hI1_int : Integrable (fun x => (h x)⁻¹) μ := by
    refine (integrable_const b).mono' hh_meas.inv₀ ?_
    filter_upwards [hh_bounds] with x hx
    have hx_pos : 0 < h x := lt_of_lt_of_le hh_pos hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx_pos.le)]
    exact inv_anti₀ hh_pos hx.1
  have hI3_int : Integrable (fun x => (h x)⁻¹ ^ 3) μ := by
    refine (integrable_const (b ^ 3)).mono' (hh_meas.inv₀.pow 3) ?_
    filter_upwards [hh_bounds] with x hx
    have hx_pos : 0 < h x := lt_of_lt_of_le hh_pos hx.1
    have hnn : 0 ≤ (h x)⁻¹ := inv_nonneg.mpr hx_pos.le
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn 3)]
    exact pow_le_pow_left₀ hnn (inv_anti₀ hh_pos hx.1) 3
  set A := μ.real Set.univ
  set I₁ := ∫ x, (h x)⁻¹ ∂μ
  set I₃ := ∫ x, (h x)⁻¹ ^ 3 ∂μ
  have hI1_nn : 0 ≤ I₁ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hh_bounds] with x hx
    exact inv_nonneg.mpr (lt_of_lt_of_le hh_pos hx.1).le
  set c₁ := a ^ 2 + a * b + b ^ 2
  set c₀ := a * b * (a + b)
  have hchord : I₃ ≤ c₁ * I₁ - A * c₀ := by
    have hrhs_int : Integrable (fun x => c₁ * (h x)⁻¹ - c₀) μ :=
      (hI1_int.const_mul c₁).sub' (integrable_const c₀)
    have hle : I₃ ≤ ∫ x, (c₁ * (h x)⁻¹ - c₀) ∂μ := by
      refine integral_mono_ae hI3_int hrhs_int ?_
      filter_upwards [hh_bounds] with x hx
      have hx_pos : 0 < h x := lt_of_lt_of_le hh_pos hx.1
      have hva : a ≤ (h x)⁻¹ := inv_anti₀ hx_pos hx.2
      have hvb : (h x)⁻¹ ≤ b := inv_anti₀ hh_pos hx.1
      have hprod : 0 ≤ ((h x)⁻¹ - a) * (b - (h x)⁻¹) * ((h x)⁻¹ + a + b) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have hid : (c₁ * (h x)⁻¹ - c₀) - (h x)⁻¹ ^ 3 =
          ((h x)⁻¹ - a) * (b - (h x)⁻¹) * ((h x)⁻¹ + a + b) := by
        dsimp only [c₁, c₀]; ring
      linarith
    rw [integral_sub (hI1_int.const_mul c₁) (integrable_const c₀),
      integral_const_mul, integral_const, smul_eq_mul] at hle
    exact hle
  suffices hbound : c₁ * I₁ - A * c₀ ≤ (cubicChordC r / A ^ 2) * I₁ ^ 3 from
    le_trans hchord hbound
  set D := 27 * r ^ 2 * (r + 1) ^ 2 * A ^ 2
  have hD_pos : 0 < D := by positivity
  have hrhs_eq : (cubicChordC r / A ^ 2) * I₁ ^ 3 =
      (4 * (r ^ 2 + r + 1) ^ 3 * I₁ ^ 3) / D := by
    dsimp only [cubicChordC, D]
    field_simp [hr_pos.ne', hμ.ne', (by linarith : r + 1 ≠ 0)]
  rw [hrhs_eq, le_div_iff₀ hD_pos]
  set S := r ^ 2 + r + 1
  set P := r * (r + 1)
  have hS_nn : 0 ≤ S := by positivity
  have hP_nn : 0 ≤ P := by positivity
  have hsos_nn : 0 ≤ (2 * S * I₁ - 3 * P * A * a) ^ 2 * (S * I₁ + 3 * P * A * a) := by
    positivity
  have hsos_id : 4 * (r ^ 2 + r + 1) ^ 3 * I₁ ^ 3 - (c₁ * I₁ - A * c₀) * D =
      (2 * S * I₁ - 3 * P * A * a) ^ 2 * (S * I₁ + 3 * P * A * a) := by
    dsimp only [c₁, c₀, D, S, P]
    rw [hb_eq]
    ring
  linarith

/-! ### Private Helpers for 2D and 1D Stribeck Floors -/

private theorem kirchhoffQ_eq_of_isoviscous {L : ConstitutiveLaw} (hIso : IsIsoviscous L)
    {s : ℝ} (hs : L.p_c ≤ s) : kirchhoffQ L s = s - L.p_a := by
  unfold kirchhoffQ
  have hcongr : Set.EqOn (fun t => L.η0 / L.η t) (fun _ => (1 : ℝ)) (Set.uIcc L.p_a s) := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    have htc : L.p_c ≤ t := by
      rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [L.pc_le_pa]
    dsimp only
    rw [hIso t htc, div_self L.η0_pos.ne']
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]

private theorem kirchhoffGrad_eq_of_isoviscous {L : ConstitutiveLaw} (hIso : IsIsoviscous L)
    {p : E2 → ℝ} {gp : E2 → E2} {z : E2} (hz : L.p_c ≤ p z) :
    kirchhoffGrad L p gp z = gp z := by
  unfold kirchhoffGrad
  rw [hIso (p z) hz, div_self L.η0_pos.ne', one_mul, one_mul, Prod.mk.eta]

private theorem kappaStribeck_pos {r θ_min : ℝ} (hr : 1 < r) (hθ : 0 < θ_min) :
    0 < kappaStribeck r θ_min := by
  have hC : 0 < cubicChordC r := lt_of_lt_of_le zero_lt_one (cubicChordC_bounds hr.le).1
  have hrsub : 0 < r - 1 := by linarith
  have hradd : 0 < r + 1 := by linarith
  have hβ : 0 < betaEff r θ_min := by unfold betaEff; positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold kappaStribeck
  split_ifs <;> positivity

private theorem kappaStribeck_one_of_two_le {r : ℝ} (hr : 2 ≤ r) :
    kappaStribeck r 1 = (9 / (16 * Real.sqrt Real.pi)) * Real.sqrt (cubicChordC r) := by
  have hge : 1 / 3 ≤ betaEff r 1 := by
    unfold betaEff
    have hden : 0 < (r + 1) ^ 2 := by positivity
    have heq : (3 / (1 : ℝ)) * ((r - 1) / (r + 1)) ^ 2 = 3 * (r - 1) ^ 2 / (r + 1) ^ 2 := by
      rw [div_pow]; ring
    rw [heq, le_div_iff₀ hden]
    have hr2 : 0 ≤ r - 2 := by linarith
    have hr21 : 0 ≤ 2 * r - 1 := by linarith
    have hnn : 0 ≤ (4 / (3 : ℝ)) * ((r - 2) * (2 * r - 1)) := by positivity
    have hid : 3 * (r - 1) ^ 2 - (1 / (3 : ℝ)) * (r + 1) ^ 2 =
        (4 / (3 : ℝ)) * ((r - 2) * (2 * r - 1)) := by ring
    linarith
  unfold kappaStribeck
  exact ite_eq_right (not_lt.mpr hge)

private theorem cubicChordC_two : cubicChordC 2 = 343 / 243 := by
  unfold cubicChordC; norm_num

private theorem stribeck_core_bound {r θ_min η0 U DC DP W F : ℝ}
    (hr : 1 ≤ r) (hθ_pos : 0 < θ_min) (hη_pos : 0 < η0) (hU_pos : 0 < U)
    (hDC_nn : 0 ≤ DC) (hDP_nn : 0 ≤ DP)
    (henergy : θ_min * DC + DP ≤ U * F)
    (hcassels : DP ≤ casselsRatio r * DC)
    (hW2 : W ^ 2 ≤ (3 * cubicChordC r / (η0 ^ 2 * U ^ 6)) * DC ^ 3 * DP) :
    |W| ≤ (Real.sqrt Real.pi * kappaStribeck r θ_min / θ_min ^ ((3 : ℝ) / 2)) *
      (F ^ 2 / (η0 * U)) := by
  have hC_pos : 0 < cubicChordC r := lt_of_lt_of_le zero_lt_one (cubicChordC_bounds hr).1
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hF_nn : 0 ≤ F := by
    have hUF : 0 ≤ U * F := le_trans (by positivity) henergy
    nlinarith
  have hβ_nn : 0 ≤ betaEff r θ_min := by
    unfold betaEff
    have : 0 < r + 1 := by linarith
    positivity
  have hκ_nn : 0 ≤ kappaStribeck r θ_min := by
    unfold kappaStribeck; split_ifs <;> positivity
  have hθ32_eq : θ_min ^ ((3 : ℝ) / 2) = θ_min * Real.sqrt θ_min := by
    calc θ_min ^ ((3 : ℝ) / 2) = θ_min ^ ((1 : ℝ) + 1 / 2) := by norm_num
      _ = θ_min ^ (1 : ℝ) * θ_min ^ ((1 : ℝ) / 2) := Real.rpow_add hθ_pos 1 (1 / 2)
      _ = θ_min * Real.sqrt θ_min := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
  have hθ32_pos : 0 < θ_min ^ ((3 : ℝ) / 2) := by rw [hθ32_eq]; positivity
  have hθ32_sq : (θ_min ^ ((3 : ℝ) / 2)) ^ 2 = θ_min ^ 3 := by
    rw [hθ32_eq, mul_pow, Real.sq_sqrt hθ_pos.le]; ring
  set RHS := (Real.sqrt Real.pi * kappaStribeck r θ_min / θ_min ^ ((3 : ℝ) / 2)) *
    (F ^ 2 / (η0 * U))
  have hRHS_nn : 0 ≤ RHS := by positivity
  suffices hsq : W ^ 2 ≤ RHS ^ 2 by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hRHS_nn]
    exact Real.sqrt_le_sqrt hsq
  set β := betaEff r θ_min
  set X := θ_min * DC
  set Y := DP
  have hX_nn : 0 ≤ X := by positivity
  have hY_nn : 0 ≤ Y := hDP_nn
  have hXY_pow : (X + Y) ^ 4 ≤ (U * F) ^ 4 :=
    pow_le_pow_left₀ (by positivity) henergy 4
  have hY_le : Y ≤ β * X := by
    have hβX : β * X = casselsRatio r * DC := by
      dsimp only [β, X, betaEff, casselsRatio]
      field_simp [hθ_pos.ne']
    rw [hβX]; exact hcassels
  have hW2' : W ^ 2 ≤ (3 * cubicChordC r / (θ_min ^ 3 * η0 ^ 2 * U ^ 6)) * (X ^ 3 * Y) := by
    have hrew : (3 * cubicChordC r / (θ_min ^ 3 * η0 ^ 2 * U ^ 6)) * (X ^ 3 * Y) =
        (3 * cubicChordC r / (η0 ^ 2 * U ^ 6)) * DC ^ 3 * DP := by
      dsimp only [X, Y]
      field_simp [hθ_pos.ne', hη_pos.ne', hU_pos.ne']
    rw [hrew]; exact hW2
  have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  by_cases hβ : β < 1 / 3
  · have hκ_eq : Real.sqrt Real.pi * kappaStribeck r θ_min =
        Real.sqrt 3 * (Real.sqrt (cubicChordC r) * Real.sqrt β / (1 + β) ^ 2) := by
      unfold kappaStribeck
      rw [ite_eq_left hβ, ← mul_assoc, mul_div_cancel₀ _ hsqrt_pi_ne]
    have hκ_sq : (Real.sqrt Real.pi * kappaStribeck r θ_min) ^ 2 =
        3 * cubicChordC r * (β / (1 + β) ^ 4) := by
      rw [hκ_eq, mul_pow, div_pow, mul_pow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt hC_pos.le, Real.sq_sqrt hβ_nn]
      ring
    have hRHS_sq : RHS ^ 2 =
        (3 * cubicChordC r / (θ_min ^ 3 * η0 ^ 2 * U ^ 6)) *
          ((β / (1 + β) ^ 4) * (U * F) ^ 4) := by
      dsimp only [RHS]
      rw [mul_pow, div_pow, div_pow, hκ_sq, hθ32_sq]
      field_simp [hθ_pos.ne', hη_pos.ne', hU_pos.ne', (by positivity : 1 + β ≠ 0)]
    have hpoly : X ^ 3 * Y ≤ (β / (1 + β) ^ 4) * (X + Y) ^ 4 := by
      have heq_div : (β / (1 + β) ^ 4) * (X + Y) ^ 4 = (β * (X + Y) ^ 4) / (1 + β) ^ 4 := by
        ring
      rw [heq_div, le_div_iff₀ (by positivity : 0 < (1 + β) ^ 4)]
      have hd : 0 ≤ β * X - Y := by linarith
      have h13 : 0 ≤ 1 - 3 * β := by linarith
      set Q := (1 - 3 * β) * (1 + β) ^ 3 * X ^ 3 +
        (6 * β + 4 * β ^ 2 + β ^ 3) * X ^ 2 * (β * X - Y) +
        (4 * β + β ^ 2) * X * (β * X - Y) * (β * X + Y) +
        β * (β * X - Y) * (β ^ 2 * X ^ 2 + β * X * Y + Y ^ 2)
      have hQ_nn : 0 ≤ Q := by positivity
      have hdiff_nn : 0 ≤ (β * X - Y) * Q := mul_nonneg hd hQ_nn
      have hid : β * (X + Y) ^ 4 - (X ^ 3 * Y) * (1 + β) ^ 4 = (β * X - Y) * Q := by
        dsimp only [Q]; ring
      linarith
    calc W ^ 2
        ≤ (3 * cubicChordC r / (θ_min ^ 3 * η0 ^ 2 * U ^ 6)) * (X ^ 3 * Y) := hW2'
      _ ≤ (3 * cubicChordC r / (θ_min ^ 3 * η0 ^ 2 * U ^ 6)) *
            ((β / (1 + β) ^ 4) * (X + Y) ^ 4) :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ ≤ (3 * cubicChordC r / (θ_min ^ 3 * η0 ^ 2 * U ^ 6)) *
            ((β / (1 + β) ^ 4) * (U * F) ^ 4) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hXY_pow (by positivity)) (by positivity)
      _ = RHS ^ 2 := hRHS_sq.symm
  · have hκ_eq : Real.sqrt Real.pi * kappaStribeck r θ_min =
        (9 / 16) * Real.sqrt (cubicChordC r) := by
      unfold kappaStribeck
      rw [ite_eq_right hβ]
      field_simp [hsqrt_pi_ne]
    have hκ_sq : (Real.sqrt Real.pi * kappaStribeck r θ_min) ^ 2 =
        3 * cubicChordC r * (27 / 256) := by
      rw [hκ_eq, mul_pow, Real.sq_sqrt hC_pos.le]; ring
    have hRHS_sq : RHS ^ 2 =
        (3 * cubicChordC r / (θ_min ^ 3 * η0 ^ 2 * U ^ 6)) *
          ((27 / 256) * (U * F) ^ 4) := by
      dsimp only [RHS]
      rw [mul_pow, div_pow, div_pow, hκ_sq, hθ32_sq]
      field_simp [hθ_pos.ne', hη_pos.ne', hU_pos.ne']
    have hpoly : X ^ 3 * Y ≤ (27 / 256) * (X + Y) ^ 4 := by
      have hid : 27 * (X + Y) ^ 4 - 256 * (X ^ 3 * Y) =
          (X - 3 * Y) ^ 2 * (27 * X ^ 2 + 14 * X * Y + 3 * Y ^ 2) := by ring
      have hnn : 0 ≤ (X - 3 * Y) ^ 2 * (27 * X ^ 2 + 14 * X * Y + 3 * Y ^ 2) := by positivity
      linarith
    calc W ^ 2
        ≤ (3 * cubicChordC r / (θ_min ^ 3 * η0 ^ 2 * U ^ 6)) * (X ^ 3 * Y) := hW2'
      _ ≤ (3 * cubicChordC r / (θ_min ^ 3 * η0 ^ 2 * U ^ 6)) *
            ((27 / 256) * (X + Y) ^ 4) :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ ≤ (3 * cubicChordC r / (θ_min ^ 3 * η0 ^ 2 * U ^ 6)) *
            ((27 / 256) * (U * F) ^ 4) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hXY_pow (by positivity)) (by positivity)
      _ = RHS ^ 2 := hRHS_sq.symm

/-- **Theorem 3(2) (Explicit universal 2D Stribeck friction floor, eqs. (18)–(19)):**
For an isoviscous weak solution of `(EA)` (with `θ ≥ θ_min > 0` a.e.) or `(VI)` (`θ ≡ 1`,
`θ_min = 1`) with `U > 0`, establishes the multiplicative bound, Hersey ratio bound, and
full-film `r ≥ 2` floor `16 √π / (9 √C(r)) > 16 √π / (9 r)` (exceeding `2.652` at `r = 2`). -/
theorem thm3_2_stribeck_floor_2D
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} (hIso : IsIsoviscous L)
    {h : E2 → ℝ} {hMin r U θ_min : ℝ}
    (hh : FilmBounds Ω h hMin r) (hU : 0 < U) (hθpos : 0 < θ_min) (hθle : θ_min ≤ 1)
    {p : E2 → ℝ} {gp : E2 → E2} {θ : E2 → ℝ}
    (hSol : (IsWeakEA Ω L h U p gp θ ∧ ∀ᵐ z ∂(volume.restrict Ω), θ_min ≤ θ z) ∨
      (IsWeakVI Ω L h U p gp ∧ θ = fun _ => 1))
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω L.η0 h U p_inc gp_inc)
    {ψ_h : E2 → ℝ} {gψ_h : E2 → E2}
    (hSQ : IsSqueezeTorsion Ω h ψ_h gψ_h)
    (hChain : HasSobolevChainRule Ω)
    (hStamp : HasStampacchiaLevelSet Ω)
    (hFR : HasFlemingRishel2D Ω) :
    let W := load2D Ω (fun z => p z - L.p_a)
    let F := runnerFriction2D Ω L.η0 h U θ gp
    |W| ≤ (kappaStribeck r θ_min / θ_min ^ ((3 : ℝ) / 2)) *
      (F ^ 2 / (L.η0 * U * Real.sqrt (area2 Ω))) ∧
    (0 < W → 1 < r →
      θ_min ^ ((3 : ℝ) / 2) / kappaStribeck r θ_min ≤
        F ^ 2 / (L.η0 * U * Real.sqrt (area2 Ω) * W) ∧
      Real.sqrt ((θ_min ^ ((3 : ℝ) / 2) / kappaStribeck r θ_min) *
        (L.η0 * U * Real.sqrt (area2 Ω) / W)) ≤ F / W) ∧
    (θ_min = 1 → 0 < W → 2 ≤ r →
      16 * Real.sqrt Real.pi / (9 * Real.sqrt (cubicChordC r)) ≤
        F ^ 2 / (L.η0 * U * Real.sqrt (area2 Ω) * W) ∧
      16 * Real.sqrt Real.pi / (9 * r) <
        16 * Real.sqrt Real.pi / (9 * Real.sqrt (cubicChordC r))) ∧
    ((2652 : ℝ) / 1000 ≤ 16 * Real.sqrt Real.pi / (9 * Real.sqrt (cubicChordC 2))) := by
  dsimp only
  set W := load2D Ω (fun z => p z - L.p_a)
  set F := runnerFriction2D Ω L.η0 h U θ gp
  have : Fact (volume Ω < ⊤) := ⟨hΩ.measure_lt_top⟩
  set μ := volume.restrict Ω
  have hA_pos : 0 < area2 Ω := hΩ.area_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hSol' : (∃ θ', IsWeakEA Ω L h U p gp θ') ∨ IsWeakVI Ω L h U p gp := by
    rcases hSol with ⟨hEA, _⟩ | ⟨hVI, _⟩
    · exact Or.inl ⟨θ, hEA⟩
    · exact Or.inr hVI
  have hp_ge_pc : ∀ᵐ z ∂μ, L.p_c ≤ p z := by
    rcases hSol with ⟨hEA, _⟩ | ⟨hVI, _⟩
    · exact hEA.p_ge_pc
    · exact hVI.p_ge_pc
  have hp_h01 : IsInH01 Ω (fun z => p z - L.p_a) gp := by
    rcases hSol with ⟨hEA, _⟩ | ⟨hVI, _⟩
    · exact hEA.p_h01
    · exact hVI.p_h01
  have hθ_meas : AEStronglyMeasurable θ μ := by
    rcases hSol with ⟨hEA, _⟩ | ⟨_, hθ1⟩
    · exact hEA.θ_meas
    · rw [hθ1]; exact aestronglyMeasurable_const
  have hθ_ge : ∀ᵐ z ∂μ, θ_min ≤ θ z := by
    rcases hSol with ⟨_, hge⟩ | ⟨_, hθ1⟩
    · exact hge
    · rw [hθ1]; exact ae_of_all _ fun _ => hθle
  have hθ_le1 : ∀ᵐ z ∂μ, θ z ≤ 1 := by
    rcases hSol with ⟨hEA, _⟩ | ⟨_, hθ1⟩
    · exact hEA.θ_bounds.mono fun _ hz => hz.2
    · rw [hθ1]; exact ae_of_all _ fun _ => le_rfl
  set q := fun z => kirchhoffQ L (p z)
  set gq := kirchhoffGrad L p gp
  have hq_ae : q =ᵐ[μ] (fun z => p z - L.p_a) :=
    hp_ge_pc.mono fun z hz => kirchhoffQ_eq_of_isoviscous hIso hz
  have hgq_ae : gq =ᵐ[μ] gp :=
    hp_ge_pc.mono fun z hz => kirchhoffGrad_eq_of_isoviscous hIso hz
  have hW_eq : load2D Ω q = W := integral_congr_ae hq_ae
  set DC := couetteFull Ω L.η0 h U
  set DP := poiseuilleEnergy Ω L.η0 h gq
  have hDC_nn : 0 ≤ DC := by
    unfold DC couetteFull
    refine mul_nonneg (by have := L.η0_pos; positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [hh.ae_bounds] with z hz
    exact inv_nonneg.mpr (lt_of_lt_of_le hh.hMin_pos hz.1).le
  have hDP_nn : 0 ≤ DP := by
    unfold DP poiseuilleEnergy
    refine mul_nonneg (by have := L.η0_pos; positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [hh.ae_bounds] with z hz
    have hz_pos : 0 < h z := lt_of_lt_of_le hh.hMin_pos hz.1
    have hsq : 0 ≤ sqNorm2 (gq z) := by unfold sqNorm2; positivity
    positivity
  have hinv_int : Integrable (fun z => (h z)⁻¹) μ := by
    refine (integrable_const hMin⁻¹).mono' hh.aestronglyMeasurable.inv₀ ?_
    filter_upwards [hh.ae_bounds] with z hz
    have hz_pos : 0 < h z := lt_of_lt_of_le hh.hMin_pos hz.1
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hz_pos.le)]
    exact inv_anti₀ hh.hMin_pos hz.1
  have hf1_int : Integrable (fun z => θ z * (L.η0 * U / h z)) μ := by
    have hmeas : AEStronglyMeasurable (fun z => θ z * ((L.η0 * U) * (h z)⁻¹)) μ :=
      hθ_meas.mul (aestronglyMeasurable_const.mul hh.aestronglyMeasurable.inv₀)
    have hmeas' : AEStronglyMeasurable (fun z => θ z * (L.η0 * U / h z)) μ := by
      simpa only [div_eq_mul_inv] using hmeas
    refine (integrable_const (L.η0 * U * hMin⁻¹)).mono' hmeas' ?_
    filter_upwards [hh.ae_bounds, hθ_ge, hθ_le1] with z hz hθ1 hθ2
    have hz_pos : 0 < h z := lt_of_lt_of_le hh.hMin_pos hz.1
    have hθ_nn : 0 ≤ θ z := le_trans hθpos.le hθ1
    have hinv_le : (h z)⁻¹ ≤ hMin⁻¹ := inv_anti₀ hh.hMin_pos hz.1
    have hdiv_nn : 0 ≤ L.η0 * U / h z := by have := L.η0_pos; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hθ_nn hdiv_nn), div_eq_mul_inv]
    calc θ z * (L.η0 * U * (h z)⁻¹)
        ≤ 1 * (L.η0 * U * hMin⁻¹) :=
          mul_le_mul hθ2 (mul_le_mul_of_nonneg_left hinv_le (by have := L.η0_pos; positivity))
            (by have := L.η0_pos; positivity) zero_le_one
      _ = L.η0 * U * hMin⁻¹ := one_mul _
  have hf2_int : Integrable (fun z => (h z / 2) * (gp z).1) μ := by
    have hdom : Integrable (fun z => (r * hMin / 2) * (((gp z).1) ^ 2 + 1)) μ :=
      (hp_h01.2.1.integrable_sq.fun_add (integrable_const 1)).const_mul (r * hMin / 2)
    have hmeas : AEStronglyMeasurable (fun z => (h z * (1 / 2)) * (gp z).1) μ :=
      (hh.aestronglyMeasurable.mul_const (1 / 2)).mul hp_h01.2.1.aestronglyMeasurable
    have hmeas' : AEStronglyMeasurable (fun z => (h z / 2) * (gp z).1) μ := by
      simpa only [div_eq_mul_inv, one_mul] using hmeas
    refine hdom.mono' hmeas' ?_
    filter_upwards [hh.ae_bounds] with z hz
    have hz_pos : 0 < h z := lt_of_lt_of_le hh.hMin_pos hz.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h z / 2)]
    have habs_le : |(gp z).1| ≤ ((gp z).1) ^ 2 + 1 := by
      nlinarith [sq_nonneg (|(gp z).1| - 1), sq_abs ((gp z).1), abs_nonneg ((gp z).1)]
    exact mul_le_mul (by linarith [hz.2]) habs_le (abs_nonneg _)
      (by have := hh.r_ge_one; have := hh.hMin_pos; positivity)
  have hpoiseuille_le : DP ≤ U * ∫ z in Ω, (h z / 2) * (gp z).1 := by
    have hraw : ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gq z) ≤
        6 * L.η0 * U * ∫ z in Ω, (h z - 0) * (gq z).1 := by
      rcases hSol with ⟨hEA, _⟩ | ⟨hVI, _⟩
      · exact le_of_eq
          ((thm1_1_EA_hilbert_sphere hΩ hh hEA hLIN hChain hStamp).2.1
            (fun _ => 0) 0 measurable_const (by simp)).1
      · exact ((thm1_1_VI_hilbert_ball hΩ hh hVI hLIN hChain).2.1
            (fun _ => 0) 0 measurable_const (by simp)).1
    have hrhs_eq : 6 * L.η0 * U * (∫ z in Ω, (h z - 0) * (gq z).1) =
        12 * L.η0 * (U * ∫ z in Ω, (h z / 2) * (gp z).1) := by
      have hcongr : (fun z => (h z - 0) * (gq z).1) =ᵐ[μ]
          (fun z => 2 * ((h z / 2) * (gp z).1)) := by
        filter_upwards [hgq_ae] with z hz
        rw [hz]; ring
      rw [integral_congr_ae hcongr, integral_const_mul]
      ring
    rw [hrhs_eq] at hraw
    unfold DP poiseuilleEnergy
    have hη_pos := L.η0_pos
    calc (1 / (12 * L.η0)) * ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gq z)
        ≤ (1 / (12 * L.η0)) * (12 * L.η0 * (U * ∫ z in Ω, (h z / 2) * (gp z).1)) :=
          mul_le_mul_of_nonneg_left hraw (by positivity)
      _ = U * ∫ z in Ω, (h z / 2) * (gp z).1 := by
          field_simp [hη_pos.ne']
  have hcouette_le : θ_min * DC ≤ U * ∫ z in Ω, θ z * (L.η0 * U / h z) := by
    have h1 : θ_min * DC = ∫ z in Ω, (θ_min * L.η0 * U ^ 2) * (h z)⁻¹ := by
      unfold DC couetteFull
      rw [integral_const_mul]; ring
    have h2 : U * (∫ z in Ω, θ z * (L.η0 * U / h z)) =
        ∫ z in Ω, U * (θ z * (L.η0 * U / h z)) := (integral_const_mul _ _).symm
    rw [h1, h2]
    refine integral_mono_ae (hinv_int.const_mul (θ_min * L.η0 * U ^ 2)) (hf1_int.const_mul U) ?_
    filter_upwards [hh.ae_bounds, hθ_ge] with z hz hθz
    have hz_pos : 0 < h z := lt_of_lt_of_le hh.hMin_pos hz.1
    have hη_pos := L.η0_pos
    have heq : U * (θ z * (L.η0 * U / h z)) = (θ z * L.η0 * U ^ 2) * (h z)⁻¹ := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθz hη_pos.le) (sq_nonneg U))
      (inv_nonneg.mpr hz_pos.le)
  have henergy : θ_min * DC + DP ≤ U * F := by
    have hF_split : F = (∫ z in Ω, θ z * (L.η0 * U / h z)) +
        (∫ z in Ω, (h z / 2) * (gp z).1) := by
      unfold F runnerFriction2D
      exact integral_add hf1_int hf2_int
    rw [hF_split, mul_add]
    exact add_le_add hcouette_le hpoiseuille_le
  have hF_nn : 0 ≤ F := by
    have : 0 ≤ U * F := le_trans (add_nonneg (mul_nonneg hθpos.le hDC_nn) hDP_nn) henergy
    nlinarith
  have hcassels : DP ≤ casselsRatio r * DC := by
    have hc := thm1_3_cassels_ratio hΩ hh hSol' hLIN hChain hStamp
    exact le_trans hc.1 hc.2.1
  have hrecip : |W| ≤ Real.sqrt (12 * L.η0 * weightedTorsion Ω ψ_h * DP) := by
    have hr1 := (thm2_2_reciprocity hΩ hh (zero_lt_one : 0 < (1 : ℝ))
      hSol' hLIN hSQ hChain hStamp).1
    rw [hW_eq] at hr1
    have hsq_eq : (squeezeLoad Ω L.η0 1 ψ_h / 1) * DP =
        12 * L.η0 * weightedTorsion Ω ψ_h * DP := by
      unfold squeezeLoad; ring
    rwa [hsq_eq] at hr1
  have hT_le := (thm3_1_weighted_squeeze hΩ hh L.η0_pos (zero_lt_one : 0 < (1 : ℝ)) hSQ hFR).1
  have hA_univ : μ.real Set.univ = area2 Ω := by
    rw [measureReal_restrict_apply_univ]; rfl
  have hchord := integral_inv_cube_le_cubicChordC (μ := μ)
    (by rw [hA_univ]; exact hA_pos) hh.hMin_pos hh.r_ge_one hh.aestronglyMeasurable hh.ae_bounds
  rw [hA_univ] at hchord
  have hT_nn : 0 ≤ weightedTorsion Ω ψ_h := by
    have hw := hSQ.weak_eq ψ_h gψ_h hSQ.h01
    unfold weightedTorsion
    rw [← hw]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hh.ae_bounds] with z hz
    have hz_pos : 0 < h z := lt_of_lt_of_le hh.hMin_pos hz.1
    have hd_nn : 0 ≤ dot2 (gψ_h z) (gψ_h z) := by
      unfold dot2; nlinarith [sq_nonneg (gψ_h z).1, sq_nonneg (gψ_h z).2]
    positivity
  have hW_sq : W ^ 2 ≤
      (3 * cubicChordC r / (Real.pi * L.η0 ^ 2 * U ^ 6 * area2 Ω)) * DC ^ 3 * DP := by
    have hη_pos := L.η0_pos
    have h1 : W ^ 2 ≤ 12 * L.η0 * weightedTorsion Ω ψ_h * DP := by
      rw [← sq_abs]
      calc |W| ^ 2
          ≤ (Real.sqrt (12 * L.η0 * weightedTorsion Ω ψ_h * DP)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg W) hrecip 2
        _ = 12 * L.η0 * weightedTorsion Ω ψ_h * DP :=
            Real.sq_sqrt (by positivity)
    have hDC_eq : (∫ z in Ω, (h z)⁻¹) ^ 3 = DC ^ 3 / (L.η0 ^ 3 * U ^ 6) := by
      unfold DC couetteFull
      field_simp [hη_pos.ne', hU.ne']
    calc W ^ 2
        ≤ 12 * L.η0 * weightedTorsion Ω ψ_h * DP := h1
      _ ≤ 12 * L.η0 * ((area2 Ω / (4 * Real.pi)) * (∫ z in Ω, (h z)⁻¹ ^ 3)) * DP :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_le (by positivity)) hDP_nn
      _ ≤ 12 * L.η0 * ((area2 Ω / (4 * Real.pi)) *
            ((cubicChordC r / (area2 Ω) ^ 2) * (∫ z in Ω, (h z)⁻¹) ^ 3)) * DP :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hchord (by positivity)) (by positivity))
            hDP_nn
      _ = (3 * cubicChordC r / (Real.pi * L.η0 ^ 2 * U ^ 6 * area2 Ω)) * DC ^ 3 * DP := by
          rw [hDC_eq]
          field_simp [hpi_pos.ne', hη_pos.ne', hU.ne', hA_pos.ne']; ring
  have hscaled_sq : (Real.sqrt (Real.pi * area2 Ω) * W) ^ 2 ≤
      (3 * cubicChordC r / (L.η0 ^ 2 * U ^ 6)) * DC ^ 3 * DP := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc (Real.pi * area2 Ω) * W ^ 2
        ≤ (Real.pi * area2 Ω) *
            ((3 * cubicChordC r / (Real.pi * L.η0 ^ 2 * U ^ 6 * area2 Ω)) * DC ^ 3 * DP) :=
          mul_le_mul_of_nonneg_left hW_sq (by positivity)
      _ = (3 * cubicChordC r / (L.η0 ^ 2 * U ^ 6)) * DC ^ 3 * DP := by
          have hη_pos := L.η0_pos
          field_simp [hpi_pos.ne', hA_pos.ne', hη_pos.ne', hU.ne']
  have hcore := stribeck_core_bound hh.r_ge_one hθpos L.η0_pos hU hDC_nn hDP_nn
    henergy hcassels hscaled_sq
  have hmult : |W| ≤ (kappaStribeck r θ_min / θ_min ^ ((3 : ℝ) / 2)) *
      (F ^ 2 / (L.η0 * U * Real.sqrt (area2 Ω))) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hpi_pos.le] at hcore
    have hprod_pos : 0 < Real.sqrt Real.pi * Real.sqrt (area2 Ω) :=
      mul_pos (Real.sqrt_pos.mpr hpi_pos) (Real.sqrt_pos.mpr hA_pos)
    have hη_pos := L.η0_pos
    have hθ32_pos : 0 < θ_min ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hθpos _
    have hrhs_rew : (kappaStribeck r θ_min / θ_min ^ ((3 : ℝ) / 2)) *
        (F ^ 2 / (L.η0 * U * Real.sqrt (area2 Ω))) =
        ((Real.sqrt Real.pi * kappaStribeck r θ_min / θ_min ^ ((3 : ℝ) / 2)) *
          (F ^ 2 / (L.η0 * U))) / (Real.sqrt Real.pi * Real.sqrt (area2 Ω)) := by
      field_simp [(Real.sqrt_pos.mpr hpi_pos).ne', (Real.sqrt_pos.mpr hA_pos).ne',
        hθ32_pos.ne', hη_pos.ne', hU.ne']
    rw [hrhs_rew, le_div_iff₀ hprod_pos]
    linarith
  have hconj2 : 0 < W → 1 < r →
      θ_min ^ ((3 : ℝ) / 2) / kappaStribeck r θ_min ≤
        F ^ 2 / (L.η0 * U * Real.sqrt (area2 Ω) * W) ∧
      Real.sqrt ((θ_min ^ ((3 : ℝ) / 2) / kappaStribeck r θ_min) *
        (L.η0 * U * Real.sqrt (area2 Ω) / W)) ≤ F / W := by
    intro hW hr1
    have hη_pos := L.η0_pos
    have hκ_pos : 0 < kappaStribeck r θ_min := kappaStribeck_pos hr1 hθpos
    have hθ32_pos : 0 < θ_min ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hθpos _
    have hden1 : 0 < L.η0 * U * Real.sqrt (area2 Ω) := by positivity
    have hden2 : 0 < L.η0 * U * Real.sqrt (area2 Ω) * W := by positivity
    have hW_le : W ≤ (kappaStribeck r θ_min * F ^ 2) /
        (θ_min ^ ((3 : ℝ) / 2) * (L.η0 * U * Real.sqrt (area2 Ω))) := by
      have hm := hmult
      rw [abs_of_pos hW] at hm
      calc W ≤ (kappaStribeck r θ_min / θ_min ^ ((3 : ℝ) / 2)) *
              (F ^ 2 / (L.η0 * U * Real.sqrt (area2 Ω))) := hm
        _ = (kappaStribeck r θ_min * F ^ 2) /
              (θ_min ^ ((3 : ℝ) / 2) * (L.η0 * U * Real.sqrt (area2 Ω))) := by ring
    rw [le_div_iff₀ (mul_pos hθ32_pos hden1)] at hW_le
    constructor
    · rw [div_le_div_iff₀ hκ_pos hden2]
      linarith
    · refine Real.sqrt_le_iff.mpr ⟨div_nonneg hF_nn hW.le, ?_⟩
      have hlhs : (θ_min ^ ((3 : ℝ) / 2) / kappaStribeck r θ_min) *
          (L.η0 * U * Real.sqrt (area2 Ω) / W) =
          (θ_min ^ ((3 : ℝ) / 2) * (L.η0 * U * Real.sqrt (area2 Ω))) /
            (kappaStribeck r θ_min * W) := by ring
      rw [hlhs, div_pow, div_le_div_iff₀ (mul_pos hκ_pos hW) (sq_pos_of_pos hW)]
      nlinarith
  have hconj3 : θ_min = 1 → 0 < W → 2 ≤ r →
      16 * Real.sqrt Real.pi / (9 * Real.sqrt (cubicChordC r)) ≤
        F ^ 2 / (L.η0 * U * Real.sqrt (area2 Ω) * W) ∧
      16 * Real.sqrt Real.pi / (9 * r) <
        16 * Real.sqrt Real.pi / (9 * Real.sqrt (cubicChordC r)) := by
    intro hθ1 hW hr2
    have hr1 : 1 < r := by linarith
    have hC_pos : 0 < cubicChordC r := lt_of_lt_of_le zero_lt_one (cubicChordC_bounds hr1.le).1
    constructor
    · have hc := (hconj2 hW hr1).1
      rw [hθ1, Real.one_rpow, kappaStribeck_one_of_two_le hr2] at hc
      have hrew : 1 / ((9 / (16 * Real.sqrt Real.pi)) * Real.sqrt (cubicChordC r)) =
          16 * Real.sqrt Real.pi / (9 * Real.sqrt (cubicChordC r)) := by
        field_simp [(Real.sqrt_pos.mpr hpi_pos).ne', (Real.sqrt_pos.mpr hC_pos).ne']
      rwa [hrew] at hc
    · have hC_lt : cubicChordC r < r ^ 2 := (cubicChordC_bounds hr1.le).2 hr1
      have hsqrt_lt : Real.sqrt (cubicChordC r) < r := by
        conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ r)]
        exact Real.sqrt_lt_sqrt hC_pos.le hC_lt
      rw [div_lt_div_iff₀ (by positivity : 0 < 9 * r)
        (by positivity : 0 < 9 * Real.sqrt (cubicChordC r))]
      have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
      nlinarith
  have hconj4 : (2652 : ℝ) / 1000 ≤ 16 * Real.sqrt Real.pi / (9 * Real.sqrt (cubicChordC 2)) := by
    rw [cubicChordC_two]
    have hden : 0 < 9 * Real.sqrt ((343 : ℝ) / 243) := by positivity
    rw [le_div_iff₀ hden]
    have hlhs_nn : 0 ≤ (2652 : ℝ) / 1000 * (9 * Real.sqrt ((343 : ℝ) / 243)) := by positivity
    have hrhs_nn : 0 ≤ 16 * Real.sqrt Real.pi := by positivity
    rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
    refine Real.sqrt_le_sqrt ?_
    have hsq1 : ((2652 : ℝ) / 1000 * (9 * Real.sqrt ((343 : ℝ) / 243))) ^ 2 =
        ((2652 : ℝ) / 1000 * 9) ^ 2 * (Real.sqrt ((343 : ℝ) / 243)) ^ 2 := by ring
    have hsq2 : (16 * Real.sqrt Real.pi) ^ 2 = 256 * (Real.sqrt Real.pi) ^ 2 := by ring
    rw [hsq1, hsq2, Real.sq_sqrt (by norm_num), Real.sq_sqrt hpi_pos.le]
    have hpi4 := Real.pi_gt_d4
    linarith
  exact ⟨hmult, hconj2, hconj3, hconj4⟩

/-! ### 1D Weak-Form Energy and Cassels Helper -/

private theorem poiseuille1D_and_cassels1D
    {Len : ℝ} {L : ConstitutiveLaw} (hIso : IsIsoviscous L)
    {h : ℝ → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds1D Len h hMin r) (hU : 0 < U)
    {p p' : ℝ → ℝ}
    (hSol : (∃ θ, IsWeakEA1D Len L h U p p' θ) ∨ IsWeakVI1D Len L h U p p')
    (hChain : HasSobolevChainRule1D Len)
    (hStamp : HasStampacchiaLevelSet1D Len) :
    let μ := volume.restrict (Set.Ioo 0 Len)
    Integrable (fun x => (h x) ^ 3 * (p' x) ^ 2) μ ∧
    Integrable (fun x => h x * p' x) μ ∧
    poiseuilleEnergy1D Len L.η0 h p' ≤ (U / 2) * (∫ x in Set.Ioo 0 Len, h x * p' x) ∧
    poiseuilleEnergy1D Len L.η0 h p' ≤ casselsRatio r * couetteFull1D Len L.η0 h U := by
  dsimp only
  set μ := volume.restrict (Set.Ioo 0 Len)
  have hp_h01 : IsInH01_1D Len (fun x => p x - L.p_a) p' := by
    rcases hSol with ⟨_, hEA⟩ | hVI
    · exact hEA.p_h01
    · exact hVI.p_h01
  have hp_ge_pc : ∀ᵐ x ∂μ, L.p_c ≤ p x := by
    rcases hSol with ⟨_, hEA⟩ | hVI
    · exact hEA.p_ge_pc
    · exact hVI.p_ge_pc
  have hp'_int : Integrable p' μ := by
    refine (hp_h01.2.1.integrable_sq.fun_add (integrable_const 1)).mono'
      hp_h01.2.1.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|p' x| - 1), sq_abs (p' x), abs_nonneg (p' x)]
  have hhp'_int : Integrable (fun x => h x * p' x) μ := by
    refine ((hp_h01.2.1.integrable_sq.fun_add (integrable_const 1)).const_mul (r * hMin)).mono'
      (hh.aestronglyMeasurable.mul hp_h01.2.1.aestronglyMeasurable :
        AEStronglyMeasurable (fun x => h x * p' x) μ) ?_
    filter_upwards [hh.ae_bounds] with x hx
    have hx_pos : 0 < h x := lt_of_lt_of_le hh.hMin_pos hx.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx_pos.le]
    have habs : |p' x| ≤ (p' x) ^ 2 + 1 := by
      nlinarith [sq_nonneg (|p' x| - 1), sq_abs (p' x), abs_nonneg (p' x)]
    exact mul_le_mul hx.2 habs (abs_nonneg _) (by have := hh.r_ge_one; have := hh.hMin_pos; positivity)
  have hh3p'2_int : Integrable (fun x => (h x) ^ 3 * (p' x) ^ 2) μ := by
    refine (hp_h01.2.1.integrable_sq.const_mul ((r * hMin) ^ 3)).mono'
      ((hh.aestronglyMeasurable.pow 3).mul (hp_h01.2.1.aestronglyMeasurable.pow 2) :
        AEStronglyMeasurable (fun x => (h x) ^ 3 * (p' x) ^ 2) μ) ?_
    filter_upwards [hh.ae_bounds] with x hx
    have hx_pos : 0 < h x := lt_of_lt_of_le hh.hMin_pos hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx_pos.le hx.2 3) (sq_nonneg _)
  set f_ext : ℝ → ℝ := fun x => L.η0 / (L.η (max x L.p_c) * L.ρ (max x L.p_c))
  set M : ℝ := L.η0 / L.m_ηρ
  have hM_pos : 0 < M := div_pos L.η0_pos L.m_ηρ_pos
  have hf_pos : ∀ x : ℝ, 0 < f_ext x := fun x =>
    div_pos L.η0_pos (lt_of_lt_of_le L.m_ηρ_pos (L.ηρ_ge _ (le_max_right x L.p_c)))
  have hf_le : ∀ x : ℝ, f_ext x ≤ M := by
    intro x
    dsimp only [f_ext, M]
    have hge := L.ηρ_ge (max x L.p_c) (le_max_right x L.p_c)
    have hpos := lt_of_lt_of_le L.m_ηρ_pos hge
    rw [div_le_div_iff₀ hpos L.m_ηρ_pos]
    exact mul_le_mul_of_nonneg_left hge L.η0_pos.le
  have hf_shift_cont : Continuous (fun s : ℝ => f_ext (s + L.p_a)) := by
    have hmax_c : Continuous (fun s : ℝ => max (s + L.p_a) L.p_c) :=
      (continuous_id.add continuous_const).max continuous_const
    have hη_c : Continuous (fun s : ℝ => L.η (max (s + L.p_a) L.p_c)) :=
      L.η_cont.comp_continuous hmax_c (fun s => le_max_right _ _)
    have hρ_c : Continuous (fun s : ℝ => L.ρ (max (s + L.p_a) L.p_c)) :=
      L.ρ_cont.comp_continuous hmax_c (fun s => le_max_right _ _)
    exact continuous_const.div (hη_c.mul hρ_c) fun s =>
      ne_of_gt (lt_of_lt_of_le L.m_ηρ_pos (L.ηρ_ge _ (le_max_right _ _)))
  set F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, f_ext (s + L.p_a)
  have hF_hasDeriv : ∀ t : ℝ, HasDerivAt F (f_ext (t + L.p_a)) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (hf_shift_cont.intervalIntegrable 0 t)
      (hf_shift_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hf_shift_cont.continuousAt
  have hF_diff : Differentiable ℝ F := fun t => (hF_hasDeriv t).differentiableAt
  have hF_deriv_eq : deriv F = fun t => f_ext (t + L.p_a) :=
    funext fun t => (hF_hasDeriv t).deriv
  have hF_c1 : ContDiff ℝ 1 F :=
    contDiff_one_iff_deriv.mpr ⟨hF_diff, by rw [hF_deriv_eq]; exact hf_shift_cont⟩
  have hF_zero : F 0 = 0 := by simp [F]
  have hF_lip : LipschitzWith (Real.toNNReal M) F := by
    refine lipschitzWith_of_nnNorm_deriv_le hF_diff fun t => NNReal.coe_le_coe.1 ?_
    rw [coe_nnNorm, Real.coe_toNNReal M hM_pos.le, hF_deriv_eq, Real.norm_eq_abs,
      abs_of_pos (hf_pos (t + L.p_a))]
    exact hf_le (t + L.p_a)
  have hF_h01 : IsInH01_1D Len (fun x => F (p x - L.p_a))
      (fun x => deriv F (p x - L.p_a) * p' x) :=
    hChain (fun x => p x - L.p_a) p' F (Real.toNNReal M) hp_h01 hF_c1 hF_lip hF_zero
  have hderivF_ae : ∀ᵐ x ∂μ, deriv F (p x - L.p_a) = (L.ρ (p x))⁻¹ := by
    filter_upwards [hp_ge_pc] with x hx
    rw [hF_deriv_eq]
    dsimp only [f_ext]
    have hadd : p x - L.p_a + L.p_a = p x := sub_add_cancel (p x) L.p_a
    rw [hadd, max_eq_left hx, hIso (p x) hx]
    have hρ_pos := L.ρ_pos (p x) hx
    have hη_pos := L.η0_pos
    field_simp [hη_pos.ne', hρ_pos.ne']
  have hweak_ineq : ∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x) ^ 2 ≤
      6 * L.η0 * U * ∫ x in Set.Ioo 0 Len, h x * p' x := by
    rcases hSol with ⟨θ, hEA⟩ | hVI
    · have hweq := hEA.weak_eq (fun x => F (p x - L.p_a))
        (fun x => deriv F (p x - L.p_a) * p' x) hF_h01
      have hlhs_congr : (fun x => ((h x) ^ 3 * L.ρ (p x) / L.η (p x)) *
            (p' x * (deriv F (p x - L.p_a) * p' x))) =ᵐ[μ]
          (fun x => (1 / L.η0) * ((h x) ^ 3 * (p' x) ^ 2)) := by
        filter_upwards [hp_ge_pc, hderivF_ae] with x hx hdf
        rw [hdf, hIso (p x) hx]
        have hρ_pos := L.ρ_pos (p x) hx
        have hη_pos := L.η0_pos
        field_simp [hη_pos.ne', hρ_pos.ne']
      have hst := hStamp (fun x => p x - L.p_a) p' (L.p_c - L.p_a) hEA.p_h01
      have hrhs_congr : (fun x => θ x * L.ρ (p x) * h x * (deriv F (p x - L.p_a) * p' x)) =ᵐ[μ]
          (fun x => h x * p' x) := by
        filter_upwards [hp_ge_pc, hderivF_ae, hEA.complementarity, hst] with x hx hdf hcomp hlev
        rw [hdf]
        have hρ_pos := L.ρ_pos (p x) hx
        have hsimp : θ x * L.ρ (p x) * h x * ((L.ρ (p x))⁻¹ * p' x) = θ x * h x * p' x := by
          field_simp [hρ_pos.ne']
        rw [hsimp]
        by_cases hpc : p x = L.p_c
        · have hp'0 : p' x = 0 := hlev (by rw [hpc])
          rw [hp'0]; ring
        · have hsub_ne : p x - L.p_c ≠ 0 := sub_ne_zero.mpr hpc
          rcases mul_eq_zero.mp hcomp with hθ1 | hbad
          · have hθ_eq : θ x = 1 := by linarith
            rw [hθ_eq, one_mul]
          · exact False.elim (hsub_ne hbad)
      rw [integral_congr_ae hlhs_congr, integral_const_mul, integral_congr_ae hrhs_congr] at hweq
      have hη_pos := L.η0_pos
      have hmul := congrArg (fun t => L.η0 * t) hweq
      have hlhs_s : L.η0 * ((1 / L.η0) * ∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x) ^ 2) =
          ∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x) ^ 2 := by
        field_simp [hη_pos.ne']
      rw [hlhs_s] at hmul
      linarith
    · set ε_t : ℝ := 1 / (2 * M)
      have hε_pos : 0 < ε_t := by positivity
      set v : ℝ → ℝ := fun x => p x - ε_t * F (p x - L.p_a)
      set v' : ℝ → ℝ := fun x => p' x - ε_t * (deriv F (p x - L.p_a) * p' x)
      have hv_h01 : IsInH01_1D Len (fun x => v x - L.p_a) v' := by
        have hv_eq : (fun x => v x - L.p_a) =
            (fun x => (p x - L.p_a) - ε_t * F (p x - L.p_a)) := by
          ext x; dsimp only [v]; ring
        rw [hv_eq]
        exact hVI.p_h01.sub (hF_h01.smul ε_t)
      have hv_ge_pc : ∀ᵐ x ∂μ, L.p_c ≤ v x := by
        filter_upwards [hVI.p_ge_pc] with x hx
        dsimp only [v]
        set t₁ : ℝ := L.p_c - L.p_a
        set t₂ : ℝ := p x - L.p_a
        have ht1_le0 : t₁ ≤ 0 := by dsimp only [t₁]; linarith [L.pc_le_pa]
        have ht12 : t₁ ≤ t₂ := by dsimp only [t₁, t₂]; linarith
        have hF_t1_nonpos : F t₁ ≤ 0 := by
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (hf_shift_cont.intervalIntegrable (μ := volume) 0 t₁)
            (hf_shift_cont.intervalIntegrable (μ := volume) t₁ 0)
          rw [intervalIntegral.integral_same] at hadj
          have hnn : 0 ≤ ∫ s in t₁..(0 : ℝ), f_ext (s + L.p_a) :=
            intervalIntegral.integral_nonneg ht1_le0 (fun s _ => (hf_pos _).le)
          dsimp only [F]
          linarith
        have hF_diff12 : F t₂ - F t₁ ≤ M * (t₂ - t₁) := by
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (hf_shift_cont.intervalIntegrable (μ := volume) 0 t₁)
            (hf_shift_cont.intervalIntegrable (μ := volume) t₁ t₂)
          have heq_diff : F t₂ - F t₁ = ∫ s in t₁..t₂, f_ext (s + L.p_a) := by
            dsimp only [F]; linarith
          rw [heq_diff]
          calc ∫ s in t₁..t₂, f_ext (s + L.p_a)
              ≤ ∫ _ in t₁..t₂, M :=
                intervalIntegral.integral_mono_on ht12
                  (hf_shift_cont.intervalIntegrable t₁ t₂)
                  intervalIntegrable_const (fun s _ => hf_le _)
            _ = M * (t₂ - t₁) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        have hεM : ε_t * M = 1 / 2 := by
          dsimp only [ε_t]; field_simp [hM_pos.ne']
        have hstep1 : ε_t * (F t₂ - F t₁) ≤ (1 / 2) * (t₂ - t₁) := by
          calc ε_t * (F t₂ - F t₁)
              ≤ ε_t * (M * (t₂ - t₁)) := mul_le_mul_of_nonneg_left hF_diff12 hε_pos.le
            _ = (ε_t * M) * (t₂ - t₁) := by ring
            _ = (1 / 2) * (t₂ - t₁) := by rw [hεM]
        have hstep2 : ε_t * F t₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le hF_t1_nonpos
        dsimp only [t₁, t₂] at ht12 hstep1 hstep2 ⊢
        linarith
      have hvi := hVI.weak_vi v v' hv_h01 hv_ge_pc
      have hlhs_congr : (fun x => ((h x) ^ 3 * L.ρ (p x) / L.η (p x)) * (p' x * (v' x - p' x))) =ᵐ[μ]
          (fun x => -(ε_t / L.η0) * ((h x) ^ 3 * (p' x) ^ 2)) := by
        filter_upwards [hp_ge_pc, hderivF_ae] with x hx hdf
        dsimp only [v']
        rw [hdf, hIso (p x) hx]
        have hρ_pos := L.ρ_pos (p x) hx
        have hη_pos := L.η0_pos
        field_simp [hη_pos.ne', hρ_pos.ne']; ring
      have hrhs_congr : (fun x => L.ρ (p x) * h x * (v' x - p' x)) =ᵐ[μ]
          (fun x => -ε_t * (h x * p' x)) := by
        filter_upwards [hp_ge_pc, hderivF_ae] with x hx hdf
        dsimp only [v']
        rw [hdf]
        have hρ_pos := L.ρ_pos (p x) hx
        field_simp [hρ_pos.ne']; ring
      rw [integral_congr_ae hlhs_congr, integral_const_mul,
        integral_congr_ae hrhs_congr, integral_const_mul] at hvi
      have hη_pos := L.η0_pos
      have hpos_fac : 0 < L.η0 / ε_t := div_pos hη_pos hε_pos
      have hmul := mul_le_mul_of_nonneg_left hvi hpos_fac.le
      have hs1 : (L.η0 / ε_t) * (6 * U * (-ε_t * ∫ x in Set.Ioo 0 Len, h x * p' x)) =
          -(6 * L.η0 * U * ∫ x in Set.Ioo 0 Len, h x * p' x) := by
        field_simp [hε_pos.ne']
      have hs2 : (L.η0 / ε_t) * (-(ε_t / L.η0) * ∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x) ^ 2) =
          -(∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x) ^ 2) := by
        field_simp [hε_pos.ne', hη_pos.ne']
      rw [hs1, hs2] at hmul
      linarith
  have hDP_le : poiseuilleEnergy1D Len L.η0 h p' ≤
      (U / 2) * ∫ x in Set.Ioo 0 Len, h x * p' x := by
    unfold poiseuilleEnergy1D
    have hη_pos := L.η0_pos
    calc (1 / (12 * L.η0)) * ∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x) ^ 2
        ≤ (1 / (12 * L.η0)) * (6 * L.η0 * U * ∫ x in Set.Ioo 0 Len, h x * p' x) :=
          mul_le_mul_of_nonneg_left hweak_ineq (by positivity)
      _ = (U / 2) * ∫ x in Set.Ioo 0 Len, h x * p' x := by
          field_simp [hη_pos.ne']; ring
  have hcassels1D : poiseuilleEnergy1D Len L.η0 h p' ≤
      casselsRatio r * couetteFull1D Len L.η0 h U := by
    set hstar : ℝ := 2 * r * hMin / (r + 1)
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hh.r_ge_one
    have hr1_pos : 0 < r + 1 := by linarith
    have hhinv_int : Integrable (fun x => (h x)⁻¹) μ := by
      refine (integrable_const hMin⁻¹).mono' hh.aestronglyMeasurable.inv₀ ?_
      filter_upwards [hh.ae_bounds] with x hx
      have hx_pos : 0 < h x := lt_of_lt_of_le hh.hMin_pos hx.1
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx_pos.le)]
      exact inv_anti₀ hh.hMin_pos hx.1
    have hpw_hstar : ∀ᵐ x ∂μ,
        (h x - hstar) ^ 2 / (h x) ^ 3 ≤ ((r - 1) / (r + 1)) ^ 2 * (h x)⁻¹ := by
      filter_upwards [hh.ae_bounds] with x hx
      have hx_pos : 0 < h x := lt_of_lt_of_le hh.hMin_pos hx.1
      have hsub1 : 0 ≤ h x - hMin := by linarith [hx.1]
      have hsub2 : 0 ≤ r * hMin - h x := by linarith [hx.2]
      have hnn : 0 ≤ 4 * r * (h x - hMin) * (r * hMin - h x) /
          ((r + 1) ^ 2 * (h x) ^ 3) := by positivity
      have hid : ((r - 1) / (r + 1)) ^ 2 * (h x)⁻¹ - (h x - hstar) ^ 2 / (h x) ^ 3 =
          4 * r * (h x - hMin) * (r * hMin - h x) / ((r + 1) ^ 2 * (h x) ^ 3) := by
        dsimp only [hstar]
        field_simp [hx_pos.ne', hr1_pos.ne']; ring
      linarith
    have hhstar_int : Integrable (fun x => (h x - hstar) ^ 2 / (h x) ^ 3) μ := by
      have hmeas : AEStronglyMeasurable (fun x => (h x - hstar) ^ 2 * ((h x) ^ 3)⁻¹) μ :=
        ((hh.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2).mul
          (hh.aestronglyMeasurable.pow 3).inv₀
      have hmeas' : AEStronglyMeasurable (fun x => (h x - hstar) ^ 2 / (h x) ^ 3) μ := by
        simpa only [div_eq_mul_inv] using hmeas
      refine (hhinv_int.const_mul (((r - 1) / (r + 1)) ^ 2)).mono' hmeas' ?_
      filter_upwards [hh.ae_bounds, hpw_hstar] with x hx hle
      have hx_pos : 0 < h x := lt_of_lt_of_le hh.hMin_pos hx.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hle
    have hp'_zero : ∫ x in Set.Ioo 0 Len, p' x = 0 :=
      integral_deriv_1D_eq_zero hh.L_pos hp_h01
    have hshift_eq : ∫ x in Set.Ioo 0 Len, h x * p' x =
        ∫ x in Set.Ioo 0 Len, (h x - hstar) * p' x := by
      have heq : (fun x => (h x - hstar) * p' x) = (fun x => h x * p' x - hstar * p' x) := by
        ext x; ring
      rw [heq, integral_sub hhp'_int (hp'_int.const_mul hstar), integral_const_mul,
        hp'_zero, mul_zero, sub_zero]
    have hsq_complete : 6 * L.η0 * U * (∫ x in Set.Ioo 0 Len, (h x - hstar) * p' x) ≤
        (1 / 2) * (∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x) ^ 2) +
          18 * L.η0 ^ 2 * U ^ 2 *
            (∫ x in Set.Ioo 0 Len, (h x - hstar) ^ 2 / (h x) ^ 3) := by
      have hlhs_int : Integrable (fun x => 6 * L.η0 * U * ((h x - hstar) * p' x)) μ := by
        have heq : (fun x => 6 * L.η0 * U * ((h x - hstar) * p' x)) =
            (fun x => 6 * L.η0 * U * (h x * p' x - hstar * p' x)) := by
          ext x; ring
        rw [heq]
        exact (hhp'_int.sub' (hp'_int.const_mul hstar)).const_mul (6 * L.η0 * U)
      have hrhs_int : Integrable (fun x =>
          (1 / 2) * ((h x) ^ 3 * (p' x) ^ 2) +
            18 * L.η0 ^ 2 * U ^ 2 * ((h x - hstar) ^ 2 / (h x) ^ 3)) μ :=
        (hh3p'2_int.const_mul (1 / 2)).fun_add (hhstar_int.const_mul (18 * L.η0 ^ 2 * U ^ 2))
      have hle := integral_mono_ae hlhs_int hrhs_int ?_
      · rw [integral_const_mul,
          integral_add (hh3p'2_int.const_mul (1 / 2))
            (hhstar_int.const_mul (18 * L.η0 ^ 2 * U ^ 2)),
          integral_const_mul, integral_const_mul] at hle
        exact hle
      · filter_upwards [hh.ae_bounds] with x hx
        have hx_pos : 0 < h x := lt_of_lt_of_le hh.hMin_pos hx.1
        have hnn : 0 ≤ (1 / 2) * (h x) ^ 3 *
            (p' x - 6 * L.η0 * U * (h x - hstar) / (h x) ^ 3) ^ 2 := by positivity
        have hid : ((1 / 2) * ((h x) ^ 3 * (p' x) ^ 2) +
              18 * L.η0 ^ 2 * U ^ 2 * ((h x - hstar) ^ 2 / (h x) ^ 3)) -
            6 * L.η0 * U * ((h x - hstar) * p' x) =
            (1 / 2) * (h x) ^ 3 *
              (p' x - 6 * L.η0 * U * (h x - hstar) / (h x) ^ 3) ^ 2 := by
          field_simp [hx_pos.ne']; ring
        linarith
    have h36 : ∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x) ^ 2 ≤
        36 * L.η0 ^ 2 * U ^ 2 *
          (∫ x in Set.Ioo 0 Len, (h x - hstar) ^ 2 / (h x) ^ 3) := by
      rw [hshift_eq] at hweak_ineq
      linarith
    have hint_le : ∫ x in Set.Ioo 0 Len, (h x - hstar) ^ 2 / (h x) ^ 3 ≤
        ((r - 1) / (r + 1)) ^ 2 * ∫ x in Set.Ioo 0 Len, (h x)⁻¹ := by
      rw [← integral_const_mul]
      exact integral_mono_ae hhstar_int (hhinv_int.const_mul _) hpw_hstar
    unfold poiseuilleEnergy1D casselsRatio couetteFull1D
    have hη_pos := L.η0_pos
    calc (1 / (12 * L.η0)) * ∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x) ^ 2
        ≤ (1 / (12 * L.η0)) *
            (36 * L.η0 ^ 2 * U ^ 2 *
              (∫ x in Set.Ioo 0 Len, (h x - hstar) ^ 2 / (h x) ^ 3)) :=
          mul_le_mul_of_nonneg_left h36 (by positivity)
      _ ≤ (1 / (12 * L.η0)) *
            (36 * L.η0 ^ 2 * U ^ 2 *
              (((r - 1) / (r + 1)) ^ 2 * ∫ x in Set.Ioo 0 Len, (h x)⁻¹)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hint_le (by positivity)) (by positivity)
      _ = 3 * ((r - 1) / (r + 1)) ^ 2 * (L.η0 * U ^ 2 * ∫ x in Set.Ioo 0 Len, (h x)⁻¹) := by
          field_simp [hη_pos.ne']; ring
  exact ⟨hh3p'2_int, hhp'_int, hDP_le, hcassels1D⟩

/-- **Theorem 3(3)(a) — Part 1 (Universal 1D `1/r` Stribeck floor, eq. (20)):**
For any 1D isoviscous weak solution on `(0, L)` with `θ ≥ θ_min > 0` and `U > 0`,
`|W'| ≤ (√π κ(r, θ_min) / θ_min^{3/2}) (F')² / (η_0 U)` and ratio form for `r > 1, W' > 0`. -/
theorem thm3_3a_1D_floor
    {Len : ℝ} {L : ConstitutiveLaw} (hIso : IsIsoviscous L)
    {h : ℝ → ℝ} {hMin r U θ_min : ℝ}
    (hh : FilmBounds1D Len h hMin r) (hU : 0 < U) (hθpos : 0 < θ_min) (hθle : θ_min ≤ 1)
    {p p' θ : ℝ → ℝ}
    (hSol : (IsWeakEA1D Len L h U p p' θ ∧ ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 Len)), θ_min ≤ θ x) ∨
      (IsWeakVI1D Len L h U p p' ∧ θ = fun _ => 1))
    (hChain : HasSobolevChainRule1D Len)
    (hStamp : HasStampacchiaLevelSet1D Len) :
    let W' := load1D Len (fun x => p x - L.p_a)
    let F' := runnerFriction1D Len L.η0 h U θ p'
    |W'| ≤ (Real.sqrt Real.pi * kappaStribeck r θ_min / θ_min ^ ((3 : ℝ) / 2)) *
      (F' ^ 2 / (L.η0 * U)) ∧
    (0 < W' → 1 < r →
      θ_min ^ ((3 : ℝ) / 2) / (Real.sqrt Real.pi * kappaStribeck r θ_min) ≤
        F' ^ 2 / (L.η0 * U * W')) ∧
    (θ_min = 1 → 0 < W' → 2 ≤ r →
      16 / (9 * Real.sqrt (cubicChordC r)) ≤ F' ^ 2 / (L.η0 * U * W')) ∧
    ((1496 : ℝ) / 1000 ≤ 16 / (9 * Real.sqrt (cubicChordC 2))) := by
  dsimp only
  set W' := load1D Len (fun x => p x - L.p_a)
  set F' := runnerFriction1D Len L.η0 h U θ p'
  set μ := volume.restrict (Set.Ioo 0 Len)
  have hSol' : (∃ θ', IsWeakEA1D Len L h U p p' θ') ∨ IsWeakVI1D Len L h U p p' := by
    rcases hSol with ⟨hEA, _⟩ | ⟨hVI, _⟩
    · exact Or.inl ⟨θ, hEA⟩
    · exact Or.inr hVI
  have hp_h01 : IsInH01_1D Len (fun x => p x - L.p_a) p' := by
    rcases hSol with ⟨hEA, _⟩ | ⟨hVI, _⟩
    · exact hEA.p_h01
    · exact hVI.p_h01
  have hθ_meas : AEStronglyMeasurable θ μ := by
    rcases hSol with ⟨hEA, _⟩ | ⟨_, hθ1⟩
    · exact hEA.θ_meas
    · rw [hθ1]; exact aestronglyMeasurable_const
  have hθ_ge : ∀ᵐ x ∂μ, θ_min ≤ θ x := by
    rcases hSol with ⟨_, hge⟩ | ⟨_, hθ1⟩
    · exact hge
    · rw [hθ1]; exact ae_of_all _ fun _ => hθle
  have hθ_le1 : ∀ᵐ x ∂μ, θ x ≤ 1 := by
    rcases hSol with ⟨hEA, _⟩ | ⟨_, hθ1⟩
    · exact hEA.θ_bounds.mono fun _ hx => hx.2
    · rw [hθ1]; exact ae_of_all _ fun _ => le_rfl
  obtain ⟨hh3p'2_int, hhp'_int, hDP_le, hcassels⟩ :=
    poiseuille1D_and_cassels1D hIso hh hU hSol' hChain hStamp
  set DC' := couetteFull1D Len L.η0 h U
  set DP' := poiseuilleEnergy1D Len L.η0 h p'
  have hDC'_nn : 0 ≤ DC' := by
    unfold DC' couetteFull1D
    refine mul_nonneg (by have := L.η0_pos; positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [hh.ae_bounds] with x hx
    exact inv_nonneg.mpr (lt_of_lt_of_le hh.hMin_pos hx.1).le
  have hDP'_nn : 0 ≤ DP' := by
    unfold DP' poiseuilleEnergy1D
    refine mul_nonneg (by have := L.η0_pos; positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [hh.ae_bounds] with x hx
    have hx_pos : 0 < h x := lt_of_lt_of_le hh.hMin_pos hx.1
    positivity
  have hinv_int : Integrable (fun x => (h x)⁻¹) μ := by
    refine (integrable_const hMin⁻¹).mono' hh.aestronglyMeasurable.inv₀ ?_
    filter_upwards [hh.ae_bounds] with x hx
    have hx_pos : 0 < h x := lt_of_lt_of_le hh.hMin_pos hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx_pos.le)]
    exact inv_anti₀ hh.hMin_pos hx.1
  have hf1_int : Integrable (fun x => θ x * (L.η0 * U / h x)) μ := by
    have hmeas : AEStronglyMeasurable (fun x => θ x * ((L.η0 * U) * (h x)⁻¹)) μ :=
      hθ_meas.mul (aestronglyMeasurable_const.mul hh.aestronglyMeasurable.inv₀)
    have hmeas' : AEStronglyMeasurable (fun x => θ x * (L.η0 * U / h x)) μ := by
      simpa only [div_eq_mul_inv] using hmeas
    refine (integrable_const (L.η0 * U * hMin⁻¹)).mono' hmeas' ?_
    filter_upwards [hh.ae_bounds, hθ_ge, hθ_le1] with x hx hθ1 hθ2
    have hx_pos : 0 < h x := lt_of_lt_of_le hh.hMin_pos hx.1
    have hθ_nn : 0 ≤ θ x := le_trans hθpos.le hθ1
    have hinv_le : (h x)⁻¹ ≤ hMin⁻¹ := inv_anti₀ hh.hMin_pos hx.1
    have hdiv_nn : 0 ≤ L.η0 * U / h x := by have := L.η0_pos; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hθ_nn hdiv_nn), div_eq_mul_inv]
    calc θ x * (L.η0 * U * (h x)⁻¹)
        ≤ 1 * (L.η0 * U * hMin⁻¹) :=
          mul_le_mul hθ2 (mul_le_mul_of_nonneg_left hinv_le (by have := L.η0_pos; positivity))
            (by have := L.η0_pos; positivity) zero_le_one
      _ = L.η0 * U * hMin⁻¹ := one_mul _
  have hf2_int : Integrable (fun x => (h x / 2) * p' x) μ := by
    have heq : (fun x => (h x / 2) * p' x) = (fun x => (1 / 2) * (h x * p' x)) := by
      ext x; ring
    rw [heq]
    exact hhp'_int.const_mul (1 / 2)
  have hcouette_le : θ_min * DC' ≤ U * ∫ x in Set.Ioo 0 Len, θ x * (L.η0 * U / h x) := by
    have h1 : θ_min * DC' = ∫ x in Set.Ioo 0 Len, (θ_min * L.η0 * U ^ 2) * (h x)⁻¹ := by
      unfold DC' couetteFull1D
      rw [integral_const_mul]; ring
    have h2 : U * (∫ x in Set.Ioo 0 Len, θ x * (L.η0 * U / h x)) =
        ∫ x in Set.Ioo 0 Len, U * (θ x * (L.η0 * U / h x)) := (integral_const_mul _ _).symm
    rw [h1, h2]
    refine integral_mono_ae (hinv_int.const_mul (θ_min * L.η0 * U ^ 2)) (hf1_int.const_mul U) ?_
    filter_upwards [hh.ae_bounds, hθ_ge] with x hx hθx
    have hx_pos : 0 < h x := lt_of_lt_of_le hh.hMin_pos hx.1
    have hη_pos := L.η0_pos
    have heq : U * (θ x * (L.η0 * U / h x)) = (θ x * L.η0 * U ^ 2) * (h x)⁻¹ := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθx hη_pos.le) (sq_nonneg U))
      (inv_nonneg.mpr hx_pos.le)
  have henergy : θ_min * DC' + DP' ≤ U * F' := by
    have hF_split : F' = (∫ x in Set.Ioo 0 Len, θ x * (L.η0 * U / h x)) +
        (∫ x in Set.Ioo 0 Len, (h x / 2) * p' x) := by
      unfold F' runnerFriction1D
      exact integral_add hf1_int hf2_int
    have hf2_eq : U * (∫ x in Set.Ioo 0 Len, (h x / 2) * p' x) =
        (U / 2) * (∫ x in Set.Ioo 0 Len, h x * p' x) := by
      have heq : (fun x => (h x / 2) * p' x) = (fun x => (1 / 2) * (h x * p' x)) := by
        ext x; ring
      rw [heq, integral_const_mul]; ring
    rw [hF_split, mul_add, hf2_eq]
    exact add_le_add hcouette_le hDP_le
  have habs_p'_int : Integrable (fun x => |p' x|) μ := by
    refine (hp_h01.2.1.integrable_sq.fun_add (integrable_const 1)).mono'
      hp_h01.2.1.aestronglyMeasurable.norm (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg (|p' x| - 1), sq_abs (p' x), abs_nonneg (p' x)]
  have hW'_le1 : |W'| ≤ (Len / 2) * ∫ x in Set.Ioo 0 Len, |p' x| := by
    have hibp := integral_1D_eq_neg_centered_deriv hh.L_pos hp_h01
    have hW'_eq : W' = -∫ x in Set.Ioo 0 Len, (x - Len / 2) * p' x := hibp
    rw [hW'_eq, abs_neg]
    calc |∫ x in Set.Ioo 0 Len, (x - Len / 2) * p' x|
        ≤ ∫ x in Set.Ioo 0 Len, |(x - Len / 2) * p' x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in Set.Ioo 0 Len, (Len / 2) * |p' x| := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (habs_p'_int.const_mul (Len / 2)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [abs_mul]
          have hxc : |x - Len / 2| ≤ Len / 2 :=
            abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          exact mul_le_mul_of_nonneg_right hxc (abs_nonneg _)
      _ = (Len / 2) * ∫ x in Set.Ioo 0 Len, |p' x| := integral_const_mul _ _
  have hG2_eq : (fun x => |p' x| ^ 2) = (fun x => (p' x) ^ 2) := by
    ext x; exact sq_abs (p' x)
  have hG2_int : Integrable (fun x => |p' x| ^ 2) μ := by
    rw [hG2_eq]; exact hp_h01.2.1.integrable_sq
  have hcs := (weighted_cauchy_schwarz hh.hMin_pos hh.r_ge_one hh.aestronglyMeasurable
    hh.ae_bounds hp_h01.2.1.aestronglyMeasurable.norm hG2_int).2
  simp_rw [Real.norm_eq_abs, sq_abs] at hcs
  have hLen_univ : μ.real Set.univ = Len := by
    dsimp only [μ]
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le hh.L_pos.le, sub_zero]
  have hchord := integral_inv_cube_le_cubicChordC (μ := μ)
    (by rw [hLen_univ]; exact hh.L_pos) hh.hMin_pos hh.r_ge_one
    hh.aestronglyMeasurable hh.ae_bounds
  rw [hLen_univ] at hchord
  have hW'_sq : W' ^ 2 ≤ (3 * cubicChordC r / (L.η0 ^ 2 * U ^ 6)) * DC' ^ 3 * DP' := by
    have hη_pos := L.η0_pos
    have hL_pos := hh.L_pos
    have hsq1 : W' ^ 2 ≤ (Len ^ 2 / 4) * (∫ x in Set.Ioo 0 Len, |p' x|) ^ 2 := by
      rw [← sq_abs]
      calc |W'| ^ 2
          ≤ ((Len / 2) * ∫ x in Set.Ioo 0 Len, |p' x|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg W') hW'_le1 2
        _ = (Len ^ 2 / 4) * (∫ x in Set.Ioo 0 Len, |p' x|) ^ 2 := by ring
    have hDP'_eq : ∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x) ^ 2 = 12 * L.η0 * DP' := by
      unfold DP' poiseuilleEnergy1D
      field_simp [hη_pos.ne']
    have hDC'_eq : (∫ x in Set.Ioo 0 Len, (h x)⁻¹) ^ 3 = DC' ^ 3 / (L.η0 ^ 3 * U ^ 6) := by
      unfold DC' couetteFull1D
      field_simp [hη_pos.ne', hU.ne']
    calc W' ^ 2
        ≤ (Len ^ 2 / 4) * (∫ x in Set.Ioo 0 Len, |p' x|) ^ 2 := hsq1
      _ ≤ (Len ^ 2 / 4) *
            ((∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x) ^ 2) *
              (∫ x in Set.Ioo 0 Len, (h x)⁻¹ ^ 3)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (Len ^ 2 / 4) * ((12 * L.η0 * DP') * (∫ x in Set.Ioo 0 Len, (h x)⁻¹ ^ 3)) := by
          rw [hDP'_eq]
      _ ≤ (Len ^ 2 / 4) *
            ((12 * L.η0 * DP') *
              ((cubicChordC r / Len ^ 2) * (∫ x in Set.Ioo 0 Len, (h x)⁻¹) ^ 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hchord (by positivity)) (by positivity)
      _ = (3 * cubicChordC r / (L.η0 ^ 2 * U ^ 6)) * DC' ^ 3 * DP' := by
          rw [hDC'_eq]
          field_simp [hL_pos.ne', hη_pos.ne', hU.ne']; ring
  have hmult := stribeck_core_bound hh.r_ge_one hθpos L.η0_pos hU hDC'_nn hDP'_nn
    henergy hcassels hW'_sq
  have hconj2 : 0 < W' → 1 < r →
      θ_min ^ ((3 : ℝ) / 2) / (Real.sqrt Real.pi * kappaStribeck r θ_min) ≤
        F' ^ 2 / (L.η0 * U * W') := by
    intro hW' hr1
    have hη_pos := L.η0_pos
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hκ_pos : 0 < kappaStribeck r θ_min := kappaStribeck_pos hr1 hθpos
    have hθ32_pos : 0 < θ_min ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hθpos _
    have hm := hmult
    rw [abs_of_pos hW'] at hm
    have hrew : (Real.sqrt Real.pi * kappaStribeck r θ_min / θ_min ^ ((3 : ℝ) / 2)) *
        (F' ^ 2 / (L.η0 * U)) =
        (Real.sqrt Real.pi * kappaStribeck r θ_min * F' ^ 2) /
          (θ_min ^ ((3 : ℝ) / 2) * (L.η0 * U)) := by ring
    rw [hrew, le_div_iff₀ (by positivity)] at hm
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hconj3 : θ_min = 1 → 0 < W' → 2 ≤ r →
      16 / (9 * Real.sqrt (cubicChordC r)) ≤ F' ^ 2 / (L.η0 * U * W') := by
    intro hθ1 hW' hr2
    have hr1 : 1 < r := by linarith
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hC_pos : 0 < cubicChordC r := lt_of_lt_of_le zero_lt_one (cubicChordC_bounds hr1.le).1
    have hc := hconj2 hW' hr1
    rw [hθ1, Real.one_rpow, kappaStribeck_one_of_two_le hr2] at hc
    have hrew : 1 / (Real.sqrt Real.pi *
          ((9 / (16 * Real.sqrt Real.pi)) * Real.sqrt (cubicChordC r))) =
        16 / (9 * Real.sqrt (cubicChordC r)) := by
      field_simp [(Real.sqrt_pos.mpr hpi_pos).ne', (Real.sqrt_pos.mpr hC_pos).ne']
    rwa [hrew] at hc
  have hconj4 : (1496 : ℝ) / 1000 ≤ 16 / (9 * Real.sqrt (cubicChordC 2)) := by
    rw [cubicChordC_two]
    have hden : 0 < 9 * Real.sqrt ((343 : ℝ) / 243) := by positivity
    rw [le_div_iff₀ hden]
    have hlhs_nn : 0 ≤ (1496 : ℝ) / 1000 * (9 * Real.sqrt ((343 : ℝ) / 243)) := by positivity
    rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
    refine Real.sqrt_le_sqrt ?_
    have hsq1 : ((1496 : ℝ) / 1000 * (9 * Real.sqrt ((343 : ℝ) / 243))) ^ 2 =
        ((1496 : ℝ) / 1000 * 9) ^ 2 * (Real.sqrt ((343 : ℝ) / 243)) ^ 2 := by ring
    rw [hsq1, Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨hmult, hconj2, hconj3, hconj4⟩

/-! ### Private Helpers for 1D Two-Level Step Slider (Theorem 3(3)(a) Part 2) -/

private theorem stribeckTwoLevel1D_eq_rat {r ε : ℝ}
    (hr : 1 < r) (hε0 : 0 < ε) (hε1 : ε < 1) :
    stribeckTwoLevel1D r ε =
      (4 * (ε * r + 1 - ε) * (ε * r ^ 3 + 1 - ε) - 3 * (ε * r ^ 2 + 1 - ε) ^ 2) ^ 2 /
        (3 * r ^ 2 * ε * (1 - ε) * (r - 1) * (ε * r ^ 3 + 1 - ε)) := by
  have hr0 : 0 < r := by linarith
  have hr_sub : 0 < r - 1 := by linarith
  have h1e : 0 < 1 - ε := by linarith
  have hD3 : 0 < ε * r ^ 3 + (1 - ε) := by positivity
  have hm3 : 0 < ε + (1 - ε) * r⁻¹ ^ 3 := by positivity
  have hW : 0 < 3 * ε * (1 - ε) * (r - 1) / (ε * r ^ 3 + (1 - ε)) := by positivity
  unfold stribeckTwoLevel1D
  dsimp only
  field_simp [hr0.ne', hr_sub.ne', hε0.ne', h1e.ne', hD3.ne', hm3.ne', hW.ne',
    (by linarith : ε * r ^ 3 + 1 - ε ≠ 0)]; ring

private theorem stribeckTwoLevel1D_sub_three_sos {r ε : ℝ}
    (hr : 1 < r) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let v := r * ε / (1 - ε)
    stribeckTwoLevel1D r ε - 3 =
      ((r ^ 2 * v ^ 2 - (4 * r ^ 2 - 3 * r - 5) / 2 * v + 1) ^ 2 +
        (3 / 4) * v * (r - 1) ^ 2 * ((4 * r * v - 2) ^ 2 + (2 * r - 5) ^ 2 * v)) /
        (3 * v * (r - 1) * (r + v) * (r ^ 2 * v + 1)) := by
  dsimp only
  set v := r * ε / (1 - ε)
  have hr0 : 0 < r := by linarith
  have hr_sub : 0 < r - 1 := by linarith
  have h1e : 0 < 1 - ε := by linarith
  have hv_pos : 0 < v := by positivity
  have hrv_pos : 0 < r + v := by positivity
  have hr2v_pos : 0 < r ^ 2 * v + 1 := by positivity
  have hε_eq : ε = v / (v + r) := by
    have hv : v * (1 - ε) = r * ε := div_mul_cancel₀ _ h1e.ne'
    rw [eq_div_iff (by positivity)]
    linarith
  rw [stribeckTwoLevel1D_eq_rat hr hε0 hε1]
  have h1m : 1 - ε = r / (v + r) := by
    rw [hε_eq, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]; ring
  have h1m' : ε * r ^ 3 + 1 - ε = r * (r ^ 2 * v + 1) / (v + r) := by
    rw [hε_eq, eq_div_iff (by positivity), sub_mul, add_mul, mul_right_comm,
      div_mul_cancel₀ _ (by positivity)]; ring
  have hεr1 : ε * r + 1 - ε = r * (v + 1) / (v + r) := by
    rw [hε_eq, eq_div_iff (by positivity), sub_mul, add_mul, mul_right_comm,
      div_mul_cancel₀ _ (by positivity)]; ring
  have hεr2 : ε * r ^ 2 + 1 - ε = r * (r * v + 1) / (v + r) := by
    rw [hε_eq, eq_div_iff (by positivity), sub_mul, add_mul, mul_right_comm,
      div_mul_cancel₀ _ (by positivity)]; ring
  rw [hεr1, h1m', hεr2, h1m, hε_eq]
  set VR : ℝ := v + r with hVR_def
  have hVR_ne : VR ≠ 0 := by positivity
  set R2V : ℝ := r ^ 2 * v + 1 with hR2V_def
  have hR2V_ne : R2V ≠ 0 := hr2v_pos.ne'
  have hrv_vr : r + v = VR := by rw [hVR_def]; ring
  rw [hrv_vr]
  field_simp [hv_pos.ne', hr0.ne', hr_sub.ne', hVR_ne, hR2V_ne]
  rw [hVR_def, hR2V_def]
  ring

private theorem stribeckTwoLevel1D_z_form {r ε : ℝ}
    (hr : 1 < r) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let z := r ^ 3 * ε / (1 - ε)
    stribeckTwoLevel1D r ε =
      (z ^ 2 + (4 * r ^ 2 - 6 * r + 4) * z + r ^ 2) ^ 2 /
        (3 * z * (r - 1) * (r ^ 3 + z) * (z + 1)) := by
  dsimp only
  set z := r ^ 3 * ε / (1 - ε)
  have hr0 : 0 < r := by linarith
  have hr_sub : 0 < r - 1 := by linarith
  have h1e : 0 < 1 - ε := by linarith
  have hz_pos : 0 < z := by positivity
  have hr3z_pos : 0 < r ^ 3 + z := by positivity
  have hz1_pos : 0 < z + 1 := by positivity
  have hε_eq : ε = z / (z + r ^ 3) := by
    have hz : z * (1 - ε) = r ^ 3 * ε := div_mul_cancel₀ _ h1e.ne'
    rw [eq_div_iff (by positivity)]
    linarith
  rw [stribeckTwoLevel1D_eq_rat hr hε0 hε1]
  have h1m : 1 - ε = r ^ 3 / (z + r ^ 3) := by
    rw [hε_eq, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]; ring
  have h1m' : ε * r ^ 3 + 1 - ε = r ^ 3 * (z + 1) / (z + r ^ 3) := by
    rw [hε_eq, eq_div_iff (by positivity), sub_mul, add_mul, mul_right_comm,
      div_mul_cancel₀ _ (by positivity)]; ring
  have hεr1 : ε * r + 1 - ε = r * (z + r ^ 2) / (z + r ^ 3) := by
    rw [hε_eq, eq_div_iff (by positivity), sub_mul, add_mul, mul_right_comm,
      div_mul_cancel₀ _ (by positivity)]; ring
  have hεr2 : ε * r ^ 2 + 1 - ε = r ^ 2 * (z + r) / (z + r ^ 3) := by
    rw [hε_eq, eq_div_iff (by positivity), sub_mul, add_mul, mul_right_comm,
      div_mul_cancel₀ _ (by positivity)]; ring
  rw [hεr1, h1m', hεr2, h1m, hε_eq]
  set ZR : ℝ := z + r ^ 3 with hZR_def
  have hZR_ne : ZR ≠ 0 := by positivity
  set Z1 : ℝ := z + 1 with hZ1_def
  have hZ1_ne : Z1 ≠ 0 := hz1_pos.ne'
  have hrz_zr : r ^ 3 + z = ZR := by rw [hZR_def]; ring
  rw [hrz_zr]
  field_simp [hz_pos.ne', hr0.ne', hr_sub.ne', hZR_ne, hZ1_ne]
  rw [hZ1_def]
  ring

private noncomputable def smoothPlateau (a b δ : ℝ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((x - (a + δ)) * δ⁻¹) *
    Real.smoothTransition (((b - δ) - x) * δ⁻¹)

private theorem smoothPlateau_contDiff (a b δ : ℝ) :
    ContDiff ℝ ∞ (smoothPlateau a b δ) := by
  unfold smoothPlateau
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => (x - (a + δ)) * δ⁻¹) :=
    (contDiff_id.sub contDiff_const).mul contDiff_const
  have h2 : ContDiff ℝ ∞ (fun x : ℝ => ((b - δ) - x) * δ⁻¹) :=
    (contDiff_const.sub contDiff_id).mul contDiff_const
  exact ((@Real.smoothTransition.contDiff (⊤ : ℕ∞)).comp h1).mul
    ((@Real.smoothTransition.contDiff (⊤ : ℕ∞)).comp h2)

private theorem smoothPlateau_nonneg (a b δ x : ℝ) :
    0 ≤ smoothPlateau a b δ x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem smoothPlateau_le_one (a b δ x : ℝ) :
    smoothPlateau a b δ x ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg ((x - (a + δ)) * δ⁻¹)
  have h2 := Real.smoothTransition.le_one ((x - (a + δ)) * δ⁻¹)
  have h3 := Real.smoothTransition.nonneg (((b - δ) - x) * δ⁻¹)
  have h4 := Real.smoothTransition.le_one (((b - δ) - x) * δ⁻¹)
  unfold smoothPlateau
  nlinarith

private theorem smoothPlateau_zero_left {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ a + δ) :
    smoothPlateau a b δ x = 0 := by
  unfold smoothPlateau
  have hle : (x - (a + δ)) * δ⁻¹ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_nonneg.mpr hδ.le)
  rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul]

private theorem smoothPlateau_zero_right {a b δ x : ℝ} (hδ : 0 < δ) (hx : b - δ ≤ x) :
    smoothPlateau a b δ x = 0 := by
  unfold smoothPlateau
  have hle : ((b - δ) - x) * δ⁻¹ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_nonneg.mpr hδ.le)
  rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]

private theorem smoothPlateau_one {a b δ x : ℝ} (hδ : 0 < δ)
    (hx1 : a + 2 * δ ≤ x) (hx2 : x ≤ b - 2 * δ) :
    smoothPlateau a b δ x = 1 := by
  unfold smoothPlateau
  have h1 : 1 ≤ (x - (a + δ)) * δ⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hδ]; linarith
  have h2 : 1 ≤ ((b - δ) - x) * δ⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hδ]; linarith
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

private theorem smoothPlateau_integral_bounds {Len a b δ : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ Len) (hδ : 0 < δ) (hab : a + 4 * δ ≤ b) :
    (b - a) - 4 * δ ≤ ∫ t in (0 : ℝ)..Len, smoothPlateau a b δ t ∧
    ∫ t in (0 : ℝ)..Len, smoothPlateau a b δ t ≤ b - a := by
  have hcont : Continuous (smoothPlateau a b δ) := (smoothPlateau_contDiff a b δ).continuous
  have hii : ∀ p q : ℝ, IntervalIntegrable (smoothPlateau a b δ) volume p q :=
    fun p q => hcont.intervalIntegrable p q
  constructor
  · have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hii 0 (a + 2 * δ)) (hii (a + 2 * δ) (b - 2 * δ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hii 0 (b - 2 * δ)) (hii (b - 2 * δ) Len)
    have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..(a + 2 * δ), smoothPlateau a b δ t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => smoothPlateau_nonneg a b δ t)
    have hnn2 : 0 ≤ ∫ t in (b - 2 * δ)..Len, smoothPlateau a b δ t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => smoothPlateau_nonneg a b δ t)
    have hmid : ∫ t in (a + 2 * δ)..(b - 2 * δ), smoothPlateau a b δ t = (b - a) - 4 * δ := by
      have hcongr : Set.EqOn (smoothPlateau a b δ) (fun _ => (1 : ℝ))
          (Set.uIcc (a + 2 * δ) (b - 2 * δ)) := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact smoothPlateau_one hδ ht.1 ht.2
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
        smul_eq_mul, mul_one]
      ring
    linarith
  · have h1 := intervalIntegral.integral_add_adjacent_intervals (hii 0 a) (hii a b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hii 0 b) (hii b Len)
    have hz1 : ∫ t in (0 : ℝ)..a, smoothPlateau a b δ t = 0 := by
      have hcongr : Set.EqOn (smoothPlateau a b δ) (fun _ => (0 : ℝ)) (Set.uIcc 0 a) := by
        intro t ht
        rw [Set.uIcc_of_le ha] at ht
        exact smoothPlateau_zero_left hδ (by linarith [ht.2])
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
        smul_eq_mul, mul_zero]
    have hz2 : ∫ t in b..Len, smoothPlateau a b δ t = 0 := by
      have hcongr : Set.EqOn (smoothPlateau a b δ) (fun _ => (0 : ℝ)) (Set.uIcc b Len) := by
        intro t ht
        rw [Set.uIcc_of_le hb] at ht
        exact smoothPlateau_zero_right hδ (by linarith [ht.1])
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
        smul_eq_mul, mul_zero]
    have hmid : ∫ t in a..b, smoothPlateau a b δ t ≤ b - a := by
      calc ∫ t in a..b, smoothPlateau a b δ t
          ≤ ∫ _ in a..b, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hii a b)
              intervalIntegrable_const (fun t _ => smoothPlateau_le_one a b δ t)
        _ = b - a := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith

private theorem intervalIntegrable_of_measurable_bounded {f : ℝ → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  constructor
  · refine (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hC x
  · refine (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hC x

private theorem isInH01_1D_tent {Len xs c1 c2 : ℝ}
    (hxs_pos : 0 < xs) (hxs_lt : xs < Len)
    (hbal : xs * c1 + (Len - xs) * c2 = 0) :
    let u' : ℝ → ℝ := fun x => if x < xs then c1 else c2
    let u : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, u' t
    (∀ x, 0 ≤ x → x ≤ xs → u x = c1 * x) ∧
    (∀ x, xs ≤ x → x ≤ Len → u x = -c2 * (Len - x)) ∧
    IsInH01_1D Len u u' := by
  dsimp only
  set u' : ℝ → ℝ := fun x => if x < xs then c1 else c2
  set u : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, u' t
  have hLen : 0 < Len := lt_trans hxs_pos hxs_lt
  have hsub_pos : 0 < Len - xs := sub_pos.mpr hxs_lt
  have hu'_meas : Measurable u' :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hu'_bound : ∀ x, |u' x| ≤ |c1| + |c2| := by
    intro x; dsimp only [u']
    split_ifs <;> [linarith [abs_nonneg c2]; linarith [abs_nonneg c1]]
  have hu'_ii : ∀ a b : ℝ, IntervalIntegrable u' volume a b :=
    intervalIntegrable_of_measurable_bounded hu'_meas hu'_bound
  have hu_left : ∀ x, 0 ≤ x → x ≤ xs → u x = c1 * x := by
    intro x hx0 hxxs
    dsimp only [u]
    have hcongr : Set.EqOn u' (fun _ => c1) (Set.Ioo 0 x) := by
      intro t ht
      dsimp only [u']
      exact ite_eq_left (lt_of_lt_of_le ht.2 hxxs)
    rw [intervalIntegral.integral_congr_Ioo_of_le hx0 hcongr,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hu_right : ∀ x, xs ≤ x → x ≤ Len → u x = -c2 * (Len - x) := by
    intro x hxsx _
    dsimp only [u]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hu'_ii 0 xs) (hu'_ii xs x)]
    have h1 : ∫ t in (0 : ℝ)..xs, u' t = c1 * xs := hu_left xs hxs_pos.le le_rfl
    have hcongr : Set.EqOn u' (fun _ => c2) (Set.Ioo xs x) := by
      intro t ht
      dsimp only [u']
      exact ite_eq_right (not_lt.mpr ht.1.le)
    have h2 : ∫ t in xs..x, u' t = c2 * (x - xs) := by
      rw [intervalIntegral.integral_congr_Ioo_of_le hxsx hcongr,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [h1, h2]
    linarith [hbal]
  refine ⟨hu_left, hu_right, ?_⟩
  set μ := volume.restrict (Set.Ioo 0 Len)
  have hu'_memLp : MemLp u' 2 μ := by
    rw [memLp_two_iff_integrable_sq hu'_meas.aestronglyMeasurable]
    refine (integrable_const ((|c1| + |c2|) ^ 2)).mono'
      (hu'_meas.aestronglyMeasurable.pow 2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu'_bound x) 2
  have hu_memLp : MemLp u 2 μ := by
    set u_pw : ℝ → ℝ := fun x => if x < xs then c1 * x else -c2 * (Len - x)
    have hupw_meas : Measurable u_pw :=
      Measurable.ite measurableSet_Iio (measurable_const.mul measurable_id)
        (measurable_const.mul (measurable_const.sub measurable_id))
    have hu_ae : u_pw =ᵐ[μ] u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      dsimp only [u_pw]
      split_ifs with hlt
      · exact (hu_left x hx.1.le hlt.le).symm
      · exact (hu_right x (not_lt.mp hlt) hx.2.le).symm
    have hu_aemeas : AEStronglyMeasurable u μ := hupw_meas.aestronglyMeasurable.congr hu_ae
    rw [memLp_two_iff_integrable_sq hu_aemeas]
    refine (integrable_const (((|c1| + |c2|) * Len) ^ 2)).mono' (hu_aemeas.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    by_cases hlt : x < xs
    · rw [hu_left x hx.1.le hlt.le, abs_mul, abs_of_pos hx.1]
      nlinarith [abs_nonneg c1, abs_nonneg c2, hx.2]
    · rw [hu_right x (not_lt.mp hlt) hx.2.le, abs_mul, abs_neg,
        abs_of_pos (sub_pos.mpr hx.2)]
      nlinarith [abs_nonneg c1, abs_nonneg c2, hx.1]
  set m_min : ℝ := min xs (Len - xs)
  have hm_pos : 0 < m_min := lt_min hxs_pos hsub_pos
  set δ : ℕ → ℝ := fun n => (m_min / 8) * (1 / ((n : ℝ) + 1))
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n => by dsimp only [δ]; positivity
  have hδ_le : ∀ n : ℕ, 8 * δ n ≤ m_min := by
    intro n
    dsimp only [δ]
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_pos n
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    nlinarith
  have hδ_xs : ∀ n : ℕ, 4 * δ n ≤ xs / 2 := by
    intro n
    have h1 : m_min ≤ xs := min_le_left _ _
    linarith [hδ_le n]
  have hδ_r : ∀ n : ℕ, 4 * δ n ≤ (Len - xs) / 2 := by
    intro n
    have h1 : m_min ≤ Len - xs := min_le_right _ _
    linarith [hδ_le n]
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h0 := Filter.Tendsto.const_mul (m_min / 8)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at h0
    exact h0
  set b1 : ℕ → ℝ → ℝ := fun n => smoothPlateau 0 xs (δ n)
  set b2 : ℕ → ℝ → ℝ := fun n => smoothPlateau xs Len (δ n)
  set I1 : ℕ → ℝ := fun n => ∫ t in (0 : ℝ)..Len, b1 n t
  set I2 : ℕ → ℝ := fun n => ∫ t in (0 : ℝ)..Len, b2 n t
  have hI1_bounds : ∀ n : ℕ, xs - 4 * δ n ≤ I1 n ∧ I1 n ≤ xs := by
    intro n
    have hb := smoothPlateau_integral_bounds (Len := Len) le_rfl hxs_lt.le (hδ_pos n)
      (by linarith [hδ_xs n])
    simpa [I1, b1] using hb
  have hI2_bounds : ∀ n : ℕ, (Len - xs) - 4 * δ n ≤ I2 n ∧ I2 n ≤ Len - xs := by
    intro n
    exact smoothPlateau_integral_bounds (Len := Len) hxs_pos.le le_rfl (hδ_pos n)
      (by linarith [hδ_r n])
  have hI1_nn : ∀ n : ℕ, 0 ≤ I1 n := fun n => by linarith [(hI1_bounds n).1, hδ_xs n]
  have hI2_ge : ∀ n : ℕ, (Len - xs) / 2 ≤ I2 n := fun n => by
    linarith [(hI2_bounds n).1, hδ_r n]
  have hI2_pos : ∀ n : ℕ, 0 < I2 n := fun n => lt_of_lt_of_le (half_pos hsub_pos) (hI2_ge n)
  set c2n : ℕ → ℝ := fun n => -c1 * I1 n / I2 n
  set gn : ℕ → ℝ → ℝ := fun n x => c1 * b1 n x + c2n n * b2 n x
  set ψ : ℕ → ℝ → ℝ := fun n x => ∫ t in (0 : ℝ)..x, gn n t
  have hgn_smooth : ∀ n : ℕ, ContDiff ℝ ∞ (gn n) := fun n =>
    (contDiff_const.mul (smoothPlateau_contDiff 0 xs (δ n))).add
      (contDiff_const.mul (smoothPlateau_contDiff xs Len (δ n)))
  have hgn_cont : ∀ n : ℕ, Continuous (gn n) := fun n => (hgn_smooth n).continuous
  have hgn_int_zero : ∀ n : ℕ, ∫ t in (0 : ℝ)..Len, gn n t = 0 := by
    intro n
    dsimp only [gn]
    have hi1 : IntervalIntegrable (fun t => c1 * b1 n t) volume 0 Len :=
      (continuous_const.mul (smoothPlateau_contDiff 0 xs (δ n)).continuous).intervalIntegrable 0 Len
    have hi2 : IntervalIntegrable (fun t => c2n n * b2 n t) volume 0 Len :=
      (continuous_const.mul (smoothPlateau_contDiff xs Len (δ n)).continuous).intervalIntegrable 0 Len
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change c1 * I1 n + (-c1 * I1 n / I2 n) * I2 n = 0
    have hne := (hI2_pos n).ne'
    field_simp [hne]; ring
  have hψ_deriv : ∀ n : ℕ, deriv (ψ n) = gn n := by
    intro n
    ext x
    exact (intervalIntegral.integral_hasDerivAt_right
      ((hgn_cont n).intervalIntegrable 0 x)
      ((hgn_cont n).stronglyMeasurableAtFilter volume (𝓝 x))
      (hgn_cont n).continuousAt).deriv
  have hψ_test : ∀ n : ℕ, IsTestFun1D Len (ψ n) := by
    intro n
    have hψ_diff : Differentiable ℝ (ψ n) := fun x =>
      (intervalIntegral.integral_hasDerivAt_right
        ((hgn_cont n).intervalIntegrable 0 x)
        ((hgn_cont n).stronglyMeasurableAtFilter volume (𝓝 x))
        (hgn_cont n).continuousAt).differentiableAt
    have hψ_smooth : ContDiff ℝ ∞ (ψ n) :=
      contDiff_infty_iff_deriv.mpr ⟨hψ_diff, by rw [hψ_deriv n]; exact hgn_smooth n⟩
    have hψ_zero_left : ∀ x : ℝ, x ≤ δ n → ψ n x = 0 := by
      intro x hx
      dsimp only [ψ]
      have hcongr : Set.EqOn (gn n) (fun _ => (0 : ℝ)) (Set.uIcc 0 x) := by
        intro t ht
        rw [Set.mem_uIcc] at ht
        have ht_le : t ≤ δ n := by
          rcases ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [hδ_pos n]
        dsimp only [gn, b1, b2]
        rw [smoothPlateau_zero_left (hδ_pos n) (by linarith),
          smoothPlateau_zero_left (hδ_pos n) (by linarith), mul_zero, mul_zero, add_zero]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
        smul_eq_mul, mul_zero]
    have hψ_zero_right : ∀ x : ℝ, Len - δ n ≤ x → ψ n x = 0 := by
      intro x hx
      dsimp only [ψ]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hgn_cont n).intervalIntegrable 0 Len) ((hgn_cont n).intervalIntegrable Len x),
        hgn_int_zero n, zero_add]
      have hcongr : Set.EqOn (gn n) (fun _ => (0 : ℝ)) (Set.uIcc Len x) := by
        intro t ht
        rw [Set.mem_uIcc] at ht
        have ht_ge : Len - δ n ≤ t := by
          rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hδ_pos n]
        dsimp only [gn, b1, b2]
        rw [smoothPlateau_zero_right (hδ_pos n) (by linarith [hδ_r n, hδ_pos n]),
          smoothPlateau_zero_right (hδ_pos n) ht_ge, mul_zero, mul_zero, add_zero]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
        smul_eq_mul, mul_zero]
    have hsupp : Function.support (ψ n) ⊆ Set.Icc (δ n) (Len - δ n) := by
      intro x hx
      rw [Function.mem_support] at hx
      refine ⟨?_, ?_⟩
      · by_contra hlt
        exact hx (hψ_zero_left x (not_le.mp hlt).le)
      · by_contra hgt
        exact hx (hψ_zero_right x (not_le.mp hgt).le)
    have hcs : HasCompactSupport (ψ n) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
    have htsupp : tsupport (ψ n) ⊆ Set.Ioo 0 Len := by
      refine (closure_minimal hsupp isClosed_Icc).trans ?_
      intro x hx
      exact ⟨lt_of_lt_of_le (hδ_pos n) hx.1, lt_of_le_of_lt hx.2 (by linarith [hδ_pos n])⟩
    exact ⟨hψ_smooth, hcs, htsupp⟩
  have hI1_lim : Tendsto I1 atTop (𝓝 xs) := by
    have hlow : Tendsto (fun n => xs - 4 * δ n) atTop (𝓝 xs) := by
      have h4 := Filter.Tendsto.const_mul 4 hδ_lim
      rw [mul_zero] at h4
      simpa using tendsto_const_nhds.sub h4
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => (hI1_bounds n).1) (fun n => (hI1_bounds n).2)
  have hI2_lim : Tendsto I2 atTop (𝓝 (Len - xs)) := by
    have hlow : Tendsto (fun n => (Len - xs) - 4 * δ n) atTop (𝓝 (Len - xs)) := by
      have h4 := Filter.Tendsto.const_mul 4 hδ_lim
      rw [mul_zero] at h4
      simpa using tendsto_const_nhds.sub h4
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => (hI2_bounds n).1) (fun n => (hI2_bounds n).2)
  have hc2_eq : c2 = -c1 * xs / (Len - xs) := by
    rw [eq_comm]
    have hdiff : (-c1 * xs / (Len - xs)) - c2 = 0 := by
      field_simp [hsub_pos.ne']; linarith [hbal]
    linarith
  have hc2n_lim : Tendsto c2n atTop (𝓝 c2) := by
    rw [hc2_eq]
    exact (Filter.Tendsto.const_mul (-c1) hI1_lim).div hI2_lim hsub_pos.ne'
  have hc2n_bound : ∀ n : ℕ, |c2n n| ≤ 2 * |c2| := by
    intro n
    have hc2_abs : |c2| = |c1| * xs / (Len - xs) := by
      rw [hc2_eq, abs_div, abs_mul, abs_neg, abs_of_pos hxs_pos, abs_of_pos hsub_pos]
    dsimp only [c2n]
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (hI1_nn n), abs_of_pos (hI2_pos n)]
    have hle1 : |c1| * I1 n / I2 n ≤ |c1| * xs / ((Len - xs) / 2) := by
      rw [div_le_div_iff₀ (hI2_pos n) (half_pos hsub_pos)]
      have hm : I1 n * ((Len - xs) / 2) ≤ xs * I2 n :=
        mul_le_mul (hI1_bounds n).2 (hI2_ge n) (half_pos hsub_pos).le hxs_pos.le
      calc (|c1| * I1 n) * ((Len - xs) / 2)
          = |c1| * (I1 n * ((Len - xs) / 2)) := by ring
        _ ≤ |c1| * (xs * I2 n) := mul_le_mul_of_nonneg_left hm (abs_nonneg c1)
        _ = (|c1| * xs) * I2 n := by ring
    have hrew : |c1| * xs / ((Len - xs) / 2) = 2 * |c2| := by
      rw [hc2_abs]
      field_simp [hsub_pos.ne']
    linarith
  set M_err : ℝ := 2 * |c1| + 3 * |c2|
  have herr_bound : ∀ (n : ℕ) (x : ℝ), |gn n x - u' x| ≤ M_err := by
    intro n x
    have hb1_abs : |b1 n x| ≤ 1 := by
      rw [abs_of_nonneg (smoothPlateau_nonneg _ _ _ _)]
      exact smoothPlateau_le_one _ _ _ _
    have hb2_abs : |b2 n x| ≤ 1 := by
      rw [abs_of_nonneg (smoothPlateau_nonneg _ _ _ _)]
      exact smoothPlateau_le_one _ _ _ _
    have hgn_abs : |gn n x| ≤ |c1| + 2 * |c2| := by
      dsimp only [gn]
      calc |c1 * b1 n x + c2n n * b2 n x|
          ≤ |c1 * b1 n x| + |c2n n * b2 n x| := abs_add_le _ _
        _ = |c1| * |b1 n x| + |c2n n| * |b2 n x| := by rw [abs_mul, abs_mul]
        _ ≤ |c1| * 1 + (2 * |c2|) * 1 :=
            add_le_add
              (mul_le_mul_of_nonneg_left hb1_abs (abs_nonneg _))
              (mul_le_mul (hc2n_bound n) hb2_abs (abs_nonneg _) (by positivity))
        _ = |c1| + 2 * |c2| := by ring
    calc |gn n x - u' x|
        = |gn n x + (-u' x)| := by rw [sub_eq_add_neg]
      _ ≤ |gn n x| + |-u' x| := abs_add_le _ _
      _ = |gn n x| + |u' x| := by rw [abs_neg]
      _ ≤ (|c1| + 2 * |c2|) + (|c1| + |c2|) := add_le_add hgn_abs (hu'_bound x)
      _ = M_err := by dsimp only [M_err]; ring
  have hderiv_l2 : Tendsto (fun n => ∫ x in Set.Ioo 0 Len, (deriv (ψ n) x - u' x) ^ 2)
      atTop (𝓝 0) := by
    have hbound_n : ∀ n : ℕ,
        0 ≤ ∫ x in Set.Ioo 0 Len, (deriv (ψ n) x - u' x) ^ 2 ∧
        ∫ x in Set.Ioo 0 Len, (deriv (ψ n) x - u' x) ^ 2 ≤
          8 * M_err ^ 2 * δ n + Len * (c2n n - c2) ^ 2 := by
      intro n
      rw [hψ_deriv n]
      refine ⟨integral_nonneg (fun _ => sq_nonneg _), ?_⟩
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hLen.le]
      set sqf : ℝ → ℝ := fun x => (gn n x - u' x) ^ 2
      have hsqf_meas : Measurable sqf :=
        ((_root_.continuous_pow 2).measurable).comp ((hgn_cont n).measurable.sub hu'_meas)
      have hsqf_bd : ∀ x : ℝ, |sqf x| ≤ M_err ^ 2 := by
        intro x
        dsimp only [sqf]
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (herr_bound n x) 2
      have hii : ∀ p q : ℝ, IntervalIntegrable sqf volume p q :=
        intervalIntegrable_of_measurable_bounded hsqf_meas hsqf_bd
      set p1 := 2 * δ n
      set p2 := xs - 2 * δ n
      set p3 := xs + 2 * δ n
      set p4 := Len - 2 * δ n
      have hp01 : 0 ≤ p1 := by dsimp only [p1]; linarith [hδ_pos n]
      have hp12 : p1 ≤ p2 := by dsimp only [p1, p2]; linarith [hδ_xs n]
      have hp23 : p2 ≤ p3 := by dsimp only [p2, p3]; linarith [hδ_pos n]
      have hp34 : p3 ≤ p4 := by dsimp only [p3, p4]; linarith [hδ_r n]
      have hp45 : p4 ≤ Len := by dsimp only [p4]; linarith [hδ_pos n]
      have hs1 := intervalIntegral.integral_add_adjacent_intervals (hii 0 p1) (hii p1 p2)
      have hs2 := intervalIntegral.integral_add_adjacent_intervals (hii 0 p2) (hii p2 p3)
      have hs3 := intervalIntegral.integral_add_adjacent_intervals (hii 0 p3) (hii p3 p4)
      have hs4 := intervalIntegral.integral_add_adjacent_intervals (hii 0 p4) (hii p4 Len)
      have hi1 : ∫ x in (0 : ℝ)..p1, sqf x ≤ p1 * M_err ^ 2 := by
        calc ∫ x in (0 : ℝ)..p1, sqf x
            ≤ ∫ _ in (0 : ℝ)..p1, M_err ^ 2 :=
              intervalIntegral.integral_mono_on hp01 (hii 0 p1) intervalIntegrable_const
                (fun x _ => le_trans (le_abs_self _) (hsqf_bd x))
          _ = p1 * M_err ^ 2 := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hi2 : ∫ x in p1..p2, sqf x = 0 := by
        have hcongr : Set.EqOn sqf (fun _ => (0 : ℝ)) (Set.Ioo p1 p2) := by
          intro x hx
          dsimp only [sqf, gn, b1, b2, u']
          have hx_lt_xs : x < xs := lt_of_lt_of_le hx.2 (by dsimp only [p2]; linarith [hδ_pos n])
          rw [smoothPlateau_one (hδ_pos n) (by dsimp only [p1] at hx; linarith [hx.1]) hx.2.le,
            smoothPlateau_zero_left (hδ_pos n) (by linarith [hx_lt_xs, hδ_pos n]),
            ite_eq_left hx_lt_xs]
          ring
        rw [intervalIntegral.integral_congr_Ioo_of_le hp12 hcongr,
          intervalIntegral.integral_const, smul_eq_mul, mul_zero]
      have hi3 : ∫ x in p2..p3, sqf x ≤ (p3 - p2) * M_err ^ 2 := by
        calc ∫ x in p2..p3, sqf x
            ≤ ∫ _ in p2..p3, M_err ^ 2 :=
              intervalIntegral.integral_mono_on hp23 (hii p2 p3) intervalIntegrable_const
                (fun x _ => le_trans (le_abs_self _) (hsqf_bd x))
          _ = (p3 - p2) * M_err ^ 2 := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
      have hi4 : ∫ x in p3..p4, sqf x ≤ Len * (c2n n - c2) ^ 2 := by
        have hcongr : Set.EqOn sqf (fun _ => (c2n n - c2) ^ 2) (Set.Ioo p3 p4) := by
          intro x hx
          dsimp only [sqf, gn, b1, b2, u']
          have hxs_lt_x : xs < x := lt_of_le_of_lt (by dsimp only [p3]; linarith [hδ_pos n]) hx.1
          rw [smoothPlateau_zero_right (hδ_pos n) (by linarith [hxs_lt_x, hδ_pos n]),
            smoothPlateau_one (hδ_pos n) hx.1.le hx.2.le,
            ite_eq_right (not_lt.mpr hxs_lt_x.le)]
          ring
        rw [intervalIntegral.integral_congr_Ioo_of_le hp34 hcongr,
          intervalIntegral.integral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by dsimp only [p3, p4]; linarith [hxs_pos, hδ_pos n]) (sq_nonneg _)
      have hi5 : ∫ x in p4..Len, sqf x ≤ (Len - p4) * M_err ^ 2 := by
        calc ∫ x in p4..Len, sqf x
            ≤ ∫ _ in p4..Len, M_err ^ 2 :=
              intervalIntegral.integral_mono_on hp45 (hii p4 Len) intervalIntegrable_const
                (fun x _ => le_trans (le_abs_self _) (hsqf_bd x))
          _ = (Len - p4) * M_err ^ 2 := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
      have hsum_len : p1 * M_err ^ 2 + (p3 - p2) * M_err ^ 2 + (Len - p4) * M_err ^ 2 =
          8 * M_err ^ 2 * δ n := by
        dsimp only [p1, p2, p3, p4]; ring
      change ∫ x in (0 : ℝ)..Len, sqf x ≤ 8 * M_err ^ 2 * δ n + Len * (c2n n - c2) ^ 2
      linarith
    have hup_lim : Tendsto (fun n => 8 * M_err ^ 2 * δ n + Len * (c2n n - c2) ^ 2)
        atTop (𝓝 0) := by
      have ht1 := Filter.Tendsto.const_mul (8 * M_err ^ 2) hδ_lim
      rw [mul_zero] at ht1
      have hsub_c : Tendsto (fun n => c2n n - c2) atTop (𝓝 (c2 - c2)) :=
        hc2n_lim.sub tendsto_const_nhds
      rw [sub_self] at hsub_c
      have hsq_c : Tendsto (fun n => (c2n n - c2) ^ 2) atTop (𝓝 0) := by
        have hm := hsub_c.mul hsub_c
        simpa [sq] using hm
      have ht2 := Filter.Tendsto.const_mul Len hsq_c
      rw [mul_zero] at ht2
      simpa using ht1.add ht2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup_lim
      (fun n => (hbound_n n).1) (fun n => (hbound_n n).2)
  have hval_l2 : Tendsto (fun n => ∫ x in Set.Ioo 0 Len, (ψ n x - u x) ^ 2)
      atTop (𝓝 0) := by
    have hLen_univ : μ.real Set.univ = Len := by
      dsimp only [μ]
      rw [measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le hLen.le, sub_zero]
    have hbound_u : ∀ n : ℕ,
        0 ≤ ∫ x in Set.Ioo 0 Len, (ψ n x - u x) ^ 2 ∧
        ∫ x in Set.Ioo 0 Len, (ψ n x - u x) ^ 2 ≤
          Len ^ 2 * ∫ t in Set.Ioo 0 Len, (deriv (ψ n) t - u' t) ^ 2 := by
      intro n
      refine ⟨integral_nonneg (fun _ => sq_nonneg _), ?_⟩
      rw [hψ_deriv n]
      have hdiff_meas : Measurable (fun t => gn n t - u' t) :=
        (hgn_cont n).measurable.sub hu'_meas
      have habs_ii : ∀ p q : ℝ, IntervalIntegrable (fun t => |gn n t - u' t|) volume p q :=
        intervalIntegrable_of_measurable_bounded
          (continuous_abs.measurable.comp hdiff_meas)
          (fun t => by rw [abs_abs]; exact herr_bound n t)
      have hdiff_memLp : MemLp (fun t => gn n t - u' t) 2 μ := by
        rw [memLp_two_iff_integrable_sq hdiff_meas.aestronglyMeasurable]
        refine (integrable_const (M_err ^ 2)).mono'
          (hdiff_meas.aestronglyMeasurable.pow 2) (ae_of_all _ fun t => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (herr_bound n t) 2
      set E_n : ℝ := ∫ t in Set.Ioo 0 Len, (gn n t - u' t) ^ 2
      have hEn_nn : 0 ≤ E_n := integral_nonneg (fun _ => sq_nonneg _)
      have hcs1 : ∫ t in Set.Ioo 0 Len, |gn n t - u' t| ≤
          Real.sqrt Len * Real.sqrt E_n := by
        have h := integral_abs_le_sqrt_mul_sqrt_sq hdiff_memLp
        rwa [hLen_univ] at h
      have hpw : ∀ᵐ x ∂μ, (ψ n x - u x) ^ 2 ≤ Len * E_n := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hsub_int : ψ n x - u x = ∫ t in (0 : ℝ)..x, (gn n t - u' t) := by
          dsimp only [ψ, u]
          exact (intervalIntegral.integral_sub
            ((hgn_cont n).intervalIntegrable 0 x) (hu'_ii 0 x)).symm
        have habs_le : |ψ n x - u x| ≤ Real.sqrt Len * Real.sqrt E_n := by
          rw [hsub_int]
          calc |∫ t in (0 : ℝ)..x, (gn n t - u' t)|
              ≤ ∫ t in (0 : ℝ)..x, |gn n t - u' t| :=
                intervalIntegral.abs_integral_le_integral_abs hx.1.le
            _ ≤ ∫ t in (0 : ℝ)..Len, |gn n t - u' t| :=
                intervalIntegral.integral_mono_interval le_rfl hx.1.le hx.2.le
                  (ae_of_all _ fun _ => abs_nonneg _) (habs_ii 0 Len)
            _ = ∫ t in Set.Ioo 0 Len, |gn n t - u' t| := by
                rw [intervalIntegral.integral_of_le hLen.le, integral_Ioc_eq_integral_Ioo]
            _ ≤ Real.sqrt Len * Real.sqrt E_n := hcs1
        rw [← sq_abs]
        calc |ψ n x - u x| ^ 2
            ≤ (Real.sqrt Len * Real.sqrt E_n) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs_le 2
          _ = (Real.sqrt Len) ^ 2 * (Real.sqrt E_n) ^ 2 := by ring
          _ = Len * E_n := by rw [Real.sq_sqrt hLen.le, Real.sq_sqrt hEn_nn]
      calc ∫ x in Set.Ioo 0 Len, (ψ n x - u x) ^ 2
          ≤ ∫ _ in Set.Ioo 0 Len, (Len * E_n) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
              (integrable_const (Len * E_n)) hpw
        _ = Len ^ 2 * E_n := by
            change ∫ _ : ℝ, (Len * E_n) ∂μ = Len ^ 2 * E_n
            rw [integral_const, hLen_univ, smul_eq_mul]
            ring
    have hup_u : Tendsto
        (fun n => Len ^ 2 * ∫ t in Set.Ioo 0 Len, (deriv (ψ n) t - u' t) ^ 2)
        atTop (𝓝 0) := by
      have h := Filter.Tendsto.const_mul (Len ^ 2) hderiv_l2
      rwa [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup_u
      (fun n => (hbound_u n).1) (fun n => (hbound_u n).2)
  exact ⟨hu_memLp, hu'_memLp, ψ, hψ_test, hval_l2, hderiv_l2⟩

/-- **Theorem 3(3)(a) — Part 2 (Exact 1D two-level SOS floor `3` and large-`r` asymptote `4`,
eq. (21) and Step 3.4):** For all `r > 1` and `ε ∈ (0, 1)`, `stribeckTwoLevel1D r ε ≥ 3`,
with equality if and only if `r = 5 / 2` and `ε = 2 / 27`; and the optimal value over `ε ∈ (0, 1)`
converges to `4` as `r → ∞`. Also verifies that integrating the 1D step ODE yields exact
`W'` and `F'` matching `stribeckTwoLevel1D r ε`. -/
theorem thm3_3a_two_level_floor_3 :
    (∀ r ε : ℝ, 1 < r → 0 < ε → ε < 1 → 3 ≤ stribeckTwoLevel1D r ε) ∧
    (∀ r ε : ℝ, 1 < r → 0 < ε → ε < 1 →
      (stribeckTwoLevel1D r ε = 3 ↔ r = 5 / 2 ∧ ε = 2 / 27)) ∧
    Tendsto (fun r : ℝ => sInf { s : ℝ | ∃ ε ∈ Set.Ioo (0 : ℝ) 1, s = stribeckTwoLevel1D r ε })
      atTop (𝓝 4) ∧
    (∀ Len η0 U hMin r ε : ℝ,
      0 < Len → 0 < η0 → 0 < U → 0 < hMin → 1 < r → 0 < ε → ε < 1 →
      let h := twoLevelStepH Len hMin r ε
      let m2 := ε * hMin⁻¹ ^ 2 + (1 - ε) * (r * hMin)⁻¹ ^ 2
      let m3 := ε * hMin⁻¹ ^ 3 + (1 - ε) * (r * hMin)⁻¹ ^ 3
      let hstar := m2 / m3
      let p' := fun x => 6 * η0 * U * (h x - hstar) / (h x) ^ 3
      let pGauge := fun x => ∫ t in (0 : ℝ)..x, p' t
      (∀ x ∈ Set.Ioo 0 Len, 0 < pGauge x) ∧
      IsInH01_1D Len pGauge p' ∧
      (∀ (φ φ' : ℝ → ℝ), IsInH01_1D Len φ φ' →
        ∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x * φ' x) =
          6 * η0 * U * ∫ x in Set.Ioo 0 Len, h x * φ' x) ∧
      (runnerFriction1D Len η0 h U (fun _ => 1) p') ^ 2 / (η0 * U * load1D Len pGauge) =
        stribeckTwoLevel1D r ε) := by
  have hpart1 : ∀ r ε : ℝ, 1 < r → 0 < ε → ε < 1 → 3 ≤ stribeckTwoLevel1D r ε := by
    intro r ε hr hε0 hε1
    have hsos := stribeckTwoLevel1D_sub_three_sos hr hε0 hε1
    dsimp only at hsos
    have hr0 : 0 < r := by linarith
    have hr_sub : 0 < r - 1 := by linarith
    have h1e : 0 < 1 - ε := by linarith
    have hv_pos : 0 < r * ε / (1 - ε) := by positivity
    have hnn : 0 ≤ stribeckTwoLevel1D r ε - 3 := by
      rw [hsos]; positivity
    linarith
  have hpart2 : ∀ r ε : ℝ, 1 < r → 0 < ε → ε < 1 →
      (stribeckTwoLevel1D r ε = 3 ↔ r = 5 / 2 ∧ ε = 2 / 27) := by
    intro r ε hr hε0 hε1
    constructor
    · intro heq
      have hsos := stribeckTwoLevel1D_sub_three_sos hr hε0 hε1
      dsimp only at hsos
      rw [heq, sub_self] at hsos
      set v := r * ε / (1 - ε) with hv_def
      have hr0 : 0 < r := by linarith
      have hr_sub : 0 < r - 1 := by linarith
      have h1e : 0 < 1 - ε := by linarith
      have hv_pos : 0 < v := by rw [hv_def]; positivity
      have hden_pos : 0 < 3 * v * (r - 1) * (r + v) * (r ^ 2 * v + 1) := by positivity
      have hnum_zero : (r ^ 2 * v ^ 2 - (4 * r ^ 2 - 3 * r - 5) / 2 * v + 1) ^ 2 +
          (3 / 4) * v * (r - 1) ^ 2 * ((4 * r * v - 2) ^ 2 + (2 * r - 5) ^ 2 * v) = 0 := by
        have hmul := congrArg (fun t => t * (3 * v * (r - 1) * (r + v) * (r ^ 2 * v + 1))) hsos
        rw [zero_mul, div_mul_cancel₀ _ hden_pos.ne'] at hmul
        exact hmul.symm
      have hsq1_nn : 0 ≤ (r ^ 2 * v ^ 2 - (4 * r ^ 2 - 3 * r - 5) / 2 * v + 1) ^ 2 :=
        sq_nonneg _
      have hfac_pos : 0 < (3 / 4) * v * (r - 1) ^ 2 := by positivity
      have hinner_nn : 0 ≤ (4 * r * v - 2) ^ 2 + (2 * r - 5) ^ 2 * v := by positivity
      have hinner_zero : (4 * r * v - 2) ^ 2 + (2 * r - 5) ^ 2 * v = 0 := by
        nlinarith
      have h2r5_nn : 0 ≤ (2 * r - 5) ^ 2 := sq_nonneg _
      have h4rv_nn : 0 ≤ (4 * r * v - 2) ^ 2 := sq_nonneg _
      have h2r5_sq : (2 * r - 5) ^ 2 = 0 := by nlinarith
      have h4rv_sq : (4 * r * v - 2) ^ 2 = 0 := by nlinarith
      have hr_eq : r = 5 / 2 := by
        have h0 : 2 * r - 5 = 0 := sq_eq_zero_iff.mp h2r5_sq
        linarith
      have hv_eq : v = 1 / 5 := by
        have h0 : 4 * r * v - 2 = 0 := sq_eq_zero_iff.mp h4rv_sq
        rw [hr_eq] at h0
        linarith
      have hv_mul : v * (1 - ε) = r * ε := by
        rw [hv_def, div_mul_cancel₀ _ h1e.ne']
      rw [hr_eq, hv_eq] at hv_mul
      exact ⟨hr_eq, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      unfold stribeckTwoLevel1D
      norm_num
  have hpart3 : Tendsto
      (fun r : ℝ => sInf { s : ℝ | ∃ ε ∈ Set.Ioo (0 : ℝ) 1, s = stribeckTwoLevel1D r ε })
      atTop (𝓝 4) := by
    set f : ℝ → ℝ := fun r =>
      sInf { s : ℝ | ∃ ε ∈ Set.Ioo (0 : ℝ) 1, s = stribeckTwoLevel1D r ε }
    set g : ℝ → ℝ := fun r => 4 - 12 * r⁻¹
    have hg_lim : Tendsto g atTop (𝓝 4) := by
      have h0 := Filter.Tendsto.const_mul (12 : ℝ) (tendsto_inv_atTop_zero (𝕜 := ℝ))
      rw [mul_zero] at h0
      have h4 : Tendsto (fun _ : ℝ => (4 : ℝ)) atTop (𝓝 4) := tendsto_const_nhds
      have hsub := h4.sub h0
      rw [sub_zero] at hsub
      exact hsub
    have hbounds : ∀ r : ℝ, 3 ≤ r → g r ≤ f r ∧ f r ≤ 4 := by
      intro r hr3
      have hr1 : 1 < r := by linarith
      have hr0 : 0 < r := by linarith
      set ε₀ : ℝ := 1 / (2 * r ^ 3 + 1)
      have hden0 : 1 < 2 * r ^ 3 + 1 := by
        have : (1 : ℝ) ≤ r ^ 3 := one_le_pow₀ (by linarith)
        linarith
      have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
      have hε₀_lt1 : ε₀ < 1 := by
        dsimp only [ε₀]
        rw [div_lt_iff₀ (by linarith)]; linarith
      have hε₀_mem : ε₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε₀_pos, hε₀_lt1⟩
      set S_r : Set ℝ := { s : ℝ | ∃ ε ∈ Set.Ioo (0 : ℝ) 1, s = stribeckTwoLevel1D r ε }
      have hne : S_r.Nonempty := ⟨stribeckTwoLevel1D r ε₀, ε₀, hε₀_mem, rfl⟩
      have hbdd : BddBelow S_r := by
        refine ⟨3, ?_⟩
        rintro s ⟨ε, hε, rfl⟩
        exact hpart1 r ε hr1 hε.1 hε.2
      constructor
      · refine le_csInf hne ?_
        rintro s ⟨ε, hε, rfl⟩
        have hzform := stribeckTwoLevel1D_z_form hr1 hε.1 hε.2
        dsimp only at hzform
        set z := r ^ 3 * ε / (1 - ε) with hz_def
        have h1e : 0 < 1 - ε := by linarith [hε.2]
        have hz_pos : 0 < z := by rw [hz_def]; have := hε.1; positivity
        have hr_sub : 0 < r - 1 := by linarith
        have hden_z : 0 < 3 * z * (r - 1) * (r ^ 3 + z) * (z + 1) := by positivity
        rw [hzform, le_div_iff₀ hden_z]
        have hg_mul : g r * (3 * z * (r - 1) * (r ^ 3 + z) * (z + 1)) =
            ((4 * r - 12) * (3 * z * (r - 1) * (r ^ 3 + z) * (z + 1))) / r := by
          dsimp only [g]
          field_simp [hr0.ne']
        rw [hg_mul, div_le_iff₀ hr0]
        have hr_3 : 0 ≤ r - 3 := by linarith
        have hr_2 : 0 ≤ r - 2 := by linarith
        have hr_1 : 0 ≤ r - 1 := by linarith
        have hr_97 : 0 ≤ 9 * r - 7 := by linarith
        have hsos_z : 0 ≤ r ^ 5 * (2 * z - 1) ^ 2 + r * z ^ 4 +
            (8 * r ^ 2 * (r - 3) + 56 * (r - 1) + 20) * z ^ 3 +
            (34 * r ^ 2 * (r - 2) + 8 * r * (r - 2) + 80 * (r - 1) + 44) * z ^ 2 +
            4 * r ^ 3 * (9 * r - 7) * z := by positivity
        have hid_z : (z ^ 2 + (4 * r ^ 2 - 6 * r + 4) * z + r ^ 2) ^ 2 * r -
            (4 * r - 12) * (3 * z * (r - 1) * (r ^ 3 + z) * (z + 1)) =
            r ^ 5 * (2 * z - 1) ^ 2 + r * z ^ 4 +
            (8 * r ^ 2 * (r - 3) + 56 * (r - 1) + 20) * z ^ 3 +
            (34 * r ^ 2 * (r - 2) + 8 * r * (r - 2) + 80 * (r - 1) + 44) * z ^ 2 +
            4 * r ^ 3 * (9 * r - 7) * z := by ring
        linarith
      · refine csInf_le_of_le hbdd ⟨ε₀, hε₀_mem, rfl⟩ ?_
        have hzform0 := stribeckTwoLevel1D_z_form hr1 hε₀_pos hε₀_lt1
        dsimp only at hzform0
        have hz0 : r ^ 3 * ε₀ / (1 - ε₀) = 1 / 2 := by
          have h1e0 : 1 - ε₀ ≠ 0 := by linarith
          dsimp only [ε₀]
          have hd : 2 * r ^ 3 + 1 ≠ 0 := by linarith
          have hd2 : 1 - 1 / (2 * r ^ 3 + 1) ≠ 0 := h1e0
          field_simp [hd, hd2]; ring
        rw [hz0] at hzform0
        rw [hzform0]
        have hr_sub : 0 < r - 1 := by linarith
        have hden_half : 0 < 3 * ((1 : ℝ) / 2) * (r - 1) * (r ^ 3 + 1 / 2) * (1 / 2 + 1) := by
          positivity
        rw [div_le_iff₀ hden_half]
        have hr_3 : 0 ≤ r - 3 := by linarith
        have hnn : 0 ≤ (9 / (16 : ℝ)) *
            (16 * r ^ 2 * (r - 3) + 8 * r * (r - 3) + 56 * (r - 3) + 151) := by positivity
        have hid_half : 4 * (3 * ((1 : ℝ) / 2) * (r - 1) * (r ^ 3 + 1 / 2) * (1 / 2 + 1)) -
            (((1 : ℝ) / 2) ^ 2 + (4 * r ^ 2 - 6 * r + 4) * (1 / 2) + r ^ 2) ^ 2 =
            (9 / (16 : ℝ)) *
              (16 * r ^ 2 * (r - 3) + 8 * r * (r - 3) + 56 * (r - 3) + 151) := by ring
        linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_lim tendsto_const_nhds
      (Filter.eventually_atTop.mpr ⟨3, fun r hr => (hbounds r hr).1⟩)
      (Filter.eventually_atTop.mpr ⟨3, fun r hr => (hbounds r hr).2⟩)
  have hpart4 : ∀ Len η0 U hMin r ε : ℝ,
      0 < Len → 0 < η0 → 0 < U → 0 < hMin → 1 < r → 0 < ε → ε < 1 →
      let h := twoLevelStepH Len hMin r ε
      let m2 := ε * hMin⁻¹ ^ 2 + (1 - ε) * (r * hMin)⁻¹ ^ 2
      let m3 := ε * hMin⁻¹ ^ 3 + (1 - ε) * (r * hMin)⁻¹ ^ 3
      let hstar := m2 / m3
      let p' := fun x => 6 * η0 * U * (h x - hstar) / (h x) ^ 3
      let pGauge := fun x => ∫ t in (0 : ℝ)..x, p' t
      (∀ x ∈ Set.Ioo 0 Len, 0 < pGauge x) ∧
      IsInH01_1D Len pGauge p' ∧
      (∀ (φ φ' : ℝ → ℝ), IsInH01_1D Len φ φ' →
        ∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x * φ' x) =
          6 * η0 * U * ∫ x in Set.Ioo 0 Len, h x * φ' x) ∧
      (runnerFriction1D Len η0 h U (fun _ => 1) p') ^ 2 / (η0 * U * load1D Len pGauge) =
        stribeckTwoLevel1D r ε := by
    intro Len η0 U hMin r ε hLen hη0 hU hhMin hr hε0 hε1
    dsimp only
    set h := twoLevelStepH Len hMin r ε
    set m2 := ε * hMin⁻¹ ^ 2 + (1 - ε) * (r * hMin)⁻¹ ^ 2
    set m3 := ε * hMin⁻¹ ^ 3 + (1 - ε) * (r * hMin)⁻¹ ^ 3
    set hstar := m2 / m3
    set p' := fun x => 6 * η0 * U * (h x - hstar) / (h x) ^ 3
    set pGauge := fun x => ∫ t in (0 : ℝ)..x, p' t
    have hr0 : 0 < r := by linarith
    have hr_sub : 0 < r - 1 := by linarith
    have h1e : 0 < 1 - ε := by linarith
    set xs : ℝ := (1 - ε) * Len
    have hxs_pos : 0 < xs := mul_pos h1e hLen
    have hxs_lt : xs < Len := by dsimp only [xs]; nlinarith
    set D₃ : ℝ := ε * r ^ 3 + (1 - ε)
    have hD3_pos : 0 < D₃ := by positivity
    have hhstar_eq : hstar = hMin * r * (ε * r ^ 2 + (1 - ε)) / D₃ := by
      dsimp only [hstar, m2, m3, D₃]
      have hm3_pos : 0 < ε * hMin⁻¹ ^ 3 + (1 - ε) * (r * hMin)⁻¹ ^ 3 := by positivity
      field_simp [hhMin.ne', hr0.ne', hD3_pos.ne', hm3_pos.ne',
        (by positivity : ε * r ^ 3 + (1 - ε) ≠ 0)]
    set c1 : ℝ := 6 * η0 * U * (r * hMin - hstar) / (r * hMin) ^ 3
    set c2 : ℝ := 6 * η0 * U * (hMin - hstar) / hMin ^ 3
    have hc1_eq : c1 = 6 * η0 * U * ε * (r - 1) / (hMin ^ 2 * D₃) := by
      dsimp only [c1]
      rw [hhstar_eq]
      field_simp [hhMin.ne', hr0.ne', hD3_pos.ne']; ring
    have hc2_eq : c2 = -(6 * η0 * U * (1 - ε) * (r - 1) / (hMin ^ 2 * D₃)) := by
      dsimp only [c2]
      rw [hhstar_eq]
      field_simp [hhMin.ne', hr0.ne', hD3_pos.ne']; ring
    have hc1_pos : 0 < c1 := by rw [hc1_eq]; positivity
    have hneg_c2_pos : 0 < -c2 := by
      have : -c2 = 6 * η0 * U * (1 - ε) * (r - 1) / (hMin ^ 2 * D₃) := by
        rw [hc2_eq]; ring
      rw [this]; positivity
    have hbal : xs * c1 + (Len - xs) * c2 = 0 := by
      dsimp only [xs]
      rw [hc1_eq, hc2_eq]
      field_simp [hhMin.ne', hD3_pos.ne']; ring
    have hp'_eq : p' = (fun x => if x < xs then c1 else c2) := by
      ext x
      dsimp only [p', h, twoLevelStepH, xs, c1, c2]
      split_ifs <;> rfl
    have hpG_eq : pGauge = (fun x => ∫ t in (0 : ℝ)..x, (if t < xs then c1 else c2)) := by
      ext x
      dsimp only [pGauge]
      rw [hp'_eq]
    obtain ⟨hu_left, hu_right, htent_h01⟩ := isInH01_1D_tent hxs_pos hxs_lt hbal
    rw [← hp'_eq] at htent_h01
    rw [← hpG_eq] at hu_left hu_right
    have hsub1 : ∀ x ∈ Set.Ioo 0 Len, 0 < pGauge x := by
      intro x hx
      by_cases hlt : x ≤ xs
      · rw [hu_left x hx.1.le hlt]
        exact mul_pos hc1_pos hx.1
      · rw [hu_right x (not_le.mp hlt).le hx.2.le]
        exact mul_pos hneg_c2_pos (sub_pos.mpr hx.2)
    have hsub3 : ∀ (φ φ' : ℝ → ℝ), IsInH01_1D Len φ φ' →
        ∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x * φ' x) =
          6 * η0 * U * ∫ x in Set.Ioo 0 Len, h x * φ' x := by
      intro φ φ' hφ
      set μ := volume.restrict (Set.Ioo 0 Len)
      have hh_meas : Measurable h := by
        dsimp only [h, twoLevelStepH]
        exact Measurable.ite measurableSet_Iio measurable_const measurable_const
      have hh_pos_all : ∀ x : ℝ, 0 < h x := by
        intro x; dsimp only [h, twoLevelStepH]
        split_ifs <;> positivity
      have hh_le_all : ∀ x : ℝ, h x ≤ r * hMin := by
        intro x; dsimp only [h, twoLevelStepH]
        split_ifs
        · exact le_rfl
        · nlinarith
      have hφ'_int : Integrable φ' μ := by
        refine (hφ.2.1.integrable_sq.fun_add (integrable_const 1)).mono'
          hφ.2.1.aestronglyMeasurable (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|φ' x| - 1), sq_abs (φ' x), abs_nonneg (φ' x)]
      have hhφ'_int : Integrable (fun x => h x * φ' x) μ := by
        refine (hφ'_int.norm.const_mul (r * hMin)).mono'
          (hh_meas.aestronglyMeasurable.mul hφ.2.1.aestronglyMeasurable :
            AEStronglyMeasurable (fun x => h x * φ' x) μ)
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hh_pos_all x), ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hh_le_all x) (norm_nonneg _)
      have hpw_eq : (fun x => (h x) ^ 3 * (p' x * φ' x)) =
          (fun x => (6 * η0 * U) * (h x * φ' x) - (6 * η0 * U * hstar) * φ' x) := by
        ext x
        dsimp only [p']
        have hne : (h x) ≠ 0 := (hh_pos_all x).ne'
        field_simp [hne]
      rw [hpw_eq, integral_sub (hhφ'_int.const_mul (6 * η0 * U))
        (hφ'_int.const_mul (6 * η0 * U * hstar)),
        integral_const_mul, integral_const_mul,
        integral_deriv_1D_eq_zero hLen hφ, mul_zero, sub_zero]
    have hsub4 : (runnerFriction1D Len η0 h U (fun _ => 1) p') ^ 2 /
        (η0 * U * load1D Len pGauge) = stribeckTwoLevel1D r ε := by
      have hD3_ne : ε * r ^ 3 + (1 - ε) ≠ 0 := hD3_pos.ne'
      have hW_eq : load1D Len pGauge =
          (η0 * U * Len ^ 2 / hMin ^ 2) *
            (3 * ε * (1 - ε) * (r - 1) / (ε * r ^ 3 + (1 - ε))) := by
        unfold load1D
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hLen.le]
        have hii_l : IntervalIntegrable pGauge volume 0 xs :=
          ((continuous_const.mul continuous_id).intervalIntegrable 0 xs).congr
            (fun x hx => by
              rw [Set.uIoc_of_le hxs_pos.le] at hx
              exact (hu_left x hx.1.le hx.2).symm)
        have hii_r : IntervalIntegrable pGauge volume xs Len :=
          ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable
            xs Len).congr
            (fun x hx => by
              rw [Set.uIoc_of_le hxs_lt.le] at hx
              exact (hu_right x hx.1.le hx.2).symm)
        rw [← intervalIntegral.integral_add_adjacent_intervals hii_l hii_r]
        have hint_l : ∫ x in (0 : ℝ)..xs, pGauge x = c1 * (xs ^ 2 / 2) := by
          have hcongr : Set.EqOn pGauge (fun x => c1 * x) (Set.uIcc 0 xs) := by
            intro x hx
            rw [Set.uIcc_of_le hxs_pos.le] at hx
            exact hu_left x hx.1 hx.2
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
            integral_id]
          ring
        have hint_r : ∫ x in xs..Len, pGauge x = -c2 * ((Len - xs) ^ 2 / 2) := by
          have hcongr : Set.EqOn pGauge (fun x => (-c2 * Len) - (-c2 * x))
              (Set.uIcc xs Len) := by
            intro x hx
            rw [Set.uIcc_of_le hxs_lt.le] at hx
            rw [hu_right x hx.1 hx.2]; ring
          have hlin : Continuous (fun x : ℝ => -c2 * x) := continuous_const.mul continuous_id
          rw [intervalIntegral.integral_congr hcongr,
            intervalIntegral.integral_sub intervalIntegrable_const (hlin.intervalIntegrable xs Len),
            intervalIntegral.integral_const, smul_eq_mul,
            intervalIntegral.integral_const_mul, integral_id]
          ring
        rw [hint_l, hint_r]
        dsimp only [xs]
        rw [hc1_eq, hc2_eq]
        dsimp only [D₃]
        field_simp [hhMin.ne', hD3_ne]; ring
      have hF_eq : runnerFriction1D Len η0 h U (fun _ => 1) p' =
          (η0 * U * Len / hMin) *
            (4 * (ε + (1 - ε) * r⁻¹) -
              3 * (ε + (1 - ε) * r⁻¹ ^ 2) ^ 2 / (ε + (1 - ε) * r⁻¹ ^ 3)) := by
        unfold runnerFriction1D
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hLen.le]
        set fr1 : ℝ := 1 * (η0 * U / (r * hMin)) + (r * hMin / 2) * c1
        set fr2 : ℝ := 1 * (η0 * U / hMin) + (hMin / 2) * c2
        set fr : ℝ → ℝ := fun x => 1 * (η0 * U / h x) + (h x / 2) * p' x
        have hfr_eq : fr = (fun x => if x < xs then fr1 else fr2) := by
          ext x
          dsimp only [fr, h, twoLevelStepH, xs, fr1, fr2]
          rw [hp'_eq]
          dsimp only [xs]
          split_ifs <;> rfl
        have hfr_meas : Measurable fr := by
          rw [hfr_eq]
          exact Measurable.ite measurableSet_Iio measurable_const measurable_const
        have hfr_bd : ∀ x : ℝ, |fr x| ≤ |fr1| + |fr2| := by
          intro x; rw [hfr_eq]; dsimp only
          split_ifs <;> [linarith [abs_nonneg fr2]; linarith [abs_nonneg fr1]]
        have hfr_ii : ∀ a b : ℝ, IntervalIntegrable fr volume a b :=
          intervalIntegrable_of_measurable_bounded hfr_meas hfr_bd
        change ∫ x in (0 : ℝ)..Len, fr x = _
        rw [← intervalIntegral.integral_add_adjacent_intervals (hfr_ii 0 xs) (hfr_ii xs Len)]
        have hi1 : ∫ x in (0 : ℝ)..xs, fr x = xs * fr1 := by
          have hcongr : Set.EqOn fr (fun _ => fr1) (Set.Ioo 0 xs) := by
            intro x hx; rw [hfr_eq]; exact ite_eq_left hx.2
          rw [intervalIntegral.integral_congr_Ioo_of_le hxs_pos.le hcongr,
            intervalIntegral.integral_const, smul_eq_mul]
          ring
        have hi2 : ∫ x in xs..Len, fr x = (Len - xs) * fr2 := by
          have hcongr : Set.EqOn fr (fun _ => fr2) (Set.Ioo xs Len) := by
            intro x hx; rw [hfr_eq]; exact ite_eq_right (not_lt.mpr hx.1.le)
          rw [intervalIntegral.integral_congr_Ioo_of_le hxs_lt.le hcongr,
            intervalIntegral.integral_const, smul_eq_mul]
        rw [hi1, hi2]
        dsimp only [xs, fr1, fr2]
        rw [hc1_eq, hc2_eq]
        dsimp only [D₃]
        have hm3_nd : 0 < ε + (1 - ε) * r⁻¹ ^ 3 := by positivity
        field_simp [hhMin.ne', hr0.ne', hD3_ne, hm3_nd.ne']; ring
      rw [hF_eq, hW_eq]
      unfold stribeckTwoLevel1D
      dsimp only
      have hW_nd_pos : 0 < 3 * ε * (1 - ε) * (r - 1) / (ε * r ^ 3 + (1 - ε)) := by positivity
      field_simp [hη0.ne', hU.ne', hLen.ne', hhMin.ne', hW_nd_pos.ne']
    exact ⟨hsub1, htent_h01, hsub3, hsub4⟩
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end LubricationLaws
