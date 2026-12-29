-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LubricationLaws.Defs

/-!
# Basic Calculus in `H_0^1(Ω)` and `H_0^1(0, L)`

Establishes elementary properties of the canonical Sobolev spaces `IsInH01` and `IsInH01_1D`
directly from their `C_c^∞` closure definitions using Mathlib's Fundamental Theorem of Calculus
and Fubini's theorem (zero external PDE hypotheses):
- Smooth inclusion `IsInH01.of_testFun` and `IsInH01_1D.of_testFun1D`.
- Vector-space closure (`zero`, `smul`, `add`, `sub`, `neg`).
- **Step 1.3 (Slice-wise invariance):** `∫ z in Ω, h_star z.2 * (g z).1 = 0` for any bounded
  measurable `h_star : ℝ → ℝ` and any `IsInH01 Ω u g`.
- **1D FTC & IBP in `H_0^1(0, L)`:** `∫ x in Ioo 0 L, u' x = 0` and
  `∫ x in Ioo 0 L, u x = -∫ x in Ioo 0 L, (x - L / 2) * u' x`.
- **Step 2.3 (Linear-pad integration by parts):** For `h (x, y) = h0 - s * x`,
  `∫ z in Ω, (h0 - s * z.1) * (gφ z).1 = s * ∫ z in Ω, φ z`.
-/

@[expose] public section

namespace LubricationLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- On a bounded open set `Ω`, the Lebesgue measure is finite (`volume Ω < ⊤`). -/
theorem PlanarPad.measure_lt_top {Ω : Set E2} (hΩ : PlanarPad Ω) : volume Ω < ⊤ :=
  hΩ.isBounded.measure_lt_top

/-- On a `PlanarPad Ω`, `0 < area2 Ω`. -/
theorem PlanarPad.area_pos {Ω : Set E2} (hΩ : PlanarPad Ω) : 0 < area2 Ω := by
  have hne : volume Ω ≠ 0 := (hΩ.isOpen.measure_pos volume hΩ.nonempty).ne'
  have hlt : volume Ω ≠ ⊤ := hΩ.measure_lt_top.ne
  exact ENNReal.toReal_pos hne hlt

/-- Every smooth compactly supported test function `ψ ∈ C_c^∞(Ω)` belongs to `H_0^1(Ω)` with
gradient `grad2 ψ` (agreement of `IsInH01` with ordinary smooth functions). -/
theorem IsInH01.of_testFun {Ω : Set E2} {ψ : E2 → ℝ} (hψ : IsTestFun Ω ψ) :
    IsInH01 Ω ψ (grad2 ψ) := by
  rcases hψ with ⟨hC, hsupp, hsub⟩
  have hcont : Continuous ψ := hC.continuous
  have hmem_u : MemLp ψ 2 (volume.restrict Ω) :=
    (hcont.memLp_of_hasCompactSupport hsupp).restrict Ω
  have hdiff : ∀ z : E2, HasFDerivAt ψ (fderiv ℝ ψ z) z :=
    fun z => (hC.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcont_fderiv : Continuous (fderiv ℝ ψ) :=
    hC.continuous_fderiv (by simp)
  have hgrad1_eq : (fun z : E2 => (grad2 ψ z).1) = fun z => fderiv ℝ ψ z (1, 0) := by
    funext z
    have h1 : HasDerivAt (fun x : ℝ => (x, z.2)) (1, 0) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact ((hdiff z).comp_hasDerivAt z.1 h1).deriv
  have hgrad2_eq : (fun z : E2 => (grad2 ψ z).2) = fun z => fderiv ℝ ψ z (0, 1) := by
    funext z
    have h2 : HasDerivAt (fun y : ℝ => (z.1, y)) (0, 1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact ((hdiff z).comp_hasDerivAt z.2 h2).deriv
  have hcont_g1 : Continuous (fun z : E2 => (grad2 ψ z).1) := by
    rw [hgrad1_eq]
    exact hcont_fderiv.clm_apply continuous_const
  have hcont_g2 : Continuous (fun z : E2 => (grad2 ψ z).2) := by
    rw [hgrad2_eq]
    exact hcont_fderiv.clm_apply continuous_const
  have hsupp_g1 : HasCompactSupport (fun z : E2 => (grad2 ψ z).1) := by
    rw [hgrad1_eq]
    exact (hsupp.fderiv ℝ).comp_left (g := fun L : E2 →L[ℝ] ℝ => L (1, 0)) rfl
  have hsupp_g2 : HasCompactSupport (fun z : E2 => (grad2 ψ z).2) := by
    rw [hgrad2_eq]
    exact (hsupp.fderiv ℝ).comp_left (g := fun L : E2 →L[ℝ] ℝ => L (0, 1)) rfl
  refine ⟨hmem_u, (hcont_g1.memLp_of_hasCompactSupport hsupp_g1).restrict Ω,
    (hcont_g2.memLp_of_hasCompactSupport hsupp_g2).restrict Ω,
    fun _ => ψ, fun _ => ⟨hC, hsupp, hsub⟩, ?_, ?_⟩
  · simp
  · simp [sqNorm2]

/-- Every 1D smooth compactly supported test function `ψ ∈ C_c^∞(0, L)` belongs to `H_0^1(0, L)`
with derivative `deriv ψ`. -/
theorem IsInH01_1D.of_testFun1D {L : ℝ} {ψ : ℝ → ℝ} (hψ : IsTestFun1D L ψ) :
    IsInH01_1D L ψ (deriv ψ) := by
  rcases hψ with ⟨hC, hsupp, hsub⟩
  have hmem_u : MemLp ψ 2 (volume.restrict (Set.Ioo 0 L)) :=
    (hC.continuous.memLp_of_hasCompactSupport hsupp).restrict _
  have hcont_d : Continuous (deriv ψ) := hC.continuous_deriv (by simp)
  have hsupp_d : HasCompactSupport (deriv ψ) := hsupp.deriv
  refine ⟨hmem_u, (hcont_d.memLp_of_hasCompactSupport hsupp_d).restrict _,
    fun _ => ψ, fun _ => ⟨hC, hsupp, hsub⟩, ?_, ?_⟩
  · simp
  · simp

/-- Zero function belongs to `H_0^1(Ω)`. -/
theorem IsInH01.zero (Ω : Set E2) : IsInH01 Ω (fun _ => 0) (fun _ => (0, 0)) := by
  have h0 : IsTestFun Ω (fun _ => (0 : ℝ)) := by
    refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
    simp
  have hg : grad2 (fun _ : E2 => (0 : ℝ)) = fun _ => (0, 0) := by
    funext z; simp [grad2]
  have h := IsInH01.of_testFun h0
  rwa [hg] at h

/-- Zero function belongs to `H_0^1(0, L)`. -/
theorem IsInH01_1D.zero (L : ℝ) : IsInH01_1D L (fun _ => 0) (fun _ => 0) := by
  have h0 : IsTestFun1D L (fun _ => (0 : ℝ)) := by
    refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
    simp
  simpa using IsInH01_1D.of_testFun1D h0

/-- Cauchy–Schwarz on a finite-measure set: `∫ |f| ≤ √(μ.real univ) * √(∫ f²)`. -/
theorem integral_abs_le_sqrt_mul_sqrt_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫ x, |f x| ∂μ ≤ Real.sqrt (μ.real Set.univ) * Real.sqrt (∫ x, (f x) ^ 2 ∂μ) := by
  have hsq_int : Integrable (fun x => (f x) ^ 2) μ := hf.integrable_sq
  have habs_int : Integrable (fun x => |f x|) μ := (hf.integrable one_le_two).norm
  have h1_int : Integrable (fun _ : α => (1 : ℝ)) μ := integrable_const 1
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * μ.real Set.univ - 2 * t * (∫ x, |f x| ∂μ) + ∫ x, (f x) ^ 2 ∂μ := by
    intro t
    have hnn : 0 ≤ ∫ x, (t - |f x|) ^ 2 ∂μ := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
    have hsub_int : Integrable (fun x => t ^ 2 * 1 - 2 * t * |f x|) μ :=
      (h1_int.const_mul (t ^ 2)).sub (habs_int.const_mul (2 * t))
    have hexp : (fun x => (t - |f x|) ^ 2) = fun x => (t ^ 2 * 1 - 2 * t * |f x|) + (f x) ^ 2 := by
      funext x; rw [sub_sq, sq_abs]; ring
    rw [hexp, MeasureTheory.integral_add hsub_int hsq_int,
      MeasureTheory.integral_sub (h1_int.const_mul (t ^ 2)) (habs_int.const_mul (2 * t)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn
    simpa [Measure.real] using hnn
  have hA : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
  have hC : 0 ≤ ∫ x, (f x) ^ 2 ∂μ := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  have hB : 0 ≤ ∫ x, |f x| ∂μ := MeasureTheory.integral_nonneg (fun _ => abs_nonneg _)
  have hsq : (∫ x, |f x| ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, (f x) ^ 2 ∂μ := by
    by_cases hA0 : μ.real Set.univ = 0
    · have hlin := hquad ((∫ x, (f x) ^ 2 ∂μ) + 1)
      by_cases hB0 : ∫ x, |f x| ∂μ = 0
      · simp [hB0, hA0]
      · have hBpos : 0 < ∫ x, |f x| ∂μ := lt_of_le_of_ne hB (Ne.symm hB0)
        have hbig := hquad (((∫ x, (f x) ^ 2 ∂μ) + 1) / (2 * ∫ x, |f x| ∂μ))
        rw [hA0, mul_zero, zero_sub] at hbig
        have hsimp : 2 * (((∫ x, (f x) ^ 2 ∂μ) + 1) / (2 * ∫ x, |f x| ∂μ)) * ∫ x, |f x| ∂μ =
            (∫ x, (f x) ^ 2 ∂μ) + 1 := by field_simp
        linarith
    · have hApos : 0 < μ.real Set.univ := lt_of_le_of_ne hA (Ne.symm hA0)
      have hmin := hquad ((∫ x, |f x| ∂μ) / μ.real Set.univ)
      have hcalc : ((∫ x, |f x| ∂μ) / μ.real Set.univ) ^ 2 * μ.real Set.univ -
          2 * ((∫ x, |f x| ∂μ) / μ.real Set.univ) * (∫ x, |f x| ∂μ) + ∫ x, (f x) ^ 2 ∂μ =
          ((μ.real Set.univ * ∫ x, (f x) ^ 2 ∂μ) - (∫ x, |f x| ∂μ) ^ 2) / μ.real Set.univ := by
        field_simp; ring
      rw [hcalc] at hmin
      have hnum : 0 ≤ μ.real Set.univ * ∫ x, (f x) ^ 2 ∂μ - (∫ x, |f x| ∂μ) ^ 2 := by
        have := mul_nonneg hmin (le_of_lt hApos)
        rwa [div_mul_cancel₀ _ hA0] at this
      linarith
  calc ∫ x, |f x| ∂μ = Real.sqrt ((∫ x, |f x| ∂μ) ^ 2) := (Real.sqrt_sq hB).symm
    _ ≤ Real.sqrt (μ.real Set.univ * ∫ x, (f x) ^ 2 ∂μ) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (μ.real Set.univ) * Real.sqrt (∫ x, (f x) ^ 2 ∂μ) := Real.sqrt_mul hA _

/-- For a smooth compactly supported function `ψ ∈ C_c^∞(Ω)` and any `y : ℝ`,
`∫ x, deriv (fun t => ψ (t, y)) x = 0`. -/
theorem integral_deriv_x_testFun_eq_zero {Ω : Set E2} {ψ : E2 → ℝ} (hψ : IsTestFun Ω ψ) (y : ℝ) :
    ∫ x : ℝ, deriv (fun t => ψ (t, y)) x = 0 := by
  rcases hψ with ⟨hC, hsupp, _⟩
  have hslice_contDiff : ContDiff ℝ ∞ (fun t : ℝ => ψ (t, y)) :=
    hC.comp (contDiff_id.prodMk contDiff_const)
  have hslice_supp : HasCompactSupport (fun t : ℝ => ψ (t, y)) := by
    obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : E2)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
    intro t ht
    have hmem : (t, y) ∈ tsupport ψ := subset_tsupport ψ ht
    have hball : (t, y) ∈ Metric.closedBall (0 : E2) R := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hball
    exact abs_le.mp ((le_max_left _ _).trans hball)
  obtain ⟨R, hR⟩ := hslice_supp.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hsupp_Ioo : ∀ x, x ∉ Set.Icc (-M) M → deriv (fun t => ψ (t, y)) x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport (fun t : ℝ => ψ (t, y)) := by
      intro hmem
      have hb := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
      have : |x| ≤ M := le_trans hb (by simp [M]; linarith [le_max_left R 0])
      exact hx (abs_le.mp this)
    exact image_eq_zero_of_notMem_tsupport (fun hm => hnot (tsupport_deriv_subset hm))
  have hpsi_negM : ψ (-M, y) = 0 := by
    by_contra hne
    have hb := hR (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos hM_pos] at hb
    have : R < M := by simp [M]; linarith [le_max_left R 0]
    linarith
  have hpsi_posM : ψ (M, y) = 0 := by
    by_contra hne
    have hb := hR (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hM_pos] at hb
    have : R < M := by simp [M]; linarith [le_max_left R 0]
    linarith
  have h_eq_Icc : ∫ x : ℝ, deriv (fun t => ψ (t, y)) x =
      ∫ x in Set.Icc (-M) M, deriv (fun t => ψ (t, y)) x := by
    symm
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_Ioo
  rw [h_eq_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
  have hdiff : ∀ x ∈ Set.uIcc (-M) M,
      HasDerivAt (fun t => ψ (t, y)) (deriv (fun t => ψ (t, y)) x) x :=
    fun x _ => ((hslice_contDiff.differentiable (by simp)).differentiableAt).hasDerivAt
  have hint : IntervalIntegrable (fun x => deriv (fun t => ψ (t, y)) x) volume (-M) M :=
    (hslice_contDiff.continuous_deriv (by simp)).intervalIntegrable (-M) M
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint, hpsi_posM, hpsi_negM, sub_self]

/-- **Step 1.3 (Slice-wise invariance on `H_0^1(Ω)`):** For any `PlanarPad Ω`, any `IsInH01 Ω u g`,
and any bounded measurable `h_star : ℝ → ℝ`, `∫ z in Ω, h_star z.2 * (g z).1 = 0`. -/
theorem integral_slice_mul_partialX_eq_zero {Ω : Set E2} (hΩ : PlanarPad Ω)
    {u : E2 → ℝ} {g : E2 → E2} (hu : IsInH01 Ω u g)
    {h_star : ℝ → ℝ} (hm : Measurable h_star) {C : ℝ} (hC : ∀ y, |h_star y| ≤ C) :
    ∫ z in Ω, h_star z.2 * (g z).1 = 0 := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩ.measure_lt_top]⟩
  rcases hu with ⟨_, hg1, hg2, ψ, hψ_tf, _, hψ_grad⟩
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (h_star 0)) (hC 0)
  have htest_zero : ∀ n, ∫ z in Ω, h_star z.2 * (grad2 (ψ n) z).1 = 0 := by
    intro n
    have htf := hψ_tf n
    have hdiff : ∀ z : E2, HasFDerivAt (ψ n) (fderiv ℝ (ψ n) z) z :=
      fun z => (htf.1.differentiable (by simp)).differentiableAt.hasFDerivAt
    have heq : (fun z : E2 => (grad2 (ψ n) z).1) = fun z => fderiv ℝ (ψ n) z (1, 0) := by
      funext z
      exact ((hdiff z).comp_hasDerivAt z.1
        ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
    have hgrad1_cont : Continuous (fun z : E2 => (grad2 (ψ n) z).1) := by
      rw [heq]; exact (htf.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hgrad1_supp : HasCompactSupport (fun z : E2 => (grad2 (ψ n) z).1) := by
      rw [heq]; exact (htf.2.1.fderiv ℝ).comp_left (g := fun L : E2 →L[ℝ] ℝ => L (1, 0)) rfl
    have hgrad1_zero_out : ∀ z, z ∉ Ω → (grad2 (ψ n) z).1 = 0 := by
      intro z hz
      have hnot : z ∉ tsupport (ψ n) := fun hmem => hz (htf.2.2 hmem)
      rw [show (grad2 (ψ n) z).1 = fderiv ℝ (ψ n) z (1, 0) from congrFun heq z]
      have hf0 : fderiv ℝ (ψ n) z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hmem => hnot (tsupport_fderiv_subset ℝ hmem))
      rw [hf0]
      simp
    have h_eq_full : ∫ z in Ω, h_star z.2 * (grad2 (ψ n) z).1 =
        ∫ z : E2, h_star z.2 * (grad2 (ψ n) z).1 :=
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by simp [hgrad1_zero_out z hz])
    rw [h_eq_full]
    have hint_g1 : Integrable (fun z : E2 => (grad2 (ψ n) z).1) volume :=
      hgrad1_cont.integrable_of_hasCompactSupport hgrad1_supp
    have hint_prod : Integrable (fun z : E2 => h_star z.2 * (grad2 (ψ n) z).1) volume :=
      hint_g1.bdd_mul (hm.comp measurable_snd).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun z => by simpa [Real.norm_eq_abs] using hC z.2))
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint_prod]
    have hinner : ∀ y : ℝ, ∫ x : ℝ, h_star y * (grad2 (ψ n) (x, y)).1 = 0 := by
      intro y
      rw [MeasureTheory.integral_const_mul]
      simpa [grad2] using mul_eq_zero_of_right (h_star y) (integral_deriv_x_testFun_eq_zero htf y)
    simp [hinner]
  have hdiff_tendsto :
      Tendsto (fun n => ∫ z in Ω, h_star z.2 * ((grad2 (ψ n) z).1 - (g z).1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n =>
        C * Real.sqrt (area2 Ω) * Real.sqrt (∫ z in Ω, sqNorm2 (grad2 (ψ n) z - g z))) ?_ ?_
    · intro n
      have hof := IsInH01.of_testFun (hψ_tf n)
      have hd1 : MemLp (fun z : E2 => (grad2 (ψ n) z).1 - (g z).1) 2 (volume.restrict Ω) :=
        hof.2.1.sub hg1
      have hd2 : MemLp (fun z : E2 => (grad2 (ψ n) z).2 - (g z).2) 2 (volume.restrict Ω) :=
        hof.2.2.1.sub hg2
      have hprod_int : Integrable (fun z : E2 => h_star z.2 * ((grad2 (ψ n) z).1 - (g z).1))
          (volume.restrict Ω) :=
        (hd1.integrable one_le_two).bdd_mul (hm.comp measurable_snd).aestronglyMeasurable
          (Filter.Eventually.of_forall (fun z => by simpa [Real.norm_eq_abs] using hC z.2))
      have hcs := integral_abs_le_sqrt_mul_sqrt_sq hd1
      have huniv : (volume.restrict Ω).real Set.univ = area2 Ω := by
        simp [area2, Measure.real]
      rw [huniv] at hcs
      have hsq_le : ∫ z in Ω, ((grad2 (ψ n) z).1 - (g z).1) ^ 2 ≤
          ∫ z in Ω, sqNorm2 (grad2 (ψ n) z - g z) := by
        refine MeasureTheory.integral_mono hd1.integrable_sq
          (hd1.integrable_sq.add hd2.integrable_sq) (fun z => ?_)
        simp only [sqNorm2, Prod.fst_sub, Prod.snd_sub]
        linarith [sq_nonneg ((grad2 (ψ n) z).2 - (g z).2)]
      have habs_le : |∫ z in Ω, h_star z.2 * ((grad2 (ψ n) z).1 - (g z).1)| ≤
          C * ∫ z in Ω, |(grad2 (ψ n) z).1 - (g z).1| := by
        calc |∫ z in Ω, h_star z.2 * ((grad2 (ψ n) z).1 - (g z).1)|
            ≤ ∫ z in Ω, |h_star z.2 * ((grad2 (ψ n) z).1 - (g z).1)| :=
              MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ z in Ω, C * |(grad2 (ψ n) z).1 - (g z).1| := by
              refine MeasureTheory.integral_mono hprod_int.norm
                (((hd1.integrable one_le_two).norm).const_mul C) (fun z => ?_)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hC z.2) (abs_nonneg _)
          _ = C * ∫ z in Ω, |(grad2 (ψ n) z).1 - (g z).1| := MeasureTheory.integral_const_mul _ _
      rw [Real.norm_eq_abs]
      calc |∫ z in Ω, h_star z.2 * ((grad2 (ψ n) z).1 - (g z).1)|
          ≤ C * ∫ z in Ω, |(grad2 (ψ n) z).1 - (g z).1| := habs_le
        _ ≤ C * (Real.sqrt (area2 Ω) *
              Real.sqrt (∫ z in Ω, ((grad2 (ψ n) z).1 - (g z).1) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs hC0
        _ ≤ C * (Real.sqrt (area2 Ω) *
              Real.sqrt (∫ z in Ω, sqNorm2 (grad2 (ψ n) z - g z))) := by
            gcongr
        _ = C * Real.sqrt (area2 Ω) * Real.sqrt (∫ z in Ω, sqNorm2 (grad2 (ψ n) z - g z)) := by
            ring
    · have h0 : Tendsto (fun n => Real.sqrt (∫ z in Ω, sqNorm2 (grad2 (ψ n) z - g z)))
          atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hψ_grad
      simpa using h0.const_mul (C * Real.sqrt (area2 Ω))
  have hconst : ∀ n, ∫ z in Ω, h_star z.2 * ((grad2 (ψ n) z).1 - (g z).1) =
      -(∫ z in Ω, h_star z.2 * (g z).1) := by
    intro n
    have hof := IsInH01.of_testFun (hψ_tf n)
    have h1 : Integrable (fun z : E2 => h_star z.2 * (grad2 (ψ n) z).1) (volume.restrict Ω) :=
      (hof.2.1.integrable one_le_two).bdd_mul (hm.comp measurable_snd).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun z => by simpa [Real.norm_eq_abs] using hC z.2))
    have h2 : Integrable (fun z : E2 => h_star z.2 * (g z).1) (volume.restrict Ω) :=
      (hg1.integrable one_le_two).bdd_mul (hm.comp measurable_snd).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun z => by simpa [Real.norm_eq_abs] using hC z.2))
    have hsub : (fun z : E2 => h_star z.2 * ((grad2 (ψ n) z).1 - (g z).1)) =
        fun z => h_star z.2 * (grad2 (ψ n) z).1 - h_star z.2 * (g z).1 := by
      funext z; ring
    rw [hsub, MeasureTheory.integral_sub h1 h2, htest_zero n, zero_sub]
  have ht_const : Tendsto (fun _ : ℕ => -(∫ z in Ω, h_star z.2 * (g z).1)) atTop (𝓝 0) := by
    simpa [hconst] using hdiff_tendsto
  have heq0 : -(∫ z in Ω, h_star z.2 * (g z).1) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds ht_const
  linarith

/-- Corollary of Step 1.3: `∫ z in Ω, (g z).1 = 0` for any `IsInH01 Ω u g`. -/
theorem integral_partialX_eq_zero {Ω : Set E2} (hΩ : PlanarPad Ω)
    {u : E2 → ℝ} {g : E2 → E2} (hu : IsInH01 Ω u g) :
    ∫ z in Ω, (g z).1 = 0 := by
  have h := integral_slice_mul_partialX_eq_zero hΩ hu (h_star := fun _ => (1 : ℝ))
    measurable_const (C := 1) (fun _ => by norm_num)
  simpa using h

/-- A bounded measurable weight times an `L²` function is integrable on a finite measure space. -/
private lemma integrable_weight_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {w f : α → ℝ} {C : ℝ} (hw : AEStronglyMeasurable w μ)
    (hC : ∀ᵐ x ∂μ, |w x| ≤ C) (hf : MemLp f 2 μ) :
    Integrable (fun x => w x * f x) μ := by
  have hC' : ∀ᵐ x ∂μ, ‖w x‖ ≤ C :=
    hC.mono (fun x hx => (Real.norm_eq_abs (w x)).le.trans hx)
  exact (hf.integrable one_le_two).bdd_mul hw hC'

/-- `L²` convergence passes to integrals against a bounded weight (finite measure). -/
private lemma tendsto_integral_weight_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (w : α → ℝ) (F : ℕ → α → ℝ) (f : α → ℝ) (C : ℝ)
    (hw : AEStronglyMeasurable w μ) (hC : ∀ᵐ x ∂μ, |w x| ≤ C) (hC0 : 0 ≤ C)
    (hF : ∀ n, MemLp (F n) 2 μ) (hf : MemLp f 2 μ)
    (hlim : Tendsto (fun n => ∫ x, (F n x - f x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, w x * F n x ∂μ) atTop (𝓝 (∫ x, w x * f x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n => C * (Real.sqrt (μ.real Set.univ) *
    Real.sqrt (∫ x, (F n x - f x) ^ 2 ∂μ))) (fun n => norm_nonneg _) (fun n => ?_) ?_
  · have hd : MemLp (fun x => F n x - f x) 2 μ := (hF n).sub hf
    have h1 : Integrable (fun x => w x * F n x) μ := integrable_weight_mul hw hC (hF n)
    have h2 : Integrable (fun x => w x * f x) μ := integrable_weight_mul hw hC hf
    have h3 : Integrable (fun x => w x * (F n x - f x)) μ := integrable_weight_mul hw hC hd
    have heq : (∫ x, w x * F n x ∂μ) - (∫ x, w x * f x ∂μ) =
        ∫ x, w x * (F n x - f x) ∂μ := by
      rw [← MeasureTheory.integral_sub h1 h2]
      congr 1; funext x; ring
    show ‖(∫ x, w x * F n x ∂μ) - (∫ x, w x * f x ∂μ)‖ ≤
      C * (Real.sqrt (μ.real Set.univ) * Real.sqrt (∫ x, (F n x - f x) ^ 2 ∂μ))
    rw [heq, Real.norm_eq_abs]
    calc |∫ x, w x * (F n x - f x) ∂μ|
        ≤ ∫ x, |w x * (F n x - f x)| ∂μ := MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ x, C * |F n x - f x| ∂μ := by
          refine MeasureTheory.integral_mono_ae h3.norm
            (((hd.integrable one_le_two).norm).const_mul C) (hC.mono (fun x hx => ?_))
          show |w x * (F n x - f x)| ≤ C * |F n x - f x|
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ = C * ∫ x, |F n x - f x| ∂μ := MeasureTheory.integral_const_mul _ _
      _ ≤ C * (Real.sqrt (μ.real Set.univ) * Real.sqrt (∫ x, (F n x - f x) ^ 2 ∂μ)) :=
          mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_mul_sqrt_sq hd) hC0
  · have h0 : Tendsto (fun n => Real.sqrt (∫ x, (F n x - f x) ^ 2 ∂μ))
        atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hlim
    have h1 := (h0.const_mul (Real.sqrt (μ.real Set.univ))).const_mul C
    rw [Real.sqrt_zero, mul_zero, mul_zero] at h1
    exact h1

/-- Unweighted version of `tendsto_integral_weight_mul`. -/
private lemma tendsto_integral_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (F : ℕ → α → ℝ) (f : α → ℝ)
    (hF : ∀ n, MemLp (F n) 2 μ) (hf : MemLp f 2 μ)
    (hlim : Tendsto (fun n => ∫ x, (F n x - f x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have h := tendsto_integral_weight_mul (μ := μ) (fun _ => (1 : ℝ)) F f 1
    aestronglyMeasurable_const (Filter.Eventually.of_forall (fun _ => by simp)) zero_le_one
    hF hf hlim
  simpa only [one_mul] using h

/-- Product rule for a weight of slope one. -/
private lemma hasDerivAt_weight_mul {w f : ℝ → ℝ} {d x : ℝ} (hw : HasDerivAt w 1 x)
    (hf : HasDerivAt f d x) : HasDerivAt (fun t => w t * f t) (f x + w x * d) x := by
  have h := hw.mul hf
  rw [one_mul] at h
  exact h

/-- Integration by parts against `z.1` for test functions: apply `integral_partialX_eq_zero`
to the test function `z ↦ z.1 * ψ z`. -/
private lemma integral_fst_mul_partialX_testFun {Ω : Set E2} (hΩ : PlanarPad Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {ψ : E2 → ℝ} (hψ : IsTestFun Ω ψ) {C : ℝ}
    (hC : ∀ᵐ z ∂(volume.restrict Ω), |z.1| ≤ C) :
    ∫ z in Ω, z.1 * (grad2 ψ z).1 = -∫ z in Ω, ψ z := by
  have htf : IsTestFun Ω (fun z : E2 => z.1 * ψ z) := by
    refine ⟨contDiff_fst.mul hψ.1, hψ.2.1.mul_left, ?_⟩
    exact Set.Subset.trans
      (tsupport_mul_subset_right (f := fun z : E2 => z.1) (g := ψ)) hψ.2.2
  have hof := IsInH01.of_testFun hψ
  have h0 : ∫ z in Ω, (grad2 (fun z : E2 => z.1 * ψ z) z).1 = 0 :=
    integral_partialX_eq_zero hΩ (IsInH01.of_testFun htf)
  have hgr : (fun z : E2 => (grad2 (fun z : E2 => z.1 * ψ z) z).1) =
      fun z => ψ z + z.1 * (grad2 ψ z).1 := by
    funext z
    have hdiff : DifferentiableAt ℝ (fun x => ψ (x, z.2)) z.1 :=
      (hψ.1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
        |>.differentiableAt
    have hd : HasDerivAt (fun x => ψ (x, z.2)) (grad2 ψ z).1 z.1 := hdiff.hasDerivAt
    have hm := hasDerivAt_weight_mul (w := fun t : ℝ => t) (hasDerivAt_id' z.1) hd
    exact hm.deriv
  have h1 : Integrable (fun z : E2 => ψ z) (volume.restrict Ω) := hof.1.integrable one_le_two
  have h2 : Integrable (fun z : E2 => z.1 * (grad2 ψ z).1) (volume.restrict Ω) :=
    integrable_weight_mul (w := fun z : E2 => z.1) continuous_fst.aestronglyMeasurable hC hof.2.1
  rw [hgr, MeasureTheory.integral_add h1 h2] at h0
  linarith

/-- Fundamental theorem of calculus on `(0, L)` with vanishing boundary values. -/
private lemma integral_Ioo_eq_zero_of_hasDerivAt {L : ℝ} (hL : 0 < L) {F F' : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) (hc : Continuous F') (h0 : F 0 = 0) (h1 : F L = 0) :
    ∫ x in Set.Ioo 0 L, F' x = 0 := by
  have h : ∫ x in (0 : ℝ)..L, F' x = F L - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hc.intervalIntegrable 0 L)
  rw [h0, h1, sub_self, intervalIntegral.integral_of_le hL.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at h
  exact h

/-- Basic facts on 1D test functions: derivative everywhere, continuity of the derivative,
vanishing at both end points. -/
private lemma testFun1D_facts {L : ℝ} {ψ : ℝ → ℝ} (hψ : IsTestFun1D L ψ) :
    (∀ x, HasDerivAt ψ (deriv ψ x) x) ∧ Continuous (deriv ψ) ∧ ψ 0 = 0 ∧ ψ L = 0 := by
  refine ⟨fun x => ((hψ.1.differentiable (by simp)).differentiableAt).hasDerivAt,
    hψ.1.continuous_deriv (by simp), ?_, ?_⟩
  · exact image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hψ.2.2 h).1)
  · exact image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hψ.2.2 h).2)

private lemma integral_deriv_testFun1D {L : ℝ} (hL : 0 < L) {ψ : ℝ → ℝ}
    (hψ : IsTestFun1D L ψ) : ∫ x in Set.Ioo 0 L, deriv ψ x = 0 := by
  obtain ⟨hd, hc, h0, h1⟩ := testFun1D_facts hψ
  exact integral_Ioo_eq_zero_of_hasDerivAt hL hd hc h0 h1

private lemma integral_sub_mul_deriv_testFun1D {L : ℝ} (hL : 0 < L) (a : ℝ) {ψ : ℝ → ℝ}
    (hψ : IsTestFun1D L ψ) :
    ∫ x in Set.Ioo 0 L, (x - a) * deriv ψ x = -∫ x in Set.Ioo 0 L, ψ x := by
  obtain ⟨hd, hc, h0, h1⟩ := testFun1D_facts hψ
  have hcψ : Continuous ψ := hψ.1.continuous
  have hw : Continuous (fun x : ℝ => x - a) := continuous_id.sub continuous_const
  have hcm : Continuous (fun x : ℝ => (x - a) * deriv ψ x) := hw.mul hc
  have hcs : Continuous (fun x : ℝ => ψ x + (x - a) * deriv ψ x) := hcψ.add hcm
  have hdm : ∀ x, HasDerivAt (fun t : ℝ => (t - a) * ψ t) (ψ x + (x - a) * deriv ψ x) x :=
    fun x => hasDerivAt_weight_mul (w := fun t : ℝ => t - a)
      ((hasDerivAt_id' x).sub_const a) (hd x)
  have hz : ∫ x in Set.Ioo 0 L, (ψ x + (x - a) * deriv ψ x) = 0 :=
    integral_Ioo_eq_zero_of_hasDerivAt (F := fun t : ℝ => (t - a) * ψ t)
      (F' := fun x : ℝ => ψ x + (x - a) * deriv ψ x) hL hdm hcs
      (by show (0 - a) * ψ 0 = 0; rw [h0, mul_zero])
      (by show (L - a) * ψ L = 0; rw [h1, mul_zero])
  have j1 : IntegrableOn (fun x => ψ x) (Set.Icc 0 L) volume := hcψ.integrableOn_Icc
  have j2 : IntegrableOn (fun x => (x - a) * deriv ψ x) (Set.Icc 0 L) volume :=
    hcm.integrableOn_Icc
  have i1 : Integrable (fun x => ψ x) (volume.restrict (Set.Ioo 0 L)) :=
    j1.mono_set Set.Ioo_subset_Icc_self
  have i2 : Integrable (fun x => (x - a) * deriv ψ x) (volume.restrict (Set.Ioo 0 L)) :=
    j2.mono_set Set.Ioo_subset_Icc_self
  rw [MeasureTheory.integral_add i1 i2] at hz
  linarith

/-- Sums of `L²`-convergent sequences converge in `L²` (in the squared-integral form). -/
private lemma tendsto_integral_sq_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F G : ℕ → α → ℝ) (f g : α → ℝ)
    (hF : ∀ n, MemLp (F n) 2 μ) (hG : ∀ n, MemLp (G n) 2 μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h1 : Tendsto (fun n => ∫ x, (F n x - f x) ^ 2 ∂μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => ∫ x, (G n x - g x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (F n x + G n x - (f x + g x)) ^ 2 ∂μ) atTop (𝓝 0) := by
  refine squeeze_zero
    (g := fun n => 2 * (∫ x, (F n x - f x) ^ 2 ∂μ) + 2 * (∫ x, (G n x - g x) ^ 2 ∂μ))
    (fun n => MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) ?_
  · have i1 : Integrable (fun x => (F n x - f x) ^ 2) μ := ((hF n).sub hf).integrable_sq
    have i2 : Integrable (fun x => (G n x - g x) ^ 2) μ := ((hG n).sub hg).integrable_sq
    have i12 : Integrable (fun x => (F n x + G n x - (f x + g x)) ^ 2) μ :=
      (((hF n).add (hG n)).sub (hf.add hg)).integrable_sq
    calc ∫ x, (F n x + G n x - (f x + g x)) ^ 2 ∂μ
        ≤ ∫ x, (2 * (F n x - f x) ^ 2 + 2 * (G n x - g x) ^ 2) ∂μ := by
          refine MeasureTheory.integral_mono i12
            ((i1.const_mul 2).add (i2.const_mul 2)) (fun x => ?_)
          show (F n x + G n x - (f x + g x)) ^ 2 ≤
            2 * (F n x - f x) ^ 2 + 2 * (G n x - g x) ^ 2
          nlinarith [sq_nonneg ((F n x - f x) - (G n x - g x))]
      _ = 2 * (∫ x, (F n x - f x) ^ 2 ∂μ) + 2 * (∫ x, (G n x - g x) ^ 2 ∂μ) := by
          rw [MeasureTheory.integral_add (i1.const_mul 2) (i2.const_mul 2),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  · simpa using (h1.const_mul 2).add (h2.const_mul 2)

/-- **Step 2.3 (Linear-pad integration by parts):** For any `PlanarPad Ω`, `IsInH01 Ω φ gφ`,
and linearly inclined film `h(x, y) = h0 - s * x`,
`∫ z in Ω, (h0 - s * z.1) * (gφ z).1 = s * ∫ z in Ω, φ z`. -/
theorem integral_linear_mul_partialX {Ω : Set E2} (hΩ : PlanarPad Ω)
    {φ : E2 → ℝ} {gφ : E2 → E2} (hφ : IsInH01 Ω φ gφ) (h0 s : ℝ) :
    ∫ z in Ω, (h0 - s * z.1) * (gφ z).1 = s * ∫ z in Ω, φ z := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩ.measure_lt_top]⟩
  have hzero : ∫ z in Ω, (gφ z).1 = 0 := integral_partialX_eq_zero hΩ hφ
  obtain ⟨hφ_lp, hg1, hg2, ψ, hψ_tf, hψ_u, hψ_g⟩ := hφ
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall (0 : E2)
  have hbd : ∀ z ∈ Ω, |z.1| ≤ max R 0 := by
    intro z hz
    have hb := hR hz
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hb
    have hb1 : ‖z.1‖ ≤ R := (le_max_left _ _).trans hb
    rw [Real.norm_eq_abs] at hb1
    exact hb1.trans (le_max_left R 0)
  have hC : ∀ᵐ z ∂(volume.restrict Ω), |z.1| ≤ max R 0 :=
    MeasureTheory.ae_restrict_of_forall_mem hΩ.isOpen.measurableSet hbd
  have hw : AEStronglyMeasurable (fun z : E2 => z.1) (volume.restrict Ω) :=
    continuous_fst.aestronglyMeasurable
  have hlim1 : Tendsto (fun n => ∫ z in Ω, ((grad2 (ψ n) z).1 - (gφ z).1) ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => MeasureTheory.integral_nonneg (fun _ => sq_nonneg _))
      (fun n => ?_) hψ_g
    have hof := IsInH01.of_testFun (hψ_tf n)
    have hd1 : MemLp (fun z : E2 => (grad2 (ψ n) z).1 - (gφ z).1) 2 (volume.restrict Ω) :=
      hof.2.1.sub hg1
    have hd2 : MemLp (fun z : E2 => (grad2 (ψ n) z).2 - (gφ z).2) 2 (volume.restrict Ω) :=
      hof.2.2.1.sub hg2
    refine MeasureTheory.integral_mono hd1.integrable_sq
      (hd1.integrable_sq.add hd2.integrable_sq) (fun z => ?_)
    simp only [sqNorm2, Prod.fst_sub, Prod.snd_sub]
    linarith [sq_nonneg ((grad2 (ψ n) z).2 - (gφ z).2)]
  have ht1 : Tendsto (fun n => ∫ z in Ω, ψ n z) atTop (𝓝 (∫ z in Ω, φ z)) :=
    tendsto_integral_of_sq (μ := volume.restrict Ω) ψ φ
      (fun n => (IsInH01.of_testFun (hψ_tf n)).1) hφ_lp hψ_u
  have ht2 : Tendsto (fun n => ∫ z in Ω, z.1 * (grad2 (ψ n) z).1) atTop
      (𝓝 (∫ z in Ω, z.1 * (gφ z).1)) :=
    tendsto_integral_weight_mul (μ := volume.restrict Ω) (fun z : E2 => z.1)
      (fun n z => (grad2 (ψ n) z).1) (fun z => (gφ z).1) (max R 0) hw hC (le_max_right R 0)
      (fun n => (IsInH01.of_testFun (hψ_tf n)).2.1) hg1 hlim1
  have ht3 : Tendsto (fun n => -∫ z in Ω, ψ n z) atTop (𝓝 (∫ z in Ω, z.1 * (gφ z).1)) :=
    ht2.congr (fun n => integral_fst_mul_partialX_testFun hΩ (hψ_tf n) hC)
  have key : ∫ z in Ω, z.1 * (gφ z).1 = -∫ z in Ω, φ z := tendsto_nhds_unique ht3 ht1.neg
  have i1 : Integrable (fun z : E2 => h0 * (gφ z).1) (volume.restrict Ω) :=
    (hg1.integrable one_le_two).const_mul h0
  have i2 : Integrable (fun z : E2 => s * (z.1 * (gφ z).1)) (volume.restrict Ω) :=
    (integrable_weight_mul (w := fun z : E2 => z.1) hw hC hg1).const_mul s
  have hsplit : (fun z : E2 => (h0 - s * z.1) * (gφ z).1) =
      fun z => h0 * (gφ z).1 - s * (z.1 * (gφ z).1) := by
    funext z; ring
  rw [hsplit, MeasureTheory.integral_sub i1 i2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hzero, key]
  ring

/-- Vector-space operations on `IsInH01`. -/
theorem IsInH01.smul {Ω : Set E2} {u : E2 → ℝ} {g : E2 → E2} (hu : IsInH01 Ω u g) (c : ℝ) :
    IsInH01 Ω (fun z => c * u z) (fun z => (c * (g z).1, c * (g z).2)) := by
  rcases hu with ⟨hu_lp, hg1, hg2, ψ, hψ_tf, hψ_u, hψ_g⟩
  refine ⟨hu_lp.const_mul c, hg1.const_mul c, hg2.const_mul c,
    fun n z => c * ψ n z, ?_, ?_, ?_⟩
  · intro n
    refine ⟨contDiff_const.mul (hψ_tf n).1, (hψ_tf n).2.1.mul_left, ?_⟩
    exact Set.Subset.trans (tsupport_mul_subset_right (f := fun _ => c) (g := ψ n)) (hψ_tf n).2.2
  · have hstep : (fun n => ∫ z in Ω, (c * ψ n z - c * u z) ^ 2) =
        fun n => c ^ 2 * ∫ z in Ω, (ψ n z - u z) ^ 2 := by
      funext n
      rw [← MeasureTheory.integral_const_mul]
      congr 1; funext z; ring
    rw [hstep]
    simpa using hψ_u.const_mul (c ^ 2)
  · have hstep : (fun n => ∫ z in Ω,
        sqNorm2 (grad2 (fun z => c * ψ n z) z - (c * (g z).1, c * (g z).2))) =
        fun n => c ^ 2 * ∫ z in Ω, sqNorm2 (grad2 (ψ n) z - g z) := by
      funext n
      rw [← MeasureTheory.integral_const_mul]
      congr 1; funext z
      have hC := (hψ_tf n).1
      have hdx : deriv (fun x => c * ψ n (x, z.2)) z.1 = c * deriv (fun x => ψ n (x, z.2)) z.1 := by
        have hd : DifferentiableAt ℝ (fun x => ψ n (x, z.2)) z.1 :=
          (hC.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) |>.differentiableAt
        exact deriv_const_mul c hd
      have hdy : deriv (fun y => c * ψ n (z.1, y)) z.2 = c * deriv (fun y => ψ n (z.1, y)) z.2 := by
        have hd : DifferentiableAt ℝ (fun y => ψ n (z.1, y)) z.2 :=
          (hC.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) |>.differentiableAt
        exact deriv_const_mul c hd
      simp only [sqNorm2, grad2, Prod.fst_sub, Prod.snd_sub, hdx, hdy]
      ring
    rw [hstep]
    simpa using hψ_g.const_mul (c ^ 2)

theorem IsInH01.add {Ω : Set E2} {u v : E2 → ℝ} {gu gv : E2 → E2}
    (hu : IsInH01 Ω u gu) (hv : IsInH01 Ω v gv) :
    IsInH01 Ω (fun z => u z + v z) (fun z => gu z + gv z) := by
  rcases hu with ⟨hu_lp, hgu1, hgu2, ψ1, hψ1_tf, hψ1_u, hψ1_g⟩
  rcases hv with ⟨hv_lp, hgv1, hgv2, ψ2, hψ2_tf, hψ2_u, hψ2_g⟩
  refine ⟨hu_lp.add hv_lp, hgu1.add hgv1, hgu2.add hgv2,
    fun n z => ψ1 n z + ψ2 n z, ?_, ?_, ?_⟩
  · intro n
    refine ⟨(hψ1_tf n).1.add (hψ2_tf n).1, (hψ1_tf n).2.1.add (hψ2_tf n).2.1, ?_⟩
    exact (tsupport_add _ _).trans (Set.union_subset (hψ1_tf n).2.2 (hψ2_tf n).2.2)
  · refine squeeze_zero
      (g := fun n => 2 * (∫ z in Ω, (ψ1 n z - u z) ^ 2) + 2 * (∫ z in Ω, (ψ2 n z - v z) ^ 2))
      (fun n => MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)) ?_ ?_
    · intro n
      have h1 : Integrable (fun z => (ψ1 n z - u z) ^ 2) (volume.restrict Ω) :=
        ((IsInH01.of_testFun (hψ1_tf n)).1.sub hu_lp).integrable_sq
      have h2 : Integrable (fun z => (ψ2 n z - v z) ^ 2) (volume.restrict Ω) :=
        ((IsInH01.of_testFun (hψ2_tf n)).1.sub hv_lp).integrable_sq
      have h12 : Integrable (fun z => (ψ1 n z + ψ2 n z - (u z + v z)) ^ 2) (volume.restrict Ω) :=
        (((IsInH01.of_testFun (hψ1_tf n)).1.add (IsInH01.of_testFun (hψ2_tf n)).1).sub
          (hu_lp.add hv_lp)).integrable_sq
      calc ∫ z in Ω, (ψ1 n z + ψ2 n z - (u z + v z)) ^ 2
          ≤ ∫ z in Ω, (2 * (ψ1 n z - u z) ^ 2 + 2 * (ψ2 n z - v z) ^ 2) := by
            refine MeasureTheory.integral_mono h12
              ((h1.const_mul 2).add (h2.const_mul 2)) (fun z => ?_)
            nlinarith [sq_nonneg ((ψ1 n z - u z) - (ψ2 n z - v z))]
        _ = 2 * (∫ z in Ω, (ψ1 n z - u z) ^ 2) + 2 * (∫ z in Ω, (ψ2 n z - v z) ^ 2) := by
            rw [MeasureTheory.integral_add (h1.const_mul 2) (h2.const_mul 2),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    · simpa using (hψ1_u.const_mul 2).add (hψ2_u.const_mul 2)
  · refine squeeze_zero
      (g := fun n => 2 * (∫ z in Ω, sqNorm2 (grad2 (ψ1 n) z - gu z)) +
        2 * (∫ z in Ω, sqNorm2 (grad2 (ψ2 n) z - gv z)))
      (fun n => MeasureTheory.integral_nonneg (fun z => by simp [sqNorm2]; positivity)) ?_ ?_
    · intro n
      have hof1 := IsInH01.of_testFun (hψ1_tf n)
      have hof2 := IsInH01.of_testFun (hψ2_tf n)
      have hg1_int : Integrable (fun z => sqNorm2 (grad2 (ψ1 n) z - gu z)) (volume.restrict Ω) :=
        (hof1.2.1.sub hgu1).integrable_sq.add (hof1.2.2.1.sub hgu2).integrable_sq
      have hg2_int : Integrable (fun z => sqNorm2 (grad2 (ψ2 n) z - gv z)) (volume.restrict Ω) :=
        (hof2.2.1.sub hgv1).integrable_sq.add (hof2.2.2.1.sub hgv2).integrable_sq
      have hgrad_add : ∀ z : E2, grad2 (fun w => ψ1 n w + ψ2 n w) z = grad2 (ψ1 n) z + grad2 (ψ2 n) z := by
        intro z
        have hd1x : DifferentiableAt ℝ (fun x => ψ1 n (x, z.2)) z.1 :=
          ((hψ1_tf n).1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) |>.differentiableAt
        have hd2x : DifferentiableAt ℝ (fun x => ψ2 n (x, z.2)) z.1 :=
          ((hψ2_tf n).1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) |>.differentiableAt
        have hd1y : DifferentiableAt ℝ (fun y => ψ1 n (z.1, y)) z.2 :=
          ((hψ1_tf n).1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) |>.differentiableAt
        have hd2y : DifferentiableAt ℝ (fun y => ψ2 n (z.1, y)) z.2 :=
          ((hψ2_tf n).1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) |>.differentiableAt
        exact Prod.ext (deriv_add hd1x hd2x) (deriv_add hd1y hd2y)
      have hsum_int : Integrable (fun z =>
          sqNorm2 (grad2 (fun w => ψ1 n w + ψ2 n w) z - (gu z + gv z))) (volume.restrict Ω) := by
        have hsum_eq : (fun z => sqNorm2 (grad2 (fun w => ψ1 n w + ψ2 n w) z - (gu z + gv z))) =
            fun z => ((grad2 (ψ1 n) z).1 - (gu z).1 + ((grad2 (ψ2 n) z).1 - (gv z).1)) ^ 2 +
              ((grad2 (ψ1 n) z).2 - (gu z).2 + ((grad2 (ψ2 n) z).2 - (gv z).2)) ^ 2 := by
          funext z; simp [hgrad_add z, sqNorm2]; ring
        rw [hsum_eq]
        exact ((hof1.2.1.sub hgu1).add (hof2.2.1.sub hgv1)).integrable_sq.add
          ((hof1.2.2.1.sub hgu2).add (hof2.2.2.1.sub hgv2)).integrable_sq
      calc ∫ z in Ω, sqNorm2 (grad2 (fun w => ψ1 n w + ψ2 n w) z - (gu z + gv z))
          ≤ ∫ z in Ω, (2 * sqNorm2 (grad2 (ψ1 n) z - gu z) + 2 * sqNorm2 (grad2 (ψ2 n) z - gv z)) := by
            refine MeasureTheory.integral_mono hsum_int
              ((hg1_int.const_mul 2).add (hg2_int.const_mul 2)) (fun z => ?_)
            simp only [hgrad_add z, sqNorm2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
            nlinarith [sq_nonneg (((grad2 (ψ1 n) z).1 - (gu z).1) - ((grad2 (ψ2 n) z).1 - (gv z).1)),
              sq_nonneg (((grad2 (ψ1 n) z).2 - (gu z).2) - ((grad2 (ψ2 n) z).2 - (gv z).2))]
        _ = 2 * (∫ z in Ω, sqNorm2 (grad2 (ψ1 n) z - gu z)) +
            2 * (∫ z in Ω, sqNorm2 (grad2 (ψ2 n) z - gv z)) := by
            rw [MeasureTheory.integral_add (hg1_int.const_mul 2) (hg2_int.const_mul 2),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    · simpa using (hψ1_g.const_mul 2).add (hψ2_g.const_mul 2)

theorem IsInH01.neg {Ω : Set E2} {u : E2 → ℝ} {g : E2 → E2} (hu : IsInH01 Ω u g) :
    IsInH01 Ω (fun z => -u z) (fun z => -g z) := by
  have h := hu.smul (-1)
  have h1 : (fun z => (-1 : ℝ) * u z) = fun z => -u z := by funext z; ring
  have h2 : (fun z => ((-1 : ℝ) * (g z).1, (-1 : ℝ) * (g z).2)) = fun z => -g z := by
    funext z; exact Prod.ext (by simp) (by simp)
  rwa [h1, h2] at h

theorem IsInH01.sub {Ω : Set E2} {u v : E2 → ℝ} {gu gv : E2 → E2}
    (hu : IsInH01 Ω u gu) (hv : IsInH01 Ω v gv) :
    IsInH01 Ω (fun z => u z - v z) (fun z => gu z - gv z) := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

/-- **1D Fundamental Theorem of Calculus in `H_0^1(0, L)`:** `∫ x in Ioo 0 L, u' x = 0`. -/
theorem integral_deriv_1D_eq_zero {L : ℝ} (hL : 0 < L) {u u' : ℝ → ℝ} (hu : IsInH01_1D L u u') :
    ∫ x in Set.Ioo 0 L, u' x = 0 := by
  obtain ⟨_, hu'_lp, ψ, hψ_tf, _, hψ_d⟩ := hu
  have ht : Tendsto (fun n => ∫ x in Set.Ioo 0 L, deriv (ψ n) x) atTop
      (𝓝 (∫ x in Set.Ioo 0 L, u' x)) :=
    tendsto_integral_of_sq (μ := volume.restrict (Set.Ioo 0 L)) (fun n => deriv (ψ n)) u'
      (fun n => (IsInH01_1D.of_testFun1D (hψ_tf n)).2.1) hu'_lp hψ_d
  have ht0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (∫ x in Set.Ioo 0 L, u' x)) :=
    ht.congr (fun n => integral_deriv_testFun1D hL (hψ_tf n))
  exact tendsto_nhds_unique ht0 tendsto_const_nhds

/-- **Step 3.4 (1D integration by parts):** `∫ x in Ioo 0 L, u x = -∫ x in Ioo 0 L, (x - L / 2) * u' x`. -/
theorem integral_1D_eq_neg_centered_deriv {L : ℝ} (hL : 0 < L) {u u' : ℝ → ℝ}
    (hu : IsInH01_1D L u u') :
    ∫ x in Set.Ioo 0 L, u x = -∫ x in Set.Ioo 0 L, (x - L / 2) * u' x := by
  obtain ⟨hu_lp, hu'_lp, ψ, hψ_tf, hψ_u, hψ_d⟩ := hu
  have hbd : ∀ x ∈ Set.Ioo 0 L, |x - L / 2| ≤ L / 2 := by
    intro x hx
    obtain ⟨hx0, hxL⟩ := hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hC : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 L)), |x - L / 2| ≤ L / 2 :=
    MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo hbd
  have hwc : Continuous (fun x : ℝ => x - L / 2) := continuous_id.sub continuous_const
  have ht1 : Tendsto (fun n => ∫ x in Set.Ioo 0 L, ψ n x) atTop
      (𝓝 (∫ x in Set.Ioo 0 L, u x)) :=
    tendsto_integral_of_sq (μ := volume.restrict (Set.Ioo 0 L)) ψ u
      (fun n => (IsInH01_1D.of_testFun1D (hψ_tf n)).1) hu_lp hψ_u
  have ht2 : Tendsto (fun n => ∫ x in Set.Ioo 0 L, (x - L / 2) * deriv (ψ n) x) atTop
      (𝓝 (∫ x in Set.Ioo 0 L, (x - L / 2) * u' x)) :=
    tendsto_integral_weight_mul (μ := volume.restrict (Set.Ioo 0 L))
      (fun x : ℝ => x - L / 2) (fun n => deriv (ψ n)) u' (L / 2)
      hwc.aestronglyMeasurable hC (by linarith)
      (fun n => (IsInH01_1D.of_testFun1D (hψ_tf n)).2.1) hu'_lp hψ_d
  have ht3 : Tendsto (fun n => -∫ x in Set.Ioo 0 L, ψ n x) atTop
      (𝓝 (∫ x in Set.Ioo 0 L, (x - L / 2) * u' x)) :=
    ht2.congr (fun n => integral_sub_mul_deriv_testFun1D hL (L / 2) (hψ_tf n))
  have key : ∫ x in Set.Ioo 0 L, (x - L / 2) * u' x = -∫ x in Set.Ioo 0 L, u x :=
    tendsto_nhds_unique ht3 ht1.neg
  rw [key, neg_neg]

/-- Vector-space operations on `IsInH01_1D`. -/
theorem IsInH01_1D.smul {L : ℝ} {u u' : ℝ → ℝ} (hu : IsInH01_1D L u u') (c : ℝ) :
    IsInH01_1D L (fun x => c * u x) (fun x => c * u' x) := by
  obtain ⟨hu_lp, hu'_lp, ψ, hψ_tf, hψ_u, hψ_d⟩ := hu
  refine ⟨hu_lp.const_mul c, hu'_lp.const_mul c, fun n x => c * ψ n x, ?_, ?_, ?_⟩
  · intro n
    refine ⟨contDiff_const.mul (hψ_tf n).1, (hψ_tf n).2.1.mul_left, ?_⟩
    exact Set.Subset.trans (tsupport_mul_subset_right (f := fun _ => c) (g := ψ n)) (hψ_tf n).2.2
  · have hstep : (fun n => ∫ x in Set.Ioo 0 L, (c * ψ n x - c * u x) ^ 2) =
        fun n => c ^ 2 * ∫ x in Set.Ioo 0 L, (ψ n x - u x) ^ 2 := by
      funext n
      rw [← MeasureTheory.integral_const_mul]
      congr 1; funext x; ring
    rw [hstep]
    simpa using hψ_u.const_mul (c ^ 2)
  · have hstep : (fun n => ∫ x in Set.Ioo 0 L,
        (deriv (fun x => c * ψ n x) x - c * u' x) ^ 2) =
        fun n => c ^ 2 * ∫ x in Set.Ioo 0 L, (deriv (ψ n) x - u' x) ^ 2 := by
      funext n
      rw [← MeasureTheory.integral_const_mul]
      congr 1; funext x
      have hdx : deriv (fun x => c * ψ n x) x = c * deriv (ψ n) x :=
        (((testFun1D_facts (hψ_tf n)).1 x).const_mul c).deriv
      rw [hdx]
      ring
    rw [hstep]
    simpa using hψ_d.const_mul (c ^ 2)

theorem IsInH01_1D.add {L : ℝ} {u u' v v' : ℝ → ℝ}
    (hu : IsInH01_1D L u u') (hv : IsInH01_1D L v v') :
    IsInH01_1D L (fun x => u x + v x) (fun x => u' x + v' x) := by
  obtain ⟨hu_lp, hu'_lp, ψ1, hψ1_tf, hψ1_u, hψ1_d⟩ := hu
  obtain ⟨hv_lp, hv'_lp, ψ2, hψ2_tf, hψ2_u, hψ2_d⟩ := hv
  refine ⟨hu_lp.add hv_lp, hu'_lp.add hv'_lp, fun n x => ψ1 n x + ψ2 n x, ?_, ?_, ?_⟩
  · intro n
    refine ⟨(hψ1_tf n).1.add (hψ2_tf n).1, (hψ1_tf n).2.1.add (hψ2_tf n).2.1, ?_⟩
    exact (tsupport_add _ _).trans (Set.union_subset (hψ1_tf n).2.2 (hψ2_tf n).2.2)
  · exact tendsto_integral_sq_add (μ := volume.restrict (Set.Ioo 0 L)) ψ1 ψ2 u v
      (fun n => (IsInH01_1D.of_testFun1D (hψ1_tf n)).1)
      (fun n => (IsInH01_1D.of_testFun1D (hψ2_tf n)).1) hu_lp hv_lp hψ1_u hψ2_u
  · have hstep : (fun n => ∫ x in Set.Ioo 0 L,
        (deriv (fun x => ψ1 n x + ψ2 n x) x - (u' x + v' x)) ^ 2) =
        fun n => ∫ x in Set.Ioo 0 L,
          (deriv (ψ1 n) x + deriv (ψ2 n) x - (u' x + v' x)) ^ 2 := by
      funext n
      congr 1; funext x
      have hdx : deriv (fun x => ψ1 n x + ψ2 n x) x = deriv (ψ1 n) x + deriv (ψ2 n) x :=
        (((testFun1D_facts (hψ1_tf n)).1 x).add ((testFun1D_facts (hψ2_tf n)).1 x)).deriv
      rw [hdx]
    rw [hstep]
    exact tendsto_integral_sq_add (μ := volume.restrict (Set.Ioo 0 L))
      (fun n => deriv (ψ1 n)) (fun n => deriv (ψ2 n)) u' v'
      (fun n => (IsInH01_1D.of_testFun1D (hψ1_tf n)).2.1)
      (fun n => (IsInH01_1D.of_testFun1D (hψ2_tf n)).2.1) hu'_lp hv'_lp hψ1_d hψ2_d

theorem IsInH01_1D.sub {L : ℝ} {u u' v v' : ℝ → ℝ}
    (hu : IsInH01_1D L u u') (hv : IsInH01_1D L v v') :
    IsInH01_1D L (fun x => u x - v x) (fun x => u' x - v' x) := by
  have h : IsInH01_1D L (fun x => u x + (-1) * v x) (fun x => u' x + (-1) * v' x) :=
    hu.add (hv.smul (-1))
  have h1 : (fun x => u x + (-1) * v x) = fun x => u x - v x := by funext x; ring
  have h2 : (fun x => u' x + (-1) * v' x) = fun x => u' x - v' x := by funext x; ring
  rw [h1, h2] at h
  exact h

end LubricationLaws
