-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LubricationLaws.Defs
public import LubricationLaws.Proofs.H01Calculus
public import LubricationLaws.Proofs.Thm1_HilbertSphere

/-!
# Theorem 2: 2D Load Enclosure, Slide–Squeeze Reciprocity, and Pólya Ceiling

Proves all three parts of Theorem 2 (`thm:load`, Steps 2.1–2.4 of `manuscript.tex`):
1. Nonlinear-to-linear load enclosure `|W_q - W_inc / 2| ≤ √(3 η_0 T_h D_P^{inc})`, and
   vanishing `W_inc = 0` on `x`-symmetric pads/textures.
2. Exact slide–squeeze reciprocity `|W_q| ≤ √((W_sq / V) D_P(q)) ≤ ...`, with 100% equality
   on every linearly inclined 2D pad `h(x, y) = h0 - s x` (`s ≠ 0`) whenever `q = p_inc`.
3. Universal 2D aspect-ratio and Pólya–Rayleigh–Barotropic load ceiling
   `|W_q| ≤ 2 η_0 U √(A T(Ω)) / h_min² ≤ (2π)^{-1/2} η_0 U A^{3/2} / h_min²`, `h_min` ceiling,
   and positive-pressure rearrangement extension to `W_{q,+}` on `Ω_+`.
-/

@[expose] public section

namespace LubricationLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-! ### Private helpers: algebra and `h³`-weighted integration -/

private lemma aux_sq_nonneg (v : E2) : 0 ≤ sqNorm2 v := by
  unfold sqNorm2
  positivity

private lemma aux_sq_eq_dot (v : E2) : sqNorm2 v = dot2 v v := by
  simp only [sqNorm2, dot2]
  ring

private lemma aux_dot_comm (v w : E2) : dot2 v w = dot2 w v := by
  simp only [dot2]
  ring

private lemma aux_finite {Ω : Set E2} (hΩ : PlanarPad Ω) :
    IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩

private lemma aux_lin3 {μ : Measure E2} {A B C : E2 → ℝ}
    (iA : Integrable A μ) (iB : Integrable B μ) (iC : Integrable C μ) (a b c : ℝ) :
    ∫ z, (a * A z + b * B z + c * C z) ∂μ =
      a * (∫ z, A z ∂μ) + b * (∫ z, B z ∂μ) + c * (∫ z, C z ∂μ) := by
  have h1 : Integrable (fun z => a * A z) μ := iA.const_mul a
  have h2 : Integrable (fun z => b * B z) μ := iB.const_mul b
  have h3 : Integrable (fun z => c * C z) μ := iC.const_mul c
  have h12 : Integrable (fun z => a * A z + b * B z) μ := h1.add h2
  have e1 : ∫ z, (a * A z + b * B z + c * C z) ∂μ =
      (∫ z, (a * A z + b * B z) ∂μ) + ∫ z, c * C z ∂μ := integral_add h12 h3
  have e2 : ∫ z, (a * A z + b * B z) ∂μ =
      (∫ z, a * A z ∂μ) + ∫ z, b * B z ∂μ := integral_add h1 h2
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul]

private lemma aux_dot_int {Ω : Set E2} {h : E2 → ℝ} {hMin r : ℝ} (hh : FilmBounds Ω h hMin r)
    {u v : E2 → ℝ} {g k : E2 → E2} (hu : IsInH01 Ω u g) (hv : IsInH01 Ω v k) :
    Integrable (fun z => (h z) ^ 3 * dot2 (g z) (k z)) (volume.restrict Ω) := by
  have base : Integrable (fun z => dot2 (g z) (k z)) (volume.restrict Ω) :=
    (hu.2.1.integrable_mul hv.2.1).add (hu.2.2.1.integrable_mul hv.2.2.1)
  refine base.bdd_mul (c := (r * hMin) ^ 3) (hh.aestronglyMeasurable.pow 3) ?_
  filter_upwards [hh.ae_bounds] with z hz
  have h0 : 0 ≤ h z := hh.hMin_pos.le.trans hz.1
  show ‖(h z) ^ 3‖ ≤ (r * hMin) ^ 3
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 3)]
  exact pow_le_pow_left₀ h0 hz.2 3

private lemma aux_sq_int {Ω : Set E2} {h : E2 → ℝ} {hMin r : ℝ} (hh : FilmBounds Ω h hMin r)
    {u : E2 → ℝ} {g : E2 → E2} (hu : IsInH01 Ω u g) :
    Integrable (fun z => (h z) ^ 3 * sqNorm2 (g z)) (volume.restrict Ω) := by
  refine (aux_dot_int hh hu hu).congr (Filter.Eventually.of_forall fun z => ?_)
  show (h z) ^ 3 * dot2 (g z) (g z) = (h z) ^ 3 * sqNorm2 (g z)
  rw [aux_sq_eq_dot]

private lemma aux_plain_sq_int {Ω : Set E2} {u : E2 → ℝ} {g : E2 → E2} (hu : IsInH01 Ω u g) :
    Integrable (fun z => sqNorm2 (g z)) (volume.restrict Ω) :=
  hu.2.1.integrable_sq.add hu.2.2.1.integrable_sq

private lemma aux_energy_nonneg {Ω : Set E2} {h : E2 → ℝ} {hMin r : ℝ}
    (hh : FilmBounds Ω h hMin r) (g : E2 → E2) :
    0 ≤ ∫ z in Ω, (h z) ^ 3 * sqNorm2 (g z) := by
  refine integral_nonneg_of_ae (hh.ae_bounds.mono fun z hz => ?_)
  show (0 : ℝ) ≤ (h z) ^ 3 * sqNorm2 (g z)
  exact mul_nonneg (pow_nonneg (hh.hMin_pos.le.trans hz.1) 3) (aux_sq_nonneg _)

/-- `h³`-weighted Cauchy–Schwarz. -/
private lemma aux_cs {Ω : Set E2} {h : E2 → ℝ} {hMin r : ℝ} (hh : FilmBounds Ω h hMin r)
    {u v : E2 → ℝ} {g k : E2 → E2} (hu : IsInH01 Ω u g) (hv : IsInH01 Ω v k) :
    (∫ z in Ω, (h z) ^ 3 * dot2 (g z) (k z)) ^ 2 ≤
      (∫ z in Ω, (h z) ^ 3 * sqNorm2 (g z)) * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (k z)) := by
  have key : ∀ t : ℝ, 0 ≤ (∫ z in Ω, (h z) ^ 3 * sqNorm2 (g z)) * (t * t) +
      (2 * ∫ z in Ω, (h z) ^ 3 * dot2 (g z) (k z)) * t +
      ∫ z in Ω, (h z) ^ 3 * sqNorm2 (k z) := by
    intro t
    have h0 := aux_energy_nonneg hh (fun z => t • g z + k z)
    have h1 : ∫ z in Ω, (h z) ^ 3 * sqNorm2 (t • g z + k z) =
        ∫ z in Ω, ((t * t) * ((h z) ^ 3 * sqNorm2 (g z)) +
          (2 * t) * ((h z) ^ 3 * dot2 (g z) (k z)) + 1 * ((h z) ^ 3 * sqNorm2 (k z))) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [sqNorm2, dot2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    have h2 := aux_lin3 (aux_sq_int hh hu) (aux_dot_int hh hu hv) (aux_sq_int hh hv)
      (t * t) (2 * t) 1
    have h3 : 0 ≤ ∫ z in Ω, (h z) ^ 3 * sqNorm2 (t • g z + k z) := h0
    rw [h1, h2] at h3
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith [hd]

private lemma aux_torsion_eq {Ω : Set E2} {h : E2 → ℝ} {ψ_h : E2 → ℝ} {gψ_h : E2 → E2}
    (hSQ : IsSqueezeTorsion Ω h ψ_h gψ_h) :
    ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gψ_h z) = weightedTorsion Ω ψ_h := by
  have h1 := hSQ.weak_eq _ _ hSQ.h01
  have h2 : ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gψ_h z) =
      ∫ z in Ω, (h z) ^ 3 * dot2 (gψ_h z) (gψ_h z) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show (h z) ^ 3 * sqNorm2 (gψ_h z) = (h z) ^ 3 * dot2 (gψ_h z) (gψ_h z)
    rw [aux_sq_eq_dot]
  exact h2.trans h1

private lemma aux_torsion_nonneg {Ω : Set E2} {h : E2 → ℝ} {hMin r : ℝ}
    (hh : FilmBounds Ω h hMin r) {ψ_h : E2 → ℝ} {gψ_h : E2 → E2}
    (hSQ : IsSqueezeTorsion Ω h ψ_h gψ_h) : 0 ≤ weightedTorsion Ω ψ_h := by
  rw [← aux_torsion_eq hSQ]
  exact aux_energy_nonneg hh gψ_h

private lemma aux_energy_eq {Ω : Set E2} {η0 : ℝ} (hη : 0 < η0) (h : E2 → ℝ) (g : E2 → E2) :
    ∫ z in Ω, (h z) ^ 3 * sqNorm2 (g z) = 12 * η0 * poiseuilleEnergy Ω η0 h g := by
  have h12 : 12 * η0 ≠ 0 := by positivity
  unfold poiseuilleEnergy
  generalize ∫ z in Ω, (h z) ^ 3 * sqNorm2 (g z) = X
  calc X = (12 * η0 * (1 / (12 * η0))) * X := by rw [mul_one_div_cancel h12, one_mul]
    _ = 12 * η0 * (1 / (12 * η0) * X) := by ring

private lemma aux_poiseuille_nonneg {Ω : Set E2} {h : E2 → ℝ} {hMin r η0 : ℝ}
    (hη : 0 < η0) (hh : FilmBounds Ω h hMin r) (g : E2 → E2) :
    0 ≤ poiseuilleEnergy Ω η0 h g := by
  unfold poiseuilleEnergy
  exact mul_nonneg (by positivity) (aux_energy_nonneg hh g)

/-- Cauchy–Schwarz against the torsion function: `(∫ φ)² ≤ T_h ∫ h³ |∇φ|²`. -/
private lemma aux_load_sq {Ω : Set E2} {h : E2 → ℝ} {hMin r : ℝ}
    (hh : FilmBounds Ω h hMin r) {ψ_h : E2 → ℝ} {gψ_h : E2 → E2}
    (hSQ : IsSqueezeTorsion Ω h ψ_h gψ_h) {φ : E2 → ℝ} {gφ : E2 → E2} (hφ : IsInH01 Ω φ gφ) :
    (∫ z in Ω, φ z) ^ 2 ≤
      weightedTorsion Ω ψ_h * ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gφ z) := by
  have h1 := aux_cs hh hSQ.h01 hφ
  rw [hSQ.weak_eq _ _ hφ, aux_torsion_eq hSQ] at h1
  exact h1

private lemma aux_q_facts
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r)
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω L.η0 h U p_inc gp_inc)
    (hChain : HasSobolevChainRule Ω)
    (hStamp : HasStampacchiaLevelSet Ω) :
    IsInH01 Ω (fun z => kirchhoffQ L (p z)) (kirchhoffGrad L p gp) ∧
    (∫ z in Ω, (h z) ^ 3 * sqNorm2 (kirchhoffGrad L p gp z - (1 / 2 : ℝ) • gp_inc z)) ≤
      (1 / 4) * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_inc z)) := by
  rcases hSol with ⟨θ, hEA⟩ | hVI
  · obtain ⟨a, _, c⟩ := thm1_1_EA_hilbert_sphere hΩ hh hEA hLIN hChain hStamp
    exact ⟨a, le_of_eq c⟩
  · obtain ⟨a, _, c, _⟩ := thm1_1_VI_hilbert_ball hΩ hh hVI hLIN hChain
    exact ⟨a, c⟩

/-- Squared form of the load enclosure (Step 2.2). -/
private lemma aux_enclosure_sq
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r)
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω L.η0 h U p_inc gp_inc)
    {ψ_h : E2 → ℝ} {gψ_h : E2 → E2}
    (hSQ : IsSqueezeTorsion Ω h ψ_h gψ_h)
    (hChain : HasSobolevChainRule Ω)
    (hStamp : HasStampacchiaLevelSet Ω) :
    (load2D Ω (fun z => kirchhoffQ L (p z)) - (1 / 2) * load2D Ω p_inc) ^ 2 ≤
      3 * L.η0 * weightedTorsion Ω ψ_h * poiseuilleEnergy Ω L.η0 h gp_inc := by
  have := aux_finite hΩ
  obtain ⟨hq, hball⟩ := aux_q_facts hΩ hh hSol hLIN hChain hStamp
  have hd := hq.sub (hLIN.h01.smul (1 / 2))
  have h1 := aux_load_sq hh hSQ hd
  have iq : Integrable (fun z => kirchhoffQ L (p z)) (volume.restrict Ω) :=
    hq.1.integrable one_le_two
  have ip : Integrable p_inc (volume.restrict Ω) := hLIN.h01.1.integrable one_le_two
  have ip2 : Integrable (fun z => (1 / 2 : ℝ) * p_inc z) (volume.restrict Ω) := ip.const_mul _
  have h2 : ∫ z in Ω, (kirchhoffQ L (p z) - (1 / 2 : ℝ) * p_inc z) =
      load2D Ω (fun z => kirchhoffQ L (p z)) - (1 / 2) * load2D Ω p_inc := by
    have e1 : ∫ z in Ω, (kirchhoffQ L (p z) - (1 / 2 : ℝ) * p_inc z) =
        (∫ z in Ω, kirchhoffQ L (p z)) - ∫ z in Ω, (1 / 2 : ℝ) * p_inc z := integral_sub iq ip2
    rw [e1, integral_const_mul]
    rfl
  have h3 : (load2D Ω (fun z => kirchhoffQ L (p z)) - (1 / 2) * load2D Ω p_inc) ^ 2 ≤
      weightedTorsion Ω ψ_h * ∫ z in Ω, (h z) ^ 3 *
        sqNorm2 (kirchhoffGrad L p gp z - (1 / 2 : ℝ) • gp_inc z) := by
    rw [← h2]
    exact h1
  have hE := aux_energy_eq (Ω := Ω) hLIN.η0_pos h gp_inc
  rw [hE] at hball
  have h4 := mul_le_mul_of_nonneg_left hball (aux_torsion_nonneg hh hSQ)
  linarith

/-! ### Private helpers: reflection `(x, y) ↦ (x0 - x, y)` -/

private lemma aux_refl_mp {Ω : Set E2} (hΩ : PlanarPad Ω) {x0 : ℝ}
    (hsym : ∀ z : E2, z ∈ Ω ↔ (x0 - z.1, z.2) ∈ Ω) :
    MeasurePreserving (fun z : E2 => ((x0 - z.1, z.2) : E2))
      (volume.restrict Ω) (volume.restrict Ω) := by
  have h1 : MeasurePreserving (fun x : ℝ => x0 - x) volume volume :=
    Measure.measurePreserving_sub_left volume x0
  have h2 : MeasurePreserving (fun z : E2 => ((x0 - z.1, z.2) : E2)) volume volume :=
    h1.prod (MeasurePreserving.id volume)
  have h3 := h2.restrict_preimage hΩ.isOpen.measurableSet
  have h4 : (fun z : E2 => ((x0 - z.1, z.2) : E2)) ⁻¹' Ω = Ω := by
    ext z
    exact (hsym z).symm
  rw [h4] at h3
  exact h3

private lemma aux_refl_invol (x0 : ℝ) :
    Function.Involutive (fun z : E2 => ((x0 - z.1, z.2) : E2)) := by
  intro z
  refine Prod.ext ?_ rfl
  show x0 - (x0 - z.1) = z.1
  ring

private lemma aux_refl_integral {Ω : Set E2} (hΩ : PlanarPad Ω) {x0 : ℝ}
    (hsym : ∀ z : E2, z ∈ Ω ↔ (x0 - z.1, z.2) ∈ Ω) (F : E2 → ℝ) :
    ∫ z in Ω, F (x0 - z.1, z.2) = ∫ z in Ω, F z := by
  have hmeas : Measurable (fun z : E2 => ((x0 - z.1, z.2) : E2)) := by fun_prop
  have hemb : MeasurableEmbedding (fun z : E2 => ((x0 - z.1, z.2) : E2)) :=
    (MeasurableEquiv.ofInvolutive _ (aux_refl_invol x0) hmeas).measurableEmbedding
  exact (aux_refl_mp hΩ hsym).integral_comp hemb F

private lemma aux_refl_testFun {Ω : Set E2} {x0 : ℝ}
    (hsym : ∀ z : E2, z ∈ Ω ↔ (x0 - z.1, z.2) ∈ Ω) {ψ : E2 → ℝ} (hψ : IsTestFun Ω ψ) :
    IsTestFun Ω (fun z => ψ (x0 - z.1, z.2)) := by
  obtain ⟨k1, k2, k3⟩ := hψ
  have hR : ContDiff ℝ ∞ (fun z : E2 => ((x0 - z.1, z.2) : E2)) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hc : Continuous (fun z : E2 => ((x0 - z.1, z.2) : E2)) := hR.continuous
  let e : E2 ≃ₜ E2 :=
    { toFun := fun z => (x0 - z.1, z.2)
      invFun := fun z => (x0 - z.1, z.2)
      left_inv := aux_refl_invol x0
      right_inv := aux_refl_invol x0
      continuous_toFun := hc
      continuous_invFun := hc }
  refine ⟨k1.comp hR, k2.comp_homeomorph e, fun z hz => ?_⟩
  have hsub : tsupport (fun z : E2 => ψ (x0 - z.1, z.2)) ⊆
      (fun z : E2 => ((x0 - z.1, z.2) : E2)) ⁻¹' (tsupport ψ) := by
    refine closure_minimal (fun w hw => ?_) ((isClosed_tsupport ψ).preimage hc)
    have hw' : ((x0 - w.1, w.2) : E2) ∈ Function.support ψ := hw
    exact subset_tsupport ψ hw'
  exact (hsym z).2 (k3 (hsub hz))

private lemma aux_refl_H01 {Ω : Set E2} (hΩ : PlanarPad Ω) {x0 : ℝ}
    (hsym : ∀ z : E2, z ∈ Ω ↔ (x0 - z.1, z.2) ∈ Ω)
    {u : E2 → ℝ} {g : E2 → E2} (hu : IsInH01 Ω u g) :
    IsInH01 Ω (fun z => u (x0 - z.1, z.2))
      (fun z => (-(g (x0 - z.1, z.2)).1, (g (x0 - z.1, z.2)).2)) := by
  have mp := aux_refl_mp hΩ hsym
  obtain ⟨h1, h2, h3, ψ, hψ, c1, c2⟩ := hu
  refine ⟨h1.comp_measurePreserving mp, (h2.comp_measurePreserving mp).neg,
    h3.comp_measurePreserving mp, fun n z => ψ n (x0 - z.1, z.2),
    fun n => aux_refl_testFun hsym (hψ n), ?_, ?_⟩
  · refine c1.congr fun n => ?_
    exact (aux_refl_integral hΩ hsym (fun z => (ψ n z - u z) ^ 2)).symm
  · refine c2.congr fun n => ?_
    refine (aux_refl_integral hΩ hsym
      (fun z => sqNorm2 (grad2 (ψ n) z - g z))).symm.trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have hd : deriv (fun x => ψ n (x0 - x, z.2)) z.1 =
        -deriv (fun x => ψ n (x, z.2)) (x0 - z.1) :=
      deriv_comp_const_sub (fun x => ψ n (x, z.2)) x0 z.1
    have hg : grad2 (fun w : E2 => ψ n (x0 - w.1, w.2)) z =
        (-(grad2 (ψ n) (x0 - z.1, z.2)).1, (grad2 (ψ n) (x0 - z.1, z.2)).2) :=
      Prod.ext hd rfl
    show sqNorm2 (grad2 (ψ n) (x0 - z.1, z.2) - g (x0 - z.1, z.2)) =
      sqNorm2 (grad2 (fun w : E2 => ψ n (x0 - w.1, w.2)) z -
        (-(g (x0 - z.1, z.2)).1, (g (x0 - z.1, z.2)).2))
    rw [hg]
    simp only [sqNorm2, Prod.fst_sub, Prod.snd_sub]
    ring
/-- On an `x`-symmetric pad with `x`-symmetric film, `W_inc = 0`. -/
private lemma aux_winc_zero
    {Ω : Set E2} (hΩ : PlanarPad Ω) {h : E2 → ℝ} {η0 U : ℝ}
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω η0 h U p_inc gp_inc)
    {ψ_h : E2 → ℝ} {gψ_h : E2 → E2}
    (hSQ : IsSqueezeTorsion Ω h ψ_h gψ_h) {x0 : ℝ}
    (hsym : ∀ z : E2, z ∈ Ω ↔ (x0 - z.1, z.2) ∈ Ω)
    (hhs : ∀ z ∈ Ω, h (x0 - z.1, z.2) = h z) :
    load2D Ω p_inc = 0 := by
  have hψ' := aux_refl_H01 hΩ hsym hSQ.h01
  have hp' := aux_refl_H01 hΩ hsym hLIN.h01
  have a := hSQ.weak_eq _ _ hp'
  have b := aux_refl_integral hΩ hsym (fun z => (h z) ^ 3 * dot2 (gψ_h z)
    (-(gp_inc (x0 - z.1, z.2)).1, (gp_inc (x0 - z.1, z.2)).2))
  have c := aux_refl_integral hΩ hsym p_inc
  have d : ∫ z in Ω, (h z) ^ 3 * dot2 (gp_inc z)
        (-(gψ_h (x0 - z.1, z.2)).1, (gψ_h (x0 - z.1, z.2)).2) =
      ∫ z in Ω, (h (x0 - z.1, z.2)) ^ 3 * dot2 (gψ_h (x0 - z.1, z.2))
        (-(gp_inc (x0 - (x0 - z.1), z.2)).1, (gp_inc (x0 - (x0 - z.1), z.2)).2) := by
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun z hz => ?_
    show (h z) ^ 3 * dot2 (gp_inc z)
        (-(gψ_h (x0 - z.1, z.2)).1, (gψ_h (x0 - z.1, z.2)).2) =
      (h (x0 - z.1, z.2)) ^ 3 * dot2 (gψ_h (x0 - z.1, z.2))
        (-(gp_inc (x0 - (x0 - z.1), z.2)).1, (gp_inc (x0 - (x0 - z.1), z.2)).2)
    have hz2 : ((x0 - (x0 - z.1), z.2) : E2) = z := aux_refl_invol x0 z
    rw [hhs z hz, hz2]
    simp only [dot2]
    ring
  have hW1 : ∫ z in Ω, (h z) ^ 3 * dot2 (gp_inc z)
      (-(gψ_h (x0 - z.1, z.2)).1, (gψ_h (x0 - z.1, z.2)).2) = ∫ z in Ω, p_inc z :=
    ((d.trans b).trans a).trans c
  have e2 : ∫ z in Ω, (h z) ^ 3 * dot2 (gp_inc z)
      (-(gψ_h (x0 - z.1, z.2)).1, (gψ_h (x0 - z.1, z.2)).2) =
      6 * η0 * U * ∫ z in Ω, h z * (-(gψ_h (x0 - z.1, z.2)).1) := hLIN.weak_eq _ _ hψ'
  have e3 : ∫ z in Ω, h z * (-(gψ_h (x0 - z.1, z.2)).1) = -∫ z in Ω, h z * (gψ_h z).1 := by
    have s1 : ∫ z in Ω, h z * (-(gψ_h (x0 - z.1, z.2)).1) =
        ∫ z in Ω, -(h (x0 - z.1, z.2) * (gψ_h (x0 - z.1, z.2)).1) := by
      refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun z hz => ?_
      show h z * (-(gψ_h (x0 - z.1, z.2)).1) =
        -(h (x0 - z.1, z.2) * (gψ_h (x0 - z.1, z.2)).1)
      rw [hhs z hz]
      ring
    have s2 := aux_refl_integral hΩ hsym (fun z => -(h z * (gψ_h z).1))
    exact (s1.trans s2).trans (integral_neg _)
  have e4 := hLIN.weak_eq _ _ hSQ.h01
  have e5 := hSQ.weak_eq _ _ hLIN.h01
  have e6 : ∫ z in Ω, (h z) ^ 3 * dot2 (gψ_h z) (gp_inc z) =
      ∫ z in Ω, (h z) ^ 3 * dot2 (gp_inc z) (gψ_h z) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show (h z) ^ 3 * dot2 (gψ_h z) (gp_inc z) = (h z) ^ 3 * dot2 (gp_inc z) (gψ_h z)
    rw [aux_dot_comm]
  have f1 : ∫ z in Ω, p_inc z = 6 * η0 * U * ∫ z in Ω, h z * (gψ_h z).1 :=
    e5.symm.trans (e6.trans e4)
  have f2 : ∫ z in Ω, p_inc z = 6 * η0 * U * (-∫ z in Ω, h z * (gψ_h z).1) := by
    rw [← e3]
    exact hW1.symm.trans e2
  show ∫ z in Ω, p_inc z = 0
  rw [mul_neg] at f2
  linarith

/-! ### Private helpers: torsional rigidity, `Ψ`, and powers -/

private lemma aux_tr_nonneg (Ω : Set E2) : 0 ≤ torsionalRigidity Ω := by
  unfold torsionalRigidity
  refine Real.sSup_nonneg ?_
  rintro t ⟨φ, gφ, _, hpos, rfl⟩
  exact div_nonneg (sq_nonneg _) hpos.le

private lemma aux_tr_mem_le {Ω : Set E2} (hPolya : HasPolyaSaintVenant Ω) {t : ℝ}
    (ht : ∃ φ gφ, IsInH01 Ω φ gφ ∧ 0 < (∫ z in Ω, sqNorm2 (gφ z)) ∧
      t = (∫ z in Ω, φ z) ^ 2 / (∫ z in Ω, sqNorm2 (gφ z))) :
    t ≤ (area2 Ω) ^ 2 / (8 * Real.pi) := by
  obtain ⟨φ, gφ, hφ, hpos, rfl⟩ := ht
  rw [div_le_iff₀ hpos]
  exact hPolya φ gφ hφ

private lemma aux_tr_le {Ω : Set E2} (hPolya : HasPolyaSaintVenant Ω) :
    torsionalRigidity Ω ≤ (area2 Ω) ^ 2 / (8 * Real.pi) := by
  unfold torsionalRigidity
  exact Real.sSup_le (fun t ht => aux_tr_mem_le hPolya ht) (by positivity)

private lemma aux_le_tr {Ω : Set E2} (hPolya : HasPolyaSaintVenant Ω)
    {φ : E2 → ℝ} {gφ : E2 → E2} (hφ : IsInH01 Ω φ gφ)
    (hpos : 0 < ∫ z in Ω, sqNorm2 (gφ z)) :
    (∫ z in Ω, φ z) ^ 2 ≤ torsionalRigidity Ω * ∫ z in Ω, sqNorm2 (gφ z) := by
  rw [← div_le_iff₀ hpos]
  unfold torsionalRigidity
  exact le_csSup ⟨(area2 Ω) ^ 2 / (8 * Real.pi), fun t ht => aux_tr_mem_le hPolya ht⟩
    ⟨φ, gφ, hφ, hpos, rfl⟩

/-- `h_min³ T_h ≤ T(Ω)`. -/
private lemma aux_torsion_le {Ω : Set E2} {h : E2 → ℝ} {hMin r : ℝ}
    (hh : FilmBounds Ω h hMin r) {ψ_h : E2 → ℝ} {gψ_h : E2 → E2}
    (hSQ : IsSqueezeTorsion Ω h ψ_h gψ_h) (hPolya : HasPolyaSaintVenant Ω) :
    hMin ^ 3 * weightedTorsion Ω ψ_h ≤ torsionalRigidity Ω := by
  have hm := hh.hMin_pos
  have hI0 : 0 ≤ ∫ z in Ω, sqNorm2 (gψ_h z) := integral_nonneg fun z => aux_sq_nonneg _
  have hTR := aux_tr_nonneg Ω
  have hIJ : hMin ^ 3 * (∫ z in Ω, sqNorm2 (gψ_h z)) ≤ weightedTorsion Ω ψ_h := by
    rw [← aux_torsion_eq hSQ, ← integral_const_mul]
    refine integral_mono_ae ((aux_plain_sq_int hSQ.h01).const_mul _) (aux_sq_int hh hSQ.h01) ?_
    refine hh.ae_bounds.mono fun z hz => ?_
    show hMin ^ 3 * sqNorm2 (gψ_h z) ≤ (h z) ^ 3 * sqNorm2 (gψ_h z)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hz.1 3) (aux_sq_nonneg _)
  rcases hI0.eq_or_lt with h0 | hpos
  · have h1 := hPolya ψ_h gψ_h hSQ.h01
    rw [← h0, mul_zero] at h1
    have h2 : weightedTorsion Ω ψ_h = 0 := by
      have h3 : (weightedTorsion Ω ψ_h) ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
    rw [h2, mul_zero]
    exact hTR
  · have h1 : (weightedTorsion Ω ψ_h) ^ 2 ≤
        torsionalRigidity Ω * ∫ z in Ω, sqNorm2 (gψ_h z) := aux_le_tr hPolya hSQ.h01 hpos
    have hT : 0 < weightedTorsion Ω ψ_h :=
      lt_of_lt_of_le (mul_pos (pow_pos hm 3) hpos) hIJ
    have h2 := mul_le_mul_of_nonneg_left hIJ hTR
    have h3 := mul_le_mul_of_nonneg_left h1 (pow_pos hm 3).le
    have h4 : (hMin ^ 3 * weightedTorsion Ω ψ_h) * weightedTorsion Ω ψ_h ≤
        torsionalRigidity Ω * weightedTorsion Ω ψ_h := by
      calc (hMin ^ 3 * weightedTorsion Ω ψ_h) * weightedTorsion Ω ψ_h
          = hMin ^ 3 * (weightedTorsion Ω ψ_h) ^ 2 := by ring
        _ ≤ hMin ^ 3 * (torsionalRigidity Ω * ∫ z in Ω, sqNorm2 (gψ_h z)) := h3
        _ = torsionalRigidity Ω * (hMin ^ 3 * ∫ z in Ω, sqNorm2 (gψ_h z)) := by ring
        _ ≤ torsionalRigidity Ω * weightedTorsion Ω ψ_h := h2
    exact le_of_mul_le_mul_right h4 hT

private lemma aux_psi_nonneg (r : ℝ) : 0 ≤ psiBound r := by
  unfold psiBound
  split_ifs
  · positivity
  · norm_num

private lemma aux_psi_le {r : ℝ} (hr : 1 ≤ r) : 3 * psiBound r ≤ 1 := by
  unfold psiBound
  split_ifs with h4
  · have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
    have h1 : r ^ ((3 : ℝ) / 2) = r * Real.sqrt r := by
      have e : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
      rw [e, Real.rpow_add hr0, Real.rpow_one, Real.sqrt_eq_rpow]
    have ht0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
    have e1 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
    have hp : 0 ≤ (Real.sqrt r - 2) ^ 2 * (Real.sqrt r + 1) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have hp2 : (Real.sqrt r - 2) ^ 2 * (Real.sqrt r + 1) =
        (Real.sqrt r * Real.sqrt r) * Real.sqrt r - 3 * (Real.sqrt r * Real.sqrt r) + 4 := by
      ring
    rw [hp2, e1] at hp
    have hD : 0 < r * Real.sqrt r + 1 := by positivity
    rw [h1]
    have hx0 : 0 ≤ (r - 1) / (r * Real.sqrt r + 1) := div_nonneg (by linarith) hD.le
    have hx1 : (r - 1) / (r * Real.sqrt r + 1) ≤ 1 / 3 := by
      rw [div_le_iff₀ hD]
      linarith
    have hx2 := pow_le_pow_left₀ hx0 hx1 2
    linarith
  · norm_num

private lemma aux_pow_sq {a : ℝ} (ha : 0 ≤ a) : (a ^ ((3 : ℝ) / 2)) ^ 2 = a ^ 3 := by
  calc (a ^ ((3 : ℝ) / 2)) ^ 2 = a ^ ((3 : ℝ) / 2) * a ^ ((3 : ℝ) / 2) := sq _
    _ = a ^ ((3 : ℝ) / 2 + (3 : ℝ) / 2) :=
        (Real.rpow_add_of_nonneg ha (by norm_num) (by norm_num)).symm
    _ = a ^ ((3 : ℕ) : ℝ) := by
        congr 1
        norm_num
    _ = a ^ 3 := Real.rpow_natCast a 3

private lemma aux_const_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1 : ℝ) / 4)) ^ 2 = 1 / Real.sqrt x := by
  calc (x ^ (-(1 : ℝ) / 4)) ^ 2 = x ^ (-(1 : ℝ) / 4) * x ^ (-(1 : ℝ) / 4) := sq _
    _ = x ^ (-(1 : ℝ) / 4 + -(1 : ℝ) / 4) := (Real.rpow_add hx _ _).symm
    _ = x ^ (-(1 / (2 : ℝ))) := by
        congr 1
        norm_num
    _ = (x ^ (1 / (2 : ℝ)))⁻¹ := Real.rpow_neg hx.le _
    _ = 1 / Real.sqrt x := by
        rw [Real.sqrt_eq_rpow]
        exact (one_div _).symm

private lemma aux_two_pi_pos : 0 < 2 * Real.pi := by positivity

/-- Converts a load ceiling into a ceiling on the minimum film thickness. -/
private lemma aux_hmin_bound {m W M : ℝ} (hW : 0 < W) (hM : 0 ≤ M)
    (H : m ^ 2 * W ≤ (1 / Real.sqrt (2 * Real.pi)) * M) :
    m ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 4) * Real.sqrt (M / W) := by
  have hb : 0 ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 4) * Real.sqrt (M / W) :=
    mul_nonneg (Real.rpow_nonneg aux_two_pi_pos.le _) (Real.sqrt_nonneg _)
  refine (le_abs_self m).trans (abs_le_of_sq_le_sq ?_ hb)
  rw [mul_pow, aux_const_sq aux_two_pi_pos, Real.sq_sqrt (div_nonneg hM hW.le),
    ← mul_div_assoc, le_div_iff₀ hW]
  exact H

/-! ### Private helpers: positive-pressure part -/

private lemma aux_kirchhoff_pos (L : ConstitutiveLaw) {s : ℝ} (hs : L.p_c ≤ s) :
    0 < kirchhoffQ L s ↔ L.p_a < s := by
  have hpos : ∀ t, L.p_c ≤ t → 0 < L.η0 / L.η t := fun t ht =>
    div_pos L.η0_pos (L.m_η_pos.trans_le (L.η_ge t ht))
  constructor
  · intro hq
    by_contra hcon
    have hle : s ≤ L.p_a := not_lt.1 hcon
    have h1 : 0 ≤ ∫ t in s..L.p_a, L.η0 / L.η t :=
      intervalIntegral.integral_nonneg hle fun u hu => (hpos u (hs.trans hu.1)).le
    have h2 : kirchhoffQ L s = -∫ t in s..L.p_a, L.η0 / L.η t :=
      intervalIntegral.integral_symm s L.p_a
    linarith
  · intro hlt
    have hsub : Set.Icc L.p_a s ⊆ Set.Ici L.p_c := fun t ht => L.pc_le_pa.trans ht.1
    have hcont : ContinuousOn (fun t => L.η0 / L.η t) (Set.Icc L.p_a s) :=
      continuousOn_const.div (L.η_cont.mono hsub) fun t ht =>
        (L.m_η_pos.trans_le (L.η_ge t (hsub ht))).ne'
    have hint : IntervalIntegrable (fun t => L.η0 / L.η t) volume L.p_a s :=
      hcont.intervalIntegrable_of_Icc hlt.le
    exact intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun t ht => hpos t (L.pc_le_pa.trans ht.1.le)) hlt

/-- Energy bound on `Ω_+` from the shifted energy identity with shift `(4/3) m`; it uses
`h³ - 9 m (h - 4m/3)² = (h - m) (h - 4m)² ≥ 0`. -/
private lemma aux_epos_bound {Ω S : Set E2} (hΩ : PlanarPad Ω) (hS : S ⊆ Ω)
    {h : E2 → ℝ} {hMin r : ℝ} (hh : FilmBounds Ω h hMin r)
    {u : E2 → ℝ} {G : E2 → E2} (hu : IsInH01 Ω u G) {κ m : ℝ} (hm : 0 < m)
    (hb : ∀ᵐ z ∂(volume.restrict S), m ≤ h z)
    (hid : (∫ z in S, (h z) ^ 3 * sqNorm2 (G z)) =
      6 * (κ * m) * (∫ z in S, (h z - 4 / 3 * m) * (G z).1)) :
    m * (∫ z in S, (h z) ^ 3 * sqNorm2 (G z)) ≤ 4 * (κ * m) ^ 2 * area2 S := by
  have := aux_finite hΩ
  have hfin : IsFiniteMeasure (volume.restrict S) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono hS) hΩ.measure_lt_top⟩
  have iE : Integrable (fun z => (h z) ^ 3 * sqNorm2 (G z)) (volume.restrict S) :=
    IntegrableOn.mono_set (aux_sq_int hh hu) hS
  have iLΩ : Integrable (fun z => (h z - 4 / 3 * m) * (G z).1) (volume.restrict Ω) := by
    have iG : Integrable (fun z => (G z).1) (volume.restrict Ω) := hu.2.1.integrable one_le_two
    refine iG.bdd_mul (c := r * hMin + 4 / 3 * m)
      (hh.aestronglyMeasurable.sub aestronglyMeasurable_const) ?_
    filter_upwards [hh.ae_bounds] with z hz
    have h0 : 0 ≤ h z := hh.hMin_pos.le.trans hz.1
    show ‖h z - 4 / 3 * m‖ ≤ r * hMin + 4 / 3 * m
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [hz.2]
    · linarith [hz.2]
  have iL : Integrable (fun z => (h z - 4 / 3 * m) * (G z).1) (volume.restrict S) :=
    IntegrableOn.mono_set iLΩ hS
  have i1 : Integrable (fun _ : E2 => (1 : ℝ)) (volume.restrict S) := integrable_const 1
  have hone : ∫ _ in S, (1 : ℝ) = area2 S := by simp [area2]
  have hlin := aux_lin3 iE iE i1 (1 / 2) 0 (2 * κ ^ 2 * m)
  have hR : Integrable (fun z => (1 / 2 : ℝ) * ((h z) ^ 3 * sqNorm2 (G z)) +
      0 * ((h z) ^ 3 * sqNorm2 (G z)) + (2 * κ ^ 2 * m) * (1 : ℝ)) (volume.restrict S) :=
    ((iE.const_mul _).add (iE.const_mul _)).add (i1.const_mul _)
  have hmono : ∫ z in S, 6 * (κ * m) * ((h z - 4 / 3 * m) * (G z).1) ≤
      ∫ z in S, ((1 / 2 : ℝ) * ((h z) ^ 3 * sqNorm2 (G z)) +
        0 * ((h z) ^ 3 * sqNorm2 (G z)) + (2 * κ ^ 2 * m) * (1 : ℝ)) := by
    refine integral_mono_ae (iL.const_mul _) hR (hb.mono fun z hz => ?_)
    show 6 * (κ * m) * ((h z - 4 / 3 * m) * (G z).1) ≤
      (1 / 2 : ℝ) * ((h z) ^ 3 * sqNorm2 (G z)) +
        0 * ((h z) ^ 3 * sqNorm2 (G z)) + (2 * κ ^ 2 * m) * (1 : ℝ)
    unfold sqNorm2
    generalize h z = H at hz ⊢
    generalize (G z).1 = x
    generalize (G z).2 = y
    have hH : 0 < H := lt_of_lt_of_le hm hz
    have k1 : 9 * m * (H - 4 / 3 * m) ^ 2 ≤ H ^ 3 := by
      have k0 : 0 ≤ (H - m) * (H - 4 * m) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have k00 : H ^ 3 - 9 * m * (H - 4 / 3 * m) ^ 2 = (H - m) * (H - 4 * m) ^ 2 := by ring
      linarith
    have k2 := mul_le_mul_of_nonneg_right k1 (sq_nonneg x)
    have k3 : 0 ≤ H ^ 3 * y ^ 2 := by positivity
    have k4 : 0 ≤ m / 2 * (3 * ((H - 4 / 3 * m) * x) - 2 * κ) ^ 2 := by positivity
    have k5 : (1 / 2 : ℝ) * (H ^ 3 * (x ^ 2 + y ^ 2)) + 0 * (H ^ 3 * (x ^ 2 + y ^ 2)) +
        (2 * κ ^ 2 * m) * (1 : ℝ) - 6 * (κ * m) * ((H - 4 / 3 * m) * x) =
        1 / 2 * (H ^ 3 * x ^ 2 - 9 * m * (H - 4 / 3 * m) ^ 2 * x ^ 2) +
        1 / 2 * (H ^ 3 * y ^ 2) +
        m / 2 * (3 * ((H - 4 / 3 * m) * x) - 2 * κ) ^ 2 := by ring
    linarith
  rw [hlin, integral_const_mul, ← hid, hone] at hmono
  have hE : (∫ z in S, (h z) ^ 3 * sqNorm2 (G z)) ≤ 4 * κ ^ 2 * m * area2 S := by linarith
  calc m * (∫ z in S, (h z) ^ 3 * sqNorm2 (G z)) ≤ m * (4 * κ ^ 2 * m * area2 S) :=
        mul_le_mul_of_nonneg_left hE hm.le
    _ = 4 * (κ * m) ^ 2 * area2 S := by ring

private lemma aux_positive_gen
    {Ω S S' : Set E2} (hΩ : PlanarPad Ω) (hSΩ : S ⊆ Ω)
    {h : E2 → ℝ} {hMin r K : ℝ} (hh : FilmBounds Ω h hMin r) (hKU : 0 ≤ K)
    {w : E2 → ℝ} {G : E2 → E2} (hH' : IsInH01 Ω w G) {m : ℝ} (hm : 0 < m)
    (hb : ∀ᵐ z ∂(volume.restrict S), m ≤ h z)
    (hid' : (∫ z in S, (h z) ^ 3 * sqNorm2 (G z)) =
      6 * K * (∫ z in S, (h z - 4 / 3 * m) * (G z).1))
    (e1 : ∫ z in S, w z = ∫ z in S', w z)
    (e2 : ∫ z in S, sqNorm2 (G z) = ∫ z in S', sqNorm2 (G z))
    (e3 : area2 S = area2 S')
    (hR' : (∫ z in S', w z) ^ 2 ≤
      ((area2 S') ^ 2 / (8 * Real.pi)) * (∫ z in S', sqNorm2 (G z))) :
    m ^ 2 * (∫ z in S, w z) ≤
      (1 / Real.sqrt (2 * Real.pi)) * (K * (area2 S) ^ ((3 : ℝ) / 2)) := by
  have hR : (∫ z in S, w z) ^ 2 ≤
      ((area2 S) ^ 2 / (8 * Real.pi)) * (∫ z in S, sqNorm2 (G z)) := by
    rw [e1, e2, e3]
    exact hR'
  -- lower the weight on `S`
  have iN : Integrable (fun z => sqNorm2 (G z)) (volume.restrict S) :=
    IntegrableOn.mono_set (aux_plain_sq_int hH') hSΩ
  have iE : Integrable (fun z => (h z) ^ 3 * sqNorm2 (G z)) (volume.restrict S) :=
    IntegrableOn.mono_set (aux_sq_int hh hH') hSΩ
  have hNE : m ^ 3 * (∫ z in S, sqNorm2 (G z)) ≤ ∫ z in S, (h z) ^ 3 * sqNorm2 (G z) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (iN.const_mul _) iE (hb.mono fun z hz => ?_)
    show m ^ 3 * sqNorm2 (G z) ≤ (h z) ^ 3 * sqNorm2 (G z)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hz 3) (aux_sq_nonneg _)
  have hκ : K / m * m = K := div_mul_cancel₀ _ hm.ne'
  have hEb : m * (∫ z in S, (h z) ^ 3 * sqNorm2 (G z)) ≤ 4 * K ^ 2 * area2 S := by
    have h1 := aux_epos_bound (κ := K / m) hΩ hSΩ hh hH' hm hb (by
      rw [hκ]
      exact hid')
    rw [hκ] at h1
    exact h1
  have hA0 : 0 ≤ area2 S := measureReal_nonneg
  have hB := aux_pow_sq hA0
  have hB0 : 0 ≤ (area2 S) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hA0 _
  have hs2 : (1 / Real.sqrt (2 * Real.pi)) ^ 2 = 1 / (2 * Real.pi) := by
    rw [div_pow, one_pow, Real.sq_sqrt aux_two_pi_pos.le]
  have hrhs : 0 ≤ (1 / Real.sqrt (2 * Real.pi)) * (K * (area2 S) ^ ((3 : ℝ) / 2)) :=
    mul_nonneg (by positivity) (mul_nonneg hKU hB0)
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hrhs)
  have hc : 0 ≤ (area2 S) ^ 2 / (8 * Real.pi) := by positivity
  have hNE' : m * (m ^ 3 * (∫ z in S, sqNorm2 (G z))) ≤ 4 * K ^ 2 * area2 S :=
    (mul_le_mul_of_nonneg_left hNE hm.le).trans hEb
  calc (m ^ 2 * (∫ z in S, w z)) ^ 2
      = m ^ 4 * (∫ z in S, w z) ^ 2 := by ring
    _ ≤ m ^ 4 * (((area2 S) ^ 2 / (8 * Real.pi)) * (∫ z in S, sqNorm2 (G z))) :=
        mul_le_mul_of_nonneg_left hR (pow_pos hm 4).le
    _ = ((area2 S) ^ 2 / (8 * Real.pi)) * (m * (m ^ 3 * (∫ z in S, sqNorm2 (G z)))) := by ring
    _ ≤ ((area2 S) ^ 2 / (8 * Real.pi)) * (4 * K ^ 2 * area2 S) :=
        mul_le_mul_of_nonneg_left hNE' hc
    _ = 1 / (2 * Real.pi) * (K ^ 2 * (area2 S) ^ 3) := by ring
    _ = ((1 / Real.sqrt (2 * Real.pi)) * (K * (area2 S) ^ ((3 : ℝ) / 2))) ^ 2 := by
        rw [mul_pow (1 / Real.sqrt (2 * Real.pi)), hs2, mul_pow K, hB]

private lemma aux_positive_core
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r)
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    (hChain : HasSobolevChainRule Ω)
    (hPos : HasStampacchiaPosPart Ω)
    (hRearr : HasPolyaSzegoPosPart Ω) {m : ℝ}
    (hA : 0 < area2 {z ∈ Ω | L.p_a < p z}) (hm : 0 < m)
    (hb : ∀ᵐ z ∂(volume.restrict {z ∈ Ω | L.p_a < p z}), m ≤ h z) :
    m ^ 2 * (∫ z in {z ∈ Ω | L.p_a < p z}, posPart (fun w => kirchhoffQ L (p w)) z) ≤
      (1 / Real.sqrt (2 * Real.pi)) *
        (L.η0 * U * (area2 {z ∈ Ω | L.p_a < p z}) ^ ((3 : ℝ) / 2)) := by
  have hpc : ∀ᵐ z ∂(volume.restrict Ω), L.p_c ≤ p z := by
    rcases hSol with ⟨θ, hEA⟩ | hVI
    · exact hEA.p_ge_pc
    · exact hVI.p_ge_pc
  have hU : 0 ≤ U := by
    rcases hSol with ⟨θ, hEA⟩ | hVI
    · exact hEA.U_nonneg
    · exact hVI.U_nonneg
  obtain ⟨hH, hid⟩ := thm1_1_qplus hΩ hh hSol hChain hPos
  obtain ⟨G, hG⟩ : ∃ G : E2 → E2, G = fun z =>
      if 0 < kirchhoffQ L (p z) then kirchhoffGrad L p gp z else (0, 0) := ⟨_, rfl⟩
  have hH' : IsInH01 Ω (posPart (fun w => kirchhoffQ L (p w))) G := by
    rw [hG]
    exact hH
  have hid' : (∫ z in {z ∈ Ω | L.p_a < p z}, (h z) ^ 3 * sqNorm2 (G z)) =
      6 * L.η0 * U * (∫ z in {z ∈ Ω | L.p_a < p z}, (h z - 4 / 3 * m) * (G z).1) := by
    rw [hG]
    exact hid (fun _ => 4 / 3 * m) (|4 / 3 * m|) measurable_const (fun _ => le_rfl)
  have hSS : ({z ∈ Ω | L.p_a < p z} : Set E2) =ᵐ[volume]
      ({z ∈ Ω | 0 < posPart (fun w => kirchhoffQ L (p w)) z} : Set E2) := by
    have h1 : ∀ᵐ z ∂(volume : Measure E2), z ∈ Ω → L.p_c ≤ p z :=
      (ae_restrict_iff' hΩ.isOpen.measurableSet).1 hpc
    refine Filter.Eventually.set_eq (h1.mono fun z hz => ?_)
    have key : z ∈ Ω → (L.p_a < p z ↔ 0 < posPart (fun w => kirchhoffQ L (p w)) z) := by
      intro hzΩ
      rw [← aux_kirchhoff_pos L (hz hzΩ)]
      show 0 < kirchhoffQ L (p z) ↔ 0 < max (kirchhoffQ L (p z)) 0
      simp
    constructor
    · intro hz1
      exact ⟨hz1.1, (key hz1.1).1 hz1.2⟩
    · intro hz1
      exact ⟨hz1.1, (key hz1.1).2 hz1.2⟩
  have hSΩ : ({z ∈ Ω | L.p_a < p z} : Set E2) ⊆ Ω := fun z hz => hz.1
  have hKU : 0 ≤ L.η0 * U := mul_nonneg L.η0_pos.le hU
  refine aux_positive_gen (S' := {z ∈ Ω | 0 < posPart (fun w => kirchhoffQ L (p w)) z})
    hΩ hSΩ hh hKU hH' hm hb (hid'.trans (by ring))
    (setIntegral_congr_set hSS) (setIntegral_congr_set hSS) (measureReal_congr hSS) ?_
  have hA' : 0 < area2 {z ∈ Ω | 0 < posPart (fun w => kirchhoffQ L (p w)) z} :=
    lt_of_lt_of_eq hA (measureReal_congr hSS)
  exact hRearr _ _ hH' (Filter.Eventually.of_forall fun z => le_max_right _ _) hA'
/-! ### Private helper: linearly inclined pads -/

private lemma aux_linear_pad
    {Ω : Set E2} (_hΩ : PlanarPad Ω) {h : E2 → ℝ} {η0 U V s hMin r : ℝ} (hV : 0 < V)
    (hh : FilmBounds Ω h hMin r)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω η0 h U p_inc gp_inc)
    {ψ_h : E2 → ℝ} {gψ_h : E2 → E2}
    (hSQ : IsSqueezeTorsion Ω h ψ_h gψ_h)
    (hlin : ∀ (φ : E2 → ℝ) (gφ : E2 → E2), IsInH01 Ω φ gφ →
      ∫ z in Ω, h z * (gφ z).1 = s * ∫ z in Ω, φ z) :
    (∀ᵐ z ∂(volume.restrict Ω), gp_inc z = (6 * η0 * U * s) • gψ_h z) ∧
    |load2D Ω p_inc| =
      Real.sqrt ((squeezeLoad Ω η0 V ψ_h / V) * poiseuilleEnergy Ω η0 h gp_inc) := by
  have hd := hLIN.h01.sub (hSQ.h01.smul (6 * η0 * U * s))
  constructor
  · have h1 := hLIN.weak_eq _ _ hd
    rw [hlin _ _ hd] at h1
    have h2 := hSQ.weak_eq _ _ hd
    have h3 := aux_lin3 (aux_dot_int hh hLIN.h01 hd) (aux_dot_int hh hSQ.h01 hd)
      (aux_dot_int hh hSQ.h01 hd) 1 (-(6 * η0 * U * s)) 0
    rw [h1, h2] at h3
    have h4 : ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_inc z -
        ((6 * η0 * U * s) * (gψ_h z).1, (6 * η0 * U * s) * (gψ_h z).2)) = 0 := by
      refine Eq.trans ?_ (h3.trans (by ring))
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [sqNorm2, dot2, Prod.fst_sub, Prod.snd_sub]
      ring
    have hnn : 0 ≤ᵐ[volume.restrict Ω] fun z => (h z) ^ 3 * sqNorm2 (gp_inc z -
        ((6 * η0 * U * s) * (gψ_h z).1, (6 * η0 * U * s) * (gψ_h z).2)) := by
      refine hh.ae_bounds.mono fun z hz => ?_
      show (0 : ℝ) ≤ (h z) ^ 3 * sqNorm2 (gp_inc z -
        ((6 * η0 * U * s) * (gψ_h z).1, (6 * η0 * U * s) * (gψ_h z).2))
      exact mul_nonneg (pow_nonneg (hh.hMin_pos.le.trans hz.1) 3) (aux_sq_nonneg _)
    have h5 := (integral_eq_zero_iff_of_nonneg_ae hnn (aux_sq_int hh hd)).1 h4
    filter_upwards [h5, hh.ae_bounds] with z hz hb
    have hz' : (h z) ^ 3 * sqNorm2 (gp_inc z -
        ((6 * η0 * U * s) * (gψ_h z).1, (6 * η0 * U * s) * (gψ_h z).2)) = 0 := hz
    have hh3 : (h z) ^ 3 ≠ 0 := (pow_pos (lt_of_lt_of_le hh.hMin_pos hb.1) 3).ne'
    have hsq := (mul_eq_zero.1 hz').resolve_left hh3
    simp only [sqNorm2, Prod.fst_sub, Prod.snd_sub] at hsq
    have ha : ((gp_inc z).1 - (6 * η0 * U * s) * (gψ_h z).1) ^ 2 = 0 := by
      linarith [sq_nonneg ((gp_inc z).1 - (6 * η0 * U * s) * (gψ_h z).1),
        sq_nonneg ((gp_inc z).2 - (6 * η0 * U * s) * (gψ_h z).2)]
    have hb' : ((gp_inc z).2 - (6 * η0 * U * s) * (gψ_h z).2) ^ 2 = 0 := by
      linarith [sq_nonneg ((gp_inc z).1 - (6 * η0 * U * s) * (gψ_h z).1),
        sq_nonneg ((gp_inc z).2 - (6 * η0 * U * s) * (gψ_h z).2)]
    refine Prod.ext ?_ ?_
    · show (gp_inc z).1 = (6 * η0 * U * s) * (gψ_h z).1
      exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ha)
    · show (gp_inc z).2 = (6 * η0 * U * s) * (gψ_h z).2
      exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hb')
  · have hη := hLIN.η0_pos
    -- `W_inc = c T_h`
    have a1 := hLIN.weak_eq _ _ hSQ.h01
    rw [hlin _ _ hSQ.h01] at a1
    have a2 := hSQ.weak_eq _ _ hLIN.h01
    have a3 : ∫ z in Ω, (h z) ^ 3 * dot2 (gψ_h z) (gp_inc z) =
        ∫ z in Ω, (h z) ^ 3 * dot2 (gp_inc z) (gψ_h z) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      show (h z) ^ 3 * dot2 (gψ_h z) (gp_inc z) = (h z) ^ 3 * dot2 (gp_inc z) (gψ_h z)
      rw [aux_dot_comm]
    have hW : load2D Ω p_inc = 6 * η0 * U * (s * weightedTorsion Ω ψ_h) :=
      a2.symm.trans (a3.trans a1)
    -- `∫ h³ |∇p_inc|² = c W_inc`
    have b1 := hLIN.weak_eq _ _ hLIN.h01
    rw [hlin _ _ hLIN.h01] at b1
    have b2 : ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_inc z) =
        ∫ z in Ω, (h z) ^ 3 * dot2 (gp_inc z) (gp_inc z) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      show (h z) ^ 3 * sqNorm2 (gp_inc z) = (h z) ^ 3 * dot2 (gp_inc z) (gp_inc z)
      rw [aux_sq_eq_dot]
    have hE : 12 * η0 * poiseuilleEnergy Ω η0 h gp_inc =
        6 * η0 * U * (s * load2D Ω p_inc) :=
      (aux_energy_eq hη h gp_inc).symm.trans (b2.trans b1)
    have hsqz : squeezeLoad Ω η0 V ψ_h / V = 12 * η0 * weightedTorsion Ω ψ_h := by
      unfold squeezeLoad
      rw [div_eq_iff hV.ne']
      ring
    have hfin : (squeezeLoad Ω η0 V ψ_h / V) * poiseuilleEnergy Ω η0 h gp_inc =
        (load2D Ω p_inc) ^ 2 := by
      rw [hsqz]
      calc 12 * η0 * weightedTorsion Ω ψ_h * poiseuilleEnergy Ω η0 h gp_inc
          = weightedTorsion Ω ψ_h * (12 * η0 * poiseuilleEnergy Ω η0 h gp_inc) := by ring
        _ = weightedTorsion Ω ψ_h * (6 * η0 * U * (s * load2D Ω p_inc)) := by rw [hE]
        _ = (6 * η0 * U * (s * weightedTorsion Ω ψ_h)) * load2D Ω p_inc := by ring
        _ = load2D Ω p_inc * load2D Ω p_inc := by rw [← hW]
        _ = (load2D Ω p_inc) ^ 2 := by ring
    rw [hfin, Real.sqrt_sq_eq_abs]

/-- **Theorem 2(1) (Nonlinear-to-linear load enclosure and symmetric-texture lift, eq. (13)):**
Under `(EA)` or `(VI)`, `|W_q - W_inc / 2| ≤ √(3 η_0 T_h D_P^{inc}) ≤ 3 η_0 U √(T_h V(h))`.
If `Ω` and `h` are invariant under `x ↦ x0 - x`, then `W_inc = 0` and
`|W_q| ≤ √(3 η_0 T_h D_P^{inc})`. -/
theorem thm2_1_load_enclosure
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r)
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω L.η0 h U p_inc gp_inc)
    {ψ_h : E2 → ℝ} {gψ_h : E2 → E2}
    (hSQ : IsSqueezeTorsion Ω h ψ_h gψ_h)
    (hChain : HasSobolevChainRule Ω)
    (hStamp : HasStampacchiaLevelSet Ω) :
    let q := fun z => kirchhoffQ L (p z)
    |load2D Ω q - (1 / 2) * load2D Ω p_inc| ≤
      Real.sqrt (3 * L.η0 * weightedTorsion Ω ψ_h * poiseuilleEnergy Ω L.η0 h gp_inc) ∧
    Real.sqrt (3 * L.η0 * weightedTorsion Ω ψ_h * poiseuilleEnergy Ω L.η0 h gp_inc) ≤
      3 * L.η0 * U * Real.sqrt (weightedTorsion Ω ψ_h * sliceVariance Ω h) ∧
    (∀ x0 : ℝ,
      (∀ z : E2, z ∈ Ω ↔ (x0 - z.1, z.2) ∈ Ω) →
      (∀ z ∈ Ω, h (x0 - z.1, z.2) = h z) →
      load2D Ω p_inc = 0 ∧
      |load2D Ω q| ≤ Real.sqrt (3 * L.η0 * weightedTorsion Ω ψ_h * poiseuilleEnergy Ω L.η0 h gp_inc)) := by
  have hT := aux_torsion_nonneg hh hSQ
  have hη : 0 < L.η0 := hLIN.η0_pos
  have hU : 0 ≤ U := hLIN.U_nonneg
  have hsq := aux_enclosure_sq hΩ hh hSol hLIN hSQ hChain hStamp
  have hD : poiseuilleEnergy Ω L.η0 h gp_inc ≤ 3 * L.η0 * U ^ 2 * sliceVariance Ω h :=
    (thm1_2_poiseuille_ceiling hΩ hh hSol hLIN hChain hStamp).2.1
  have hmain : |load2D Ω (fun z => kirchhoffQ L (p z)) - (1 / 2) * load2D Ω p_inc| ≤
      Real.sqrt (3 * L.η0 * weightedTorsion Ω ψ_h * poiseuilleEnergy Ω L.η0 h gp_inc) :=
    Real.abs_le_sqrt hsq
  have h3 : 0 ≤ 3 * L.η0 * U := by positivity
  have h3T : 0 ≤ 3 * L.η0 * weightedTorsion Ω ψ_h := mul_nonneg (by positivity) hT
  intro q
  refine ⟨hmain, ?_, ?_⟩
  · calc Real.sqrt (3 * L.η0 * weightedTorsion Ω ψ_h * poiseuilleEnergy Ω L.η0 h gp_inc)
        ≤ Real.sqrt ((3 * L.η0 * U) ^ 2 *
            (weightedTorsion Ω ψ_h * sliceVariance Ω h)) := by
          refine Real.sqrt_le_sqrt ?_
          calc 3 * L.η0 * weightedTorsion Ω ψ_h * poiseuilleEnergy Ω L.η0 h gp_inc
              ≤ 3 * L.η0 * weightedTorsion Ω ψ_h *
                  (3 * L.η0 * U ^ 2 * sliceVariance Ω h) := mul_le_mul_of_nonneg_left hD h3T
            _ = (3 * L.η0 * U) ^ 2 * (weightedTorsion Ω ψ_h * sliceVariance Ω h) := by ring
      _ = 3 * L.η0 * U * Real.sqrt (weightedTorsion Ω ψ_h * sliceVariance Ω h) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h3]
  · intro x0 hsym hhs
    have hW : load2D Ω p_inc = 0 := aux_winc_zero hΩ hLIN hSQ hsym hhs
    refine ⟨hW, ?_⟩
    rw [hW, mul_zero, sub_zero] at hmain
    exact hmain

/-- **Theorem 2(2) (Exact slide–squeeze reciprocity & linear-pad equality, eq. (14)):**
For `V > 0`, `|W_q| ≤ √((W_sq / V) D_P(q)) ≤ √((W_sq / V) D_P^{inc}) ≤ √((η_0 U² A / h_min) Ψ(r) (W_sq / V))`.
On any linearly inclined pad `h(x, y) = h0 - s x` (`s ≠ 0`), `p_inc = 6 η_0 U s ψ_h` a.e. and
reciprocity holds with exact equality whenever `q = p_inc`. -/
theorem thm2_2_reciprocity
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U V : ℝ}
    (hh : FilmBounds Ω h hMin r) (hV : 0 < V)
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω L.η0 h U p_inc gp_inc)
    {ψ_h : E2 → ℝ} {gψ_h : E2 → E2}
    (hSQ : IsSqueezeTorsion Ω h ψ_h gψ_h)
    (hChain : HasSobolevChainRule Ω)
    (hStamp : HasStampacchiaLevelSet Ω) :
    let q := fun z => kirchhoffQ L (p z)
    let gq := kirchhoffGrad L p gp
    |load2D Ω q| ≤ Real.sqrt ((squeezeLoad Ω L.η0 V ψ_h / V) * poiseuilleEnergy Ω L.η0 h gq) ∧
    Real.sqrt ((squeezeLoad Ω L.η0 V ψ_h / V) * poiseuilleEnergy Ω L.η0 h gq) ≤
      Real.sqrt ((squeezeLoad Ω L.η0 V ψ_h / V) * poiseuilleEnergy Ω L.η0 h gp_inc) ∧
    Real.sqrt ((squeezeLoad Ω L.η0 V ψ_h / V) * poiseuilleEnergy Ω L.η0 h gp_inc) ≤
      Real.sqrt ((L.η0 * U ^ 2 * area2 Ω / hMin) * psiBound r * (squeezeLoad Ω L.η0 V ψ_h / V)) := by
  have hT := aux_torsion_nonneg hh hSQ
  have hη : 0 < L.η0 := hLIN.η0_pos
  have hq := (aux_q_facts hΩ hh hSol hLIN hChain hStamp).1
  obtain ⟨c1, c2, c3⟩ := thm1_2_poiseuille_ceiling hΩ hh hSol hLIN hChain hStamp
  have hsqz : squeezeLoad Ω L.η0 V ψ_h / V = 12 * L.η0 * weightedTorsion Ω ψ_h := by
    unfold squeezeLoad
    rw [div_eq_iff hV.ne']
    ring
  have hs0 : 0 ≤ squeezeLoad Ω L.η0 V ψ_h / V := by
    rw [hsqz]
    exact mul_nonneg (by positivity) hT
  have hmain : (load2D Ω (fun z => kirchhoffQ L (p z))) ^ 2 ≤
      (squeezeLoad Ω L.η0 V ψ_h / V) *
        poiseuilleEnergy Ω L.η0 h (kirchhoffGrad L p gp) := by
    have h1 : (load2D Ω (fun z => kirchhoffQ L (p z))) ^ 2 ≤ weightedTorsion Ω ψ_h *
        ∫ z in Ω, (h z) ^ 3 * sqNorm2 (kirchhoffGrad L p gp z) := aux_load_sq hh hSQ hq
    rw [aux_energy_eq hη h (kirchhoffGrad L p gp)] at h1
    rw [hsqz]
    calc (load2D Ω (fun z => kirchhoffQ L (p z))) ^ 2
        ≤ weightedTorsion Ω ψ_h *
            (12 * L.η0 * poiseuilleEnergy Ω L.η0 h (kirchhoffGrad L p gp)) := h1
      _ = 12 * L.η0 * weightedTorsion Ω ψ_h *
            poiseuilleEnergy Ω L.η0 h (kirchhoffGrad L p gp) := by ring
  intro q gq
  refine ⟨Real.abs_le_sqrt hmain, Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left c1 hs0),
    Real.sqrt_le_sqrt ?_⟩
  calc (squeezeLoad Ω L.η0 V ψ_h / V) * poiseuilleEnergy Ω L.η0 h gp_inc
      ≤ (squeezeLoad Ω L.η0 V ψ_h / V) * ((L.η0 * U ^ 2 * area2 Ω / hMin) * psiBound r) :=
        mul_le_mul_of_nonneg_left (c2.trans c3) hs0
    _ = (L.η0 * U ^ 2 * area2 Ω / hMin) * psiBound r * (squeezeLoad Ω L.η0 V ψ_h / V) := by ring

/-- **Theorem 2(2) Equality on linearly inclined pads:** On `h(x, y) = h0 - s x` (`s ≠ 0`),
`∇p_inc = 6 η_0 U s ∇ψ_h` a.e. and `|W_inc| = √((W_sq / V) D_P^{inc})` identically. -/
theorem thm2_2_linear_pad_equality
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {η0 U V h0 s hMin r : ℝ} (hV : 0 < V)
    (hh : FilmBounds Ω (fun z => h0 - s * z.1) hMin r)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω η0 (fun z => h0 - s * z.1) U p_inc gp_inc)
    {ψ_h : E2 → ℝ} {gψ_h : E2 → E2}
    (hSQ : IsSqueezeTorsion Ω (fun z => h0 - s * z.1) ψ_h gψ_h) :
    (∀ᵐ z ∂(volume.restrict Ω), gp_inc z = (6 * η0 * U * s) • gψ_h z) ∧
    |load2D Ω p_inc| =
      Real.sqrt ((squeezeLoad Ω η0 V ψ_h / V) * poiseuilleEnergy Ω η0 (fun z => h0 - s * z.1) gp_inc) := by
  exact aux_linear_pad (s := s) hΩ hV hh hLIN hSQ
    (fun φ gφ hφ => integral_linear_mul_partialX hΩ hφ h0 s)

/-- **Theorem 2(3a) (Universal 2D aspect-ratio & Pólya–Rayleigh–Barotropic load ceiling,
eqs. (15)–(16)):** Under `HasPolyaSaintVenant Ω`,
`|W_q| ≤ 2 η_0 U √(3 Ψ(r) A T(Ω)) / h_min² ≤ 2 η_0 U √(A T(Ω)) / h_min² ≤ (2π)^{-1/2} η_0 U A^{3/2} / h_min²`,
and when `W_q > 0`, `h_min ≤ (2π)^{-1/4} √(η_0 U A^{3/2} / W_q)`. -/
theorem thm2_3_polya_load_ceiling
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r)
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω L.η0 h U p_inc gp_inc)
    {ψ_h : E2 → ℝ} {gψ_h : E2 → E2}
    (hSQ : IsSqueezeTorsion Ω h ψ_h gψ_h)
    (hChain : HasSobolevChainRule Ω)
    (hStamp : HasStampacchiaLevelSet Ω)
    (hPolya : HasPolyaSaintVenant Ω) :
    let q := fun z => kirchhoffQ L (p z)
    |load2D Ω q| ≤
      2 * L.η0 * U * Real.sqrt (3 * psiBound r * area2 Ω * torsionalRigidity Ω) / hMin ^ 2 ∧
    2 * L.η0 * U * Real.sqrt (3 * psiBound r * area2 Ω * torsionalRigidity Ω) / hMin ^ 2 ≤
      2 * L.η0 * U * Real.sqrt (area2 Ω * torsionalRigidity Ω) / hMin ^ 2 ∧
    2 * L.η0 * U * Real.sqrt (area2 Ω * torsionalRigidity Ω) / hMin ^ 2 ≤
      (1 / Real.sqrt (2 * Real.pi)) * (L.η0 * U * (area2 Ω) ^ ((3 : ℝ) / 2) / hMin ^ 2) ∧
    (0 < load2D Ω q →
      hMin ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 4) *
        Real.sqrt (L.η0 * U * (area2 Ω) ^ ((3 : ℝ) / 2) / load2D Ω q)) := by
  have hT := aux_torsion_nonneg hh hSQ
  have hη : 0 < L.η0 := hLIN.η0_pos
  have hU : 0 ≤ U := hLIN.U_nonneg
  have hm : 0 < hMin := hh.hMin_pos
  have hA0 : 0 ≤ area2 Ω := hΩ.area_pos.le
  have hTR0 := aux_tr_nonneg Ω
  have hTR := aux_tr_le hPolya
  have hTT := aux_torsion_le hh hSQ hPolya
  have hΨ0 := aux_psi_nonneg r
  have hΨ1 := aux_psi_le hh.r_ge_one
  have hq := (aux_q_facts hΩ hh hSol hLIN hChain hStamp).1
  obtain ⟨c1, c2, c3⟩ := thm1_2_poiseuille_ceiling hΩ hh hSol hLIN hChain hStamp
  have hB := aux_pow_sq hA0
  have hB0 : 0 ≤ (area2 Ω) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hA0 _
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 aux_two_pi_pos
  have hs2 : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi := Real.sq_sqrt aux_two_pi_pos.le
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * L.η0 * U / hMin ^ 2 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    positivity
  have hform : ∀ t : ℝ, 2 * L.η0 * U * t / hMin ^ 2 = a * t := by
    intro t
    rw [ha]
    ring
  -- the squared load ceiling
  have hsq : (load2D Ω (fun z => kirchhoffQ L (p z))) ^ 2 ≤
      a ^ 2 * (3 * psiBound r * area2 Ω * torsionalRigidity Ω) := by
    have h1 : (load2D Ω (fun z => kirchhoffQ L (p z))) ^ 2 ≤ weightedTorsion Ω ψ_h *
        ∫ z in Ω, (h z) ^ 3 * sqNorm2 (kirchhoffGrad L p gp z) := aux_load_sq hh hSQ hq
    rw [aux_energy_eq hη h (kirchhoffGrad L p gp)] at h1
    have h2 : poiseuilleEnergy Ω L.η0 h (kirchhoffGrad L p gp) ≤
        (L.η0 * U ^ 2 * area2 Ω / hMin) * psiBound r := c1.trans (c2.trans c3)
    have h3 : weightedTorsion Ω ψ_h ≤ torsionalRigidity Ω / hMin ^ 3 := by
      rw [le_div_iff₀ (pow_pos hm 3)]
      linarith
    have h4 : 0 ≤ 12 * L.η0 * ((L.η0 * U ^ 2 * area2 Ω / hMin) * psiBound r) := by positivity
    calc (load2D Ω (fun z => kirchhoffQ L (p z))) ^ 2
        ≤ weightedTorsion Ω ψ_h *
            (12 * L.η0 * poiseuilleEnergy Ω L.η0 h (kirchhoffGrad L p gp)) := h1
      _ ≤ weightedTorsion Ω ψ_h *
            (12 * L.η0 * ((L.η0 * U ^ 2 * area2 Ω / hMin) * psiBound r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hT
      _ ≤ torsionalRigidity Ω / hMin ^ 3 *
            (12 * L.η0 * ((L.η0 * U ^ 2 * area2 Ω / hMin) * psiBound r)) :=
          mul_le_mul_of_nonneg_right h3 h4
      _ = a ^ 2 * (3 * psiBound r * area2 Ω * torsionalRigidity Ω) := by
          rw [ha]
          ring
  have hc1 : |load2D Ω (fun z => kirchhoffQ L (p z))| ≤
      a * Real.sqrt (3 * psiBound r * area2 Ω * torsionalRigidity Ω) := by
    have h1 := Real.abs_le_sqrt hsq
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha0] at h1
    exact h1
  have hc2 : a * Real.sqrt (3 * psiBound r * area2 Ω * torsionalRigidity Ω) ≤
      a * Real.sqrt (area2 Ω * torsionalRigidity Ω) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) ha0
    calc 3 * psiBound r * area2 Ω * torsionalRigidity Ω
        = (3 * psiBound r) * (area2 Ω * torsionalRigidity Ω) := by ring
      _ ≤ 1 * (area2 Ω * torsionalRigidity Ω) :=
          mul_le_mul_of_nonneg_right hΨ1 (mul_nonneg hA0 hTR0)
      _ = area2 Ω * torsionalRigidity Ω := one_mul _
  have hroot : Real.sqrt (area2 Ω * torsionalRigidity Ω) ≤
      (area2 Ω) ^ ((3 : ℝ) / 2) / (2 * Real.sqrt (2 * Real.pi)) := by
    refine Real.sqrt_le_iff.2 ⟨div_nonneg hB0 (by positivity), ?_⟩
    rw [div_pow, mul_pow, hs2, hB]
    calc area2 Ω * torsionalRigidity Ω
        ≤ area2 Ω * ((area2 Ω) ^ 2 / (8 * Real.pi)) := mul_le_mul_of_nonneg_left hTR hA0
      _ = (area2 Ω) ^ 3 / (2 ^ 2 * (2 * Real.pi)) := by ring
  have hc3 : a * Real.sqrt (area2 Ω * torsionalRigidity Ω) ≤
      (1 / Real.sqrt (2 * Real.pi)) * (L.η0 * U * (area2 Ω) ^ ((3 : ℝ) / 2) / hMin ^ 2) := by
    calc a * Real.sqrt (area2 Ω * torsionalRigidity Ω)
        ≤ a * ((area2 Ω) ^ ((3 : ℝ) / 2) / (2 * Real.sqrt (2 * Real.pi))) :=
          mul_le_mul_of_nonneg_left hroot ha0
      _ = (1 / Real.sqrt (2 * Real.pi)) *
            (L.η0 * U * (area2 Ω) ^ ((3 : ℝ) / 2) / hMin ^ 2) := by
          rw [ha]
          ring
  intro q
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hform]
    exact hc1
  · rw [hform, hform]
    exact hc2
  · rw [hform]
    exact hc3
  · intro hW
    have hW' : 0 < load2D Ω (fun z => kirchhoffQ L (p z)) := hW
    have hM : 0 ≤ L.η0 * U * (area2 Ω) ^ ((3 : ℝ) / 2) :=
      mul_nonneg (mul_nonneg hη.le hU) hB0
    have h1 : load2D Ω (fun z => kirchhoffQ L (p z)) ≤ (1 / Real.sqrt (2 * Real.pi)) *
        (L.η0 * U * (area2 Ω) ^ ((3 : ℝ) / 2) / hMin ^ 2) :=
      (le_abs_self _).trans (hc1.trans (hc2.trans hc3))
    have hm2 : hMin ^ 2 ≠ 0 := (pow_pos hm 2).ne'
    have h2 : hMin ^ 2 * load2D Ω (fun z => kirchhoffQ L (p z)) ≤
        (1 / Real.sqrt (2 * Real.pi)) * (L.η0 * U * (area2 Ω) ^ ((3 : ℝ) / 2)) := by
      calc hMin ^ 2 * load2D Ω (fun z => kirchhoffQ L (p z))
          ≤ hMin ^ 2 * ((1 / Real.sqrt (2 * Real.pi)) *
              (L.η0 * U * (area2 Ω) ^ ((3 : ℝ) / 2) / hMin ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (1 / Real.sqrt (2 * Real.pi)) *
              (hMin ^ 2 * (L.η0 * U * (area2 Ω) ^ ((3 : ℝ) / 2) / hMin ^ 2)) :=
            mul_left_comm _ _ _
        _ = (1 / Real.sqrt (2 * Real.pi)) * (L.η0 * U * (area2 Ω) ^ ((3 : ℝ) / 2)) := by
            rw [mul_div_assoc', mul_div_cancel_left₀ _ hm2]
    exact aux_hmin_bound hW' hM h2

/-- **Theorem 2(3b) (Positive-pressure rearrangement extension on `Ω_+ = {p > p_a}`):**
If `A_+ = 0`, then `W_{q,+} = 0`. If `A_+ > 0` with `hMinPos ≤ h ≤ rPos * hMinPos` a.e. on `Ω_+`,
then `hMinPos² W_{q,+} ≤ (2π)^{-1/2} η_0 U A_+^{3/2}` and (when `W_{q,+} > 0`)
`hMinPos ≤ (2π)^{-1/4} √(η_0 U A_+^{3/2} / W_{q,+})`. -/
theorem thm2_3_positive_pressure_ceiling
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r)
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    (hChain : HasSobolevChainRule Ω)
    (hPos : HasStampacchiaPosPart Ω)
    (hRearr : HasPolyaSzegoPosPart Ω) :
    let q := fun z => kirchhoffQ L (p z)
    let Ωpos := {z ∈ Ω | L.p_a < p z}
    let Wpos := ∫ z in Ωpos, posPart q z
    (area2 Ωpos = 0 → Wpos = 0) ∧
    (∀ hMinPos rPos : ℝ,
      0 < area2 Ωpos →
      0 < hMinPos → 1 ≤ rPos →
      (∀ᵐ z ∂(volume.restrict Ωpos), hMinPos ≤ h z ∧ h z ≤ rPos * hMinPos) →
      hMinPos ^ 2 * Wpos ≤
        (1 / Real.sqrt (2 * Real.pi)) * L.η0 * U * (area2 Ωpos) ^ ((3 : ℝ) / 2) ∧
      (0 < Wpos →
        hMinPos ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 4) *
          Real.sqrt (L.η0 * U * (area2 Ωpos) ^ ((3 : ℝ) / 2) / Wpos))) := by
  intro q Ωpos Wpos
  constructor
  · intro hA
    have hsub : ({z ∈ Ω | L.p_a < p z} : Set E2) ⊆ Ω := fun z hz => hz.1
    have hfin : volume {z ∈ Ω | L.p_a < p z} ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hΩ.measure_lt_top)
    have h0 : volume {z ∈ Ω | L.p_a < p z} = 0 := (measureReal_eq_zero_iff hfin).1 hA
    exact setIntegral_measure_zero _ h0
  · intro hMinPos rPos hA hm hr hb
    have hb' : ∀ᵐ z ∂(volume.restrict {z ∈ Ω | L.p_a < p z}), hMinPos ≤ h z :=
      Filter.Eventually.mono hb fun z hz => hz.1
    have hU : 0 ≤ U := by
      rcases hSol with ⟨θ, hEA⟩ | hVI
      · exact hEA.U_nonneg
      · exact hVI.U_nonneg
    have hcore := aux_positive_core hΩ hh hSol hChain hPos hRearr hA hm hb'
    refine ⟨?_, fun hW => ?_⟩
    · refine le_trans hcore (le_of_eq ?_)
      show (1 / Real.sqrt (2 * Real.pi)) *
          (L.η0 * U * (area2 {z ∈ Ω | L.p_a < p z}) ^ ((3 : ℝ) / 2)) =
        (1 / Real.sqrt (2 * Real.pi)) * L.η0 * U *
          (area2 {z ∈ Ω | L.p_a < p z}) ^ ((3 : ℝ) / 2)
      ring
    · have hM : 0 ≤ L.η0 * U * (area2 {z ∈ Ω | L.p_a < p z}) ^ ((3 : ℝ) / 2) :=
        mul_nonneg (mul_nonneg L.η0_pos.le hU) (Real.rpow_nonneg measureReal_nonneg _)
      exact aux_hmin_bound hW hM hcore

end LubricationLaws
