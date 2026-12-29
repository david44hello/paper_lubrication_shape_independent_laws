-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LubricationLaws.Defs
public import LubricationLaws.Proofs.H01Calculus
public import LubricationLaws.Proofs.Thm1_HilbertSphere
public import LubricationLaws.Proofs.Thm2_LoadCeiling
public import LubricationLaws.Proofs.Thm3A_StribeckFloor

/-!
# Theorem 5: Barus EHL Footprint Ceiling, Boussinesq Capacity Floor, and Finite-Slope 3D Stokes Squeeze Bound

Proves all three parts of Theorem 5 (`thm:ehl`, Steps 5.1–5.3 of `manuscript.tex`):
1. Reynolds–Boussinesq piezoviscous EHL high-pressure footprint ceiling (general + Barus
   exponential law + smooth isoviscous limit as `α ↓ 0`).
2. 3D Boussinesq–Newtonian capacity elastic strain-energy and deflection floor (general
   capacity, circumradius, Jung diameter, ellipse and circular-disk specializations, and
   Barus high-pressure pairing).
3. Non-perturbative Helmholtz 3D Stokes finite-slope squeeze-force upper bound (eq. (31)),
   proving divergence-freeness, boundary conditions, exact strain-rate blocks, all 9 rational
   vertical moments of the cubic trial velocity field, and the flat circular disk reduction
   `(3π η V R⁴ / (2 h_0³)) (1 + (12/5) (h_0² / R²))`.
-/

@[expose] public section

namespace LubricationLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-! ### Private helpers for Theorem 5(1) -/

private lemma aux5_kirchhoff_integrable (L : ConstitutiveLaw) {a b : ℝ}
    (ha : L.p_c ≤ a) (hb : L.p_c ≤ b) :
    IntervalIntegrable (fun t => L.η0 / L.η t) volume a b := by
  have hsub : Set.uIcc a b ⊆ Set.Ici L.p_c := by
    intro t ht
    rcases ht with ⟨h1, _⟩
    exact le_trans (le_min ha hb) h1
  have hcont : ContinuousOn (fun t => L.η0 / L.η t) (Set.uIcc a b) := by
    refine ContinuousOn.div continuousOn_const (L.η_cont.mono hsub) ?_
    intro t ht
    exact (lt_of_lt_of_le L.m_η_pos (L.η_ge t (hsub ht))).ne'
  exact hcont.intervalIntegrable

private lemma aux5_kirchhoff_mono (L : ConstitutiveLaw) {a b : ℝ}
    (ha : L.p_c ≤ a) (hab : a ≤ b) :
    kirchhoffQ L a ≤ kirchhoffQ L b := by
  have hb : L.p_c ≤ b := le_trans ha hab
  have hsplit : kirchhoffQ L b - kirchhoffQ L a = ∫ t in a..b, L.η0 / L.η t := by
    unfold kirchhoffQ
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (aux5_kirchhoff_integrable L L.pc_le_pa ha)
      (aux5_kirchhoff_integrable L ha hb)
    linarith
  have hnn : 0 ≤ ∫ t in a..b, L.η0 / L.η t := by
    refine intervalIntegral.integral_nonneg hab fun t ht => ?_
    exact div_nonneg L.η0_pos.le (le_trans L.m_η_pos.le (L.η_ge t (le_trans ha ht.1)))
  linarith

private lemma aux5_kirchhoff_pos_of_gt (L : ConstitutiveLaw) {s : ℝ} (hs : L.p_a < s) :
    0 < kirchhoffQ L s := by
  unfold kirchhoffQ
  have hsub : Set.Icc L.p_a s ⊆ Set.Ici L.p_c := fun t ht => le_trans L.pc_le_pa ht.1
  have hcont : ContinuousOn (fun t => L.η0 / L.η t) (Set.Icc L.p_a s) := by
    refine ContinuousOn.div continuousOn_const (L.η_cont.mono hsub) ?_
    intro t ht
    exact (lt_of_lt_of_le L.m_η_pos (L.η_ge t (hsub ht))).ne'
  have hpos : ∀ t ∈ Set.Icc L.p_a s, 0 < L.η0 / L.η t := fun t ht =>
    div_pos L.η0_pos (lt_of_lt_of_le L.m_η_pos (L.η_ge t (hsub ht)))
  exact intervalIntegral.integral_pos hs hcont (fun t ht => (hpos t ⟨ht.1.le, ht.2⟩).le)
    ⟨L.p_a, Set.left_mem_Icc.2 hs.le, hpos L.p_a (Set.left_mem_Icc.2 hs.le)⟩

private lemma aux5_kirchhoff_pos_iff (L : ConstitutiveLaw) {s : ℝ} (hs : L.p_c ≤ s) :
    0 < kirchhoffQ L s ↔ L.p_a < s := by
  constructor
  · intro hq
    by_contra hle
    push Not at hle
    have h1 := aux5_kirchhoff_mono L hs hle
    have h2 : kirchhoffQ L L.p_a = 0 := by simp [kirchhoffQ]
    linarith
  · exact aux5_kirchhoff_pos_of_gt L

private lemma aux5_kirchhoff_barus (L : ConstitutiveLaw) {α p0 : ℝ}
    (hB : IsBarusViscosity L α) (hp0 : L.p_a < p0) :
    kirchhoffQ L p0 = (1 - Real.exp (-α * (p0 - L.p_a))) / α := by
  rcases hB with ⟨hα, hη⟩
  have heq : Set.EqOn (fun t => L.η0 / L.η t)
      (fun t => Real.exp (-α * (t - L.p_a))) (Set.uIcc L.p_a p0) := by
    intro t ht
    have ht_ge : L.p_c ≤ t := by
      have hmin : min L.p_a p0 = L.p_a := min_eq_left hp0.le
      exact le_trans L.pc_le_pa (hmin ▸ ht.1)
    dsimp only
    rw [hη t ht_ge, div_mul_eq_div_div, div_self L.η0_pos.ne', one_div, ← Real.exp_neg]
    ring_nf
  unfold kirchhoffQ
  rw [intervalIntegral.integral_congr heq]
  let F : ℝ → ℝ := fun t => -Real.exp (-α * (t - L.p_a)) / α
  have hderiv : ∀ t ∈ Set.uIcc L.p_a p0, HasDerivAt F (Real.exp (-α * (t - L.p_a))) t := by
    intro t _
    have h1 : HasDerivAt (fun x => -α * (x - L.p_a)) (-α) t := by
      simpa using ((hasDerivAt_id t).sub_const L.p_a).const_mul (-α)
    have h2 : HasDerivAt (fun x => Real.exp (-α * (x - L.p_a)))
        (Real.exp (-α * (t - L.p_a)) * (-α)) t := h1.exp
    have h3 : HasDerivAt F (-(Real.exp (-α * (t - L.p_a)) * (-α)) / α) t := (h2.neg).div_const α
    convert h3 using 1
    field_simp [hα.ne']
  have hint : IntervalIntegrable (fun t => Real.exp (-α * (t - L.p_a))) volume L.p_a p0 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_self, mul_zero, Real.exp_zero]
  ring

private lemma aux5_psi_shift_exists {r : ℝ} (hr : 1 ≤ r) :
    ∃ γ : ℝ, ∀ u : ℝ, r⁻¹ ≤ u → u ≤ 1 → u * (1 - γ * u) ^ 2 ≤ psiBound r / 3 := by
  by_cases h4 : r ≤ 4
  · let s : ℝ := Real.sqrt r
    have hs1 : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt hr
    have hs2 : s ≤ 2 := by
      calc s = Real.sqrt r := rfl
        _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h4
        _ = 2 := by norm_num
    have hs_sq : s ^ 2 = r := Real.sq_sqrt (by linarith)
    have hs_pos : 0 < s := by linarith
    have hd_pos : 0 < s ^ 2 - s + 1 := by nlinarith
    refine ⟨s ^ 2 / (s ^ 2 - s + 1), fun u hu1 hu2 => ?_⟩
    have hr32 : r ^ ((3 : ℝ) / 2) = s ^ 3 := by
      have h1 : (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 := by norm_num
      rw [h1, Real.rpow_add (by linarith), Real.rpow_one, ← Real.sqrt_eq_rpow]
      show r * s = s ^ 3
      rw [← hs_sq]; ring
    have hpsi : psiBound r / 3 = ((s - 1) / (s ^ 2 - s + 1)) ^ 2 := by
      unfold psiBound
      rw [ite_eq_left h4, hr32]
      have hne1 : s ^ 3 + 1 ≠ 0 := by positivity
      have hne2 : s ^ 2 - s + 1 ≠ 0 := hd_pos.ne'
      rw [← hs_sq]
      field_simp [hne1, hne2]
      ring
    rw [hpsi]
    have hsu : 1 ≤ s ^ 2 * u := by
      have : r * r⁻¹ ≤ r * u := mul_le_mul_of_nonneg_left hu1 (by linarith)
      rw [mul_inv_cancel₀ (by linarith), ← hs_sq] at this
      exact this
    have hfact : (s - 1) ^ 2 - u * (s ^ 2 - s + 1 - s ^ 2 * u) ^ 2 =
        (1 - u) * (s ^ 2 * u - 1) * (s ^ 2 * u - (s - 1) ^ 2) := by ring
    have h3 : 0 ≤ s ^ 2 * u - (s - 1) ^ 2 := by nlinarith
    have hnn : 0 ≤ (s - 1) ^ 2 - u * (s ^ 2 - s + 1 - s ^ 2 * u) ^ 2 := by
      rw [hfact]
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) h3
    have hdiv : u * (1 - s ^ 2 / (s ^ 2 - s + 1) * u) ^ 2 =
        u * (s ^ 2 - s + 1 - s ^ 2 * u) ^ 2 / (s ^ 2 - s + 1) ^ 2 := by
      field_simp [hd_pos.ne']
    rw [hdiv, div_pow]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  · refine ⟨4 / 3, fun u _ hu2 => ?_⟩
    unfold psiBound
    rw [ite_eq_right h4]
    have hfact : (1 / 3 : ℝ) / 3 - u * (1 - (4 / 3) * u) ^ 2 =
        (1 / 9) * (1 - u) * (4 * u - 1) ^ 2 := by ring
    have hnn : 0 ≤ (1 / 9) * (1 - u) * (4 * u - 1) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
    linarith

private lemma aux5_weighted_cs {S : Set E2} {f g : E2 → ℝ}
    (hf : MemLp f 2 (volume.restrict S)) (hg : MemLp g 2 (volume.restrict S)) :
    (∫ z in S, f z * g z) ^ 2 ≤ (∫ z in S, (f z) ^ 2) * (∫ z in S, (g z) ^ 2) := by
  let A := ∫ z in S, (f z) ^ 2
  let B := ∫ z in S, f z * g z
  let C := ∫ z in S, (g z) ^ 2
  have hA : Integrable (fun z => (f z) ^ 2) (volume.restrict S) := hf.integrable_sq
  have hC : Integrable (fun z => (g z) ^ 2) (volume.restrict S) := hg.integrable_sq
  have hB : Integrable (fun z => f z * g z) (volume.restrict S) := hf.integrable_mul hg
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ z in S, (t * f z + g z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h1 : Integrable (fun z => t ^ 2 * (f z) ^ 2) (volume.restrict S) := hA.const_mul (t ^ 2)
    have h2 : Integrable (fun z => 2 * t * (f z * g z)) (volume.restrict S) := hB.const_mul (2 * t)
    have h12 : Integrable (fun z => t ^ 2 * (f z) ^ 2 + 2 * t * (f z * g z)) (volume.restrict S) :=
      h1.add h2
    have hexp : ∫ z in S, (t * f z + g z) ^ 2 = t ^ 2 * A + 2 * t * B + C := by
      have hpt : (fun z => (t * f z + g z) ^ 2) =
          (fun z => (t ^ 2 * (f z) ^ 2 + 2 * t * (f z * g z)) + (g z) ^ 2) := by
        ext z; ring
      rw [hpt, integral_add h12 hC, integral_add h1 h2,
        integral_const_mul, integral_const_mul]
    linarith
  have hA_nn : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hne
      have h := hquad (-(C + 1) / (2 * B))
      rw [← hA0] at h
      have hsimp : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hne]
      linarith
    show B ^ 2 ≤ A * C
    rw [← hA0, hB0]; norm_num
  · have h := hquad (-B / A)
    have hsimp : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hsimp, div_nonneg_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

/-- **Theorem 5(1) (Reynolds–Boussinesq EHL footprint ceiling & Barus `α ↓ 0` limit, eqs. (26)–(27)):** -/
theorem thm5_1_ehl_footprint_ceiling
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U p0 : ℝ}
    (hh : FilmBounds Ω h hMin r) (hp0 : L.p_a < p0)
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    (hChain : HasSobolevChainRule Ω)
    (hPos : HasStampacchiaPosPart Ω)
    (hRearr : HasPolyaSzegoPosPart Ω)
    (hFR : HasFlemingRishel2D Ω) :
    let q := fun z => kirchhoffQ L (p z)
    let Ωpos := {z ∈ Ω | L.p_a < p z}
    let ΩH := {z ∈ Ω | p0 ≤ p z}
    let Wpos := ∫ z in Ωpos, posPart q z
    (area2 Ωpos = 0 → Wpos = 0 ∧ area2 ΩH = 0) ∧
    (∀ hMinPos rPos : ℝ,
      0 < area2 Ωpos →
      hMin ≤ hMinPos → 1 ≤ rPos →
      (∀ᵐ z ∂(volume.restrict Ωpos), hMinPos ≤ h z ∧ h z ≤ rPos * hMinPos) →
      kirchhoffQ L p0 * area2 ΩH ≤ Wpos ∧
      Wpos ≤ (1 / Real.sqrt (2 * Real.pi)) * (L.η0 * U * (area2 Ωpos) ^ ((3 : ℝ) / 2) / hMinPos ^ 2) ∧
      Wpos ≤ Real.sqrt ((3 * psiBound rPos * area2 Ωpos / Real.pi) *
        (∫ z in Ωpos, (h z)⁻¹ ^ 3) * (L.η0 ^ 2 * U ^ 2 * area2 Ωpos / hMinPos)) ∧
      (∀ α : ℝ, IsBarusViscosity L α → 0 < area2 ΩH →
        hMin ≤ hMinPos ∧
        hMinPos ≤ Real.sqrt ((1 / Real.sqrt (2 * Real.pi)) *
          (L.η0 * α * U * (area2 Ωpos) ^ ((3 : ℝ) / 2) /
            ((1 - Real.exp (-α * (p0 - L.p_a))) * area2 ΩH))) ∧
        Real.sqrt ((1 / Real.sqrt (2 * Real.pi)) *
          (L.η0 * α * U * (area2 Ωpos) ^ ((3 : ℝ) / 2) /
            ((1 - Real.exp (-α * (p0 - L.p_a))) * area2 ΩH))) ≤
        Real.sqrt ((1 / Real.sqrt (2 * Real.pi)) *
          (L.η0 * α * U * (area2 Ω) ^ ((3 : ℝ) / 2) /
            ((1 - Real.exp (-α * (p0 - L.p_a))) * area2 ΩH))))) := by
  intro q Ωpos ΩH Wpos
  have hvolΩ : volume Ω < ⊤ := hΩ.measure_lt_top
  have hΩpos_sub : Ωpos ⊆ Ω := fun _ hz => hz.1
  have hΩH_sub : ΩH ⊆ Ωpos := fun _ hz => ⟨hz.1, lt_of_lt_of_le hp0 hz.2⟩
  have hvolΩpos : volume Ωpos < ⊤ := lt_of_le_of_lt (measure_mono hΩpos_sub) hvolΩ
  have hvolΩH : volume ΩH < ⊤ := lt_of_le_of_lt (measure_mono hΩH_sub) hvolΩpos
  have hU : 0 ≤ U := by
    rcases hSol with ⟨_, hEA⟩ | hVI
    · exact hEA.U_nonneg
    · exact hVI.U_nonneg
  have hpc : ∀ᵐ z ∂(volume.restrict Ω), L.p_c ≤ p z := by
    rcases hSol with ⟨_, hEA⟩ | hVI
    · exact hEA.p_ge_pc
    · exact hVI.p_ge_pc
  have h23 := thm2_3_positive_pressure_ceiling hΩ hh hSol hChain hPos hRearr
  constructor
  · intro hA0
    refine ⟨h23.1 hA0, ?_⟩
    have hle : area2 ΩH ≤ area2 Ωpos := by
      unfold area2
      exact ENNReal.toReal_mono hvolΩpos.ne (measure_mono hΩH_sub)
    have hnn : 0 ≤ area2 ΩH := ENNReal.toReal_nonneg
    linarith
  · intro hMinPos rPos hApos hhMin_le hrPos hbPos
    have hm_pos : 0 < hMinPos := lt_of_lt_of_le hh.hMin_pos hhMin_le
    obtain ⟨hH01, hqplus_id⟩ := thm1_1_qplus hΩ hh hSol hChain hPos
    let gqPos : E2 → E2 := fun z => if 0 < q z then kirchhoffGrad L p gp z else (0, 0)
    have hH01' : IsInH01 Ω (posPart q) gqPos := hH01
    have hMemLp_qpos : MemLp (posPart q) 2 (volume.restrict Ω) := hH01'.1
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvolΩ]⟩
    have : IsFiniteMeasure (volume.restrict Ωpos) := ⟨by simp [hvolΩpos]⟩
    have : IsFiniteMeasure (volume.restrict ΩH) := ⟨by simp [hvolΩH]⟩
    have hInt_qpos_Ω : IntegrableOn (posPart q) Ω := hMemLp_qpos.integrable one_le_two
    have hqpos_zero_off : ∀ᵐ z ∂(volume.restrict Ω), z ∉ Ωpos → posPart q z = 0 := by
      filter_upwards [hpc, ae_restrict_mem hΩ.isOpen.measurableSet] with z hpc_z hzΩ hnot
      have hle : p z ≤ L.p_a := by
        by_contra hlt
        push Not at hlt
        exact hnot ⟨hzΩ, hlt⟩
      have hq_le : q z ≤ 0 := by
        have h1 := aux5_kirchhoff_mono L hpc_z hle
        have h2 : kirchhoffQ L L.p_a = 0 := by simp [kirchhoffQ]
        linarith
      exact max_eq_right hq_le
    have hWpos_eq_Ω : ∫ z in Ω, posPart q z = Wpos := by
      have h1 : ∫ z in Ω, posPart q z = ∫ z in Ω, Ωpos.indicator (posPart q) z := by
        refine integral_congr_ae ?_
        filter_upwards [hqpos_zero_off] with z hz
        by_cases hmem : z ∈ Ωpos
        · simp [Set.indicator_of_mem hmem]
        · simp [Set.indicator_of_notMem hmem, hz hmem]
      -- Ωpos is null-measurable since p - p_a is AEStronglyMeasurable on Ω
      have hΩpos_nm : NullMeasurableSet Ωpos (volume.restrict Ω) := by
        have hmeas_q : AEMeasurable (posPart q) (volume.restrict Ω) :=
          hMemLp_qpos.aestronglyMeasurable.aemeasurable
        have hset_ae : (Ωpos : Set E2) =ᵐ[volume.restrict Ω] {z | 0 < posPart q z} := by
          filter_upwards [hpc, ae_restrict_mem hΩ.isOpen.measurableSet] with z hpc_z hzΩ
          simp only [Set.mem_ofPred_eq, Ωpos, posPart, lt_max_iff, lt_self_iff_false, or_false]
          exact ⟨fun h => (aux5_kirchhoff_pos_iff L hpc_z).2 h.2,
            fun h => ⟨hzΩ, (aux5_kirchhoff_pos_iff L hpc_z).1 h⟩⟩
        exact (hmeas_q.nullMeasurable measurableSet_Ioi).congr hset_ae.symm
      rw [h1, integral_indicator₀ hΩpos_nm, Measure.restrict_restrict₀ hΩpos_nm,
        Set.inter_eq_left.2 hΩpos_sub]
    -- 1. Lower bound: kirchhoffQ L p0 * area2 ΩH ≤ Wpos (Markov via lintegral on Ω)
    have h_lower : kirchhoffQ L p0 * area2 ΩH ≤ Wpos := by
      have hqp0_pos : 0 < kirchhoffQ L p0 := aux5_kirchhoff_pos_of_gt L hp0
      have hqp_ae : AEMeasurable (fun z => ENNReal.ofReal (posPart q z)) (volume.restrict Ω) :=
        hInt_qpos_Ω.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      have hmarkov := mul_meas_ge_le_lintegral₀ hqp_ae (ENNReal.ofReal (kirchhoffQ L p0))
      have hlint : ∫⁻ z in Ω, ENNReal.ofReal (posPart q z) = ENNReal.ofReal Wpos := by
        rw [← hWpos_eq_Ω]
        exact (ofReal_integral_eq_lintegral_ofReal hInt_qpos_Ω
          (Filter.Eventually.of_forall fun _ => le_max_right _ _)).symm
      have hmeas_le : volume ΩH ≤
          (volume.restrict Ω) {z | ENNReal.ofReal (kirchhoffQ L p0) ≤ ENNReal.ofReal (posPart q z)} := by
        rw [Measure.restrict_apply' hΩ.isOpen.measurableSet]
        refine measure_mono fun z hz => ?_
        refine ⟨?_, hz.1⟩
        refine ENNReal.ofReal_le_ofReal ?_
        exact (aux5_kirchhoff_mono L (le_trans L.pc_le_pa hp0.le) hz.2).trans (le_max_left _ _)
      have hle_enn : ENNReal.ofReal (kirchhoffQ L p0) * volume ΩH ≤ ENNReal.ofReal Wpos := by
        calc ENNReal.ofReal (kirchhoffQ L p0) * volume ΩH
            ≤ ENNReal.ofReal (kirchhoffQ L p0) *
              (volume.restrict Ω) {z | ENNReal.ofReal (kirchhoffQ L p0) ≤ ENNReal.ofReal (posPart q z)} := by
              gcongr
          _ ≤ ∫⁻ z in Ω, ENNReal.ofReal (posPart q z) := hmarkov
          _ = ENNReal.ofReal Wpos := hlint
      have hWpos_nn : 0 ≤ Wpos := integral_nonneg fun _ => le_max_right _ _
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hqp0_pos.le,
        ENNReal.toReal_ofReal hWpos_nn] at htoReal
      exact htoReal
    -- 2. First upper bound from thm2_3_positive_pressure_ceiling
    have h_ub1 : Wpos ≤ (1 / Real.sqrt (2 * Real.pi)) *
        (L.η0 * U * (area2 Ωpos) ^ ((3 : ℝ) / 2) / hMinPos ^ 2) := by
      have hbound := (h23.2 hMinPos rPos hApos hm_pos hrPos hbPos).1
      have hsq : 0 < hMinPos ^ 2 := sq_pos_of_pos hm_pos
      calc Wpos = (hMinPos ^ 2 * Wpos) / hMinPos ^ 2 := by field_simp [hsq.ne']
        _ ≤ ((1 / Real.sqrt (2 * Real.pi)) * L.η0 * U * (area2 Ωpos) ^ ((3 : ℝ) / 2)) / hMinPos ^ 2 :=
            div_le_div_of_nonneg_right hbound hsq.le
        _ = (1 / Real.sqrt (2 * Real.pi)) *
            (L.η0 * U * (area2 Ωpos) ^ ((3 : ℝ) / 2) / hMinPos ^ 2) := by ring
    -- 3. Second upper bound (Fleming–Rishel weighted)
    have h_ub2 : Wpos ≤ Real.sqrt ((3 * psiBound rPos * area2 Ωpos / Real.pi) *
        (∫ z in Ωpos, (h z)⁻¹ ^ 3) * (L.η0 ^ 2 * U ^ 2 * area2 Ωpos / hMinPos)) := by
      have hΩpos_nm : NullMeasurableSet Ωpos (volume.restrict Ω) := by
        have hmeas_q : AEMeasurable (posPart q) (volume.restrict Ω) :=
          hMemLp_qpos.aestronglyMeasurable.aemeasurable
        have hset_ae : (Ωpos : Set E2) =ᵐ[volume.restrict Ω] {z | 0 < posPart q z} := by
          filter_upwards [hpc, ae_restrict_mem hΩ.isOpen.measurableSet] with z hpc_z hzΩ
          simp only [Set.mem_ofPred_eq, Ωpos, posPart, lt_max_iff, lt_self_iff_false, or_false]
          exact ⟨fun h => (aux5_kirchhoff_pos_iff L hpc_z).2 h.2,
            fun h => ⟨hzΩ, (aux5_kirchhoff_pos_iff L hpc_z).1 h⟩⟩
        exact (hmeas_q.nullMeasurable measurableSet_Ioi).congr hset_ae.symm
      have hWpos_nn : 0 ≤ Wpos := integral_nonneg fun _ => le_max_right _ _
      -- Step A: Wpos² ≤ area2 Ωpos * ∫_{Ωpos} (posPart q)²
      have hMemLp_qpos_pos : MemLp (posPart q) 2 (volume.restrict Ωpos) :=
        hMemLp_qpos.mono_measure (Measure.restrict_mono hΩpos_sub le_rfl)
      have hCS1 : Wpos ^ 2 ≤ area2 Ωpos * ∫ z in Ωpos, (posPart q z) ^ 2 := by
        have h1 := aux5_weighted_cs (memLp_const (1 : ℝ)) hMemLp_qpos_pos
        simpa [area2, setIntegral_const, smul_eq_mul, mul_one, one_mul] using h1
      -- Step B: ∫_{Ωpos} (posPart q)² = ∫_Ω (posPart q)² ≤ (1/(4π)) (∫_{Ωpos} norm2 (gqPos z))²
      have hqsq_eq : ∫ z in Ωpos, (posPart q z) ^ 2 = ∫ z in Ω, (posPart q z) ^ 2 := by
        symm
        have h1 : ∫ z in Ω, (posPart q z) ^ 2 =
            ∫ z in Ω, Ωpos.indicator (fun z => (posPart q z) ^ 2) z := by
          refine integral_congr_ae ?_
          filter_upwards [hqpos_zero_off] with z hz
          by_cases hmem : z ∈ Ωpos
          · simp [Set.indicator_of_mem hmem]
          · simp [Set.indicator_of_notMem hmem, hz hmem]
        rw [h1, integral_indicator₀ hΩpos_nm, Measure.restrict_restrict₀ hΩpos_nm,
          Set.inter_eq_left.2 hΩpos_sub]
      have hnorm_eq : ∫ z in Ω, norm2 (gqPos z) = ∫ z in Ωpos, norm2 (gqPos z) := by
        have hzero : ∀ᵐ z ∂(volume.restrict Ω), z ∉ Ωpos → norm2 (gqPos z) = 0 := by
          filter_upwards [hpc, ae_restrict_mem hΩ.isOpen.measurableSet] with z hpc_z hzΩ hnot
          have hle : p z ≤ L.p_a := by
            by_contra hlt
            push Not at hlt
            exact hnot ⟨hzΩ, hlt⟩
          have hq_le : ¬ 0 < q z := by
            rw [aux5_kirchhoff_pos_iff L hpc_z]
            exact not_lt.2 hle
          simp [gqPos, ite_eq_right hq_le, norm2, sqNorm2]
        have h1 : ∫ z in Ω, norm2 (gqPos z) =
            ∫ z in Ω, Ωpos.indicator (fun z => norm2 (gqPos z)) z := by
          refine integral_congr_ae ?_
          filter_upwards [hzero] with z hz
          by_cases hmem : z ∈ Ωpos
          · simp [Set.indicator_of_mem hmem]
          · simp [Set.indicator_of_notMem hmem, hz hmem]
        rw [h1, integral_indicator₀ hΩpos_nm, Measure.restrict_restrict₀ hΩpos_nm,
          Set.inter_eq_left.2 hΩpos_sub]
      have hFR_bound : ∫ z in Ωpos, (posPart q z) ^ 2 ≤
          (1 / (4 * Real.pi)) * (∫ z in Ωpos, norm2 (gqPos z)) ^ 2 := by
        rw [hqsq_eq, ← hnorm_eq]
        exact hFR (posPart q) gqPos hH01'
      -- Step C: (∫_{Ωpos} norm2 (gqPos z))² ≤ (∫_{Ωpos} h³ |gqPos|²) * (∫_{Ωpos} h⁻³)
      have hh_meas_pos : AEStronglyMeasurable h (volume.restrict Ωpos) :=
        hh.aestronglyMeasurable.mono_measure (Measure.restrict_mono hΩpos_sub le_rfl)
      have hMemLp_g1 : MemLp (fun z => (gqPos z).1) 2 (volume.restrict Ωpos) :=
        hH01'.2.1.mono_measure (Measure.restrict_mono hΩpos_sub le_rfl)
      have hMemLp_g2 : MemLp (fun z => (gqPos z).2) 2 (volume.restrict Ωpos) :=
        hH01'.2.2.1.mono_measure (Measure.restrict_mono hΩpos_sub le_rfl)
      have hMemLp_norm : MemLp (fun z => norm2 (gqPos z)) 2 (volume.restrict Ωpos) := by
        have hsq_meas : AEStronglyMeasurable (fun z => norm2 (gqPos z)) (volume.restrict Ωpos) := by
          unfold norm2 sqNorm2
          exact Real.continuous_sqrt.comp_aestronglyMeasurable
            ((hMemLp_g1.aestronglyMeasurable.pow 2).add (hMemLp_g2.aestronglyMeasurable.pow 2))
        have hdom : MemLp (fun z => |(gqPos z).1| + |(gqPos z).2|) 2 (volume.restrict Ωpos) :=
          hMemLp_g1.abs.add hMemLp_g2.abs
        refine hdom.mono' hsq_meas (Filter.Eventually.of_forall fun z => ?_)
        show ‖norm2 (gqPos z)‖ ≤ |(gqPos z).1| + |(gqPos z).2|
        unfold norm2 sqNorm2
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        nlinarith [abs_nonneg (gqPos z).1, abs_nonneg (gqPos z).2,
          sq_abs (gqPos z).1, sq_abs (gqPos z).2]
      have hMemLp_h32g : MemLp (fun z => (h z) ^ ((3 : ℝ) / 2) * norm2 (gqPos z))
          2 (volume.restrict Ωpos) := by
        have hmeas : AEStronglyMeasurable (fun z => (h z) ^ ((3 : ℝ) / 2) * norm2 (gqPos z))
            (volume.restrict Ωpos) :=
          (hh_meas_pos.aemeasurable.pow_const _).aestronglyMeasurable.mul hMemLp_norm.aestronglyMeasurable
        refine (hMemLp_norm.const_mul ((rPos * hMinPos) ^ ((3 : ℝ) / 2))).mono' hmeas ?_
        filter_upwards [hbPos] with z hz
        show ‖(h z) ^ ((3 : ℝ) / 2) * norm2 (gqPos z)‖ ≤ (rPos * hMinPos) ^ ((3 : ℝ) / 2) * norm2 (gqPos z)
        have hnn_n : 0 ≤ norm2 (gqPos z) := Real.sqrt_nonneg _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hm_pos hz.1).le _),
          abs_of_nonneg hnn_n]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (lt_of_lt_of_le hm_pos hz.1).le hz.2 (by norm_num)) hnn_n
      have hMemLp_hm32 : MemLp (fun z => (h z) ^ (-(3 : ℝ) / 2)) 2 (volume.restrict Ωpos) := by
        have hmeas : AEStronglyMeasurable (fun z => (h z) ^ (-(3 : ℝ) / 2)) (volume.restrict Ωpos) :=
          (hh_meas_pos.aemeasurable.pow_const _).aestronglyMeasurable
        refine (memLp_const (hMinPos ^ (-(3 : ℝ) / 2))).mono' hmeas ?_
        filter_upwards [hbPos] with z hz
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hm_pos hz.1).le _)]
        exact Real.rpow_le_rpow_of_nonpos hm_pos hz.1 (by norm_num)
      have hCS2 : (∫ z in Ωpos, norm2 (gqPos z)) ^ 2 ≤
          (∫ z in Ωpos, (h z) ^ 3 * sqNorm2 (gqPos z)) * (∫ z in Ωpos, (h z)⁻¹ ^ 3) := by
        have h1 := aux5_weighted_cs hMemLp_h32g hMemLp_hm32
        have heq_l : ∫ z in Ωpos, (h z) ^ ((3 : ℝ) / 2) * norm2 (gqPos z) * (h z) ^ (-(3 : ℝ) / 2) =
            ∫ z in Ωpos, norm2 (gqPos z) := by
          refine integral_congr_ae ?_
          filter_upwards [hbPos] with z hz
          have hpos : 0 < h z := lt_of_lt_of_le hm_pos hz.1
          calc (h z) ^ ((3 : ℝ) / 2) * norm2 (gqPos z) * (h z) ^ (-(3 : ℝ) / 2)
              = ((h z) ^ ((3 : ℝ) / 2) * (h z) ^ (-(3 : ℝ) / 2)) * norm2 (gqPos z) := by ring
            _ = (h z) ^ (((3 : ℝ) / 2) + (-(3 : ℝ) / 2)) * norm2 (gqPos z) := by
                rw [Real.rpow_add hpos]
            _ = norm2 (gqPos z) := by norm_num
        have heq_r1 : ∫ z in Ωpos, ((h z) ^ ((3 : ℝ) / 2) * norm2 (gqPos z)) ^ 2 =
            ∫ z in Ωpos, (h z) ^ 3 * sqNorm2 (gqPos z) := by
          refine integral_congr_ae ?_
          filter_upwards [hbPos] with z hz
          have hpos : 0 < h z := lt_of_lt_of_le hm_pos hz.1
          have hpow3 : ((h z) ^ ((3 : ℝ) / 2)) ^ 2 = (h z) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
            norm_num
          have hnsq : (norm2 (gqPos z)) ^ 2 = sqNorm2 (gqPos z) :=
            Real.sq_sqrt (by unfold sqNorm2; positivity)
          rw [mul_pow, hpow3, hnsq]
        have heq_r2 : ∫ z in Ωpos, ((h z) ^ (-(3 : ℝ) / 2)) ^ 2 = ∫ z in Ωpos, (h z)⁻¹ ^ 3 := by
          refine integral_congr_ae ?_
          filter_upwards [hbPos] with z hz
          have hpos : 0 < h z := lt_of_lt_of_le hm_pos hz.1
          have hpow3 : ((h z) ^ (-(3 : ℝ) / 2)) ^ 2 = (h z) ^ (-(3 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
            norm_num
          rw [hpow3, Real.rpow_neg hpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, inv_pow]
        rw [heq_l, heq_r1, heq_r2] at h1
        exact h1
      -- Step D: ∫_{Ωpos} h³ |gqPos|² ≤ 12 η0² U² (area2 Ωpos / hMinPos) Ψ(rPos)
      obtain ⟨γ, hγ⟩ := aux5_psi_shift_exists hrPos
      have hEn : ∫ z in Ωpos, (h z) ^ 3 * sqNorm2 (gqPos z) ≤
          12 * L.η0 ^ 2 * U ^ 2 * (area2 Ωpos / hMinPos) * psiBound rPos := by
        have hid := hqplus_id (fun _ => γ * hMinPos) (|γ * hMinPos|) measurable_const (fun _ => le_rfl)
        let E := ∫ z in Ωpos, (h z) ^ 3 * sqNorm2 (gqPos z)
        have hE_nn : 0 ≤ E := by
          refine integral_nonneg_of_ae ?_
          filter_upwards [hbPos] with z hz
          exact mul_nonneg (pow_nonneg (lt_of_lt_of_le hm_pos hz.1).le 3) (by unfold sqNorm2; positivity)
        have hMemLp_a : MemLp (fun z => (h z - γ * hMinPos) * (h z) ^ (-(3 : ℝ) / 2))
            2 (volume.restrict Ωpos) := by
          have hmeas : AEStronglyMeasurable (fun z => (h z - γ * hMinPos) * (h z) ^ (-(3 : ℝ) / 2))
              (volume.restrict Ωpos) :=
            (hh_meas_pos.sub aestronglyMeasurable_const).mul
              (hh_meas_pos.aemeasurable.pow_const _).aestronglyMeasurable
          refine (memLp_const ((rPos * hMinPos + |γ * hMinPos|) * hMinPos ^ (-(3 : ℝ) / 2))).mono' hmeas ?_
          filter_upwards [hbPos] with z hz
          have hpos : 0 < h z := lt_of_lt_of_le hm_pos hz.1
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
          refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos hm_pos hz.1 (by norm_num))
            (Real.rpow_nonneg hpos.le _) (by positivity)
          have h1 : |h z - γ * hMinPos| ≤ |h z| + |γ * hMinPos| := abs_sub _ _
          rw [abs_of_nonneg hpos.le] at h1
          linarith [hz.2]
        have hMemLp_b : MemLp (fun z => (h z) ^ ((3 : ℝ) / 2) * (gqPos z).1)
            2 (volume.restrict Ωpos) := by
          have hmeas : AEStronglyMeasurable (fun z => (h z) ^ ((3 : ℝ) / 2) * (gqPos z).1)
              (volume.restrict Ωpos) :=
            (hh_meas_pos.aemeasurable.pow_const _).aestronglyMeasurable.mul hMemLp_g1.aestronglyMeasurable
          refine (hMemLp_g1.abs.const_mul ((rPos * hMinPos) ^ ((3 : ℝ) / 2))).mono' hmeas ?_
          filter_upwards [hbPos] with z hz
          have hpos : 0 < h z := lt_of_lt_of_le hm_pos hz.1
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hpos.le hz.2 (by norm_num)) (abs_nonneg _)
        have hcs := aux5_weighted_cs hMemLp_a hMemLp_b
        have hprod_eq : ∫ z in Ωpos, ((h z - γ * hMinPos) * (h z) ^ (-(3 : ℝ) / 2)) *
            ((h z) ^ ((3 : ℝ) / 2) * (gqPos z).1) =
            ∫ z in Ωpos, (h z - γ * hMinPos) * (gqPos z).1 := by
          refine integral_congr_ae ?_
          filter_upwards [hbPos] with z hz
          have hpos : 0 < h z := lt_of_lt_of_le hm_pos hz.1
          calc ((h z - γ * hMinPos) * (h z) ^ (-(3 : ℝ) / 2)) * ((h z) ^ ((3 : ℝ) / 2) * (gqPos z).1)
              = (h z - γ * hMinPos) * ((h z) ^ (-(3 : ℝ) / 2) * (h z) ^ ((3 : ℝ) / 2)) * (gqPos z).1 := by ring
            _ = (h z - γ * hMinPos) * (h z) ^ ((-(3 : ℝ) / 2) + ((3 : ℝ) / 2)) * (gqPos z).1 := by
                rw [Real.rpow_add hpos]
            _ = (h z - γ * hMinPos) * (gqPos z).1 := by norm_num
        have hb_sq_le : ∫ z in Ωpos, ((h z) ^ ((3 : ℝ) / 2) * (gqPos z).1) ^ 2 ≤ E := by
          refine integral_mono_ae (hMemLp_b.integrable_sq) ?_ ?_
          · have hMemLp_sq : Integrable (fun z => ((h z) ^ ((3 : ℝ) / 2) * norm2 (gqPos z)) ^ 2)
                (volume.restrict Ωpos) := hMemLp_h32g.integrable_sq
            refine hMemLp_sq.congr ?_
            filter_upwards [hbPos] with z hz
            have hpos : 0 < h z := lt_of_lt_of_le hm_pos hz.1
            have hpow3 : ((h z) ^ ((3 : ℝ) / 2)) ^ 2 = (h z) ^ 3 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
            have hnsq : (norm2 (gqPos z)) ^ 2 = sqNorm2 (gqPos z) :=
              Real.sq_sqrt (by unfold sqNorm2; positivity)
            rw [mul_pow, hpow3, hnsq]
          · filter_upwards [hbPos] with z hz
            have hpos : 0 < h z := lt_of_lt_of_le hm_pos hz.1
            have hpow3 : ((h z) ^ ((3 : ℝ) / 2)) ^ 2 = (h z) ^ 3 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
            rw [mul_pow, hpow3]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hpos.le 3)
            unfold sqNorm2; linarith [sq_nonneg (gqPos z).2]
        have ha_sq_le : ∫ z in Ωpos, ((h z - γ * hMinPos) * (h z) ^ (-(3 : ℝ) / 2)) ^ 2 ≤
            (area2 Ωpos / hMinPos) * (psiBound rPos / 3) := by
          have hconst_int : IntegrableOn (fun _ => hMinPos⁻¹ * (psiBound rPos / 3)) Ωpos :=
            integrableOn_const hvolΩpos.ne
          have hmono : ∫ z in Ωpos, ((h z - γ * hMinPos) * (h z) ^ (-(3 : ℝ) / 2)) ^ 2 ≤
              ∫ _ in Ωpos, hMinPos⁻¹ * (psiBound rPos / 3) := by
            refine integral_mono_ae hMemLp_a.integrable_sq hconst_int ?_
            filter_upwards [hbPos] with z hz
            have hpos : 0 < h z := lt_of_lt_of_le hm_pos hz.1
            let u := hMinPos / h z
            have hu1 : rPos⁻¹ ≤ u := by
              show rPos⁻¹ ≤ hMinPos / h z
              rw [inv_eq_one_div, div_le_div_iff₀ (by linarith : (0 : ℝ) < rPos) hpos]
              linarith [hz.2]
            have hu2 : u ≤ 1 := (div_le_one hpos).2 hz.1
            have hpt := hγ u hu1 hu2
            have heq : ((h z - γ * hMinPos) * (h z) ^ (-(3 : ℝ) / 2)) ^ 2 =
                hMinPos⁻¹ * (u * (1 - γ * u) ^ 2) := by
              have hpow3 : ((h z) ^ (-(3 : ℝ) / 2)) ^ 2 = (h z)⁻¹ ^ 3 := by
                have h1 : ((h z) ^ (-(3 : ℝ) / 2)) ^ 2 = (h z) ^ (-(3 : ℝ)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
                rw [h1, Real.rpow_neg hpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast, inv_pow]
              rw [mul_pow, hpow3]
              dsimp only [u]
              field_simp [hm_pos.ne', hpos.ne']
            rw [heq]
            exact mul_le_mul_of_nonneg_left hpt (inv_nonneg.2 hm_pos.le)
          simpa [area2, setIntegral_const, smul_eq_mul, div_eq_mul_inv, mul_assoc, mul_comm,
            mul_left_comm] using hmono
        have hEsq : E ^ 2 ≤ (12 * L.η0 ^ 2 * U ^ 2 * (area2 Ωpos / hMinPos) * psiBound rPos) * E := by
          rw [hprod_eq] at hcs
          have h1 : (∫ z in Ωpos, (h z - γ * hMinPos) * (gqPos z).1) ^ 2 ≤
              ((area2 Ωpos / hMinPos) * (psiBound rPos / 3)) * E :=
            hcs.trans (mul_le_mul ha_sq_le hb_sq_le (integral_nonneg fun _ => sq_nonneg _)
              (by have : 0 ≤ psiBound rPos := by
                    unfold psiBound; split_ifs <;> positivity
                  positivity))
          calc E ^ 2 = (6 * L.η0 * U * ∫ z in Ωpos, (h z - γ * hMinPos) * (gqPos z).1) ^ 2 := by
                dsimp only [E]; rw [hid]
            _ = 36 * L.η0 ^ 2 * U ^ 2 * (∫ z in Ωpos, (h z - γ * hMinPos) * (gqPos z).1) ^ 2 := by ring
            _ ≤ 36 * L.η0 ^ 2 * U ^ 2 * (((area2 Ωpos / hMinPos) * (psiBound rPos / 3)) * E) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (12 * L.η0 ^ 2 * U ^ 2 * (area2 Ωpos / hMinPos) * psiBound rPos) * E := by ring
        rcases eq_or_lt_of_le hE_nn with hE0 | hEpos
        · show E ≤ 12 * L.η0 ^ 2 * U ^ 2 * (area2 Ωpos / hMinPos) * psiBound rPos
          rw [← hE0]
          have : 0 ≤ psiBound rPos := by unfold psiBound; split_ifs <;> positivity
          positivity
        · nlinarith
      -- Combine Steps A, B, C, D
      have hWsq : Wpos ^ 2 ≤ (3 * psiBound rPos * area2 Ωpos / Real.pi) *
          (∫ z in Ωpos, (h z)⁻¹ ^ 3) * (L.η0 ^ 2 * U ^ 2 * area2 Ωpos / hMinPos) := by
        have hinv_nn : 0 ≤ ∫ z in Ωpos, (h z)⁻¹ ^ 3 := by
          refine integral_nonneg_of_ae ?_
          filter_upwards [hbPos] with z hz
          exact pow_nonneg (inv_nonneg.2 (lt_of_lt_of_le hm_pos hz.1).le) 3
        calc Wpos ^ 2
            ≤ area2 Ωpos * ∫ z in Ωpos, (posPart q z) ^ 2 := hCS1
          _ ≤ area2 Ωpos * ((1 / (4 * Real.pi)) * (∫ z in Ωpos, norm2 (gqPos z)) ^ 2) :=
              mul_le_mul_of_nonneg_left hFR_bound hApos.le
          _ ≤ area2 Ωpos * ((1 / (4 * Real.pi)) *
              ((∫ z in Ωpos, (h z) ^ 3 * sqNorm2 (gqPos z)) * (∫ z in Ωpos, (h z)⁻¹ ^ 3))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCS2 (by positivity)) hApos.le
          _ ≤ area2 Ωpos * ((1 / (4 * Real.pi)) *
              ((12 * L.η0 ^ 2 * U ^ 2 * (area2 Ωpos / hMinPos) * psiBound rPos) *
                (∫ z in Ωpos, (h z)⁻¹ ^ 3))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEn hinv_nn) (by positivity))
                hApos.le
          _ = (3 * psiBound rPos * area2 Ωpos / Real.pi) *
              (∫ z in Ωpos, (h z)⁻¹ ^ 3) * (L.η0 ^ 2 * U ^ 2 * area2 Ωpos / hMinPos) := by
              field_simp [Real.pi_pos.ne', hm_pos.ne']
              ring
      calc Wpos = Real.sqrt (Wpos ^ 2) := (Real.sqrt_sq hWpos_nn).symm
        _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hWsq
    -- 4. Barus specialization
    refine ⟨h_lower, h_ub1, h_ub2, ?_⟩
    intro α hB hAH_pos
    refine ⟨hhMin_le, ?_, ?_⟩
    · have hα_pos : 0 < α := hB.1
      have hq_barus : kirchhoffQ L p0 = (1 - Real.exp (-α * (p0 - L.p_a))) / α :=
        aux5_kirchhoff_barus L hB hp0
      have h1m_pos : 0 < 1 - Real.exp (-α * (p0 - L.p_a)) := by
        have : -α * (p0 - L.p_a) < 0 := by nlinarith
        linarith [Real.exp_lt_one_iff.2 this]
      have hchain : (1 - Real.exp (-α * (p0 - L.p_a))) / α * area2 ΩH ≤
          (1 / Real.sqrt (2 * Real.pi)) *
            (L.η0 * U * (area2 Ωpos) ^ ((3 : ℝ) / 2) / hMinPos ^ 2) := by
        rw [← hq_barus]; exact h_lower.trans h_ub1
      have hdenom_pos : 0 < (1 - Real.exp (-α * (p0 - L.p_a))) * area2 ΩH :=
        mul_pos h1m_pos hAH_pos
      have hsq_le : hMinPos ^ 2 ≤ (1 / Real.sqrt (2 * Real.pi)) *
          (L.η0 * α * U * (area2 Ωpos) ^ ((3 : ℝ) / 2) /
            ((1 - Real.exp (-α * (p0 - L.p_a))) * area2 ΩH)) := by
        have h1 : hMinPos ^ 2 * ((1 - Real.exp (-α * (p0 - L.p_a))) * area2 ΩH) ≤
            (1 / Real.sqrt (2 * Real.pi)) * (L.η0 * α * U * (area2 Ωpos) ^ ((3 : ℝ) / 2)) := by
          have hmul := mul_le_mul_of_nonneg_left hchain (mul_pos (sq_pos_of_pos hm_pos) hα_pos).le
          have hL : hMinPos ^ 2 * α * ((1 - Real.exp (-α * (p0 - L.p_a))) / α * area2 ΩH) =
              hMinPos ^ 2 * ((1 - Real.exp (-α * (p0 - L.p_a))) * area2 ΩH) := by
            field_simp [hα_pos.ne']
          have hR : hMinPos ^ 2 * α * ((1 / Real.sqrt (2 * Real.pi)) *
              (L.η0 * U * (area2 Ωpos) ^ ((3 : ℝ) / 2) / hMinPos ^ 2)) =
              (1 / Real.sqrt (2 * Real.pi)) * (L.η0 * α * U * (area2 Ωpos) ^ ((3 : ℝ) / 2)) := by
            field_simp [hm_pos.ne']
          linarith
        rw [mul_div_assoc', le_div_iff₀ hdenom_pos]
        linarith
      calc hMinPos = Real.sqrt (hMinPos ^ 2) := (Real.sqrt_sq hm_pos.le).symm
        _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hsq_le
    · refine Real.sqrt_le_sqrt ?_
      have hA_le : area2 Ωpos ≤ area2 Ω := by
        unfold area2
        exact ENNReal.toReal_mono hvolΩ.ne (measure_mono hΩpos_sub)
      have hpow : (area2 Ωpos) ^ ((3 : ℝ) / 2) ≤ (area2 Ω) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hApos.le hA_le (by norm_num)
      have h1m_pos : 0 < 1 - Real.exp (-α * (p0 - L.p_a)) := by
        have : -α * (p0 - L.p_a) < 0 := by nlinarith [hB.1]
        linarith [Real.exp_lt_one_iff.2 this]
      have hdenom_pos : 0 < (1 - Real.exp (-α * (p0 - L.p_a))) * area2 ΩH :=
        mul_pos h1m_pos hAH_pos
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine div_le_div_of_nonneg_right ?_ hdenom_pos.le
      exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg L.η0_pos.le hB.1.le) hU)

/-- Smooth isoviscous limit of the Barus EHL ceiling as `α ↓ 0` at fixed `Δp = p_0 - p_a > 0`. -/
theorem thm5_1_barus_isoviscous_limit
    {η0 U Apos AH Δp : ℝ} (hη : 0 < η0) (_hU : 0 ≤ U) (hAp : 0 < Apos) (hAH : 0 < AH) (hdp : 0 < Δp) :
    Tendsto (fun α : ℝ =>
      Real.sqrt ((1 / Real.sqrt (2 * Real.pi)) *
        (η0 * α * U * Apos ^ ((3 : ℝ) / 2) / ((1 - Real.exp (-α * Δp)) * AH))))
      (𝓝[>] 0)
      (𝓝 ((2 * Real.pi) ^ (-(1 : ℝ) / 4) * Real.sqrt (η0 * U * Apos ^ ((3 : ℝ) / 2) / (Δp * AH)))) := by
  have hslope : Tendsto (fun α : ℝ => (1 - Real.exp (-α * Δp)) / α) (𝓝[>] 0) (𝓝 Δp) := by
    have hd : HasDerivAt (fun α : ℝ => 1 - Real.exp (-α * Δp)) Δp 0 := by
      have h1 : HasDerivAt (fun α : ℝ => -α * Δp) (-Δp) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const Δp
      have h2 : HasDerivAt (fun α : ℝ => Real.exp (-α * Δp)) (Real.exp (-(0 : ℝ) * Δp) * (-Δp)) 0 :=
        h1.exp
      have h3 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h2
      convert h3 using 1
      simp
    have ht := hd.tendsto_slope_zero_right
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    simp [smul_eq_mul, div_eq_inv_mul]
  have hinv : Tendsto (fun α : ℝ => α / (1 - Real.exp (-α * Δp))) (𝓝[>] 0) (𝓝 Δp⁻¹) := by
    refine (hslope.inv₀ hdp.ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    rw [inv_div]
  have hinner : Tendsto (fun α : ℝ =>
      (1 / Real.sqrt (2 * Real.pi)) *
        (η0 * α * U * Apos ^ ((3 : ℝ) / 2) / ((1 - Real.exp (-α * Δp)) * AH)))
      (𝓝[>] 0)
      (𝓝 ((1 / Real.sqrt (2 * Real.pi)) * (η0 * U * Apos ^ ((3 : ℝ) / 2) / (Δp * AH)))) := by
    have hmul := hinv.const_mul
      ((1 / Real.sqrt (2 * Real.pi)) * (η0 * U * Apos ^ ((3 : ℝ) / 2) / AH))
    have htarget : (1 / Real.sqrt (2 * Real.pi)) * (η0 * U * Apos ^ ((3 : ℝ) / 2) / AH) * Δp⁻¹ =
        (1 / Real.sqrt (2 * Real.pi)) * (η0 * U * Apos ^ ((3 : ℝ) / 2) / (Δp * AH)) := by
      field_simp [hAH.ne', hdp.ne']
    rw [htarget] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    have h1m : 1 - Real.exp (-α * Δp) ≠ 0 := by
      have : -α * Δp < 0 := by nlinarith [Set.mem_Ioi.1 hα]
      linarith [Real.exp_lt_one_iff.2 this]
    field_simp [h1m, hAH.ne']
  have hsqrt := hinner.sqrt
  have hlim_eq : Real.sqrt ((1 / Real.sqrt (2 * Real.pi)) * (η0 * U * Apos ^ ((3 : ℝ) / 2) / (Δp * AH))) =
      (2 * Real.pi) ^ (-(1 : ℝ) / 4) * Real.sqrt (η0 * U * Apos ^ ((3 : ℝ) / 2) / (Δp * AH)) := by
    rw [Real.sqrt_mul (by positivity)]
    congr 1
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [Real.sqrt_eq_rpow, one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le,
      ← Real.rpow_mul h2pi.le]
    norm_num
  rwa [hlim_eq] at hsqrt

/-! ### Private helpers for Theorem 5(2) -/

private lemma aux5_cap3Inv_anti {K1 K2 : Set E2} (hsub : K1 ⊆ K2) :
    cap3Inv K2 ≤ cap3Inv K1 := by
  unfold cap3Inv
  refine le_sInf ?_
  rintro e ⟨ν, hprob, hsupp, rfl⟩
  refine sInf_le ⟨ν, hprob, ?_, rfl⟩
  exact measure_mono_null (Set.compl_subset_compl.2 hsub) hsupp

private lemma aux5_boussinesq_core {Ω : Set E2} (hΩm : MeasurableSet Ω)
    {E_star : ℝ} (hE : 0 < E_star)
    {p_ex : E2 → ℝ} (hp_nonneg : ∀ z ∈ Ω, 0 ≤ p_ex z) (hp_int : IntegrableOn p_ex Ω) :
    let W := ∫ z in Ω, p_ex z
    let Eel := elasticStrainEnergy Ω E_star p_ex
    ENNReal.ofReal (W ^ 2 / (2 * Real.pi * E_star)) * cap3Inv (closure Ω) ≤ Eel ∧
    (0 < W →
      ENNReal.ofReal (2 / W) * Eel ≤ ⨆ x ∈ Ω, boussinesqK Ω E_star p_ex x ∧
      ENNReal.ofReal (W / (Real.pi * E_star)) * cap3Inv (closure Ω) ≤
        ENNReal.ofReal (2 / W) * Eel) := by
  intro W Eel
  have hW_nn : 0 ≤ W := setIntegral_nonneg hΩm hp_nonneg
  have hEel_lb : ENNReal.ofReal (W ^ 2 / (2 * Real.pi * E_star)) * cap3Inv (closure Ω) ≤ Eel := by
    rcases eq_or_lt_of_le hW_nn with hW0 | hWpos
    · simp [← hW0]
    · let f : E2 → ℝ≥0∞ := fun z => ENNReal.ofReal (p_ex z)
      have hf_meas : AEMeasurable f (volume.restrict Ω) :=
        hp_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      let μ : Measure E2 := (volume.restrict Ω).withDensity f
      have hμ_univ : μ Set.univ = ENNReal.ofReal W := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact (ofReal_integral_eq_lintegral_ofReal hp_int
          ((ae_restrict_iff' hΩm).2 (Filter.Eventually.of_forall hp_nonneg))).symm
      have hW_ne : ENNReal.ofReal W ≠ 0 := (ENNReal.ofReal_pos.2 hWpos).ne'
      have hW_top : ENNReal.ofReal W ≠ ⊤ := ENNReal.ofReal_ne_top
      let c : ℝ≥0∞ := (ENNReal.ofReal W)⁻¹
      let ν : Measure E2 := c • μ
      have hprob : IsProbabilityMeasure ν := by
        refine ⟨?_⟩
        simp only [ν, smul_apply, smul_eq_mul, hμ_univ, c]
        exact ENNReal.inv_mul_cancel hW_ne hW_top
      have hsupp : ν (closure Ω)ᶜ = 0 := by
        simp only [ν, smul_apply, smul_eq_mul]
        have hμ0 : μ (closure Ω)ᶜ = 0 := by
          rw [withDensity_apply _ isClosed_closure.measurableSet.compl]
          have hdisj : (closure Ω)ᶜ ∩ Ω = ∅ :=
            Set.disjoint_iff_inter_eq_empty.1 (Set.disjoint_compl_left_iff_subset.2 subset_closure)
          rw [Measure.restrict_restrict isClosed_closure.measurableSet.compl, hdisj,
            Measure.restrict_empty, lintegral_zero_measure]
        simp [hμ0]
      have hcap_le : cap3Inv (closure Ω) ≤ newtonianEnergy2D ν :=
        sInf_le ⟨ν, hprob, hsupp, rfl⟩
      -- Compute newtonianEnergy2D ν
      let K : E2 → E2 → ℝ≥0∞ := fun x y => (ENNReal.ofReal (norm2 (x - y)))⁻¹
      have hK_meas : Measurable (Function.uncurry K) := by
        have hcont : Continuous (fun p : E2 × E2 => norm2 (p.1 - p.2)) := by
          unfold norm2 sqNorm2
          fun_prop
        exact (hcont.measurable.ennreal_ofReal).inv
      have hInner : ∀ x, ∫⁻ y, K x y ∂ν =
          c * ∫⁻ y in Ω, f y * K x y := by
        intro x
        have hKx : AEMeasurable (K x) (volume.restrict Ω) :=
          (hK_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
        rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul₀ hf_meas hKx,
          smul_eq_mul]
        rfl
      have hOuter_meas : AEMeasurable (fun x => ∫⁻ y in Ω, f y * K x y) (volume.restrict Ω) := by
        let f' : E2 → ℝ≥0∞ := hf_meas.mk f
        have hfm : Measurable f' := hf_meas.measurable_mk
        have hfeq : f =ᵐ[volume.restrict Ω] f' := hf_meas.ae_eq_mk
        have hmeas_g : Measurable (fun x => ∫⁻ y in Ω, f' y * K x y) := by
          exact Measurable.lintegral_prod_right' (ν := volume.restrict Ω)
            ((hfm.comp measurable_snd).mul hK_meas)
        refine hmeas_g.aemeasurable.congr ?_
        filter_upwards with x
        refine lintegral_congr_ae ?_
        filter_upwards [hfeq] with y hy
        rw [hy]
      have hIν : newtonianEnergy2D ν =
          (c * c) * ∫⁻ x in Ω, f x * (∫⁻ y in Ω, f y * K x y) := by
        unfold newtonianEnergy2D
        simp_rw [show ∀ x, ∫⁻ y, (ENNReal.ofReal (norm2 (x - y)))⁻¹ ∂ν =
            c * ∫⁻ y in Ω, f y * K x y from hInner]
        rw [lintegral_smul_measure, smul_eq_mul,
          lintegral_withDensity_eq_lintegral_mul₀ hf_meas (hOuter_meas.const_mul c)]
        have hrw : ∫⁻ x in Ω, f x * (c * ∫⁻ y in Ω, f y * K x y) =
            c * ∫⁻ x in Ω, f x * (∫⁻ y in Ω, f y * K x y) := by
          calc ∫⁻ x in Ω, f x * (c * ∫⁻ y in Ω, f y * K x y)
              = ∫⁻ x in Ω, c * (f x * ∫⁻ y in Ω, f y * K x y) := by
                refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
                ring
            _ = c * ∫⁻ x in Ω, f x * (∫⁻ y in Ω, f y * K x y) :=
                lintegral_const_mul'' c (hf_meas.mul hOuter_meas)
        rw [show (∫⁻ a in Ω, (f * fun x => c * ∫⁻ y in Ω, f y * K x y) a) =
            ∫⁻ x in Ω, f x * (c * ∫⁻ y in Ω, f y * K x y) from rfl, hrw]
        ring
      have hEel_eq : Eel = ENNReal.ofReal (1 / (2 * Real.pi * E_star)) *
          ∫⁻ x in Ω, f x * (∫⁻ y in Ω, f y * K x y) := by
        unfold Eel elasticStrainEnergy boussinesqK
        have hpull : ∫⁻ x in Ω, ENNReal.ofReal (p_ex x) * (ENNReal.ofReal (Real.pi * E_star)⁻¹ *
            ∫⁻ y in Ω, ENNReal.ofReal (p_ex y) * (ENNReal.ofReal (norm2 (x - y)))⁻¹) =
            ENNReal.ofReal (Real.pi * E_star)⁻¹ *
            ∫⁻ x in Ω, f x * (∫⁻ y in Ω, f y * K x y) := by
          calc ∫⁻ x in Ω, ENNReal.ofReal (p_ex x) * (ENNReal.ofReal (Real.pi * E_star)⁻¹ *
                ∫⁻ y in Ω, ENNReal.ofReal (p_ex y) * (ENNReal.ofReal (norm2 (x - y)))⁻¹)
              = ∫⁻ x in Ω, ENNReal.ofReal (Real.pi * E_star)⁻¹ * (f x * ∫⁻ y in Ω, f y * K x y) := by
                refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
                show f x * (ENNReal.ofReal (Real.pi * E_star)⁻¹ * ∫⁻ y in Ω, f y * K x y) =
                  ENNReal.ofReal (Real.pi * E_star)⁻¹ * (f x * ∫⁻ y in Ω, f y * K x y)
                ring
            _ = ENNReal.ofReal (Real.pi * E_star)⁻¹ *
                ∫⁻ x in Ω, f x * (∫⁻ y in Ω, f y * K x y) :=
                lintegral_const_mul'' _ (hf_meas.mul hOuter_meas)
        rw [hpull, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring
      have hscale : ENNReal.ofReal (W ^ 2 / (2 * Real.pi * E_star)) * (c * c) =
          ENNReal.ofReal (1 / (2 * Real.pi * E_star)) := by
        have h2piE : 0 < 2 * Real.pi * E_star := by positivity
        rw [show W ^ 2 / (2 * Real.pi * E_star) = (1 / (2 * Real.pi * E_star)) * (W * W) by ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hWpos.le]
        dsimp only [c]
        calc ENNReal.ofReal (1 / (2 * Real.pi * E_star)) *
              (ENNReal.ofReal W * ENNReal.ofReal W) *
              ((ENNReal.ofReal W)⁻¹ * (ENNReal.ofReal W)⁻¹)
            = ENNReal.ofReal (1 / (2 * Real.pi * E_star)) *
              ((ENNReal.ofReal W * (ENNReal.ofReal W)⁻¹) *
               (ENNReal.ofReal W * (ENNReal.ofReal W)⁻¹)) := by ring
          _ = ENNReal.ofReal (1 / (2 * Real.pi * E_star)) := by
              rw [ENNReal.mul_inv_cancel hW_ne hW_top, mul_one, mul_one]
      calc ENNReal.ofReal (W ^ 2 / (2 * Real.pi * E_star)) * cap3Inv (closure Ω)
          ≤ ENNReal.ofReal (W ^ 2 / (2 * Real.pi * E_star)) * newtonianEnergy2D ν := by gcongr
        _ = (ENNReal.ofReal (W ^ 2 / (2 * Real.pi * E_star)) * (c * c)) *
            ∫⁻ x in Ω, f x * (∫⁻ y in Ω, f y * K x y) := by rw [hIν, ← mul_assoc]
        _ = Eel := by rw [hscale, ← hEel_eq]
  refine ⟨hEel_lb, fun hWpos => ?_⟩
  constructor
  · have hlint : ∫⁻ x in Ω, ENNReal.ofReal (p_ex x) = ENNReal.ofReal W :=
      (ofReal_integral_eq_lintegral_ofReal hp_int
        ((ae_restrict_iff' hΩm).2 (Filter.Eventually.of_forall hp_nonneg))).symm
    have hEel_le : Eel ≤ ENNReal.ofReal (W / 2) * ⨆ x ∈ Ω, boussinesqK Ω E_star p_ex x := by
      unfold Eel elasticStrainEnergy
      have h1 : ∫⁻ x in Ω, ENNReal.ofReal (p_ex x) * boussinesqK Ω E_star p_ex x ≤
          ∫⁻ x in Ω, ENNReal.ofReal (p_ex x) * (⨆ z ∈ Ω, boussinesqK Ω E_star p_ex z) := by
        refine setLIntegral_mono_ae' hΩm (Filter.Eventually.of_forall fun x hx => ?_)
        have hle : boussinesqK Ω E_star p_ex x ≤ ⨆ z ∈ Ω, boussinesqK Ω E_star p_ex z :=
          le_biSup (fun z => boussinesqK Ω E_star p_ex z) hx
        gcongr
      rw [lintegral_mul_const'' _ hp_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
        hlint] at h1
      calc ENNReal.ofReal (1 / 2) * ∫⁻ x in Ω, ENNReal.ofReal (p_ex x) * boussinesqK Ω E_star p_ex x
          ≤ ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal W * ⨆ x ∈ Ω, boussinesqK Ω E_star p_ex x) := by gcongr
        _ = (ENNReal.ofReal (1 / 2) * ENNReal.ofReal W) *
            ⨆ x ∈ Ω, boussinesqK Ω E_star p_ex x := by rw [mul_assoc]
        _ = ENNReal.ofReal (W / 2) * ⨆ x ∈ Ω, boussinesqK Ω E_star p_ex x := by
            rw [← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring
    calc ENNReal.ofReal (2 / W) * Eel
        ≤ ENNReal.ofReal (2 / W) * (ENNReal.ofReal (W / 2) * ⨆ x ∈ Ω, boussinesqK Ω E_star p_ex x) := by
          gcongr
      _ = (ENNReal.ofReal (2 / W) * ENNReal.ofReal (W / 2)) *
          ⨆ x ∈ Ω, boussinesqK Ω E_star p_ex x := by rw [mul_assoc]
      _ = ⨆ x ∈ Ω, boussinesqK Ω E_star p_ex x := by
          rw [← ENNReal.ofReal_mul (by positivity),
            show (2 / W) * (W / 2) = 1 by field_simp [hWpos.ne'], ENNReal.ofReal_one, one_mul]
  · calc ENNReal.ofReal (W / (Real.pi * E_star)) * cap3Inv (closure Ω)
        = ENNReal.ofReal (2 / W) *
          (ENNReal.ofReal (W ^ 2 / (2 * Real.pi * E_star)) * cap3Inv (closure Ω)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp [hWpos.ne']
      _ ≤ ENNReal.ofReal (2 / W) * Eel := by gcongr

private lemma aux5_openDisk_eq_complex_ball (R : ℝ) (hR : 0 < R) :
    openDisk2D R = Complex.equivRealProdCLM.toHomeomorph '' Metric.ball (0 : ℂ) R := by
  ext ⟨x, y⟩
  simp only [openDisk2D, sqNorm2, Set.mem_ofPred_eq, Set.mem_image, Metric.mem_ball, dist_zero_right]
  constructor
  · intro hxy
    refine ⟨⟨x, y⟩, ?_, rfl⟩
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsq : x * x + y * y < R ^ 2 := by nlinarith
    calc Real.sqrt (x * x + y * y) < Real.sqrt (R ^ 2) :=
          Real.sqrt_lt_sqrt (by nlinarith) hsq
      _ = R := Real.sqrt_sq hR.le
  · rintro ⟨w, hw, heq⟩
    have hx : w.re = x := congrArg Prod.fst heq
    have hy : w.im = y := congrArg Prod.snd heq
    rw [← hx, ← hy]
    have hsq : ‖w‖ ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w]) hw
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    linarith

private lemma aux5_closedDisk_eq_complex_closedBall (R : ℝ) (_hR : 0 < R) :
    closedDisk2D (0, 0) R = Complex.equivRealProdCLM.toHomeomorph '' Metric.closedBall (0 : ℂ) R := by
  ext ⟨x, y⟩
  simp only [closedDisk2D, norm2, sqNorm2, Prod.sub_def, sub_zero, Set.mem_ofPred_eq,
    Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hxy
    refine ⟨⟨x, y⟩, ?_, rfl⟩
    rw [Complex.norm_def, Complex.normSq_apply]
    simpa [sq] using hxy
  · rintro ⟨w, hw, heq⟩
    have hx : w.re = x := congrArg Prod.fst heq
    have hy : w.im = y := congrArg Prod.snd heq
    rw [← hx, ← hy]
    rw [Complex.norm_def, Complex.normSq_apply] at hw
    simpa [sq] using hw

private lemma aux5_area_openDisk (R : ℝ) (hR : 0 < R) :
    area2 (openDisk2D R) = Real.pi * R ^ 2 := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' openDisk2D R = Metric.ball (0 : ℂ) R := by
    ext w
    simp only [Set.mem_preimage, Complex.measurableEquivRealProd_apply, openDisk2D, sqNorm2,
      Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    constructor
    · intro hxy
      rw [Complex.norm_def, Complex.normSq_apply]
      calc Real.sqrt (w.re * w.re + w.im * w.im) < Real.sqrt (R ^ 2) :=
            Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
        _ = R := Real.sqrt_sq hR.le
    · intro hw
      have hsq : ‖w‖ ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w]) hw
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      linarith
  have hvol : volume (openDisk2D R) = volume (Metric.ball (0 : ℂ) R) := by
    rw [← hpre]
    exact (Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv (openDisk2D R)).symm
  unfold area2 Measure.real
  rw [hvol, Complex.volume_ball]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
    ENNReal.coe_toReal]
  change R ^ 2 * Real.pi = Real.pi * R ^ 2
  ring

private lemma aux5_closure_openDisk (R : ℝ) (hR : 0 < R) :
    closure (openDisk2D R) = closedDisk2D (0, 0) R := by
  rw [aux5_openDisk_eq_complex_ball R hR, aux5_closedDisk_eq_complex_closedBall R hR]
  rw [← Complex.equivRealProdCLM.toHomeomorph.image_closure, closure_ball (0 : ℂ) hR.ne']

/-- **Theorem 5(2) (3D Boussinesq–Newtonian capacity elastic energy and deflection floor,
eqs. (28)–(29)):** -/
theorem thm5_2_boussinesq_capacity_floor
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {E_star R_circ : ℝ} (hE : 0 < E_star) (hRc : 0 < R_circ)
    (hJung : HasJung2D Ω R_circ)
    (hDiskCap : ∀ x₀ : E2, HasDiskCap3 x₀ R_circ)
    {p_ex : E2 → ℝ} (hp_nonneg : ∀ z ∈ Ω, 0 ≤ p_ex z)
    (hp_int : IntegrableOn p_ex Ω) :
    let W := ∫ z in Ω, p_ex z
    let Eel := elasticStrainEnergy Ω E_star p_ex
    ENNReal.ofReal (W ^ 2 / (2 * Real.pi * E_star)) * cap3Inv (closure Ω) ≤ Eel ∧
    ENNReal.ofReal (W ^ 2 / (4 * E_star * R_circ)) ≤
      ENNReal.ofReal (W ^ 2 / (2 * Real.pi * E_star)) * cap3Inv (closure Ω) ∧
    ENNReal.ofReal (Real.sqrt 3 * W ^ 2 / (4 * E_star * planarDiam Ω)) ≤
      ENNReal.ofReal (W ^ 2 / (4 * E_star * R_circ)) ∧
    (0 < W →
      let supK := ⨆ x ∈ Ω, boussinesqK Ω E_star p_ex x
      ENNReal.ofReal (2 / W) * Eel ≤ supK ∧
      ENNReal.ofReal (W / (Real.pi * E_star)) * cap3Inv (closure Ω) ≤ ENNReal.ofReal (2 / W) * Eel ∧
      ENNReal.ofReal (W / (2 * E_star * R_circ)) ≤
        ENNReal.ofReal (W / (Real.pi * E_star)) * cap3Inv (closure Ω) ∧
      ENNReal.ofReal (Real.sqrt 3 * W / (2 * E_star * planarDiam Ω)) ≤
        ENNReal.ofReal (W / (2 * E_star * R_circ))) := by
  intro W Eel
  obtain ⟨hEel_lb, hWpos_part⟩ := aux5_boussinesq_core hΩ.isOpen.measurableSet hE hp_nonneg hp_int
  rcases hJung with ⟨⟨x₀, hsub⟩, hRc_le⟩
  have hcap_ge : ENNReal.ofReal (Real.pi / (2 * R_circ)) ≤ cap3Inv (closure Ω) := by
    rw [← hDiskCap x₀ hRc]
    exact aux5_cap3Inv_anti hsub
  have hdiam_pos : 0 < planarDiam Ω := by
    have hsqrt3 : 0 < Real.sqrt 3 := by positivity
    have h1 : R_circ * Real.sqrt 3 ≤ planarDiam Ω := (le_div_iff₀ hsqrt3).1 hRc_le
    nlinarith
  have hRc_bound : Real.sqrt 3 / planarDiam Ω ≤ 1 / R_circ := by
    rw [div_le_div_iff₀ hdiam_pos hRc, one_mul, mul_comm]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 3)).1 hRc_le
  refine ⟨hEel_lb, ?_, ?_, ?_⟩
  · calc ENNReal.ofReal (W ^ 2 / (4 * E_star * R_circ))
        = ENNReal.ofReal (W ^ 2 / (2 * Real.pi * E_star)) *
          ENNReal.ofReal (Real.pi / (2 * R_circ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [Real.pi_pos.ne', hE.ne', hRc.ne']
          ring
      _ ≤ ENNReal.ofReal (W ^ 2 / (2 * Real.pi * E_star)) * cap3Inv (closure Ω) := by gcongr
  · refine ENNReal.ofReal_le_ofReal ?_
    have hmul := mul_le_mul_of_nonneg_left hRc_bound (by positivity : 0 ≤ W ^ 2 / (4 * E_star))
    calc Real.sqrt 3 * W ^ 2 / (4 * E_star * planarDiam Ω)
        = (W ^ 2 / (4 * E_star)) * (Real.sqrt 3 / planarDiam Ω) := by ring
      _ ≤ (W ^ 2 / (4 * E_star)) * (1 / R_circ) := hmul
      _ = W ^ 2 / (4 * E_star * R_circ) := by ring
  · intro hWpos
    obtain ⟨hsup, hcap_Eel⟩ := hWpos_part hWpos
    refine ⟨hsup, hcap_Eel, ?_, ?_⟩
    · calc ENNReal.ofReal (W / (2 * E_star * R_circ))
          = ENNReal.ofReal (W / (Real.pi * E_star)) *
            ENNReal.ofReal (Real.pi / (2 * R_circ)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp [Real.pi_pos.ne', hE.ne', hRc.ne']
        _ ≤ ENNReal.ofReal (W / (Real.pi * E_star)) * cap3Inv (closure Ω) := by gcongr
    · refine ENNReal.ofReal_le_ofReal ?_
      have hmul := mul_le_mul_of_nonneg_left hRc_bound (by positivity : 0 ≤ W / (2 * E_star))
      calc Real.sqrt 3 * W / (2 * E_star * planarDiam Ω)
          = (W / (2 * E_star)) * (Real.sqrt 3 / planarDiam Ω) := by ring
        _ ≤ (W / (2 * E_star)) * (1 / R_circ) := hmul
        _ = W / (2 * E_star * R_circ) := by ring

/-- **Theorem 5(2) Ellipse & circular disk specializations + Barus pairing:** -/
theorem thm5_2_boussinesq_specializations
    {E_star : ℝ} (hE : 0 < E_star) :
    (∀ (a b : ℝ) (Ω : Set E2) (p_ex : E2 → ℝ),
      MeasurableSet Ω →
      0 < b → b ≤ a → closure Ω = closedEllipse2D a b →
      HasEllipseCap3 a b →
      (∀ z ∈ Ω, 0 ≤ p_ex z) → IntegrableOn p_ex Ω →
      let W := ∫ z in Ω, p_ex z
      0 < W →
      ENNReal.ofReal (completeEllipticK (Real.sqrt (1 - b ^ 2 / a ^ 2)) * W / (Real.pi * E_star * a)) ≤
        ⨆ x ∈ Ω, boussinesqK Ω E_star p_ex x) ∧
    (∀ (R : ℝ) (p_ex : E2 → ℝ),
      0 < R → HasDiskCap3 (0, 0) R →
      (∀ z ∈ openDisk2D R, 0 ≤ p_ex z) → IntegrableOn p_ex (openDisk2D R) →
      let W := ∫ z in openDisk2D R, p_ex z
      0 < W →
      ENNReal.ofReal (Real.sqrt Real.pi * W / (2 * E_star * Real.sqrt (area2 (openDisk2D R)))) ≤
        ⨆ x ∈ openDisk2D R, boussinesqK (openDisk2D R) E_star p_ex x) ∧
    (∀ (Ω : Set E2) (p_ex : E2 → ℝ) (Δp : ℝ),
      MeasurableSet Ω →
      0 < Δp → (∀ z ∈ Ω, 0 ≤ p_ex z) → IntegrableOn p_ex Ω →
      let ΩH := {z ∈ Ω | Δp ≤ p_ex z}
      0 < area2 ΩH →
      Δp * area2 ΩH ≤ ∫ z in Ω, p_ex z ∧ 0 < ∫ z in Ω, p_ex z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b Ω p_ex hΩm hb hba hcl hEll hp_nn hp_int W hWpos
    obtain ⟨_, hpos⟩ := aux5_boussinesq_core hΩm hE hp_nn hp_int
    obtain ⟨h1, h2⟩ := hpos hWpos
    have hcap : cap3Inv (closure Ω) =
        ENNReal.ofReal (completeEllipticK (Real.sqrt (1 - b ^ 2 / a ^ 2)) / a) := by
      rw [hcl]; exact hEll hb hba
    have ha : 0 < a := lt_of_lt_of_le hb hba
    have hK_nn : 0 ≤ completeEllipticK (Real.sqrt (1 - b ^ 2 / a ^ 2)) := by
      unfold completeEllipticK
      refine intervalIntegral.integral_nonneg (by positivity) fun θ _ => by positivity
    calc ENNReal.ofReal (completeEllipticK (Real.sqrt (1 - b ^ 2 / a ^ 2)) * W / (Real.pi * E_star * a))
        = ENNReal.ofReal (W / (Real.pi * E_star)) *
          ENNReal.ofReal (completeEllipticK (Real.sqrt (1 - b ^ 2 / a ^ 2)) / a) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ = ENNReal.ofReal (W / (Real.pi * E_star)) * cap3Inv (closure Ω) := by rw [hcap]
      _ ≤ ⨆ x ∈ Ω, boussinesqK Ω E_star p_ex x := h2.trans h1
  · intro R p_ex hR hDisk hp_nn hp_int W hWpos
    have hopen : IsOpen (openDisk2D R) := by
      unfold openDisk2D sqNorm2
      exact isOpen_lt (by fun_prop) continuous_const
    obtain ⟨_, hpos⟩ := aux5_boussinesq_core hopen.measurableSet hE hp_nn hp_int
    obtain ⟨h1, h2⟩ := hpos hWpos
    have hcap : cap3Inv (closure (openDisk2D R)) = ENNReal.ofReal (Real.pi / (2 * R)) := by
      rw [aux5_closure_openDisk R hR]; exact hDisk hR
    have harea : Real.sqrt (area2 (openDisk2D R)) = Real.sqrt Real.pi * R := by
      rw [aux5_area_openDisk R hR, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hR.le]
    calc ENNReal.ofReal (Real.sqrt Real.pi * W / (2 * E_star * Real.sqrt (area2 (openDisk2D R))))
        = ENNReal.ofReal (W / (Real.pi * E_star)) * ENNReal.ofReal (Real.pi / (2 * R)) := by
          rw [harea, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
          field_simp [hsqpi, Real.pi_pos.ne', hE.ne', hR.ne']
      _ = ENNReal.ofReal (W / (Real.pi * E_star)) * cap3Inv (closure (openDisk2D R)) := by rw [hcap]
      _ ≤ ⨆ x ∈ openDisk2D R, boussinesqK (openDisk2D R) E_star p_ex x := h2.trans h1
  · intro Ω p_ex Δp hΩm hdp hp_nn hp_int ΩH hAH_pos
    have hp_ae : AEMeasurable (fun z => ENNReal.ofReal (p_ex z)) (volume.restrict Ω) :=
      hp_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hmarkov := mul_meas_ge_le_lintegral₀ hp_ae (ENNReal.ofReal Δp)
    have hlint : ∫⁻ z in Ω, ENNReal.ofReal (p_ex z) = ENNReal.ofReal (∫ z in Ω, p_ex z) :=
      (ofReal_integral_eq_lintegral_ofReal hp_int
        ((ae_restrict_iff' hΩm).2 (Filter.Eventually.of_forall hp_nn))).symm
    have hmeas_le : volume ΩH ≤
        (volume.restrict Ω) {z | ENNReal.ofReal Δp ≤ ENNReal.ofReal (p_ex z)} := by
      rw [Measure.restrict_apply' hΩm]
      refine measure_mono fun z hz => ⟨ENNReal.ofReal_le_ofReal hz.2, hz.1⟩
    have hle_enn : ENNReal.ofReal Δp * volume ΩH ≤ ENNReal.ofReal (∫ z in Ω, p_ex z) :=
      (by gcongr : ENNReal.ofReal Δp * volume ΩH ≤ ENNReal.ofReal Δp * _).trans (hmarkov.trans hlint.le)
    have hW_nn : 0 ≤ ∫ z in Ω, p_ex z := setIntegral_nonneg hΩm hp_nn
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hdp.le, ENNReal.toReal_ofReal hW_nn] at htoReal
    exact ⟨htoReal, lt_of_lt_of_le (mul_pos hdp hAH_pos) htoReal⟩

/-! ### Private helpers for Theorem 5(3) -/

private lemma aux5_grad2_contDiffOn {Ω : Set E2} (hΩ : IsOpen Ω) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) :
    ContDiffOn ℝ 1 (grad2 f) Ω := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) Ω :=
    hf.fderiv_of_isOpen hΩ (by norm_num)
  have h1 : ContDiffOn ℝ 1 (fun z => (fderiv ℝ f z) ((1 : ℝ), (0 : ℝ))) Ω :=
    hfd.clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ 1 (fun z => (fderiv ℝ f z) ((0 : ℝ), (1 : ℝ))) Ω :=
    hfd.clm_apply contDiffOn_const
  have heq : Set.EqOn (grad2 f)
      (fun z => ((fderiv ℝ f z) (1, 0), (fderiv ℝ f z) (0, 1))) Ω := by
    intro z hz
    have hdiff : DifferentiableAt ℝ f z := (hf.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hz)
    have hx : HasDerivAt (fun x : ℝ => f (x, z.2)) ((fderiv ℝ f z) (1, 0)) z.1 := by
      have hlin : HasDerivAt (fun x : ℝ => (x, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
        (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
      exact hdiff.hasFDerivAt.comp_hasDerivAt z.1 hlin
    have hy : HasDerivAt (fun y : ℝ => f (z.1, y)) ((fderiv ℝ f z) (0, 1)) z.2 := by
      have hlin : HasDerivAt (fun y : ℝ => (z.1, y)) ((0 : ℝ), (1 : ℝ)) z.2 :=
        (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
      exact hdiff.hasFDerivAt.comp_hasDerivAt z.2 hlin
    exact Prod.ext hx.deriv hy.deriv
  exact (h1.prodMk h2).congr heq

private lemma aux5_partial_x_hasDerivAt {Ω : Set E2} (hΩ : IsOpen Ω) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) {z : E2} (hz : z ∈ Ω) :
    HasDerivAt (fun x : ℝ => f (x, z.2)) (grad2 f z).1 z.1 := by
  have hdiff : DifferentiableAt ℝ f z :=
    (hf.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hz)
  have hlin : HasDerivAt (fun x : ℝ => (x, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have hd : HasDerivAt (fun x : ℝ => f (x, z.2)) ((fderiv ℝ f z) (1, 0)) z.1 :=
    hdiff.hasFDerivAt.comp_hasDerivAt z.1 hlin
  simpa [grad2, hd.deriv] using hd

private lemma aux5_partial_y_hasDerivAt {Ω : Set E2} (hΩ : IsOpen Ω) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) {z : E2} (hz : z ∈ Ω) :
    HasDerivAt (fun y : ℝ => f (z.1, y)) (grad2 f z).2 z.2 := by
  have hdiff : DifferentiableAt ℝ f z :=
    (hf.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hz)
  have hlin : HasDerivAt (fun y : ℝ => (z.1, y)) ((0 : ℝ), (1 : ℝ)) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have hd : HasDerivAt (fun y : ℝ => f (z.1, y)) ((fderiv ℝ f z) (0, 1)) z.2 :=
    hdiff.hasFDerivAt.comp_hasDerivAt z.2 hlin
  simpa [grad2, hd.deriv] using hd

private lemma aux5_poly_integrals :
    (∫ ζ in (0 : ℝ)..1, (polyP0 ζ) ^ 2 = 12) ∧
    (∫ ζ in (0 : ℝ)..1, (polyP1 ζ) ^ 2 = 6 / 5) ∧
    (∫ ζ in (0 : ℝ)..1, polyP1 ζ * polyP2 ζ = 3 / 5) ∧
    (∫ ζ in (0 : ℝ)..1, (polyP2 ζ) ^ 2 = 24 / 5) ∧
    (∫ ζ in (0 : ℝ)..1, 2 * polyP0 ζ * polyR1 ζ = -6 / 5) ∧
    (∫ ζ in (0 : ℝ)..1, 2 * polyP0 ζ * polyR2 ζ = -42 / 5) ∧
    (∫ ζ in (0 : ℝ)..1, (polyR1 ζ) ^ 2 = 12 / 35) ∧
    (∫ ζ in (0 : ℝ)..1, 2 * polyR1 ζ * polyR2 ζ = 12 / 35) ∧
    (∫ ζ in (0 : ℝ)..1, (polyR2 ζ) ^ 2 = 108 / 35) := by
  have hint_poly : ∀ (f F : ℝ → ℝ),
      (∀ ζ, HasDerivAt F (f ζ) ζ) → Continuous f →
      ∫ ζ in (0 : ℝ)..1, f ζ = F 1 - F 0 := fun f F hd hc =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ζ _ => hd ζ) (hc.intervalIntegrable 0 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hint_poly _ (fun ζ => 36 * ζ - 72 * ζ ^ 2 + 48 * ζ ^ 3) (fun ζ => ?_) (by unfold polyP0; fun_prop)).trans (by norm_num)
    have h := (((hasDerivAt_id' ζ).const_mul 36).fun_sub ((hasDerivAt_pow 2 ζ).const_mul 72)).fun_add ((hasDerivAt_pow 3 ζ).const_mul 48)
    convert h using 1; unfold polyP0; ring
  · refine (hint_poly _ (fun ζ => 12 * ζ ^ 3 - 18 * ζ ^ 4 + (36 / 5) * ζ ^ 5) (fun ζ => ?_) (by unfold polyP1; fun_prop)).trans (by norm_num)
    have h := (((hasDerivAt_pow 3 ζ).const_mul 12).fun_sub ((hasDerivAt_pow 4 ζ).const_mul 18)).fun_add ((hasDerivAt_pow 5 ζ).const_mul (36 / 5))
    convert h using 1; unfold polyP1; ring
  · refine (hint_poly _ (fun ζ => 24 * ζ ^ 3 - 45 * ζ ^ 4 + (108 / 5) * ζ ^ 5) (fun ζ => ?_) (by unfold polyP1 polyP2; fun_prop)).trans (by norm_num)
    have h := (((hasDerivAt_pow 3 ζ).const_mul 24).fun_sub ((hasDerivAt_pow 4 ζ).const_mul 45)).fun_add ((hasDerivAt_pow 5 ζ).const_mul (108 / 5))
    convert h using 1; unfold polyP1 polyP2; ring
  · refine (hint_poly _ (fun ζ => 48 * ζ ^ 3 - 108 * ζ ^ 4 + (324 / 5) * ζ ^ 5) (fun ζ => ?_) (by unfold polyP2; fun_prop)).trans (by norm_num)
    have h := (((hasDerivAt_pow 3 ζ).const_mul 48).fun_sub ((hasDerivAt_pow 4 ζ).const_mul 108)).fun_add ((hasDerivAt_pow 5 ζ).const_mul (324 / 5))
    convert h using 1; unfold polyP2; ring
  · refine (hint_poly _ (fun ζ => 24 * ζ ^ 3 - 54 * ζ ^ 4 + (144 / 5) * ζ ^ 5) (fun ζ => ?_) (by unfold polyP0 polyR1; fun_prop)).trans (by norm_num)
    have h := (((hasDerivAt_pow 3 ζ).const_mul 24).fun_sub ((hasDerivAt_pow 4 ζ).const_mul 54)).fun_add ((hasDerivAt_pow 5 ζ).const_mul (144 / 5))
    convert h using 1; unfold polyP0 polyR1; ring
  · refine (hint_poly _ (fun ζ => -48 * ζ ^ 3 + 126 * ζ ^ 4 - (432 / 5) * ζ ^ 5) (fun ζ => ?_) (by unfold polyP0 polyR2; fun_prop)).trans (by norm_num)
    have h := (((hasDerivAt_pow 3 ζ).const_mul (-48)).fun_add ((hasDerivAt_pow 4 ζ).const_mul 126)).fun_sub ((hasDerivAt_pow 5 ζ).const_mul (432 / 5))
    convert h using 1; unfold polyP0 polyR2; ring
  · refine (hint_poly _ (fun ζ => (36 / 5) * ζ ^ 5 - 12 * ζ ^ 6 + (36 / 7) * ζ ^ 7) (fun ζ => ?_) (by unfold polyR1; fun_prop)).trans (by norm_num)
    have h := (((hasDerivAt_pow 5 ζ).const_mul (36 / 5)).fun_sub ((hasDerivAt_pow 6 ζ).const_mul 12)).fun_add ((hasDerivAt_pow 7 ζ).const_mul (36 / 7))
    convert h using 1; unfold polyR1; ring
  · refine (hint_poly _ (fun ζ => -(144 / 5) * ζ ^ 5 + 60 * ζ ^ 6 - (216 / 7) * ζ ^ 7) (fun ζ => ?_) (by unfold polyR1 polyR2; fun_prop)).trans (by norm_num)
    have h := (((hasDerivAt_pow 5 ζ).const_mul (-(144 / 5))).fun_add ((hasDerivAt_pow 6 ζ).const_mul 60)).fun_sub ((hasDerivAt_pow 7 ζ).const_mul (216 / 7))
    convert h using 1; unfold polyR1 polyR2; ring
  · refine (hint_poly _ (fun ζ => (144 / 5) * ζ ^ 5 - 72 * ζ ^ 6 + (324 / 7) * ζ ^ 7) (fun ζ => ?_) (by unfold polyR2; fun_prop)).trans (by norm_num)
    have h := (((hasDerivAt_pow 5 ζ).const_mul (144 / 5)).fun_sub ((hasDerivAt_pow 6 ζ).const_mul 72)).fun_add ((hasDerivAt_pow 7 ζ).const_mul (324 / 7))
    convert h using 1; unfold polyR2; ring

private lemma aux5_squeeze_pointwise
    {Ω : Set E2} (hΩ : IsOpen Ω)
    {h : E2 → ℝ} {Q : E2 → E2} {η V : ℝ}
    (hh_cont : ContDiffOn ℝ 2 h Ω) (hh_pos : ∀ z ∈ Ω, 0 < h z)
    (hQ_cont : ContDiffOn ℝ 1 Q Ω)
    (hQ_div : ∀ z ∈ Ω, (grad2 (fun w => (Q w).1) z).1 + (grad2 (fun w => (Q w).2) z).2 = V)
    {z : E2} (hz : z ∈ Ω) (t : ℝ) :
    let v := squeezeTrialVel h Q V
    let J := jac3 v (z, t)
    let ζ := t / h z
    let A := squeezeMatA h Q z
    let B := squeezeMatB h Q z
    let As := symPart2 A
    let Bs := symPart2 B
    let qv := squeezeVecQ h Q z
    let w1 := squeezeVecW1 h Q V z
    let w2 := squeezeVecW2 h Q z
    trace3 J = 0 ∧
    2 * η * frobSq3 (symPart3 J) =
      η * ((polyP0 ζ) ^ 2 * sqNorm2 qv +
        2 * ((polyP1 ζ) ^ 2 * (frobSq2 As + (trace2 A) ^ 2) -
          2 * (polyP1 ζ * polyP2 ζ) * (matInner2 As Bs + trace2 A * trace2 B) +
          (polyP2 ζ) ^ 2 * (frobSq2 Bs + (trace2 B) ^ 2)) +
        (2 * polyP0 ζ * polyR1 ζ) * dot2 qv w1 +
        (2 * polyP0 ζ * polyR2 ζ) * dot2 qv w2 +
        (polyR1 ζ) ^ 2 * sqNorm2 w1 +
        (2 * polyR1 ζ * polyR2 ζ) * dot2 w1 w2 +
        (polyR2 ζ) ^ 2 * sqNorm2 w2) := by
  intro v J ζ A B As Bs qv w1 w2
  have hHpos : 0 < h z := hh_pos z hz
  have hHne : h z ≠ 0 := hHpos.ne'
  have hh1 : ContDiffOn ℝ 1 h Ω := hh_cont.of_le (by norm_num)
  have hQ1_c : ContDiffOn ℝ 1 (fun w => (Q w).1) Ω := contDiffOn_fst.comp hQ_cont (Set.mapsTo_univ _ _)
  have hQ2_c : ContDiffOn ℝ 1 (fun w => (Q w).2) Ω := contDiffOn_snd.comp hQ_cont (Set.mapsTo_univ _ _)
  have hα_c : ContDiffOn ℝ 1 (squeezeAlpha h Q) Ω := by
    unfold squeezeAlpha dot2
    have hgh := aux5_grad2_contDiffOn hΩ hh_cont
    have hgh1 : ContDiffOn ℝ 1 (fun w => (grad2 h w).1) Ω := contDiffOn_fst.comp hgh (Set.mapsTo_univ _ _)
    have hgh2 : ContDiffOn ℝ 1 (fun w => (grad2 h w).2) Ω := contDiffOn_snd.comp hgh (Set.mapsTo_univ _ _)
    exact ((hQ1_c.mul hgh1).add (hQ2_c.mul hgh2)).div hh1 (fun w hw => (hh_pos w hw).ne')
  -- Partial derivatives at z
  have hh_x := aux5_partial_x_hasDerivAt hΩ hh1 hz
  have hh_y := aux5_partial_y_hasDerivAt hΩ hh1 hz
  have hQ1_x := aux5_partial_x_hasDerivAt hΩ hQ1_c hz
  have hQ1_y := aux5_partial_y_hasDerivAt hΩ hQ1_c hz
  have hQ2_x := aux5_partial_x_hasDerivAt hΩ hQ2_c hz
  have hQ2_y := aux5_partial_y_hasDerivAt hΩ hQ2_c hz
  have hα_x := aux5_partial_x_hasDerivAt hΩ hα_c hz
  have hα_y := aux5_partial_y_hasDerivAt hΩ hα_c hz
  -- Helper for ∂_s ((f s / H s) * 6 * (t / H s) * (1 - t / H s))
  have hhor_deriv : ∀ {f H : ℝ → ℝ} {s f' H' : ℝ},
      H s ≠ 0 → HasDerivAt f f' s → HasDerivAt H H' s →
      HasDerivAt (fun u => (6 * f u / H u) * (t / H u) * (1 - t / H u))
        ((f' / H s) * polyP1 (t / H s) - (f s * H' / (H s) ^ 2) * polyP2 (t / H s)) s := by
    intro f H s f' H' hne hf hH
    have hζ : HasDerivAt (fun u => t / H u) (-(t * H') / (H s) ^ 2) s := by
      have h1 := (hasDerivAt_const s t).fun_div hH hne
      convert h1 using 1; ring
    have hfH : HasDerivAt (fun u => 6 * f u / H u) ((6 * f' * H s - 6 * f s * H') / (H s) ^ 2) s :=
      (hf.const_mul 6).fun_div hH hne
    have h1m : HasDerivAt (fun u => 1 - t / H u) (t * H' / (H s) ^ 2) s := by
      have h1 := (hasDerivAt_const s (1 : ℝ)).fun_sub hζ
      convert h1 using 1; ring
    have hprod := (hfH.fun_mul hζ).fun_mul h1m
    convert hprod using 1
    unfold polyP1 polyP2
    field_simp [hne]
    ring
  -- Helper for ∂_s (-V * (3 (t/H)^2 - 2 (t/H)^3) + 6 * a s * (t/H)^2 * (1 - t/H))
  have hver_deriv : ∀ {a H : ℝ → ℝ} {s a' H' : ℝ},
      H s ≠ 0 → HasDerivAt a a' s → HasDerivAt H H' s →
      HasDerivAt (fun u => -V * (3 * (t / H u) ^ 2 - 2 * (t / H u) ^ 3) +
          6 * a u * (t / H u) ^ 2 * (1 - t / H u))
        (((V / H s) * H' + a') * polyR1 (t / H s) + (a s / H s * H') * polyR2 (t / H s)) s := by
    intro a H s a' H' hne ha hH
    have hζ : HasDerivAt (fun u => t / H u) (-(t * H') / (H s) ^ 2) s := by
      have h1 := (hasDerivAt_const s t).fun_div hH hne
      convert h1 using 1; ring
    have hζ2 : HasDerivAt (fun u => (t / H u) ^ 2) (2 * (t / H s) * (-(t * H') / (H s) ^ 2)) s := by
      have h1 := hζ.fun_pow 2; convert h1 using 1; norm_num
    have hζ3 : HasDerivAt (fun u => (t / H u) ^ 3) (3 * (t / H s) ^ 2 * (-(t * H') / (H s) ^ 2)) s := by
      have h1 := hζ.fun_pow 3; convert h1 using 1
    have h1m : HasDerivAt (fun u => 1 - t / H u) (t * H' / (H s) ^ 2) s := by
      have h1 := (hasDerivAt_const s (1 : ℝ)).fun_sub hζ
      convert h1 using 1; ring
    have hp1 := ((hζ2.const_mul 3).fun_sub (hζ3.const_mul 2)).const_mul (-V)
    have hp2 := ((ha.const_mul 6).fun_mul hζ2).fun_mul h1m
    have hsum := hp1.fun_add hp2
    convert hsum using 1
    unfold polyR1 polyR2
    field_simp [hne]
    ring
  -- All 9 entries of J = jac3 v (z, t)
  have hJ00 : J 0 0 = A 0 0 * polyP1 ζ - B 0 0 * polyP2 ζ := by
    have hd := (hhor_deriv hHne hQ1_x hh_x).deriv
    change deriv (fun x => (6 * (Q (x, z.2)).1 / h (x, z.2)) * (t / h (x, z.2)) * (1 - t / h (x, z.2))) z.1 = _
    rw [hd]
    simp only [A, B, squeezeMatA, squeezeMatB, ζ, div_eq_mul_inv, ite_true]
    ring
  have hJ01 : J 0 1 = A 0 1 * polyP1 ζ - B 0 1 * polyP2 ζ := by
    have hd := (hhor_deriv hHne hQ1_y hh_y).deriv
    change deriv (fun y => (6 * (Q (z.1, y)).1 / h (z.1, y)) * (t / h (z.1, y)) * (1 - t / h (z.1, y))) z.2 = _
    rw [hd]
    simp only [A, B, squeezeMatA, squeezeMatB, ζ, div_eq_mul_inv, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    ring
  have hJ10 : J 1 0 = A 1 0 * polyP1 ζ - B 1 0 * polyP2 ζ := by
    have hd := (hhor_deriv hHne hQ2_x hh_x).deriv
    change deriv (fun x => (6 * (Q (x, z.2)).2 / h (x, z.2)) * (t / h (x, z.2)) * (1 - t / h (x, z.2))) z.1 = _
    rw [hd]
    simp only [A, B, squeezeMatA, squeezeMatB, ζ, div_eq_mul_inv, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    ring
  have hJ11 : J 1 1 = A 1 1 * polyP1 ζ - B 1 1 * polyP2 ζ := by
    have hd := (hhor_deriv hHne hQ2_y hh_y).deriv
    change deriv (fun y => (6 * (Q (z.1, y)).2 / h (z.1, y)) * (t / h (z.1, y)) * (1 - t / h (z.1, y))) z.2 = _
    rw [hd]
    simp only [A, B, squeezeMatA, squeezeMatB, ζ, div_eq_mul_inv, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    ring
  have hJ02 : J 0 2 = qv.1 * polyP0 ζ := by
    change deriv (fun s => (6 * (Q z).1 / h z) * (s / h z) * (1 - s / h z)) t = _
    have hs : HasDerivAt (fun s => s / h z) (1 / h z) t := (hasDerivAt_id t).div_const (h z)
    have h1m : HasDerivAt (fun s => 1 - s / h z) (-(1 / h z)) t := by
      have h1 := (hasDerivAt_const t (1 : ℝ)).fun_sub hs; convert h1 using 1; ring
    have hd := ((hs.const_mul (6 * (Q z).1 / h z)).fun_mul h1m).deriv
    rw [hd]
    simp only [qv, squeezeVecQ, polyP0, ζ]
    field_simp [hHne]; ring
  have hJ12 : J 1 2 = qv.2 * polyP0 ζ := by
    change deriv (fun s => (6 * (Q z).2 / h z) * (s / h z) * (1 - s / h z)) t = _
    have hs : HasDerivAt (fun s => s / h z) (1 / h z) t := (hasDerivAt_id t).div_const (h z)
    have h1m : HasDerivAt (fun s => 1 - s / h z) (-(1 / h z)) t := by
      have h1 := (hasDerivAt_const t (1 : ℝ)).fun_sub hs; convert h1 using 1; ring
    have hd := ((hs.const_mul (6 * (Q z).2 / h z)).fun_mul h1m).deriv
    rw [hd]
    simp only [qv, squeezeVecQ, polyP0, ζ]
    field_simp [hHne]; ring
  have hJ20 : J 2 0 = w1.1 * polyR1 ζ + w2.1 * polyR2 ζ := by
    have hd := (hver_deriv hHne hα_x hh_x).deriv
    change deriv (fun x => -V * (3 * (t / h (x, z.2)) ^ 2 - 2 * (t / h (x, z.2)) ^ 3) +
      6 * squeezeAlpha h Q (x, z.2) * (t / h (x, z.2)) ^ 2 * (1 - t / h (x, z.2))) z.1 = _
    rw [hd]; rfl
  have hJ21 : J 2 1 = w1.2 * polyR1 ζ + w2.2 * polyR2 ζ := by
    have hd := (hver_deriv hHne hα_y hh_y).deriv
    change deriv (fun y => -V * (3 * (t / h (z.1, y)) ^ 2 - 2 * (t / h (z.1, y)) ^ 3) +
      6 * squeezeAlpha h Q (z.1, y) * (t / h (z.1, y)) ^ 2 * (1 - t / h (z.1, y))) z.2 = _
    rw [hd]; rfl
  have hJ22 : J 2 2 = -(trace2 A * polyP1 ζ - trace2 B * polyP2 ζ) := by
    change deriv (fun s => -V * (3 * (s / h z) ^ 2 - 2 * (s / h z) ^ 3) +
      6 * squeezeAlpha h Q z * (s / h z) ^ 2 * (1 - s / h z)) t = _
    have hs : HasDerivAt (fun s => s / h z) (1 / h z) t := (hasDerivAt_id t).div_const (h z)
    have hs2 : HasDerivAt (fun s => (s / h z) ^ 2) (2 * (t / h z) * (1 / h z)) t := by
      have h1 := hs.fun_pow 2; convert h1 using 1; norm_num
    have hs3 : HasDerivAt (fun s => (s / h z) ^ 3) (3 * (t / h z) ^ 2 * (1 / h z)) t := by
      have h1 := hs.fun_pow 3; convert h1 using 1
    have h1m : HasDerivAt (fun s => 1 - s / h z) (-(1 / h z)) t := by
      have h1 := (hasDerivAt_const t (1 : ℝ)).fun_sub hs; convert h1 using 1; ring
    have hp1 := ((hs2.const_mul 3).fun_sub (hs3.const_mul 2)).const_mul (-V)
    have hp2 := (hs2.const_mul (6 * squeezeAlpha h Q z)).fun_mul h1m
    rw [(hp1.fun_add hp2).deriv]
    have htrA : trace2 A = V / h z := by
      simp only [trace2, A, squeezeMatA, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      have hd := hQ_div z hz
      field_simp [hHne]; linarith
    have htrB : trace2 B = squeezeAlpha h Q z / h z := by
      simp only [trace2, B, squeezeMatB, squeezeAlpha, dot2, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      field_simp [hHne]
    rw [htrA, htrB]
    unfold polyP1 polyP2
    dsimp only [ζ]
    field_simp [hHne]; ring
  constructor
  · unfold trace3
    rw [hJ00, hJ11, hJ22]
    unfold trace2
    ring
  · dsimp only [As, Bs]
    unfold frobSq3 matInner3 symPart3 frobSq2 matInner2 symPart2 sqNorm2 dot2
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue,
      hJ00, hJ01, hJ02, hJ10, hJ11, hJ12, hJ20, hJ21, hJ22]
    unfold trace2
    ring

/-- **Theorem 5(3a) (Non-perturbative Helmholtz 3D Stokes finite-slope squeeze bound, eq. (31)):** -/
theorem thm5_3_stokes_squeeze_bound
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {h : E2 → ℝ} {Q : E2 → E2} {η V F_sq : ℝ}
    (_hη : 0 < η) (_hV : 0 < V)
    (hh_cont : ContDiffOn ℝ 2 h Ω) (hh_pos : ∀ z ∈ Ω, 0 < h z)
    (hQ_cont : ContDiffOn ℝ 1 Q Ω)
    (hQ_div : ∀ z ∈ Ω, (grad2 (fun w => (Q w).1) z).1 + (grad2 (fun w => (Q w).2) z).2 = V)
    (hInt : IntegrableOn
      (fun p => frobSq3 (symPart3 (jac3 (squeezeTrialVel h Q V) p))) (squeezeDomain Ω h))
    (hHelm : HasHelmholtzSqueezeMin Ω h η V F_sq) :
    F_sq * V ≤ ∫ z in Ω, helmholtzSqueezeIntegrand η V h Q z := by
  let v := squeezeTrialVel h Q V
  have hh1 : ContDiffOn ℝ 1 h Ω := hh_cont.of_le (by norm_num)
  have hQ1_c : ContDiffOn ℝ 1 (fun w => (Q w).1) Ω := contDiffOn_fst.comp hQ_cont (Set.mapsTo_univ _ _)
  have hQ2_c : ContDiffOn ℝ 1 (fun w => (Q w).2) Ω := contDiffOn_snd.comp hQ_cont (Set.mapsTo_univ _ _)
  have hα_c : ContDiffOn ℝ 1 (squeezeAlpha h Q) Ω := by
    unfold squeezeAlpha dot2
    have hgh := aux5_grad2_contDiffOn hΩ.isOpen hh_cont
    have hgh1 : ContDiffOn ℝ 1 (fun w => (grad2 h w).1) Ω := contDiffOn_fst.comp hgh (Set.mapsTo_univ _ _)
    have hgh2 : ContDiffOn ℝ 1 (fun w => (grad2 h w).2) Ω := contDiffOn_snd.comp hgh (Set.mapsTo_univ _ _)
    exact ((hQ1_c.mul hgh1).add (hQ2_c.mul hgh2)).div hh1 (fun w hw => (hh_pos w hw).ne')
  -- Regularity of v on the cylinder {p : E3 | p.1 ∈ Ω}
  let cyl : Set E3 := {p : E3 | p.1 ∈ Ω}
  have hv_cyl : ContDiffOn ℝ 1 v cyl := by
    have hmap : Set.MapsTo (Prod.fst : E3 → E2) cyl Ω := fun _ hp => hp
    have hh_p : ContDiffOn ℝ 1 (fun p : E3 => h p.1) cyl := hh1.comp contDiffOn_fst hmap
    have hQ1_p : ContDiffOn ℝ 1 (fun p : E3 => (Q p.1).1) cyl := hQ1_c.comp contDiffOn_fst hmap
    have hQ2_p : ContDiffOn ℝ 1 (fun p : E3 => (Q p.1).2) cyl := hQ2_c.comp contDiffOn_fst hmap
    have hα_p : ContDiffOn ℝ 1 (fun p : E3 => squeezeAlpha h Q p.1) cyl := hα_c.comp contDiffOn_fst hmap
    have hζ_p : ContDiffOn ℝ 1 (fun p : E3 => p.2 / h p.1) cyl :=
      contDiffOn_snd.div hh_p (fun p hp => (hh_pos p.1 hp).ne')
    have h1m_p : ContDiffOn ℝ 1 (fun p : E3 => 1 - p.2 / h p.1) cyl := contDiffOn_const.sub hζ_p
    have hv1 : ContDiffOn ℝ 1 (fun p : E3 => (6 * (Q p.1).1 / h p.1) * (p.2 / h p.1) * (1 - p.2 / h p.1)) cyl :=
      (((contDiffOn_const.mul hQ1_p).div hh_p (fun p hp => (hh_pos p.1 hp).ne')).mul hζ_p).mul h1m_p
    have hv2 : ContDiffOn ℝ 1 (fun p : E3 => (6 * (Q p.1).2 / h p.1) * (p.2 / h p.1) * (1 - p.2 / h p.1)) cyl :=
      (((contDiffOn_const.mul hQ2_p).div hh_p (fun p hp => (hh_pos p.1 hp).ne')).mul hζ_p).mul h1m_p
    have hvz : ContDiffOn ℝ 1 (fun p : E3 =>
        -V * (3 * (p.2 / h p.1) ^ 2 - 2 * (p.2 / h p.1) ^ 3) +
        6 * squeezeAlpha h Q p.1 * (p.2 / h p.1) ^ 2 * (1 - p.2 / h p.1)) cyl :=
      (contDiffOn_const.mul ((contDiffOn_const.mul (hζ_p.pow 2)).sub (contDiffOn_const.mul (hζ_p.pow 3)))).add
        (((contDiffOn_const.mul hα_p).mul (hζ_p.pow 2)).mul h1m_p)
    exact (hv1.prodMk hv2).prodMk hvz
  have hv_cont : ContinuousOn v {p : E3 | p.1 ∈ Ω ∧ 0 ≤ p.2 ∧ p.2 ≤ h p.1} :=
    (hv_cyl.continuousOn).mono (fun _ hp => hp.1)
  have hv_c1 : ContDiffOn ℝ 1 v (squeezeDomain Ω h) :=
    hv_cyl.mono (fun _ hp => hp.1)
  have hv_div : ∀ p ∈ squeezeDomain Ω h, trace3 (jac3 v p) = 0 := fun p hp =>
    (aux5_squeeze_pointwise hΩ.isOpen hh_cont hh_pos hQ_cont hQ_div hp.1 p.2 (η := η)).1
  have hv_bot : ∀ z ∈ Ω, v (z, 0) = ((0, 0), 0) := by
    intro z _; simp [v, squeezeTrialVel]
  have hv_top : ∀ z ∈ Ω, v (z, h z) = ((0, 0), -V) := by
    intro z hz
    simp only [v, squeezeTrialVel, div_self (hh_pos z hz).ne']
    ext <;> ring
  have hbound : F_sq * V ≤ 2 * η * ∫ p in squeezeDomain Ω h, frobSq3 (symPart3 (jac3 v p)) :=
    hHelm v hv_cont hv_c1 hv_div hv_bot hv_top hInt
  -- Evaluate the 3D integral via Fubini on squeezeDomain Ω h
  have hdom_open : IsOpen (squeezeDomain Ω h) := by
    have h1 : IsOpen {p : E3 | p.1 ∈ Ω} := hΩ.isOpen.preimage continuous_fst
    have h2 : IsOpen {p : E3 | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have h3 : IsOpen {p : E3 | p.1 ∈ Ω ∧ p.2 < h p.1} := by
      have hc : ContinuousOn (fun p : E3 => h p.1 - p.2) {p : E3 | p.1 ∈ Ω} :=
        (hh1.continuousOn.comp continuousOn_fst (fun _ hp => hp)).sub continuousOn_snd
      have hopen := hc.isOpen_inter_preimage h1 (isOpen_Ioi (a := (0 : ℝ)))
      have heq3 : {p : E3 | p.1 ∈ Ω} ∩ (fun p : E3 => h p.1 - p.2) ⁻¹' Set.Ioi (0 : ℝ) =
          {p : E3 | p.1 ∈ Ω ∧ p.2 < h p.1} := by
        ext p; simp [sub_pos]
      rwa [heq3] at hopen
    have heq : squeezeDomain Ω h = {p : E3 | p.1 ∈ Ω ∧ p.2 < h p.1} ∩ {p : E3 | 0 < p.2} := by
      ext p; simp [squeezeDomain]; tauto
    rw [heq]; exact h3.inter h2
  let f3 : E3 → ℝ := fun p => 2 * η * frobSq3 (symPart3 (jac3 v p))
  have hf3_int : Integrable ((squeezeDomain Ω h).indicator f3) volume := by
    rw [integrable_indicator_iff hdom_open.measurableSet]
    exact hInt.const_mul (2 * η)
  have hfub : 2 * η * ∫ p in squeezeDomain Ω h, frobSq3 (symPart3 (jac3 v p)) =
      ∫ z in Ω, ∫ t in Set.Ioo 0 (h z), f3 (z, t) := by
    rw [← integral_const_mul, ← integral_indicator hdom_open.measurableSet]
    change ∫ p : E2 × ℝ, (squeezeDomain Ω h).indicator f3 p ∂(volume.prod volume) = _
    rw [integral_prod _ hf3_int]
    rw [← integral_indicator hΩ.isOpen.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : z ∈ Ω
    · rw [Set.indicator_of_mem hz]
      have hslice : (fun t => (squeezeDomain Ω h).indicator f3 (z, t)) =
          (Set.Ioo 0 (h z)).indicator (fun t => f3 (z, t)) := by
        ext t
        by_cases ht : t ∈ Set.Ioo 0 (h z)
        · have hmem : (z, t) ∈ squeezeDomain Ω h := ⟨hz, ht.1, ht.2⟩
          rw [Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
        · have hnot : (z, t) ∉ squeezeDomain Ω h := fun hp => ht ⟨hp.2.1, hp.2.2⟩
          rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnot]
      rw [hslice, integral_indicator measurableSet_Ioo]
    · rw [Set.indicator_of_notMem hz]
      have hzero : (fun t : ℝ => (squeezeDomain Ω h).indicator f3 (z, t)) = fun _ : ℝ => (0 : ℝ) := by
        ext t
        have hnot : (z, t) ∉ squeezeDomain Ω h := fun hp => hz hp.1
        exact Set.indicator_of_notMem hnot f3
      rw [hzero, integral_zero]
  -- Evaluate the inner 1D integral for each z ∈ Ω
  have hinner : ∀ z ∈ Ω, ∫ t in Set.Ioo 0 (h z), f3 (z, t) = helmholtzSqueezeIntegrand η V h Q z := by
    intro z hz
    have hHpos : 0 < h z := hh_pos z hz
    have hIoo : ∫ t in Set.Ioo (0 : ℝ) (h z), f3 (z, t) = ∫ t in (0 : ℝ)..(h z), f3 (z, t) := by
      rw [intervalIntegral.integral_of_le hHpos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hIoo]
    have hpt : ∀ t, f3 (z, t) =
        η * ((polyP0 (t / h z)) ^ 2 * sqNorm2 (squeezeVecQ h Q z) +
          2 * ((polyP1 (t / h z)) ^ 2 * (frobSq2 (symPart2 (squeezeMatA h Q z)) + (trace2 (squeezeMatA h Q z)) ^ 2) -
            2 * (polyP1 (t / h z) * polyP2 (t / h z)) *
              (matInner2 (symPart2 (squeezeMatA h Q z)) (symPart2 (squeezeMatB h Q z)) +
                trace2 (squeezeMatA h Q z) * trace2 (squeezeMatB h Q z)) +
            (polyP2 (t / h z)) ^ 2 * (frobSq2 (symPart2 (squeezeMatB h Q z)) + (trace2 (squeezeMatB h Q z)) ^ 2)) +
          (2 * polyP0 (t / h z) * polyR1 (t / h z)) * dot2 (squeezeVecQ h Q z) (squeezeVecW1 h Q V z) +
          (2 * polyP0 (t / h z) * polyR2 (t / h z)) * dot2 (squeezeVecQ h Q z) (squeezeVecW2 h Q z) +
          (polyR1 (t / h z)) ^ 2 * sqNorm2 (squeezeVecW1 h Q V z) +
          (2 * polyR1 (t / h z) * polyR2 (t / h z)) * dot2 (squeezeVecW1 h Q V z) (squeezeVecW2 h Q z) +
          (polyR2 (t / h z)) ^ 2 * sqNorm2 (squeezeVecW2 h Q z)) :=
      fun t => (aux5_squeeze_pointwise hΩ.isOpen hh_cont hh_pos hQ_cont hQ_div hz t).2
    let A := squeezeMatA h Q z
    let B := squeezeMatB h Q z
    let As := symPart2 A
    let Bs := symPart2 B
    let qv := squeezeVecQ h Q z
    let w1 := squeezeVecW1 h Q V z
    let w2 := squeezeVecW2 h Q z
    let c0 := sqNorm2 qv
    let c1 := frobSq2 As + (trace2 A) ^ 2
    let c2 := matInner2 As Bs + trace2 A * trace2 B
    let c3 := frobSq2 Bs + (trace2 B) ^ 2
    let c4 := dot2 qv w1
    let c5 := dot2 qv w2
    let c6 := sqNorm2 w1
    let c7 := dot2 w1 w2
    let c8 := sqNorm2 w2
    let g : ℝ → ℝ := fun ζ =>
      η * ((polyP0 ζ) ^ 2 * c0 +
        2 * ((polyP1 ζ) ^ 2 * c1 - 2 * (polyP1 ζ * polyP2 ζ) * c2 + (polyP2 ζ) ^ 2 * c3) +
        (2 * polyP0 ζ * polyR1 ζ) * c4 + (2 * polyP0 ζ * polyR2 ζ) * c5 +
        (polyR1 ζ) ^ 2 * c6 + (2 * polyR1 ζ * polyR2 ζ) * c7 + (polyR2 ζ) ^ 2 * c8)
    have hchange : ∫ t in (0 : ℝ)..(h z), f3 (z, t) = h z * ∫ ζ in (0 : ℝ)..1, g ζ := by
      have hsub := intervalIntegral.integral_comp_div (f := g) (a := (0 : ℝ)) (b := h z) hHpos.ne'
      simp only [zero_div, div_self hHpos.ne', smul_eq_mul] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun t _ => hpt t
    rw [hchange]
    obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8⟩ := aux5_poly_integrals
    have hgi : ∫ ζ in (0 : ℝ)..1, g ζ =
        η * (12 * c0 + 2 * ((6 / 5) * c1 - 2 * (3 / 5) * c2 + (24 / 5) * c3) +
          (-6 / 5) * c4 + (-42 / 5) * c5 + (12 / 35) * c6 + (12 / 35) * c7 + (108 / 35) * c8) := by
      have hc : ∀ (f : ℝ → ℝ), Continuous f → IntervalIntegrable f volume 0 1 :=
        fun f hf => hf.intervalIntegrable 0 1
      have h0 : IntervalIntegrable (fun ζ => (polyP0 ζ) ^ 2 * c0) volume 0 1 := hc _ (by unfold polyP0; fun_prop)
      have h1 : IntervalIntegrable (fun ζ => (polyP1 ζ) ^ 2 * c1) volume 0 1 := hc _ (by unfold polyP1; fun_prop)
      have h2 : IntervalIntegrable (fun ζ => 2 * (polyP1 ζ * polyP2 ζ) * c2) volume 0 1 := hc _ (by unfold polyP1 polyP2; fun_prop)
      have h3 : IntervalIntegrable (fun ζ => (polyP2 ζ) ^ 2 * c3) volume 0 1 := hc _ (by unfold polyP2; fun_prop)
      have h4 : IntervalIntegrable (fun ζ => (2 * polyP0 ζ * polyR1 ζ) * c4) volume 0 1 := hc _ (by unfold polyP0 polyR1; fun_prop)
      have h5 : IntervalIntegrable (fun ζ => (2 * polyP0 ζ * polyR2 ζ) * c5) volume 0 1 := hc _ (by unfold polyP0 polyR2; fun_prop)
      have h6 : IntervalIntegrable (fun ζ => (polyR1 ζ) ^ 2 * c6) volume 0 1 := hc _ (by unfold polyR1; fun_prop)
      have h7 : IntervalIntegrable (fun ζ => (2 * polyR1 ζ * polyR2 ζ) * c7) volume 0 1 := hc _ (by unfold polyR1 polyR2; fun_prop)
      have h8 : IntervalIntegrable (fun ζ => (polyR2 ζ) ^ 2 * c8) volume 0 1 := hc _ (by unfold polyR2; fun_prop)
      have h123 : IntervalIntegrable (fun ζ => 2 * ((polyP1 ζ) ^ 2 * c1 - 2 * (polyP1 ζ * polyP2 ζ) * c2 + (polyP2 ζ) ^ 2 * c3)) volume 0 1 :=
        ((h1.sub h2).add h3).const_mul 2
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (((((h0.add h123).add h4).add h5).add h6).add h7) h8,
        intervalIntegral.integral_add ((((h0.add h123).add h4).add h5).add h6) h7,
        intervalIntegral.integral_add (((h0.add h123).add h4).add h5) h6,
        intervalIntegral.integral_add ((h0.add h123).add h4) h5,
        intervalIntegral.integral_add (h0.add h123) h4,
        intervalIntegral.integral_add h0 h123,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (h1.sub h2) h3,
        intervalIntegral.integral_sub h1 h2]
      simp_rw [intervalIntegral.integral_mul_const]
      rw [show (∫ ζ in (0 : ℝ)..1, 2 * (polyP1 ζ * polyP2 ζ)) = 2 * ∫ ζ in (0 : ℝ)..1, polyP1 ζ * polyP2 ζ from
        intervalIntegral.integral_const_mul 2 _]
      rw [i0, i1, i2, i3, i4, i5, i6, i7, i8]
    rw [hgi]
    have hq_sq : h z * (12 * c0) = 12 * sqNorm2 (Q z) / (h z) ^ 3 := by
      simp only [c0, qv, squeezeVecQ, sqNorm2]
      field_simp [hHpos.ne']
    unfold helmholtzSqueezeIntegrand
    dsimp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, A, B, As, Bs, qv, w1, w2] at hq_sq ⊢
    have hq_sq' : η * (h z * (12 * sqNorm2 (squeezeVecQ h Q z))) =
        12 * η * sqNorm2 (Q z) / (h z) ^ 3 := by
      rw [hq_sq]; ring
    linarith
  have heq_int : ∫ z in Ω, ∫ t in Set.Ioo 0 (h z), f3 (z, t) =
      ∫ z in Ω, helmholtzSqueezeIntegrand η V h Q z :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet hinner
  linarith [hbound, hfub, heq_int]

private lemma aux5_isBounded_openDisk (R : ℝ) (hR : 0 < R) :
    Bornology.IsBounded (openDisk2D R) := by
  have hsub : openDisk2D R ⊆ Set.Ioo (-R) R ×ˢ Set.Ioo (-R) R := by
    intro z hz
    simp only [openDisk2D, sqNorm2, Set.mem_ofPred_eq] at hz
    have hx : z.1 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg z.2]
    have hy : z.2 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg z.1]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  exact ((Metric.isBounded_Ioo (-R) R).prod (Metric.isBounded_Ioo (-R) R)).subset hsub

private lemma aux5_integral_sqNorm2_openDisk (R : ℝ) (hR : 0 < R) :
    ∫ z in openDisk2D R, sqNorm2 z = Real.pi * R ^ 4 / 2 := by
  have hopen : IsOpen (openDisk2D R) := by
    unfold openDisk2D sqNorm2; exact isOpen_lt (by fun_prop) continuous_const
  have hcont : Continuous (sqNorm2 : E2 → ℝ) := by unfold sqNorm2; fun_prop
  have hnn : ∀ z, 0 ≤ sqNorm2 z := fun z => by unfold sqNorm2; positivity
  -- Layer-cake formula: ∫_{B_R} sqNorm2 = (∫⁻_{B_R} ofReal (sqNorm2)).toReal
  have htoReal : ∫ z in openDisk2D R, sqNorm2 z =
      (∫⁻ z in openDisk2D R, ENNReal.ofReal (sqNorm2 z)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
      hcont.aestronglyMeasurable]
  rw [htoReal]
  have hlayer : ∫⁻ z in openDisk2D R, ENNReal.ofReal (sqNorm2 z) =
      ∫⁻ t in Set.Ioi (0 : ℝ), (volume.restrict (openDisk2D R)) {z | t < sqNorm2 z} := by
    simpa [Set.mem_Ioi] using
      lintegral_eq_lintegral_meas_lt (μ := volume.restrict (openDisk2D R))
        (Filter.Eventually.of_forall hnn) hcont.aemeasurable
  rw [hlayer]
  have hslice_vol : ∀ t : ℝ, 0 < t →
      (volume.restrict (openDisk2D R)) {z | t < sqNorm2 z} =
        if t < R ^ 2 then ENNReal.ofReal (Real.pi * R ^ 2 - Real.pi * t) else 0 := by
    intro t ht
    rw [Measure.restrict_apply' hopen.measurableSet]
    by_cases hlt : t < R ^ 2
    · simp only [hlt, ite_true]
      let r := Real.sqrt t
      have hr : 0 < r := Real.sqrt_pos.2 ht
      have hset : {z | t < sqNorm2 z} ∩ openDisk2D R = openDisk2D R \ closedDisk2D (0, 0) r := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, closedDisk2D, norm2,
          Prod.sub_def, sub_zero, not_le]
        constructor
        · rintro ⟨hz1, hz2⟩
          refine ⟨hz2, ?_⟩
          exact Real.sqrt_lt_sqrt ht.le hz1
        · rintro ⟨hz2, hz1⟩
          refine ⟨?_, hz2⟩
          have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (sqNorm2 z)]) hz1
          rw [Real.sq_sqrt ht.le, Real.sq_sqrt (hnn z)] at hsq
          exact hsq
      have hsub : closedDisk2D (0, 0) r ⊆ openDisk2D R := by
        intro z hz
        simp only [closedDisk2D, norm2, Prod.sub_def, sub_zero, Set.mem_ofPred_eq] at hz
        have hsq : sqNorm2 z ≤ t := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2
          rwa [Real.sq_sqrt (hnn z), Real.sq_sqrt ht.le] at this
        exact lt_of_le_of_lt hsq hlt
      have hvol_closed : volume (closedDisk2D (0, 0) r) = ENNReal.ofReal (Real.pi * t) := by
        have hpre : Complex.measurableEquivRealProd ⁻¹' closedDisk2D (0, 0) r =
            Metric.closedBall (0 : ℂ) r := by
          ext w
          simp only [Set.mem_preimage, Complex.measurableEquivRealProd_apply, closedDisk2D, norm2,
            sqNorm2, Prod.sub_def, sub_zero, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
          rw [Complex.norm_def, Complex.normSq_apply]
          simp [sq]
        have h1 : volume (closedDisk2D (0, 0) r) = volume (Metric.closedBall (0 : ℂ) r) := by
          rw [← hpre]
          exact (Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv _).symm
        rw [h1, Complex.volume_closedBall]
        rw [ENNReal.ofReal_mul Real.pi_pos.le, ← Real.sq_sqrt ht.le, ENNReal.ofReal_pow hr.le]
        change ENNReal.ofReal r ^ 2 * ↑NNReal.pi = ENNReal.ofReal Real.pi * ENNReal.ofReal r ^ 2
        rw [mul_comm]; congr 1
        exact (ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le).symm
      have hvol_open : volume (openDisk2D R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
        have hpre : Complex.measurableEquivRealProd ⁻¹' openDisk2D R = Metric.ball (0 : ℂ) R := by
          ext w
          simp only [Set.mem_preimage, Complex.measurableEquivRealProd_apply, openDisk2D, sqNorm2,
            Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
          constructor
          · intro hxy
            rw [Complex.norm_def, Complex.normSq_apply]
            calc Real.sqrt (w.re * w.re + w.im * w.im) < Real.sqrt (R ^ 2) :=
                  Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
              _ = R := Real.sqrt_sq hR.le
          · intro hw
            have hsq : ‖w‖ ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w]) hw
            rw [Complex.sq_norm, Complex.normSq_apply] at hsq
            linarith
        have h1 : volume (openDisk2D R) = volume (Metric.ball (0 : ℂ) R) := by
          rw [← hpre]
          exact (Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv _).symm
        rw [h1, Complex.volume_ball]
        rw [ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hR.le]
        change ENNReal.ofReal R ^ 2 * ↑NNReal.pi = ENNReal.ofReal Real.pi * ENNReal.ofReal R ^ 2
        rw [mul_comm]; congr 1
        exact (ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le).symm
      have hclosed_m : NullMeasurableSet (closedDisk2D (0, 0) r) volume := by
        have : IsClosed (closedDisk2D (0, 0) r) := by
          unfold closedDisk2D norm2 sqNorm2; exact isClosed_le (by fun_prop) continuous_const
        exact this.measurableSet.nullMeasurableSet
      rw [hset, measure_sdiff hsub hclosed_m (by rw [hvol_closed]; exact ENNReal.ofReal_ne_top),
        hvol_open, hvol_closed, ← ENNReal.ofReal_sub _ (by positivity)]
    · simp only [hlt, ite_false]
      have hempty : {z | t < sqNorm2 z} ∩ openDisk2D R = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, openDisk2D, Set.mem_empty_iff_false,
          iff_false, not_and, not_lt]
        intro hz1; linarith
      rw [hempty, measure_empty]
  have hlint_eq : ∫⁻ t in Set.Ioi (0 : ℝ), (volume.restrict (openDisk2D R)) {z | t < sqNorm2 z} =
      ∫⁻ t in Set.Ioo (0 : ℝ) (R ^ 2), ENNReal.ofReal (Real.pi * R ^ 2 - Real.pi * t) := by
    have h1 : ∫⁻ t in Set.Ioi (0 : ℝ), (volume.restrict (openDisk2D R)) {z | t < sqNorm2 z} =
        ∫⁻ t in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) (R ^ 2)).indicator
          (fun t => ENNReal.ofReal (Real.pi * R ^ 2 - Real.pi * t)) t := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hslice_vol t ht]
      by_cases hlt : t < R ^ 2
      · have hmem : t ∈ Set.Ioo (0 : ℝ) (R ^ 2) := ⟨ht, hlt⟩
        simp only [hlt, ite_true, Set.indicator_of_mem hmem]
      · have hnot : t ∉ Set.Ioo (0 : ℝ) (R ^ 2) := fun h => hlt h.2
        simp only [hlt, ite_false, Set.indicator_of_notMem hnot]
    rw [h1, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.2 (fun (_ : ℝ) (ht : _ ∈ Set.Ioo (0 : ℝ) (R ^ 2)) => ht.1)]
  rw [hlint_eq]
  have hcont_f : Continuous (fun t : ℝ => Real.pi * R ^ 2 - Real.pi * t) := by fun_prop
  have hint_f : IntegrableOn (fun t : ℝ => Real.pi * R ^ 2 - Real.pi * t) (Set.Ioo 0 (R ^ 2)) :=
    (hcont_f.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hnn_f : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) (R ^ 2))), 0 ≤ Real.pi * R ^ 2 - Real.pi * t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    nlinarith [Real.pi_pos, ht.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_f hnn_f,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_f)]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (sq_nonneg R)]
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (R ^ 2),
      HasDerivAt (fun s => Real.pi * R ^ 2 * s - (Real.pi / 2) * s ^ 2)
        (Real.pi * R ^ 2 - Real.pi * t) t := by
    intro t _
    have h1 := ((hasDerivAt_id' t).const_mul (Real.pi * R ^ 2)).fun_sub ((hasDerivAt_pow 2 t).const_mul (Real.pi / 2))
    convert h1 using 1; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont_f.intervalIntegrable _ _)]
  ring

/-- **Theorem 5(3b) (Flat circular disk finite-aspect-ratio squeeze bound, eq. (32)):** -/
theorem thm5_3_flat_disk_squeeze
    {R h0 η V F_sq : ℝ} (hR : 0 < R) (hh0 : 0 < h0) (hη : 0 < η) (hV : 0 < V)
    (hHelm : HasHelmholtzSqueezeMin (openDisk2D R) (fun _ => h0) η V F_sq) :
    F_sq ≤ (3 * Real.pi * η * V * R ^ 4 / (2 * h0 ^ 3)) * (1 + (12 / 5) * (h0 ^ 2 / R ^ 2)) := by
  have hpad : PlanarPad (openDisk2D R) := by
    refine ⟨?_, aux5_isBounded_openDisk R hR, ⟨(0, 0), by simp [openDisk2D, sqNorm2, hR]⟩⟩
    unfold openDisk2D sqNorm2; exact isOpen_lt (by fun_prop) continuous_const
  let h : E2 → ℝ := fun _ => h0
  let Q : E2 → E2 := fun z => ((V / 2) * z.1, (V / 2) * z.2)
  have hh_cont : ContDiffOn ℝ 2 h (openDisk2D R) := contDiffOn_const
  have hh_pos : ∀ z ∈ openDisk2D R, 0 < h z := fun _ _ => hh0
  have hQ_cont : ContDiffOn ℝ 1 Q (openDisk2D R) :=
    (contDiffOn_const.mul contDiffOn_fst).prodMk (contDiffOn_const.mul contDiffOn_snd)
  have hQ_div : ∀ z ∈ openDisk2D R,
      (grad2 (fun w => (Q w).1) z).1 + (grad2 (fun w => (Q w).2) z).2 = V := by
    intro z _
    have h1 : (grad2 (fun w => (Q w).1) z).1 = V / 2 := by
      change deriv (fun x : ℝ => (V / 2) * x) z.1 = V / 2
      simp
    have h2 : (grad2 (fun w => (Q w).2) z).2 = V / 2 := by
      change deriv (fun y : ℝ => (V / 2) * y) z.2 = V / 2
      simp
    linarith
  -- Pointwise integrand on openDisk2D R
  have hgrad_h : ∀ z : E2, grad2 h z = (0, 0) := by
    intro z; simp [grad2, h]
  have hα_zero : ∀ z : E2, squeezeAlpha h Q z = 0 := by
    intro z; simp [squeezeAlpha, dot2, hgrad_h]
  have hInt : IntegrableOn
      (fun p => frobSq3 (symPart3 (jac3 (squeezeTrialVel h Q V) p))) (squeezeDomain (openDisk2D R) h) := by
    -- Compute the pointwise polynomial formula from aux5_squeeze_pointwise (for η = 1/2)
    have hpt : ∀ p ∈ squeezeDomain (openDisk2D R) h,
        frobSq3 (symPart3 (jac3 (squeezeTrialVel h Q V) p)) =
          (1 / 2) * ((polyP0 (p.2 / h0)) ^ 2 * (V ^ 2 * sqNorm2 p.1 / (4 * h0 ^ 4)) +
            2 * ((polyP1 (p.2 / h0)) ^ 2 * (3 * V ^ 2 / (2 * h0 ^ 2)))) := by
      intro p hp
      have hpw := (aux5_squeeze_pointwise hpad.isOpen hh_cont hh_pos hQ_cont hQ_div hp.1 p.2 (η := 1 / 2)).2
      have hA_eq : squeezeMatA h Q p.1 = fun i j => if i = j then V / (2 * h0) else 0 := by
        ext i j
        have h1 : grad2 (fun w => (Q w).1) p.1 = (V / 2, 0) := by
          ext
          · change deriv (fun x : ℝ => (V / 2) * x) p.1.1 = V / 2
            simp
          · change deriv (fun _ : ℝ => (V / 2) * p.1.1) p.1.2 = 0
            simp
        have h2 : grad2 (fun w => (Q w).2) p.1 = (0, V / 2) := by
          ext
          · change deriv (fun _ : ℝ => (V / 2) * p.1.2) p.1.1 = 0
            simp
          · change deriv (fun y : ℝ => (V / 2) * y) p.1.2 = V / 2
            simp
        fin_cases i <;> fin_cases j <;> simp [squeezeMatA, h, h1, h2, div_eq_mul_inv] <;> ring
      have hB_eq : squeezeMatB h Q p.1 = fun _ _ => 0 := by
        ext i j; simp [squeezeMatB, hgrad_h]
      have hw1_eq : squeezeVecW1 h Q V p.1 = (0, 0) := by
        have hga : grad2 (squeezeAlpha h Q) p.1 = (0, 0) := by
          have : squeezeAlpha h Q = fun _ => 0 := funext hα_zero
          rw [this]; simp [grad2]
        simp [squeezeVecW1, hgrad_h, hga]
      have hw2_eq : squeezeVecW2 h Q p.1 = (0, 0) := by
        simp [squeezeVecW2, hgrad_h]
      have hq_sq : sqNorm2 (squeezeVecQ h Q p.1) = V ^ 2 * sqNorm2 p.1 / (4 * h0 ^ 4) := by
        simp only [squeezeVecQ, Q, h, sqNorm2]; field_simp [hh0.ne']; ring
      have hAs_sq : frobSq2 (symPart2 (squeezeMatA h Q p.1)) + (trace2 (squeezeMatA h Q p.1)) ^ 2 =
          3 * V ^ 2 / (2 * h0 ^ 2) := by
        rw [hA_eq]
        simp only [frobSq2, matInner2, symPart2, trace2, Fin.sum_univ_two,
          ite_true, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_false]
        field_simp [hh0.ne']; ring
      have hBs_0 : frobSq2 (symPart2 (squeezeMatB h Q p.1)) + (trace2 (squeezeMatB h Q p.1)) ^ 2 = 0 := by
        rw [hB_eq]; simp [frobSq2, matInner2, symPart2, trace2]
      have hAB_0 : matInner2 (symPart2 (squeezeMatA h Q p.1)) (symPart2 (squeezeMatB h Q p.1)) +
          trace2 (squeezeMatA h Q p.1) * trace2 (squeezeMatB h Q p.1) = 0 := by
        rw [hB_eq]; simp [matInner2, symPart2, trace2]
      rw [hAs_sq, hBs_0, hAB_0, hq_sq, hw1_eq, hw2_eq] at hpw
      simp only [dot2, sqNorm2, mul_zero, add_zero, sub_zero] at hpw ⊢
      dsimp only [h] at hpw
      linarith
    have hcont_rhs : Continuous (fun p : E3 =>
        (1 / 2) * ((polyP0 (p.2 / h0)) ^ 2 * (V ^ 2 * sqNorm2 p.1 / (4 * h0 ^ 4)) +
          2 * ((polyP1 (p.2 / h0)) ^ 2 * (3 * V ^ 2 / (2 * h0 ^ 2))))) := by
      unfold polyP0 polyP1 sqNorm2; fun_prop
    have hbdd_dom : Bornology.IsBounded (squeezeDomain (openDisk2D R) h) := by
      have hsub : squeezeDomain (openDisk2D R) h ⊆ openDisk2D R ×ˢ Set.Ioo 0 h0 := fun p hp =>
        ⟨hp.1, hp.2.1, hp.2.2⟩
      exact (hpad.isBounded.prod (Metric.isBounded_Ioo 0 h0)).subset hsub
    have hint_rhs : IntegrableOn (fun p : E3 =>
        (1 / 2) * ((polyP0 (p.2 / h0)) ^ 2 * (V ^ 2 * sqNorm2 p.1 / (4 * h0 ^ 4)) +
          2 * ((polyP1 (p.2 / h0)) ^ 2 * (3 * V ^ 2 / (2 * h0 ^ 2)))))
        (squeezeDomain (openDisk2D R) h) :=
      (hcont_rhs.continuousOn.integrableOn_compact hbdd_dom.isCompact_closure).mono_set subset_closure
    have hopen_dom : IsOpen (squeezeDomain (openDisk2D R) h) := by
      have : squeezeDomain (openDisk2D R) h = openDisk2D R ×ˢ Set.Ioo 0 h0 := by
        ext p; simp [squeezeDomain, h]
      rw [this]; exact hpad.isOpen.prod isOpen_Ioo
    refine hint_rhs.congr_fun (fun p hp => (hpt p hp).symm) hopen_dom.measurableSet
  have hmain := thm5_3_stokes_squeeze_bound hpad hη hV hh_cont hh_pos hQ_cont hQ_div hInt hHelm
  -- Simplify helmholtzSqueezeIntegrand on the flat disk
  have hint_eq : ∀ z ∈ openDisk2D R,
      helmholtzSqueezeIntegrand η V h Q z =
        (3 * η * V ^ 2 / h0 ^ 3) * sqNorm2 z + (18 / 5) * η * V ^ 2 / h0 := by
    intro z _
    have hA_eq : squeezeMatA h Q z = fun i j => if i = j then V / (2 * h0) else 0 := by
      ext i j
      have h1 : grad2 (fun w => (Q w).1) z = (V / 2, 0) := by
        ext
        · change deriv (fun x : ℝ => (V / 2) * x) z.1 = V / 2
          simp
        · change deriv (fun _ : ℝ => (V / 2) * z.1) z.2 = 0
          simp
      have h2 : grad2 (fun w => (Q w).2) z = (0, V / 2) := by
        ext
        · change deriv (fun _ : ℝ => (V / 2) * z.2) z.1 = 0
          simp
        · change deriv (fun y : ℝ => (V / 2) * y) z.2 = V / 2
          simp
      fin_cases i <;> fin_cases j <;> simp [squeezeMatA, h, h1, h2, div_eq_mul_inv] <;> ring
    have hB_eq : squeezeMatB h Q z = fun _ _ => 0 := by
      ext i j; simp [squeezeMatB, hgrad_h]
    have hw1_eq : squeezeVecW1 h Q V z = (0, 0) := by
      have hga : grad2 (squeezeAlpha h Q) z = (0, 0) := by
        have : squeezeAlpha h Q = fun _ => 0 := funext hα_zero
        rw [this]; simp [grad2]
      simp [squeezeVecW1, hgrad_h, hga]
    have hw2_eq : squeezeVecW2 h Q z = (0, 0) := by
      simp [squeezeVecW2, hgrad_h]
    unfold helmholtzSqueezeIntegrand
    rw [hA_eq, hB_eq, hw1_eq, hw2_eq]
    simp only [frobSq2, matInner2, symPart2, trace2, Fin.sum_univ_two, dot2, sqNorm2, Q, h,
      ite_true, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    field_simp [hh0.ne']; ring
  have hvol_lt : volume (openDisk2D R) < ⊤ := hpad.measure_lt_top
  have hcont_sq : Continuous (sqNorm2 : E2 → ℝ) := by unfold sqNorm2; fun_prop
  have hint_sq : IntegrableOn sqNorm2 (openDisk2D R) :=
    (hcont_sq.continuousOn.integrableOn_compact hpad.isBounded.isCompact_closure).mono_set subset_closure
  have heval : ∫ z in openDisk2D R, helmholtzSqueezeIntegrand η V h Q z =
      (3 * Real.pi * η * V ^ 2 * R ^ 4 / (2 * h0 ^ 3)) * (1 + (12 / 5) * (h0 ^ 2 / R ^ 2)) := by
    rw [setIntegral_congr_fun hpad.isOpen.measurableSet hint_eq,
      integral_add (hint_sq.const_mul _) (integrableOn_const hvol_lt.ne),
      integral_const_mul, aux5_integral_sqNorm2_openDisk R hR,
      setIntegral_const, smul_eq_mul]
    have harea : volume.real (openDisk2D R) = Real.pi * R ^ 2 := aux5_area_openDisk R hR
    rw [harea]
    field_simp [hh0.ne', hR.ne']; ring
  rw [heval] at hmain
  have hdiv := div_le_div_of_nonneg_right hmain hV.le
  calc F_sq = F_sq * V / V := by field_simp [hV.ne']
    _ ≤ (3 * Real.pi * η * V ^ 2 * R ^ 4 / (2 * h0 ^ 3)) * (1 + (12 / 5) * (h0 ^ 2 / R ^ 2)) / V := hdiv
    _ = (3 * Real.pi * η * V * R ^ 4 / (2 * h0 ^ 3)) * (1 + (12 / 5) * (h0 ^ 2 / R ^ 2)) := by
        field_simp [hV.ne', hh0.ne', hR.ne']

end LubricationLaws
