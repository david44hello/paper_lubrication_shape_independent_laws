-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LubricationLaws.Defs

/-!
# Theorem 4: Non-Perturbative 3D Stokes Cavity-Eddy Floors and Infinite-Depth Slip Caps

Proves both parts of Theorem 4 (`thm:stokes3d`, Steps 4.1–4.5 of `manuscript.tex`):
1. Primal first-hit height floor `Φ_{3D}(D) ≥ η U² ∫_Ω (z_+ + b_0)⁻¹ dA ≥ η U² A_tot / avg(z_+ + b_0)`.
2. Complementary `H(div)` cavity-eddy floor for finitely many disjoint non-winding connected
   apertures `P_k` of finite or infinite depths `d_k ∈ (0, ∞]`:
   `Φ_{3D}(D) ≥ η U² A_tot / (h_0 + b̄_0 + ∑ φ_k ℓ_k tanh(d_k / ℓ_k)) ≥ η U² A_tot / (h_0 + b̄_0 + ∑ φ_k ℓ_k)`,
   together with the directional slip-increment cap and exact groove (`w / (4√3)`) and circular
   dimple (`D / 8`) decay scales.
-/

@[expose] public section

namespace LubricationLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-! ## Private Helpers: Matrix Algebra, Product Integrals, and 1D FTC -/

private lemma frobSq3_nonneg (M : Mat3) : 0 ≤ frobSq3 M := by
  unfold frobSq3 matInner3
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (M i j)

private lemma entry02_sq_le_frobSq3 (M : Mat3) : (M 0 2) ^ 2 ≤ frobSq3 M := by
  unfold frobSq3 matInner3
  have h1 : M 0 2 * M 0 2 ≤ ∑ j : Fin 3, M 0 j * M 0 j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (M 0 j)) (Finset.mem_univ (2 : Fin 3))
  have h2 : (∑ j : Fin 3, M 0 j * M 0 j) ≤ ∑ i : Fin 3, ∑ j : Fin 3, M i j * M i j :=
    Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (M i j))
      (Finset.mem_univ (0 : Fin 3))
  rw [sq]
  exact h1.trans h2

private lemma neg_mul_le_young {η β : ℝ} (hη : 0 < η) (hβ : 0 < β) (a b : ℝ) :
    -(a * b) ≤ (1 / (8 * η * β)) * (a * a) + (2 * η * β) * (b * b) := by
  have hpos : 0 < 8 * η * β := by positivity
  have hsq : 0 ≤ (a + 4 * η * β * b) ^ 2 / (8 * η * β) := by positivity
  have hid :
      ((1 / (8 * η * β)) * (a * a) + (2 * η * β) * (b * b)) - (-(a * b)) =
        (a + 4 * η * β * b) ^ 2 / (8 * η * β) := by
    field_simp [hpos.ne']
    ring
  linarith

private lemma neg_matInner3_le_young {η β : ℝ} (hη : 0 < η) (hβ : 0 < β) (A B : Mat3) :
    -matInner3 A B ≤ (1 / (8 * η * β)) * frobSq3 A + (2 * η * β) * frobSq3 B := by
  unfold frobSq3 matInner3
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => neg_mul_le_young hη hβ (A i j) (B i j)

private lemma frobSq3_dev3_clearanceStress : frobSq3 (dev3 clearanceStress) = 2 := by
  simp [frobSq3, matInner3, dev3, trace3, clearanceStress, Fin.sum_univ_three, one_add_one_eq_two]

private lemma frobSq3_dev3_pocketStress (xc gVal gDeriv x : ℝ) :
    frobSq3 (dev3 (pocketStress xc gVal gDeriv x)) =
      (1 / 2) * (x - xc) ^ 2 * gDeriv ^ 2 + 2 * gVal ^ 2 := by
  simp [frobSq3, matInner3, dev3, trace3, pocketStress, Fin.sum_univ_three]
  ring

private lemma measurableSet_periodCell {Lx Ly : ℝ} : MeasurableSet (periodCell Lx Ly) :=
  measurableSet_Ico.prod measurableSet_Ico

private lemma volume_periodCell_lt_top {Lx Ly : ℝ} : volume (periodCell Lx Ly) < ⊤ := by
  unfold periodCell
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma area2_periodCell {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) :
    area2 (periodCell Lx Ly) = Lx * Ly := by
  unfold area2 periodCell
  rw [Measure.volume_eq_prod ℝ ℝ, measureReal_prod_prod,
    Real.volume_real_Ico_of_le hLx.le, Real.volume_real_Ico_of_le hLy.le]
  ring

private lemma setIntegral_fst_prod (f : ℝ → ℝ) (s t : Set ℝ) :
    (∫ z in s ×ˢ t, f z.1) = (∫ x in s, f x) * volume.real t := by
  have h1 : (fun z : E2 => f z.1) = (fun z : E2 => f z.1 * (1 : ℝ)) := by
    funext z
    rw [mul_one]
  rw [h1, Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul f (fun _ : ℝ => (1 : ℝ)) s t,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]

private lemma setIntegral_prod_E2_R_mul (f : E2 → ℝ) (g : ℝ → ℝ) (s : Set E2) (t : Set ℝ) :
    (∫ p in s ×ˢ t, f p.1 * g p.2) = (∫ z in s, f z) * (∫ x in t, g x) := by
  rw [Measure.volume_eq_prod E2 ℝ, setIntegral_prod_mul f g s t]

private lemma integrableOn_prod_E2_R_mul {f : E2 → ℝ} {g : ℝ → ℝ} {s : Set E2} {t : Set ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g t) :
    IntegrableOn (fun p : E3 => f p.1 * g p.2) (s ×ˢ t) := by
  unfold IntegrableOn at hf hg ⊢
  rw [Measure.volume_eq_prod E2 ℝ, ← Measure.prod_restrict s t]
  exact hf.mul_prod hg

private lemma setIntegral_Ioo_eq_sub_of_hasDerivAt {a b : ℝ} (hab : a ≤ b)
    {f f' : ℝ → ℝ} (hderiv : ∀ x, HasDerivAt f (f' x) x) (hcont : Continuous f') :
    (∫ x in Set.Ioo a b, f' x) = f b - f a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hcont.intervalIntegrable a b)

private lemma setIntegral_Ioo_sub_sq {a b c : ℝ} (hab : a ≤ b) :
    (∫ x in Set.Ioo a b, (x - c) ^ 2) = ((b - c) ^ 3 - (a - c) ^ 3) / 3 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t => (t - c) ^ 3 / 3) ((x - c) ^ 2) x := by
    intro x
    exact ((((hasDerivAt_id' x).sub_const c).pow 3).div_const 3).congr_deriv
      (by dsimp; ring)
  rw [setIntegral_Ioo_eq_sub_of_hasDerivAt hab hd (by fun_prop)]
  ring

private lemma runner_slip_indicator_integral
    {cell : Set E2} (hcell : MeasurableSet cell) {b0 : E2 → ℝ} (hb0 : IntegrableOn b0 cell)
    {g : E2 → ℝ} (hg : IntegrableOn g {z ∈ cell | 0 < b0 z}) :
    IntegrableOn (fun z => if 0 < b0 z then g z else 0) cell ∧
    (∫ z in cell, if 0 < b0 z then g z else 0) = ∫ z in {z ∈ cell | 0 < b0 z}, g z := by
  let s : Set E2 := {z | 0 < b0 z}
  have hfun : (fun z => if 0 < b0 z then g z else 0) = s.indicator g := by
    funext z
    by_cases hz : 0 < b0 z
    · simp [s, hz]
    · simp [s, hz]
  have hs : NullMeasurableSet s (volume.restrict cell) :=
    aestronglyMeasurable_const.nullMeasurableSet_lt hb0.aestronglyMeasurable
  have hset : s ∩ cell = {z ∈ cell | 0 < b0 z} := by
    ext z
    simp only [s, Set.mem_inter_iff, Set.mem_ofPred_eq, and_comm]
  have hrest : (volume.restrict cell).restrict s = volume.restrict {z ∈ cell | 0 < b0 z} := by
    rw [Measure.restrict_restrict' hcell, hset]
  rw [hfun]
  constructor
  · unfold IntegrableOn
    rw [integrable_indicator_iff₀ hs]
    unfold IntegrableOn
    rw [hrest]
    exact hg
  · change (∫ z, s.indicator g z ∂(volume.restrict cell)) = _
    rw [integral_indicator₀ hs, hrest]

/-! ## Private Helpers for Theorem 4(1) -/

private lemma ray_cauchy_schwarz_1d {Z u : ℝ} (hZ : 0 < Z) {g f : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioo 0 Z)))
    (hf_int : IntegrableOn f (Set.Ioo 0 Z))
    (hgf : ∀ s, (g s) ^ 2 ≤ f s)
    (hu : u = - ∫ s in Set.Ioo 0 Z, g s) :
    u ^ 2 / Z ≤ ∫ s in Set.Ioo 0 Z, f s := by
  have hvol_lt : volume (Set.Ioo (0 : ℝ) Z) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hconst1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 Z) :=
    integrableOn_const hvol_lt.ne
  have hg_int : IntegrableOn g (Set.Ioo 0 Z) := by
    refine Integrable.mono' ((hf_int.add hconst1).const_mul (1 / 2)) hg_meas ?_
    refine Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs]
    have hsq : 0 ≤ (|g s| - 1) ^ 2 := sq_nonneg _
    have hexp : (|g s| - 1) ^ 2 = (g s) ^ 2 - 2 * |g s| + 1 := by
      rw [sub_sq, sq_abs]
      ring
    dsimp only [Pi.add_apply]
    linarith [hgf s]
  let c : ℝ := -u / Z
  let L : ℝ → ℝ := fun s => 2 * c * g s - c ^ 2
  have hL_int : IntegrableOn L (Set.Ioo 0 Z) :=
    (hg_int.const_mul (2 * c)).sub (integrableOn_const hvol_lt.ne)
  have hL_le : ∀ s, L s ≤ f s := by
    intro s
    dsimp only [L]
    have hsq : 0 ≤ (g s - c) ^ 2 := sq_nonneg _
    have hexp : (g s - c) ^ 2 = (g s) ^ 2 - 2 * c * g s + c ^ 2 := by ring
    linarith [hgf s]
  have hmono : (∫ s in Set.Ioo 0 Z, L s) ≤ ∫ s in Set.Ioo 0 Z, f s :=
    setIntegral_mono hL_int hf_int hL_le
  have hL_eval : (∫ s in Set.Ioo 0 Z, L s) = u ^ 2 / Z := by
    dsimp only [L]
    rw [integral_sub (hg_int.const_mul (2 * c)) (integrableOn_const hvol_lt.ne),
      integral_const_mul, MeasureTheory.setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le hZ.le, sub_zero]
    have hg_eq : (∫ s in Set.Ioo 0 Z, g s) = -u := by linarith
    rw [hg_eq]
    dsimp only [c]
    field_simp [hZ.ne']
    ring
  rwa [hL_eval] at hmono

private lemma primal_ray_fubini_bound
    {Lx Ly U : ℝ} {D : Set E3} {b0 : E2 → ℝ} {gradU : E3 → Mat3} {uRunner : E2 → E2}
    (hIn : StokesPrimalInputs D (periodCell Lx Ly) U b0 gradU uRunner)
    (hPosZ : ∀ᵐ z ∂(volume.restrict (periodCell Lx Ly)), 0 < firstHitHeight D z) :
    let cell := periodCell Lx Ly
    let lhs : E2 → ℝ := fun z =>
      if firstHitHeight D z = ⊤ then (0 : ℝ)
      else ((uRunner z).1) ^ 2 / (firstHitHeight D z).toReal
    IntegrableOn lhs cell ∧
    (∫ z in cell, lhs z) ≤ ∫ p in D, frobSq3 (gradU p) := by
  intro cell lhs
  have hcell_meas : MeasurableSet cell := measurableSet_periodCell
  let R : Set E3 :=
    {p : E3 | p.1 ∈ cell ∧ firstHitHeight D p.1 ≠ ⊤ ∧
      0 < p.2 ∧ p.2 < (firstHitHeight D p.1).toReal}
  have hR_meas : MeasurableSet R := by
    have h1 : MeasurableSet {p : E3 | p.1 ∈ cell} := measurable_fst hcell_meas
    have h2 : MeasurableSet {p : E3 | firstHitHeight D p.1 ≠ ⊤} :=
      (hIn.firstHit_meas.comp measurable_fst) (measurableSet_singleton ⊤).compl
    have h3 : MeasurableSet {p : E3 | 0 < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h4 : MeasurableSet {p : E3 | p.2 < (firstHitHeight D p.1).toReal} :=
      measurableSet_lt measurable_snd (hIn.firstHit_meas.comp measurable_fst).ennreal_toReal
    convert ((h1.inter h2).inter h3).inter h4 using 1
    ext p
    simp only [R, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
  have hR_sub : R ⊆ D := by
    rintro ⟨z, s⟩ ⟨_, htop, hs_pos, hs_lt⟩
    by_contra hnotD
    have hle : firstHitHeight D z ≤ ENNReal.ofReal s := by
      unfold firstHitHeight
      exact sInf_le ⟨s, hs_pos, rfl, hnotD⟩
    have hlt : ENNReal.ofReal s < firstHitHeight D z :=
      (ENNReal.ofReal_lt_iff_lt_toReal hs_pos.le htop).mpr hs_lt
    exact not_lt_of_ge hle hlt
  let F : E3 → ℝ := R.indicator (fun p => frobSq3 (gradU p))
  have hF_int : Integrable F volume :=
    (integrable_indicator_iff hR_meas).mpr (hIn.grad_integrable.mono_set hR_sub)
  have hF_int_prod : Integrable F (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod E2 ℝ]
  let G : E3 → ℝ := R.indicator (fun p => (gradU p) 0 2)
  have hG_meas_prod : AEStronglyMeasurable G (volume.prod volume) := by
    rw [← Measure.volume_eq_prod E2 ℝ]
    exact (aestronglyMeasurable_indicator_iff hR_meas).mpr (hIn.grad_xz_meas.mono_set hR_sub)
  have hF_slice : ∀ᵐ z ∂(volume.restrict cell), Integrable (fun s : ℝ => F (z, s)) volume :=
    ae_restrict_of_ae hF_int_prod.prod_right_ae
  have hG_slice :
      ∀ᵐ z ∂(volume.restrict cell), AEStronglyMeasurable (fun s : ℝ => G (z, s)) volume :=
    ae_restrict_of_ae hG_meas_prod.prodMk_left
  have hF_left_int : IntegrableOn (fun z : E2 => ∫ s : ℝ, F (z, s)) cell :=
    hF_int_prod.integral_prod_left.integrableOn
  have hlhs_le : ∀ᵐ z ∂(volume.restrict cell), 0 ≤ lhs z ∧ lhs z ≤ ∫ s : ℝ, F (z, s) := by
    filter_upwards [ae_restrict_mem hcell_meas, hPosZ, hIn.vertical_ray_ftc, hF_slice, hG_slice]
      with z hz hpos hftc hFs hGs
    by_cases htop : firstHitHeight D z = ⊤
    · refine ⟨by simp [lhs, htop], ?_⟩
      simp only [lhs, htop, ↓reduceIte]
      refine integral_nonneg fun s => ?_
      by_cases hp : (z, s) ∈ R
      · simp [F, hp, frobSq3_nonneg]
      · simp [F, hp]
    · let Z : ℝ := (firstHitHeight D z).toReal
      have hZ : 0 < Z := ENNReal.toReal_pos hpos.ne' htop
      have hlhs_eq : lhs z = ((uRunner z).1) ^ 2 / Z := by simp [lhs, htop, Z]
      refine ⟨by rw [hlhs_eq]; positivity, ?_⟩
      have hF_ind :
          (fun s : ℝ => F (z, s)) =
            (Set.Ioo 0 Z).indicator (fun s => frobSq3 (gradU (z, s))) := by
        funext s
        by_cases hs : s ∈ Set.Ioo 0 Z
        · have hp : (z, s) ∈ R := ⟨hz, htop, hs.1, hs.2⟩
          rw [Set.indicator_of_mem hs]
          exact Set.indicator_of_mem hp _
        · have hp : (z, s) ∉ R := fun h => hs ⟨h.2.2.1, h.2.2.2⟩
          rw [Set.indicator_of_notMem hs]
          exact Set.indicator_of_notMem hp _
      have hG_ind :
          (fun s : ℝ => G (z, s)) =
            (Set.Ioo 0 Z).indicator (fun s => (gradU (z, s)) 0 2) := by
        funext s
        by_cases hs : s ∈ Set.Ioo 0 Z
        · have hp : (z, s) ∈ R := ⟨hz, htop, hs.1, hs.2⟩
          rw [Set.indicator_of_mem hs]
          exact Set.indicator_of_mem hp _
        · have hp : (z, s) ∉ R := fun h => hs ⟨h.2.2.1, h.2.2.2⟩
          rw [Set.indicator_of_notMem hs]
          exact Set.indicator_of_notMem hp _
      have hf_int : IntegrableOn (fun s => frobSq3 (gradU (z, s))) (Set.Ioo 0 Z) :=
        (integrable_indicator_iff measurableSet_Ioo).mp (hF_ind ▸ hFs)
      have hg_meas :
          AEStronglyMeasurable (fun s => (gradU (z, s)) 0 2) (volume.restrict (Set.Ioo 0 Z)) :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mp (hG_ind ▸ hGs)
      rw [hlhs_eq, hF_ind, integral_indicator measurableSet_Ioo]
      exact ray_cauchy_schwarz_1d hZ hg_meas hf_int
        (fun s => entry02_sq_le_frobSq3 (gradU (z, s))) (hftc htop)
  have hlhs_meas : AEStronglyMeasurable lhs (volume.restrict cell) := by
    let S_fin : Set E2 := {z : E2 | firstHitHeight D z ≠ ⊤}
    have hS_fin : MeasurableSet S_fin := (hIn.firstHit_meas (measurableSet_singleton ⊤)).compl
    let num : E2 → ℝ := fun z => ((uRunner z).1) ^ 2
    let den : E2 → ℝ := fun z => (firstHitHeight D z).toReal
    have hnum : AEMeasurable num (volume.restrict cell) :=
      hIn.uRunner_meas.aemeasurable.pow_const 2
    have hden : AEMeasurable den (volume.restrict cell) :=
      hIn.firstHit_meas.ennreal_toReal.aemeasurable
    have hlhs_ind : lhs = S_fin.indicator (num / den) := by
      funext z
      by_cases htop : firstHitHeight D z = ⊤
      · have hz : z ∉ S_fin := fun h => h htop
        rw [Set.indicator_of_notMem hz]
        simp [lhs, htop]
      · have hz : z ∈ S_fin := htop
        rw [Set.indicator_of_mem hz]
        simp [lhs, htop, num, den]
    rw [hlhs_ind]
    exact ((hnum.div hden).indicator hS_fin).aestronglyMeasurable
  have hlhs_int : IntegrableOn lhs cell :=
    Integrable.mono_nonneg hF_left_int hlhs_meas
      (hlhs_le.mono fun _ h => h.1) (hlhs_le.mono fun _ h => h.2)
  refine ⟨hlhs_int, ?_⟩
  have h1 : (∫ z in cell, lhs z) ≤ ∫ z in cell, ∫ s : ℝ, F (z, s) :=
    setIntegral_mono_ae_restrict hlhs_int hF_left_int (hlhs_le.mono fun _ h => h.2)
  have hcell_ind :
      cell.indicator (fun z : E2 => ∫ s : ℝ, F (z, s)) = (fun z : E2 => ∫ s : ℝ, F (z, s)) := by
    funext z
    by_cases hz : z ∈ cell
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz]
      have hzero : (fun s : ℝ => F (z, s)) = 0 := by
        funext s
        have hp : (z, s) ∉ R := fun h => hz h.1
        simp [F, Set.indicator_of_notMem hp]
      simp [hzero]
  have h2 : (∫ z in cell, ∫ s : ℝ, F (z, s)) = ∫ p in R, frobSq3 (gradU p) := by
    rw [← integral_indicator hcell_meas, hcell_ind, ← integral_prod F hF_int_prod,
      ← Measure.volume_eq_prod E2 ℝ, integral_indicator hR_meas]
  have h3 : (∫ p in R, frobSq3 (gradU p)) ≤ ∫ p in D, frobSq3 (gradU p) :=
    setIntegral_mono_set hIn.grad_integrable
      (Eventually.of_forall fun p => frobSq3_nonneg _) (Eventually.of_forall hR_sub)
  linarith

private lemma primal_pointwise_algebra {a b u U : ℝ} (ha : 0 < a) (hb : 0 < b) :
    U ^ 2 * (a + b)⁻¹ ≤ u ^ 2 / a + (u - U) ^ 2 / b := by
  have hab : 0 < a + b := add_pos ha hb
  have hsq : 0 ≤ (b * u - a * (U - u)) ^ 2 / (a * b * (a + b)) := by positivity
  have hid :
      (u ^ 2 / a + (u - U) ^ 2 / b) - U ^ 2 * (a + b)⁻¹ =
        (b * u - a * (U - u)) ^ 2 / (a * b * (a + b)) := by
    field_simp [ha.ne', hb.ne', hab.ne']
    ring
  linarith

private lemma setIntegral_pos_of_ae_pos {s : Set E2} (hs : 0 < area2 s)
    {w : E2 → ℝ} (hw_int : IntegrableOn w s)
    (hw_pos : ∀ᵐ z ∂(volume.restrict s), 0 < w z) :
    0 < ∫ z in s, w z := by
  have hw_nn : 0 ≤ᵐ[volume.restrict s] w := hw_pos.mono fun _ h => h.le
  have hnn : 0 ≤ ∫ z in s, w z := setIntegral_nonneg_of_ae_restrict hw_nn
  refine lt_of_le_of_ne hnn fun hzero => ?_
  have hzero_ae : w =ᵐ[volume.restrict s] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hw_nn hw_int).mp hzero.symm
  have hμ_ne : volume.restrict s ≠ 0 := by
    intro hμ
    have hvol0 : volume s = 0 := Measure.restrict_eq_zero.mp hμ
    have harea0 : area2 s = 0 := by simp [area2, measureReal_def, hvol0]
    linarith
  have : (ae (volume.restrict s)).NeBot := ae_neBot.mpr hμ_ne
  rcases (hzero_ae.and hw_pos).exists with ⟨z, hz0, hzp⟩
  simp only [Pi.zero_apply] at hz0
  linarith

/-- **Theorem 4(1) (Primal first-hit height floor, eq. (24)):**
Under `StokesPrimalInputs` (reflection–Plancherel identity + vertical ray FTC), for `η > 0, U ≥ 0`,
`Φ_{3D} ≥ η U² ∫_Ω (z_+ + b_0)⁻¹ dA`, and when `z_+` is finite and integrable on `cell`,
`Φ_{3D} ≥ η U² A_tot / (A_tot⁻¹ ∫_Ω (z_+ + b_0) dA)`. -/
theorem thm4_1_primal_first_hit
    {Lx Ly η U : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hη : 0 < η) (hU : 0 ≤ U)
    {D : Set E3} {b0 : E2 → ℝ} {gradU : E3 → Mat3} {uRunner : E2 → E2}
    (hIn : StokesPrimalInputs D (periodCell Lx Ly) U b0 gradU uRunner)
    (hPosZ : ∀ᵐ z ∂(volume.restrict (periodCell Lx Ly)), 0 < firstHitHeight D z) :
    let cell := periodCell Lx Ly
    let Φ3D := stokesEnergy3D D cell η U b0 gradU uRunner
    (0 < U → η * U ^ 2 * (∫ z in cell,
      if firstHitHeight D z = ⊤ then (0 : ℝ) else ((firstHitHeight D z).toReal + b0 z)⁻¹) ≤ Φ3D) ∧
    ((∀ᵐ z ∂(volume.restrict cell), firstHitHeight D z ≠ ⊤) →
      IntegrableOn (fun z => (firstHitHeight D z).toReal) cell →
      η * U ^ 2 * area2 cell /
        ((area2 cell)⁻¹ * ∫ z in cell, ((firstHitHeight D z).toReal + b0 z)) ≤ Φ3D) := by
  let cell := periodCell Lx Ly
  let Φ3D := stokesEnergy3D D cell η U b0 gradU uRunner
  have hray := primal_ray_fubini_bound hIn hPosZ
  rcases hray with ⟨hlhs_ray_int, hray_le⟩
  let g0 : E2 → ℝ := fun z => (((uRunner z).1 - U) ^ 2 + ((uRunner z).2) ^ 2) / b0 z
  have hslip :=
    runner_slip_indicator_integral measurableSet_periodCell hIn.b0_integrable hIn.runner_integrable
  rcases hslip with ⟨hslip_int, hslip_eq⟩
  have hΦ_eq :
      Φ3D = η * ((∫ p in D, frobSq3 (gradU p)) + ∫ z in {z ∈ cell | 0 < b0 z}, g0 z) := by
    calc Φ3D = η * (2 * (∫ p in D, frobSq3 (symPart3 (gradU p))) +
            ∫ z in {z ∈ cell | 0 < b0 z}, g0 z) := by
          dsimp only [Φ3D, stokesEnergy3D, g0]; ring
      _ = η * ((∫ p in D, frobSq3 (gradU p)) + ∫ z in {z ∈ cell | 0 < b0 z}, g0 z) := by
          rw [hIn.reflection_plancherel]
  have hΦ_nonneg : 0 ≤ Φ3D := by
    rw [hΦ_eq, ← hslip_eq]
    have h1 : 0 ≤ ∫ p in D, frobSq3 (gradU p) :=
      integral_nonneg (fun p => by
        unfold frobSq3 matInner3
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _)
    have h2 : 0 ≤ ∫ z in cell, if 0 < b0 z then g0 z else 0 := by
      refine integral_nonneg (fun z => ?_)
      by_cases hb : 0 < b0 z
      · simp only [hb, ↓reduceIte, g0]
        positivity
      · simp [hb]
    exact mul_nonneg hη.le (add_nonneg h1 h2)
  rcases eq_or_lt_of_le hU with rfl | hU_pos
  · simp only [sq, mul_zero, zero_mul, zero_div]
    exact ⟨fun h0 => absurd h0 (lt_irrefl 0), fun _ _ => hΦ_nonneg⟩
  let invFun : E2 → ℝ := fun z =>
    if firstHitHeight D z = ⊤ then (0 : ℝ) else ((firstHitHeight D z).toReal + b0 z)⁻¹
  let sumFun : E2 → ℝ := fun z =>
    (if firstHitHeight D z = ⊤ then (0 : ℝ)
      else ((uRunner z).1) ^ 2 / (firstHitHeight D z).toReal) +
    (if 0 < b0 z then g0 z else 0)
  have hpw : (fun z => U ^ 2 * invFun z) ≤ᵐ[volume.restrict cell] sumFun := by
    filter_upwards [hPosZ, hIn.b0_nonneg, hIn.noslip_runner] with z hpos hb0 hnoslip
    dsimp only [invFun, sumFun, g0]
    by_cases htop : firstHitHeight D z = ⊤
    · simp only [htop, ↓reduceIte, mul_zero, zero_add]
      by_cases hb : 0 < b0 z
      · simp only [hb, ↓reduceIte]
        positivity
      · simp [hb]
    · simp only [htop, ↓reduceIte]
      have hz_pos : 0 < (firstHitHeight D z).toReal := ENNReal.toReal_pos hpos.ne' htop
      by_cases hb : 0 < b0 z
      · simp only [hb, ↓reduceIte]
        have halg := primal_pointwise_algebra (u := (uRunner z).1) (U := U) hz_pos hb
        have hextra : 0 ≤ ((uRunner z).2) ^ 2 / b0 z := by positivity
        have hsplit :
            (((uRunner z).1 - U) ^ 2 + ((uRunner z).2) ^ 2) / b0 z =
              ((uRunner z).1 - U) ^ 2 / b0 z + ((uRunner z).2) ^ 2 / b0 z := add_div _ _ _
        linarith
      · simp only [hb, ↓reduceIte, add_zero]
        have hb_eq : b0 z = 0 := by linarith
        rw [congrArg Prod.fst (hnoslip hb_eq), hb_eq, add_zero, div_eq_mul_inv]
  have hInvInt : IntegrableOn invFun cell := by
    have hinv_meas : AEStronglyMeasurable invFun (volume.restrict cell) := by
      have hpw_eq : invFun = Set.piecewise {z : E2 | firstHitHeight D z = ⊤}
          (fun _ => (0 : ℝ)) (fun z => ((firstHitHeight D z).toReal + b0 z)⁻¹) := by
        ext z; simp [invFun, Set.piecewise]
      rw [hpw_eq]
      have hsub : AEStronglyMeasurable (fun z => ((firstHitHeight D z).toReal + b0 z)⁻¹)
          (volume.restrict cell) :=
        ((hIn.firstHit_meas.ennreal_toReal.aestronglyMeasurable.add
          hIn.b0_integrable.aestronglyMeasurable).aemeasurable.inv).aestronglyMeasurable
      exact AEStronglyMeasurable.piecewise
        (hIn.firstHit_meas (measurableSet_singleton ⊤)).nullMeasurableSet
        aestronglyMeasurable_const
        (hsub.mono_measure Measure.restrict_le_self)
    refine ((hlhs_ray_int.add hslip_int).const_mul (U ^ 2)⁻¹).mono' hinv_meas ?_
    filter_upwards [hpw, hIn.b0_nonneg] with z hle hb0
    have hinv_nn : 0 ≤ invFun z := by
      dsimp only [invFun]
      by_cases htop : firstHitHeight D z = ⊤
      · simp [htop]
      · simp only [htop, ↓reduceIte]
        exact inv_nonneg.mpr (add_nonneg ENNReal.toReal_nonneg hb0)
    rw [Real.norm_of_nonneg hinv_nn]
    have hU2_pos : 0 < U ^ 2 := sq_pos_of_pos hU_pos
    calc invFun z = (U ^ 2)⁻¹ * (U ^ 2 * invFun z) := by
            rw [← mul_assoc, inv_mul_cancel₀ hU2_pos.ne', one_mul]
      _ ≤ (U ^ 2)⁻¹ * sumFun z := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hU2_pos.le)
  have hint_le :
      (∫ z in cell, U ^ 2 * invFun z) ≤ ∫ z in cell, sumFun z :=
    setIntegral_mono_ae_restrict (hInvInt.const_mul (U ^ 2)) (hlhs_ray_int.add hslip_int) hpw
  have hpart1 : η * U ^ 2 * (∫ z in cell, invFun z) ≤ Φ3D := by
    have h1 : (∫ z in cell, U ^ 2 * invFun z) = U ^ 2 * (∫ z in cell, invFun z) :=
      integral_const_mul (U ^ 2) invFun
    have h2 :
        (∫ z in cell, sumFun z) =
          (∫ z in cell, if firstHitHeight D z = ⊤ then (0 : ℝ)
            else ((uRunner z).1) ^ 2 / (firstHitHeight D z).toReal) +
          (∫ z in {z ∈ cell | 0 < b0 z}, g0 z) := by
      dsimp only [sumFun]
      rw [integral_add hlhs_ray_int hslip_int, hslip_eq]
    have hsum_le :
        U ^ 2 * (∫ z in cell, invFun z) ≤
          (∫ p in D, frobSq3 (gradU p)) + ∫ z in {z ∈ cell | 0 < b0 z}, g0 z := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le hη.le
    linarith
  refine ⟨fun _ => hpart1, ?_⟩
  intro hFin hZInt
  let A : ℝ := area2 cell
  have hA_eq : A = Lx * Ly := area2_periodCell hLx hLy
  have hA_pos : 0 < A := by
    rw [hA_eq]
    positivity
  let w : E2 → ℝ := fun z => (firstHitHeight D z).toReal + b0 z
  have hw_int : IntegrableOn w cell := hZInt.add hIn.b0_integrable
  have hw_pos : ∀ᵐ z ∂(volume.restrict cell), 0 < w z := by
    filter_upwards [hPosZ, hFin, hIn.b0_nonneg] with z hpos htop hb0
    have hz_pos : 0 < (firstHitHeight D z).toReal := ENNReal.toReal_pos hpos.ne' htop
    dsimp only [w]
    linarith
  have hW_pos : 0 < ∫ z in cell, w z := setIntegral_pos_of_ae_pos hA_pos hw_int hw_pos
  let W : ℝ := ∫ z in cell, w z
  let t : ℝ := W / A
  have ht_pos : 0 < t := div_pos hW_pos hA_pos
  have hwinv_ae : (fun z => (w z)⁻¹) =ᵐ[volume.restrict cell] invFun := by
    filter_upwards [hFin] with z htop
    simp [w, invFun, htop]
  have hwinv_int : IntegrableOn (fun z => (w z)⁻¹) cell :=
    (integrableOn_congr_fun_ae hwinv_ae).mpr hInvInt
  have hwinv_eq : (∫ z in cell, (w z)⁻¹) = ∫ z in cell, invFun z :=
    integral_congr_ae hwinv_ae
  let Llin : E2 → ℝ := fun z => 2 / t - w z / t ^ 2
  have hconst_t : IntegrableOn (fun _ : E2 => 2 / t) cell :=
    integrableOn_const volume_periodCell_lt_top.ne
  have hLlin_int : IntegrableOn Llin cell := hconst_t.sub (hw_int.div_const (t ^ 2))
  have hLlin_le : Llin ≤ᵐ[volume.restrict cell] (fun z => (w z)⁻¹) := by
    filter_upwards [hw_pos] with z hzp
    dsimp only [Llin]
    have hsq : 0 ≤ (w z - t) ^ 2 / (t ^ 2 * w z) := by positivity
    have hid : (w z)⁻¹ - (2 / t - w z / t ^ 2) = (w z - t) ^ 2 / (t ^ 2 * w z) := by
      field_simp [ht_pos.ne', hzp.ne']
      ring
    linarith
  have hcs_int : (∫ z in cell, Llin z) ≤ ∫ z in cell, (w z)⁻¹ :=
    setIntegral_mono_ae_restrict hLlin_int hwinv_int hLlin_le
  have hLlin_eval : (∫ z in cell, Llin z) = A / (A⁻¹ * W) := by
    dsimp only [Llin]
    rw [integral_sub hconst_t (hw_int.div_const (t ^ 2)),
      MeasureTheory.setIntegral_const, smul_eq_mul, integral_div]
    change volume.real cell * (2 / t) - W / t ^ 2 = A / (A⁻¹ * W)
    change A * (2 / t) - W / t ^ 2 = A / (A⁻¹ * W)
    dsimp only [t]
    field_simp [hA_pos.ne', hW_pos.ne']
    ring
  rw [hLlin_eval, hwinv_eq] at hcs_int
  have hmul : (η * U ^ 2) * (A / (A⁻¹ * W)) ≤ (η * U ^ 2) * (∫ z in cell, invFun z) :=
    mul_le_mul_of_nonneg_left hcs_int (by positivity)
  rw [← mul_div_assoc] at hmul
  exact hmul.trans hpart1

/-! ## Private Helpers for Theorem 4(2) -/

private lemma pocket_continuous_integrableOn {Lx Ly : ℝ} (P : PocketAperture Lx Ly)
    {f : E2 → ℝ} (hf : Continuous f) : IntegrableOn f P.P_tilde := by
  have hK : IsCompact (closure P.P_tilde) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure P.isBounded.closure
  exact (ContinuousOn.integrableOn_compact hK hf.continuousOn).mono_set subset_closure

private lemma pocketMomentIx_pos {Lx Ly : ℝ} (P : PocketAperture Lx Ly) :
    0 < pocketMomentIx P := by
  have hne : P.P_tilde.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hemp
    have h0 : area2 P.P_tilde = 0 := by simp [area2, hemp]
    linarith [P.area_pos]
  rcases hne with ⟨⟨x0, y0⟩, hz0⟩
  rcases isOpen_prod_iff.mp P.isOpen x0 y0 hz0 with ⟨u, v, hu, hv, hx0, hy0, huv⟩
  rcases Metric.isOpen_iff.mp hu x0 hx0 with ⟨δ1, hδ1, hu_ball⟩
  rcases Metric.isOpen_iff.mp hv y0 hy0 with ⟨δ2, hδ2, hv_ball⟩
  let δ : ℝ := min δ1 δ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  let Q : Set E2 := Set.Ioo (x0 - δ) (x0 + δ) ×ˢ Set.Ioo (y0 - δ) (y0 + δ)
  have hQ_sub : Q ⊆ P.P_tilde := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    apply huv
    refine ⟨hu_ball ?_, hv_ball ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, min_le_left δ1 δ2], by linarith [hx.2, min_le_left δ1 δ2]⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1, min_le_right δ1 δ2], by linarith [hy.2, min_le_right δ1 δ2]⟩
  let xc : ℝ := pocketCentroid P
  have hint : IntegrableOn (fun z : E2 => (z.1 - xc) ^ 2) P.P_tilde :=
    pocket_continuous_integrableOn P (by fun_prop)
  have hmono : (∫ z in Q, (z.1 - xc) ^ 2) ≤ pocketMomentIx P := by
    unfold pocketMomentIx
    exact setIntegral_mono_set hint
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hQ_sub)
  have hQ_eval :
      (∫ z in Q, (z.1 - xc) ^ 2) =
        (2 * δ * (x0 - xc) ^ 2 + (2 / 3) * δ ^ 3) * (2 * δ) := by
    dsimp only [Q]
    rw [setIntegral_fst_prod (fun x => (x - xc) ^ 2),
      setIntegral_Ioo_sub_sq (by linarith : x0 - δ ≤ x0 + δ),
      Real.volume_real_Ioo_of_le (by linarith : y0 - δ ≤ y0 + δ)]
    ring
  have hQ_pos : 0 < ∫ z in Q, (z.1 - xc) ^ 2 := by
    rw [hQ_eval]
    have h1 : 0 < 2 * δ * (x0 - xc) ^ 2 + (2 / 3) * δ ^ 3 :=
      add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    exact mul_pos h1 (by positivity)
  exact lt_of_lt_of_le hQ_pos hmono

private lemma pocketDecayDepth_pos {Lx Ly : ℝ} (P : PocketAperture Lx Ly) :
    0 < pocketDecayDepth P := by
  unfold pocketDecayDepth
  have hdiv : 0 < pocketMomentIx P / area2 P.P_tilde :=
    div_pos (pocketMomentIx_pos P) P.area_pos
  positivity

private lemma two_area_mul_pocketDecayDepth_sq {Lx Ly : ℝ} (P : PocketAperture Lx Ly) :
    2 * area2 P.P_tilde * (pocketDecayDepth P) ^ 2 = (1 / 2) * pocketMomentIx P := by
  unfold pocketDecayDepth
  have hA : 0 < area2 P.P_tilde := P.area_pos
  have hI : 0 ≤ pocketMomentIx P / area2 P.P_tilde :=
    div_nonneg (pocketMomentIx_pos P).le hA.le
  rw [mul_pow, Real.sq_sqrt hI]
  field_simp [hA.ne']

private lemma depthTanh_bounds (d : ℝ≥0∞) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    0 ≤ depthTanh d ℓ ∧ depthTanh d ℓ ≤ 1 := by
  unfold depthTanh
  split_ifs with hd
  · exact ⟨zero_le_one, le_rfl⟩
  · refine ⟨?_, (Real.tanh_lt_one _).le⟩
    rw [Real.tanh_eq]
    have hx : 0 ≤ d.toReal / ℓ := div_nonneg ENNReal.toReal_nonneg hℓ.le
    have hexp : Real.exp (-(d.toReal / ℓ)) ≤ Real.exp (d.toReal / ℓ) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpos : 0 < Real.exp (d.toReal / ℓ) + Real.exp (-(d.toReal / ℓ)) := by positivity
    exact div_nonneg (sub_nonneg.mpr hexp) hpos.le

private noncomputable def optProfileG {Lx Ly : ℝ} (P : PocketAperture Lx Ly) (ξ : ℝ) : ℝ :=
  let ℓ := pocketDecayDepth P
  if P.d = ⊤ then
    Real.exp (-ξ / ℓ)
  else
    Real.cosh ((P.d.toReal - ξ) / ℓ) / Real.cosh (P.d.toReal / ℓ)

private noncomputable def optProfileGDeriv {Lx Ly : ℝ} (P : PocketAperture Lx Ly) (ξ : ℝ) : ℝ :=
  let ℓ := pocketDecayDepth P
  if P.d = ⊤ then
    -(1 / ℓ) * Real.exp (-ξ / ℓ)
  else
    -(1 / ℓ) * Real.sinh ((P.d.toReal - ξ) / ℓ) / Real.cosh (P.d.toReal / ℓ)

private lemma optProfileG_zero {Lx Ly : ℝ} (P : PocketAperture Lx Ly) :
    optProfileG P 0 = 1 := by
  unfold optProfileG
  dsimp only
  split_ifs with hd
  · simp
  · have hC : Real.cosh (P.d.toReal / pocketDecayDepth P) ≠ 0 := (Real.cosh_pos _).ne'
    rw [sub_zero, div_self hC]

private lemma hasDerivAt_optProfileG {Lx Ly : ℝ} (P : PocketAperture Lx Ly) (ξ : ℝ) :
    HasDerivAt (optProfileG P) (optProfileGDeriv P ξ) ξ := by
  let ℓ := pocketDecayDepth P
  by_cases hd : P.d = ⊤
  · have hfun : optProfileG P = fun t => Real.exp (-t / ℓ) := by
      funext t
      simp [optProfileG, hd, ℓ]
    have hval : optProfileGDeriv P ξ = -(1 / ℓ) * Real.exp (-ξ / ℓ) := by
      simp [optProfileGDeriv, hd, ℓ]
    rw [hfun, hval]
    have h1 : HasDerivAt (fun t : ℝ => -t / ℓ) (-(1 / ℓ)) ξ := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id' ξ).neg).div_const ℓ
    exact h1.exp.congr_deriv (by ring)
  · let dk := P.d.toReal
    let C := Real.cosh (dk / ℓ)
    have hfun : optProfileG P = fun t => Real.cosh ((dk - t) / ℓ) / C := by
      funext t
      simp [optProfileG, hd, ℓ, dk, C]
    have hval : optProfileGDeriv P ξ = -(1 / ℓ) * Real.sinh ((dk - ξ) / ℓ) / C := by
      simp [optProfileGDeriv, hd, ℓ, dk, C]
    rw [hfun, hval]
    exact (((((hasDerivAt_id' ξ).const_sub dk).div_const ℓ).cosh).div_const C).congr_deriv
      (by ring)

private lemma continuous_optProfileG {Lx Ly : ℝ} (P : PocketAperture Lx Ly) :
    Continuous (optProfileG P) :=
  continuous_iff_continuousAt.mpr fun ξ => (hasDerivAt_optProfileG P ξ).continuousAt

private lemma continuous_optProfileGDeriv {Lx Ly : ℝ} (P : PocketAperture Lx Ly) :
    Continuous (optProfileGDeriv P) := by
  by_cases hd : P.d = ⊤
  · have hfun :
        optProfileGDeriv P =
          fun ξ => -(1 / pocketDecayDepth P) * Real.exp (-ξ / pocketDecayDepth P) := by
      funext ξ
      simp [optProfileGDeriv, hd]
    rw [hfun]
    exact continuous_const.mul
      (Real.continuous_exp.comp ((continuous_id.neg).div_const (pocketDecayDepth P)))
  · have hfun :
        optProfileGDeriv P =
          fun ξ =>
            -(1 / pocketDecayDepth P) *
              Real.sinh ((P.d.toReal - ξ) / pocketDecayDepth P) /
              Real.cosh (P.d.toReal / pocketDecayDepth P) := by
      funext ξ
      simp [optProfileGDeriv, hd]
    rw [hfun]
    exact (continuous_const.mul
      (Real.continuous_sinh.comp ((continuous_const.sub continuous_id).div_const _))).div_const _

private lemma optProfile_variational_integral_le {Lx Ly : ℝ} (h0 : ℝ) (P : PocketAperture Lx Ly)
    {Z : ℝ} (hZ : 0 < Z) :
    let ℓ := pocketDecayDepth P
    let H := if P.d = ⊤ then Z else min P.d.toReal Z
    (∫ s in Set.Ioo h0 (h0 + H),
      (ℓ ^ 2 * (optProfileGDeriv P (s - h0)) ^ 2 + (optProfileG P (s - h0)) ^ 2)) ≤
      ℓ * depthTanh P.d ℓ := by
  intro ℓ H
  have hℓ : 0 < ℓ := pocketDecayDepth_pos P
  by_cases hd : P.d = ⊤
  · have hH : H = Z := by simp [H, hd]
    rw [hH]
    have hfun :
        (fun s : ℝ =>
          ℓ ^ 2 * (optProfileGDeriv P (s - h0)) ^ 2 + (optProfileG P (s - h0)) ^ 2) =
        (fun s : ℝ => 2 * Real.exp (-2 * (s - h0) / ℓ)) := by
      funext s
      simp only [optProfileG, optProfileGDeriv, hd, ↓reduceIte]
      change ℓ ^ 2 * (-(1 / ℓ) * Real.exp (-(s - h0) / ℓ)) ^ 2 +
        (Real.exp (-(s - h0) / ℓ)) ^ 2 = 2 * Real.exp (-2 * (s - h0) / ℓ)
      have h1 :
          ℓ ^ 2 * (-(1 / ℓ) * Real.exp (-(s - h0) / ℓ)) ^ 2 +
            (Real.exp (-(s - h0) / ℓ)) ^ 2 =
          2 * (Real.exp (-(s - h0) / ℓ) * Real.exp (-(s - h0) / ℓ)) := by
        field_simp [hℓ.ne']
        ring
      rw [h1, ← Real.exp_add]
      congr 2
      ring
    rw [hfun]
    have hderiv : ∀ s : ℝ, HasDerivAt
        (fun t : ℝ => -ℓ * Real.exp (-2 * (t - h0) / ℓ))
        (2 * Real.exp (-2 * (s - h0) / ℓ)) s := by
      intro s
      have hu : HasDerivAt (fun t : ℝ => -2 * (t - h0) / ℓ) (-2 / ℓ) s := by
        have h0' := (((hasDerivAt_id' s).sub_const h0).const_mul (-2)).div_const ℓ
        exact h0'.congr_deriv (by ring)
      exact (hu.exp.const_mul (-ℓ)).congr_deriv (by field_simp [hℓ.ne'])
    have hcont : Continuous (fun s : ℝ => 2 * Real.exp (-2 * (s - h0) / ℓ)) :=
      continuous_const.mul
        (Real.continuous_exp.comp (((continuous_const.mul (continuous_id.sub continuous_const))).div_const ℓ))
    rw [setIntegral_Ioo_eq_sub_of_hasDerivAt (by linarith : h0 ≤ h0 + Z) hderiv hcont]
    have hexp_pos : 0 < Real.exp (-2 * (h0 + Z - h0) / ℓ) := Real.exp_pos _
    have h0_sub : -2 * (h0 - h0) / ℓ = 0 := by ring
    rw [h0_sub, Real.exp_zero]
    simp only [depthTanh, hd, ↓reduceIte]
    have hprod_pos : 0 < ℓ * Real.exp (-2 * (h0 + Z - h0) / ℓ) := mul_pos hℓ hexp_pos
    have hneg_eq :
        -ℓ * Real.exp (-2 * (h0 + Z - h0) / ℓ) - -ℓ * 1 =
          ℓ * 1 - ℓ * Real.exp (-2 * (h0 + Z - h0) / ℓ) := by ring
    linarith
  · let dk := P.d.toReal
    have hdk : 0 < dk := ENNReal.toReal_pos P.d_pos.ne' hd
    have hH_eq : H = min dk Z := by simp [H, hd, dk]
    have hH_pos : 0 < H := by rw [hH_eq]; exact lt_min hdk hZ
    have hH_le_dk : H ≤ dk := by rw [hH_eq]; exact min_le_left dk Z
    let C := Real.cosh (dk / ℓ)
    have hC : 0 < C := Real.cosh_pos _
    have hfun :
        (fun s : ℝ =>
          ℓ ^ 2 * (optProfileGDeriv P (s - h0)) ^ 2 + (optProfileG P (s - h0)) ^ 2) =
        (fun s : ℝ =>
          ((Real.sinh ((dk - (s - h0)) / ℓ)) ^ 2 +
            (Real.cosh ((dk - (s - h0)) / ℓ)) ^ 2) / C ^ 2) := by
      funext s
      simp only [optProfileG, optProfileGDeriv, hd, ↓reduceIte]
      change ℓ ^ 2 * (-(1 / ℓ) * Real.sinh ((dk - (s - h0)) / ℓ) / C) ^ 2 +
        (Real.cosh ((dk - (s - h0)) / ℓ) / C) ^ 2 =
        ((Real.sinh ((dk - (s - h0)) / ℓ)) ^ 2 +
          (Real.cosh ((dk - (s - h0)) / ℓ)) ^ 2) / C ^ 2
      field_simp [hℓ.ne', hC.ne']
    rw [hfun]
    have hderiv : ∀ s : ℝ, HasDerivAt
        (fun t : ℝ =>
          -ℓ * (Real.sinh ((dk - (t - h0)) / ℓ) * Real.cosh ((dk - (t - h0)) / ℓ)) / C ^ 2)
        (((Real.sinh ((dk - (s - h0)) / ℓ)) ^ 2 +
          (Real.cosh ((dk - (s - h0)) / ℓ)) ^ 2) / C ^ 2) s := by
      intro s
      have hu := (((hasDerivAt_id' s).sub_const h0).const_sub dk).div_const ℓ
      exact (((hu.sinh.mul hu.cosh).const_mul (-ℓ)).div_const (C ^ 2)).congr_deriv
        (by field_simp [hℓ.ne', hC.ne']; ring)
    have hu_cont : Continuous (fun s : ℝ => (dk - (s - h0)) / ℓ) :=
      (continuous_const.sub (continuous_id.sub continuous_const)).div_const ℓ
    have hcont :
        Continuous (fun s : ℝ =>
          ((Real.sinh ((dk - (s - h0)) / ℓ)) ^ 2 +
            (Real.cosh ((dk - (s - h0)) / ℓ)) ^ 2) / C ^ 2) :=
      (((Real.continuous_sinh.comp hu_cont).pow 2).add
        ((Real.continuous_cosh.comp hu_cont).pow 2)).div_const (C ^ 2)
    rw [setIntegral_Ioo_eq_sub_of_hasDerivAt (by linarith : h0 ≤ h0 + H) hderiv hcont]
    have hargH : 0 ≤ (dk - (h0 + H - h0)) / ℓ := div_nonneg (by linarith) hℓ.le
    have hsinh_nn : 0 ≤ Real.sinh ((dk - (h0 + H - h0)) / ℓ) := by
      rw [Real.sinh_eq]
      have hexp :
          Real.exp (-((dk - (h0 + H - h0)) / ℓ)) ≤
            Real.exp ((dk - (h0 + H - h0)) / ℓ) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have hcosh_pos : 0 < Real.cosh ((dk - (h0 + H - h0)) / ℓ) := Real.cosh_pos _
    have htop_nonpos :
        -ℓ * (Real.sinh ((dk - (h0 + H - h0)) / ℓ) *
          Real.cosh ((dk - (h0 + H - h0)) / ℓ)) / C ^ 2 ≤ 0 := by
      rw [neg_mul, neg_div]
      exact neg_nonpos.mpr (by positivity)
    have hbot_eq :
        -(-ℓ * (Real.sinh ((dk - (h0 - h0)) / ℓ) *
          Real.cosh ((dk - (h0 - h0)) / ℓ)) / C ^ 2) =
        ℓ * depthTanh P.d ℓ := by
      have h00 : (dk - (h0 - h0)) / ℓ = dk / ℓ := by ring
      rw [h00]
      simp only [depthTanh, hd, ↓reduceIte, Real.tanh_eq_sinh_div_cosh]
      change -(-ℓ * (Real.sinh (dk / ℓ) * Real.cosh (dk / ℓ)) / C ^ 2) =
        ℓ * (Real.sinh (dk / ℓ) / C)
      field_simp [hC.ne']
      ring
    linarith

private lemma truncPocket_stress_integral_le {Lx Ly : ℝ} (h0 : ℝ) (P : PocketAperture Lx Ly)
    {Z : ℝ} (hZ : 0 < Z) :
    let S_Z := {p ∈ pocketPrism h0 P | p.2 < h0 + Z}
    let A_P : E3 → Mat3 := fun p =>
      dev3 (pocketStress (pocketCentroid P)
        (optProfileG P (p.2 - h0)) (optProfileGDeriv P (p.2 - h0)) p.1.1)
    IntegrableOn (fun p => frobSq3 (A_P p)) S_Z ∧
    (∫ p in S_Z, frobSq3 (A_P p)) ≤
      2 * area2 P.P_tilde * pocketDecayDepth P * depthTanh P.d (pocketDecayDepth P) := by
  intro S_Z A_P
  let H : ℝ := if P.d = ⊤ then Z else min P.d.toReal Z
  have hH_pos : 0 < H := by
    by_cases hd : P.d = ⊤
    · simp [H, hd, hZ]
    · simp only [H, hd, ↓reduceIte]
      exact lt_min (ENNReal.toReal_pos P.d_pos.ne' hd) hZ
  have hSZ_eq : S_Z = P.P_tilde ×ˢ Set.Ioo h0 (h0 + H) := by
    by_cases hd : P.d = ⊤
    · ext ⟨z, s⟩
      simp only [S_Z, pocketPrism, H, hd, ↓reduceIte, ENNReal.ofReal_lt_top, and_true,
        Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioo, and_assoc]
    · ext ⟨z, s⟩
      simp only [S_Z, pocketPrism, H, hd, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨hz, hs0, hsd⟩, hsZ⟩
        have hsd' : s - h0 < P.d.toReal :=
          (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hd).mp hsd
        have hmin : s - h0 < min P.d.toReal Z := lt_min hsd' (by linarith)
        exact ⟨hz, hs0, by linarith⟩
      · rintro ⟨hz, hs0, hsH⟩
        have hmin : s - h0 < min P.d.toReal Z := by linarith
        rcases lt_min_iff.mp hmin with ⟨hsd', hsZ'⟩
        exact ⟨⟨hz, hs0, (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hd).mpr hsd'⟩, by linarith⟩
  let xc := pocketCentroid P
  let ℓ := pocketDecayDepth P
  let f1 : E2 → ℝ := fun z => (1 / 2) * (z.1 - xc) ^ 2
  let g1 : ℝ → ℝ := fun s => (optProfileGDeriv P (s - h0)) ^ 2
  let f2 : E2 → ℝ := fun _ => (2 : ℝ)
  let g2 : ℝ → ℝ := fun s => (optProfileG P (s - h0)) ^ 2
  have hf1_int : IntegrableOn f1 P.P_tilde := pocket_continuous_integrableOn P (by fun_prop)
  have hf2_int : IntegrableOn f2 P.P_tilde := pocket_continuous_integrableOn P continuous_const
  have hg1_cont : Continuous g1 :=
    ((continuous_optProfileGDeriv P).comp (continuous_id.sub continuous_const)).pow 2
  have hg2_cont : Continuous g2 :=
    ((continuous_optProfileG P).comp (continuous_id.sub continuous_const)).pow 2
  have hg1_int : IntegrableOn g1 (Set.Ioo h0 (h0 + H)) :=
    hg1_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hg2_int : IntegrableOn g2 (Set.Ioo h0 (h0 + H)) :=
    hg2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hp1_int : IntegrableOn (fun p : E3 => f1 p.1 * g1 p.2) (P.P_tilde ×ˢ Set.Ioo h0 (h0 + H)) :=
    integrableOn_prod_E2_R_mul hf1_int hg1_int
  have hp2_int : IntegrableOn (fun p : E3 => f2 p.1 * g2 p.2) (P.P_tilde ×ˢ Set.Ioo h0 (h0 + H)) :=
    integrableOn_prod_E2_R_mul hf2_int hg2_int
  have hfun_eq : (fun p : E3 => frobSq3 (A_P p)) = (fun p : E3 => f1 p.1 * g1 p.2 + f2 p.1 * g2 p.2) := by
    funext p
    dsimp only [A_P, f1, g1, f2, g2, xc]
    exact frobSq3_dev3_pocketStress _ _ _ _
  rw [hSZ_eq, hfun_eq]
  refine ⟨hp1_int.add hp2_int, ?_⟩
  rw [integral_add hp1_int hp2_int,
    setIntegral_prod_E2_R_mul f1 g1, setIntegral_prod_E2_R_mul f2 g2]
  have hf1_eval : (∫ z in P.P_tilde, f1 z) = 2 * area2 P.P_tilde * ℓ ^ 2 := by
    dsimp only [f1, xc, ℓ]
    rw [integral_const_mul]
    change (1 / 2) * pocketMomentIx P = 2 * area2 P.P_tilde * (pocketDecayDepth P) ^ 2
    exact (two_area_mul_pocketDecayDepth_sq P).symm
  have hf2_eval : (∫ z in P.P_tilde, f2 z) = 2 * area2 P.P_tilde := by
    dsimp only [f2]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    unfold area2
    ring
  rw [hf1_eval, hf2_eval]
  have hcomb :
      (2 * area2 P.P_tilde * ℓ ^ 2) * (∫ s in Set.Ioo h0 (h0 + H), g1 s) +
        (2 * area2 P.P_tilde) * (∫ s in Set.Ioo h0 (h0 + H), g2 s) =
      (2 * area2 P.P_tilde) *
        (∫ s in Set.Ioo h0 (h0 + H), (ℓ ^ 2 * g1 s + g2 s)) := by
    rw [integral_add (hg1_int.const_mul (ℓ ^ 2)) hg2_int, integral_const_mul]
    ring
  rw [hcomb]
  have hvar := optProfile_variational_integral_le h0 P hZ
  have hA_nn : 0 ≤ 2 * area2 P.P_tilde := by
    have := P.area_pos
    positivity
  have hmul := mul_le_mul_of_nonneg_left hvar hA_nn
  linarith

private lemma neg_bulk_integral_le_young {S : Set E3} {η β : ℝ} (hη : 0 < η) (hβ : 0 < β)
    {A B : E3 → Mat3}
    (hA_int : IntegrableOn (fun p => frobSq3 (A p)) S)
    (hB_int : IntegrableOn (fun p => frobSq3 (B p)) S) :
    -(∫ p in S, matInner3 (A p) (B p)) ≤
      (1 / (8 * η * β)) * (∫ p in S, frobSq3 (A p)) +
        (2 * η * β) * (∫ p in S, frobSq3 (B p)) := by
  let R : E3 → ℝ := fun p =>
    (1 / (8 * η * β)) * frobSq3 (A p) + (2 * η * β) * frobSq3 (B p)
  have hR_int : IntegrableOn R S :=
    (hA_int.const_mul (1 / (8 * η * β))).add (hB_int.const_mul (2 * η * β))
  have hR_eval :
      (∫ p in S, R p) =
        (1 / (8 * η * β)) * (∫ p in S, frobSq3 (A p)) +
          (2 * η * β) * (∫ p in S, frobSq3 (B p)) := by
    dsimp only [R]
    rw [integral_add (hA_int.const_mul _) (hB_int.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [← hR_eval]
  by_cases hf : IntegrableOn (fun p => matInner3 (A p) (B p)) S
  · rw [← integral_neg]
    exact setIntegral_mono hf.neg hR_int fun p => neg_matInner3_le_young hη hβ (A p) (B p)
  · rw [integral_undef hf, neg_zero]
    exact integral_nonneg fun p => by
      dsimp only [R]
      have h1 : 0 ≤ frobSq3 (A p) := frobSq3_nonneg (A p)
      have h2 : 0 ≤ frobSq3 (B p) := frobSq3_nonneg (B p)
      positivity

private lemma runner_integrable_and_young_bound
    {Lx Ly h0 η U : ℝ} {M : ℕ} (hη : 0 < η)
    {D : Set E3} {b0 : E2 → ℝ} {pockets : Fin M → PocketAperture Lx Ly}
    {gradU : E3 → Mat3} {uExtX : E3 → ℝ} {uRunner : E2 → E2}
    (hIn : StokesDualGreenInputs D h0 U b0 pockets gradU uExtX uRunner)
    (hu_meas : AEStronglyMeasurable (fun z => (uRunner z).1) (volume.restrict (periodCell Lx Ly))) :
    let cell := periodCell Lx Ly
    IntegrableOn (fun z => (uRunner z).1) cell ∧
    ∀ β : ℝ, 0 < β →
      (∫ z in cell, (U - (uRunner z).1)) ≤
        (1 / (4 * η * β)) * (∫ z in cell, b0 z) +
          β * η * (∫ z in {z ∈ cell | 0 < b0 z},
            (((uRunner z).1 - U) ^ 2 + ((uRunner z).2) ^ 2) / b0 z) := by
  intro cell
  let g0 : E2 → ℝ := fun z => (((uRunner z).1 - U) ^ 2 + ((uRunner z).2) ^ 2) / b0 z
  rcases runner_slip_indicator_integral measurableSet_periodCell
    hIn.b0_integrable hIn.runner_integrable with ⟨hg0_int, hg0_eq⟩
  have hconstU : IntegrableOn (fun _ : E2 => U) cell :=
    integrableOn_const volume_periodCell_lt_top.ne
  have hdiff_int : IntegrableOn (fun z => (uRunner z).1 - U) cell := by
    refine Integrable.mono'
      (((hg0_int.add hIn.b0_integrable)).const_mul (1 / 2))
      (hu_meas.sub aestronglyMeasurable_const) ?_
    filter_upwards [hIn.b0_nonneg, hIn.noslip_runner] with z hb0 hnoslip
    rw [Real.norm_eq_abs]
    change |(uRunner z).1 - U| ≤ (1 / 2) * ((if 0 < b0 z then g0 z else 0) + b0 z)
    by_cases hb : 0 < b0 z
    · simp only [hb, ↓reduceIte]
      dsimp only [g0]
      have hsq : 0 ≤ (|(uRunner z).1 - U| - b0 z) ^ 2 / (2 * b0 z) := by positivity
      have hextra : 0 ≤ ((uRunner z).2) ^ 2 / (2 * b0 z) := by positivity
      have hid :
          (1 / 2) * ((((uRunner z).1 - U) ^ 2 + ((uRunner z).2) ^ 2) / b0 z + b0 z) -
            |(uRunner z).1 - U| =
          (|(uRunner z).1 - U| - b0 z) ^ 2 / (2 * b0 z) + ((uRunner z).2) ^ 2 / (2 * b0 z) := by
        rw [sub_sq (|(uRunner z).1 - U|) (b0 z), sq_abs]
        field_simp [hb.ne']
        ring
      linarith
    · simp only [hb, ↓reduceIte, zero_add]
      have hb_eq : b0 z = 0 := by linarith
      rw [congrArg Prod.fst (hnoslip hb_eq), hb_eq, sub_self, abs_zero, mul_zero]
  have hu_int : IntegrableOn (fun z => (uRunner z).1) cell := by
    have hsum := hdiff_int.add hconstU
    convert hsum using 1
    funext z
    dsimp only [Pi.add_apply]
    ring
  refine ⟨hu_int, fun β hβ => ?_⟩
  let L : E2 → ℝ := fun z => U - (uRunner z).1
  let R : E2 → ℝ := fun z =>
    (1 / (4 * η * β)) * b0 z + (β * η) * (if 0 < b0 z then g0 z else 0)
  have hL_int : IntegrableOn L cell := hconstU.sub hu_int
  have hR_int : IntegrableOn R cell :=
    (hIn.b0_integrable.const_mul _).add (hg0_int.const_mul _)
  have hle : L ≤ᵐ[volume.restrict cell] R := by
    filter_upwards [hIn.b0_nonneg, hIn.noslip_runner] with z hb0 hnoslip
    dsimp only [L, R, g0]
    by_cases hb : 0 < b0 z
    · simp only [hb, ↓reduceIte]
      have hsq : 0 ≤ (b0 z - 2 * η * β * (U - (uRunner z).1)) ^ 2 / (4 * η * β * b0 z) := by
        positivity
      have hextra : 0 ≤ (β * η) * (((uRunner z).2) ^ 2 / b0 z) := by positivity
      have hid :
          ((1 / (4 * η * β)) * b0 z +
            (β * η) * ((((uRunner z).1 - U) ^ 2 + ((uRunner z).2) ^ 2) / b0 z)) -
            (U - (uRunner z).1) =
          (b0 z - 2 * η * β * (U - (uRunner z).1)) ^ 2 / (4 * η * β * b0 z) +
            (β * η) * (((uRunner z).2) ^ 2 / b0 z) := by
        field_simp [hη.ne', hβ.ne', hb.ne']
        ring
      linarith
    · simp only [hb, ↓reduceIte, mul_zero, add_zero]
      have hb_eq : b0 z = 0 := by linarith
      rw [congrArg Prod.fst (hnoslip hb_eq), hb_eq, sub_self, mul_zero]
  have hmono : (∫ z in cell, L z) ≤ ∫ z in cell, R z :=
    setIntegral_mono_ae_restrict hL_int hR_int hle
  have hR_eval :
      (∫ z in cell, R z) =
        (1 / (4 * η * β)) * (∫ z in cell, b0 z) +
          (β * η) * (∫ z in {z ∈ cell | 0 < b0 z}, g0 z) := by
    dsimp only [R]
    rw [integral_add (hIn.b0_integrable.const_mul _) (hg0_int.const_mul _),
      integral_const_mul, integral_const_mul, hg0_eq]
  rwa [hR_eval] at hmono

private lemma exists_truncation_topCap_le
    {Lx Ly h0 : ℝ} {M : ℕ} (pockets : Fin M → PocketAperture Lx Ly) {uExtX : E3 → ℝ}
    (huExt : ∀ k : Fin M, IntegrableOn (fun p => (uExtX p) ^ 2) (pocketPrism h0 (pockets k)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : ℝ, 0 < Z ∧
      (∑ k : Fin M,
        if ENNReal.ofReal Z < (pockets k).d then
          ∫ z in (pockets k).P_tilde, optProfileG (pockets k) Z * uExtX (z, h0 + Z)
        else 0) ≤ ε := by
  let S_inf : Finset (Fin M) := Finset.univ.filter (fun k : Fin M => (pockets k).d = ⊤)
  let F : Fin M → E3 → ℝ := fun k =>
    ((pockets k).P_tilde ×ˢ Set.Ioi h0).indicator (fun p => (uExtX p) ^ 2)
  have hFk_int : ∀ k ∈ S_inf, Integrable (F k) (volume.prod volume) := by
    intro k hk
    have hd : (pockets k).d = ⊤ := (Finset.mem_filter.mp hk).2
    have hprism : pocketPrism h0 (pockets k) = (pockets k).P_tilde ×ˢ Set.Ioi h0 := by
      ext ⟨z, s⟩
      simp [pocketPrism, hd, ENNReal.ofReal_lt_top]
    have hmeas : MeasurableSet ((pockets k).P_tilde ×ˢ Set.Ioi h0) :=
      (pockets k).isOpen.measurableSet.prod measurableSet_Ioi
    rw [← Measure.volume_eq_prod E2 ℝ]
    exact (integrable_indicator_iff hmeas).mpr (hprism ▸ huExt k)
  let ψ : Fin M → ℝ → ℝ := fun k s => ∫ z : E2, F k (z, s)
  have hψ_nn : ∀ k s, 0 ≤ ψ k s := by
    intro k s
    refine integral_nonneg fun z => ?_
    by_cases hp : (z, s) ∈ (pockets k).P_tilde ×ˢ Set.Ioi h0
    · simp [F, hp, sq_nonneg]
    · simp [F, hp]
  have hae_all :
      ∀ᵐ s : ℝ ∂volume,
        ∀ k : Fin M, (pockets k).d = ⊤ → Integrable (fun z : E2 => F k (z, s)) volume := by
    rw [ae_all_iff]
    intro k
    by_cases hd : (pockets k).d = ⊤
    · have hk : k ∈ S_inf := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hd⟩
      exact ((hFk_int k hk).prod_left_ae).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hd
  let Ψ : ℝ → ℝ := fun s => ∑ k ∈ S_inf, ψ k s
  have hΨ_nn : ∀ s, 0 ≤ Ψ s := fun s => Finset.sum_nonneg fun k _ => hψ_nn k s
  have hΨ_int : Integrable Ψ volume :=
    integrable_finsetSum S_inf fun k hk => (hFk_int k hk).integral_prod_right
  let Z0 : ℝ := 1 + ∑ k : Fin M, (pockets k).d.toReal
  have hZ0 : 1 ≤ Z0 := by
    have hsum_nn : 0 ≤ ∑ k : Fin M, (pockets k).d.toReal :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    dsimp only [Z0]
    linarith
  let wTerm : Fin M → ℝ := fun k =>
    (1 / 2) * pocketDecayDepth (pockets k) * (1 + area2 (pockets k).P_tilde)
  have hwTerm_nn : ∀ k, 0 ≤ wTerm k := by
    intro k
    dsimp only [wTerm]
    have h1 := pocketDecayDepth_pos (pockets k)
    have h2 := (pockets k).area_pos
    positivity
  let C_top : ℝ := ∑ k : Fin M, wTerm k
  have hC_nn : 0 ≤ C_top := Finset.sum_nonneg fun k _ => hwTerm_nn k
  let Z1 : ℝ := C_top / ε
  let B : ℝ := h0 + max Z0 Z1
  let L : ℝ := (∫ t : ℝ, Ψ t) + 2
  have hL : 2 ≤ L := by
    have hint_nn : 0 ≤ ∫ t : ℝ, Ψ t := integral_nonneg hΨ_nn
    dsimp only [L]
    linarith
  let I : Set ℝ := Set.Ioo B (B + L)
  have hex :
      ∃ s ∈ I, Ψ s ≤ 1 ∧
        ∀ k : Fin M, (pockets k).d = ⊤ → Integrable (fun z : E2 => F k (z, s)) volume := by
    by_contra hne
    have hge1 : ∀ᵐ s ∂(volume.restrict I), (1 : ℝ) ≤ Ψ s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_all]
        with s hsI hall
      by_contra hlt
      push Not at hlt
      exact hne ⟨s, hsI, hlt.le, hall⟩
    have hI_vol : volume I < ⊤ := by
      dsimp only [I]
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    have h1_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) I := integrableOn_const hI_vol.ne
    have hL_le : L ≤ ∫ s in I, Ψ s := by
      have hc : (∫ _ in I, (1 : ℝ)) = L := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
        dsimp only [I]
        rw [Real.volume_real_Ioo_of_le (by linarith : B ≤ B + L)]
        ring
      rw [← hc]
      exact setIntegral_mono_ae_restrict h1_int hΨ_int.integrableOn hge1
    have h_le_tot : (∫ s in I, Ψ s) ≤ ∫ t : ℝ, Ψ t :=
      setIntegral_le_integral hΨ_int (Eventually.of_forall hΨ_nn)
    dsimp only [L] at hL_le
    linarith
  rcases hex with ⟨s, hsI, hΨs, hall⟩
  let Z : ℝ := s - h0
  have hB_lt : max Z0 Z1 < Z := by
    have h1 : B < s := hsI.1
    dsimp only [B, Z] at h1 ⊢
    linarith
  have hZ_gt_Z0 : Z0 < Z := lt_of_le_of_lt (le_max_left Z0 Z1) hB_lt
  have hZ_gt_Z1 : Z1 < Z := lt_of_le_of_lt (le_max_right Z0 Z1) hB_lt
  have hZ_pos : 0 < Z := by linarith
  have hs_eq : h0 + Z = s := by
    dsimp only [Z]
    ring
  refine ⟨Z, hZ_pos, ?_⟩
  have hterm_le : ∀ k : Fin M,
      (if ENNReal.ofReal Z < (pockets k).d then
        ∫ z in (pockets k).P_tilde, optProfileG (pockets k) Z * uExtX (z, h0 + Z)
      else 0) ≤ (1 / Z) * wTerm k := by
    intro k
    by_cases hd : (pockets k).d = ⊤
    · have hk_mem : k ∈ S_inf := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hd⟩
      have hlt_top : ENNReal.ofReal Z < (pockets k).d := by
        rw [hd]
        exact ENNReal.ofReal_lt_top
      simp only [hlt_top, ↓reduceIte]
      have hF_ind :
          (fun z : E2 => F k (z, s)) =
            (pockets k).P_tilde.indicator (fun z => (uExtX (z, h0 + Z)) ^ 2) := by
        funext z
        have hs_gt : h0 < s := by
          rw [← hs_eq]
          linarith
        by_cases hz : z ∈ (pockets k).P_tilde
        · have hp : (z, s) ∈ (pockets k).P_tilde ×ˢ Set.Ioi h0 := ⟨hz, hs_gt⟩
          rw [Set.indicator_of_mem hz]
          simpa only [F, hs_eq] using Set.indicator_of_mem hp (fun p : E3 => (uExtX p) ^ 2)
        · have hp : (z, s) ∉ (pockets k).P_tilde ×ˢ Set.Ioi h0 := fun h => hz h.1
          rw [Set.indicator_of_notMem hz]
          exact Set.indicator_of_notMem hp _
      have hu2_int :
          IntegrableOn (fun z => (uExtX (z, h0 + Z)) ^ 2) (pockets k).P_tilde :=
        (integrable_indicator_iff (pockets k).isOpen.measurableSet).mp (hF_ind ▸ hall k hd)
      have hu2_le_one :
          (∫ z in (pockets k).P_tilde, (uExtX (z, h0 + Z)) ^ 2) ≤ 1 := by
        have heq_ψ : (∫ z in (pockets k).P_tilde, (uExtX (z, h0 + Z)) ^ 2) = ψ k s := by
          dsimp only [ψ]
          rw [hF_ind, integral_indicator (pockets k).isOpen.measurableSet]
        rw [heq_ψ]
        have hle_Ψ : ψ k s ≤ Ψ s :=
          Finset.single_le_sum (fun j _ => hψ_nn j s) hk_mem
        exact hle_Ψ.trans hΨs
      let ℓ := pocketDecayDepth (pockets k)
      have hℓ : 0 < ℓ := pocketDecayDepth_pos (pockets k)
      have hgZ : optProfileG (pockets k) Z = Real.exp (-Z / ℓ) := by
        simp [optProfileG, hd, ℓ]
      let a : ℝ := Real.exp (-Z / ℓ)
      have ha_pos : 0 < a := Real.exp_pos _
      let Maj : E2 → ℝ := fun z => (1 / 2) * a * ((uExtX (z, h0 + Z)) ^ 2 + 1)
      have hconst1 : IntegrableOn (fun _ : E2 => (1 : ℝ)) (pockets k).P_tilde :=
        integrableOn_const (pockets k).isBounded.measure_lt_top.ne
      have hMaj_int : IntegrableOn Maj (pockets k).P_tilde :=
        (hu2_int.add hconst1).const_mul ((1 / 2) * a)
      have hint_le_Maj :
          (∫ z in (pockets k).P_tilde, optProfileG (pockets k) Z * uExtX (z, h0 + Z)) ≤
            ∫ z in (pockets k).P_tilde, Maj z := by
        rw [hgZ]
        change (∫ z in (pockets k).P_tilde, a * uExtX (z, h0 + Z)) ≤ _
        by_cases hprod_int : IntegrableOn (fun z => a * uExtX (z, h0 + Z)) (pockets k).P_tilde
        · refine setIntegral_mono hprod_int hMaj_int fun z => ?_
          dsimp only [Maj]
          have hnn : 0 ≤ (1 / 2) * a * (uExtX (z, h0 + Z) - 1) ^ 2 := by positivity
          have hid :
              (1 / 2) * a * ((uExtX (z, h0 + Z)) ^ 2 + 1) - a * uExtX (z, h0 + Z) =
                (1 / 2) * a * (uExtX (z, h0 + Z) - 1) ^ 2 := by ring
          linarith
        · rw [integral_undef hprod_int]
          exact integral_nonneg fun z => by
            dsimp only [Maj]
            positivity
      have hMaj_eval :
          (∫ z in (pockets k).P_tilde, Maj z) =
            (1 / 2) * a *
              ((∫ z in (pockets k).P_tilde, (uExtX (z, h0 + Z)) ^ 2) +
                area2 (pockets k).P_tilde) := by
        dsimp only [Maj]
        rw [integral_const_mul, integral_add hu2_int hconst1,
          MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
        rfl
      have hMaj_le :
          (∫ z in (pockets k).P_tilde, Maj z) ≤
            (1 / 2) * a * (1 + area2 (pockets k).P_tilde) := by
        rw [hMaj_eval]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have ha_le : a ≤ ℓ / Z := by
        dsimp only [a]
        rw [neg_div, Real.exp_neg]
        have hdiv_pos : 0 < Z / ℓ := div_pos hZ_pos hℓ
        have hexp_ge : Z / ℓ ≤ Real.exp (Z / ℓ) := by
          have h1 := Real.add_one_le_exp (Z / ℓ)
          linarith
        have hinv : (Real.exp (Z / ℓ))⁻¹ ≤ (Z / ℓ)⁻¹ :=
          (inv_le_inv₀ (Real.exp_pos _) hdiv_pos).mpr hexp_ge
        rwa [inv_div] at hinv
      have hfinal :
          (1 / 2) * a * (1 + area2 (pockets k).P_tilde) ≤ (1 / Z) * wTerm k := by
        have h1 :
            (1 / 2) * a * (1 + area2 (pockets k).P_tilde) ≤
              (1 / 2) * (ℓ / Z) * (1 + area2 (pockets k).P_tilde) := by
          have hA_pos := (pockets k).area_pos
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ha_le (by norm_num)) (by positivity)
        have h2 :
            (1 / 2) * (ℓ / Z) * (1 + area2 (pockets k).P_tilde) = (1 / Z) * wTerm k := by
          dsimp only [wTerm, ℓ]
          ring
        linarith
      exact hint_le_Maj.trans (hMaj_le.trans hfinal)
    · have hdk_le : (pockets k).d.toReal ≤ ∑ j : Fin M, (pockets j).d.toReal :=
        Finset.single_le_sum (f := fun j : Fin M => (pockets j).d.toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ k)
      have hZ_gt_dk : (pockets k).d.toReal < Z := by
        dsimp only [Z0] at hZ_gt_Z0
        linarith
      have hnot_lt : ¬ (ENNReal.ofReal Z < (pockets k).d) := by
        rw [ENNReal.ofReal_lt_iff_lt_toReal hZ_pos.le hd]
        linarith
      simp only [hnot_lt, ↓reduceIte]
      have hw := hwTerm_nn k
      positivity
  have hsum_le :
      (∑ k : Fin M,
        if ENNReal.ofReal Z < (pockets k).d then
          ∫ z in (pockets k).P_tilde, optProfileG (pockets k) Z * uExtX (z, h0 + Z)
        else 0) ≤ (1 / Z) * C_top := by
    dsimp only [C_top]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hterm_le k
  have hC_lt : C_top < Z * ε := (div_lt_iff₀ hε).mp hZ_gt_Z1
  have hdiv_le : (1 / Z) * C_top ≤ ε := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hZ_pos]
    linarith
  exact hsum_le.trans hdiv_le

private lemma thm4_2_cavity_eddy_floor_of_meas
    {Lx Ly h0 η U : ℝ} {M : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hh0 : 0 < h0) (hη : 0 < η) (hU : 0 ≤ U)
    {D : Set E3} {b0 : E2 → ℝ} (pockets : Fin M → PocketAperture Lx Ly)
    {gradU : E3 → Mat3} {uExtX : E3 → ℝ} {uRunner : E2 → E2}
    (hIn : StokesDualGreenInputs D h0 U b0 pockets gradU uExtX uRunner)
    (hu_meas : AEStronglyMeasurable (fun z => (uRunner z).1) (volume.restrict (periodCell Lx Ly))) :
    let cell := periodCell Lx Ly
    let Atot := Lx * Ly
    let b0Bar := Atot⁻¹ * ∫ z in cell, b0 z
    let Φ3D := stokesEnergy3D D cell η U b0 gradU uRunner
    let capFin := ∑ k : Fin M,
      pocketAreaFrac (pockets k) * pocketDecayDepth (pockets k) *
        depthTanh (pockets k).d (pocketDecayDepth (pockets k))
    let capInf := ∑ k : Fin M,
      pocketAreaFrac (pockets k) * pocketDecayDepth (pockets k)
    η * U ^ 2 * Atot / (h0 + b0Bar + capFin) ≤ Φ3D ∧
    η * U ^ 2 * Atot / (h0 + b0Bar + capInf) ≤ η * U ^ 2 * Atot / (h0 + b0Bar + capFin) ∧
    (0 < U → 0 < Φ3D ∧
      η * U ^ 2 * Atot / Φ3D - h0 - b0Bar ≤ capFin ∧ capFin ≤ capInf) := by
  let cell := periodCell Lx Ly
  let Atot := Lx * Ly
  let b0Bar := Atot⁻¹ * ∫ z in cell, b0 z
  let Φ3D := stokesEnergy3D D cell η U b0 gradU uRunner
  let capFin := ∑ k : Fin M,
    pocketAreaFrac (pockets k) * pocketDecayDepth (pockets k) *
      depthTanh (pockets k).d (pocketDecayDepth (pockets k))
  let capInf := ∑ k : Fin M,
    pocketAreaFrac (pockets k) * pocketDecayDepth (pockets k)
  have hAtot : 0 < Atot := mul_pos hLx hLy
  have harea_cell : area2 cell = Atot := area2_periodCell hLx hLy
  have hb0_int_nn : 0 ≤ ∫ z in cell, b0 z := setIntegral_nonneg_of_ae_restrict hIn.b0_nonneg
  have hb0Bar_nn : 0 ≤ b0Bar := mul_nonneg (inv_nonneg.mpr hAtot.le) hb0_int_nn
  have hb0_int_eq : (∫ z in cell, b0 z) = Atot * b0Bar := by
    dsimp only [b0Bar]
    field_simp [hAtot.ne']
  have hΦ_nn : 0 ≤ Φ3D := by
    dsimp only [Φ3D, stokesEnergy3D]
    have h1 : 0 ≤ ∫ p in D, frobSq3 (symPart3 (gradU p)) :=
      integral_nonneg fun p => frobSq3_nonneg _
    have hslip_eq :=
      (runner_slip_indicator_integral measurableSet_periodCell
        hIn.b0_integrable hIn.runner_integrable).2
    have h2 :
        0 ≤ ∫ z in {z ∈ cell | 0 < b0 z},
          (((uRunner z).1 - U) ^ 2 + ((uRunner z).2) ^ 2) / b0 z := by
      rw [← hslip_eq]
      refine integral_nonneg fun z => ?_
      by_cases hb : 0 < b0 z
      · simp only [hb, ↓reduceIte]
        positivity
      · simp [hb]
    positivity
  have hcapFin_nn : 0 ≤ capFin := by
    refine Finset.sum_nonneg fun k _ => ?_
    have hφ : 0 ≤ pocketAreaFrac (pockets k) :=
      div_nonneg (pockets k).area_pos.le hAtot.le
    have hℓ : 0 < pocketDecayDepth (pockets k) := pocketDecayDepth_pos (pockets k)
    have ht : 0 ≤ depthTanh (pockets k).d (pocketDecayDepth (pockets k)) :=
      (depthTanh_bounds (pockets k).d hℓ).1
    positivity
  have hcap_le : capFin ≤ capInf := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hφ : 0 ≤ pocketAreaFrac (pockets k) :=
      div_nonneg (pockets k).area_pos.le hAtot.le
    have hℓ : 0 < pocketDecayDepth (pockets k) := pocketDecayDepth_pos (pockets k)
    have ha : 0 ≤ pocketAreaFrac (pockets k) * pocketDecayDepth (pockets k) :=
      mul_nonneg hφ hℓ.le
    have ht : depthTanh (pockets k).d (pocketDecayDepth (pockets k)) ≤ 1 :=
      (depthTanh_bounds (pockets k).d hℓ).2
    have hnn :
        0 ≤ (pocketAreaFrac (pockets k) * pocketDecayDepth (pockets k)) *
          (1 - depthTanh (pockets k).d (pocketDecayDepth (pockets k))) :=
      mul_nonneg ha (sub_nonneg.mpr ht)
    have hid :
        pocketAreaFrac (pockets k) * pocketDecayDepth (pockets k) -
          pocketAreaFrac (pockets k) * pocketDecayDepth (pockets k) *
            depthTanh (pockets k).d (pocketDecayDepth (pockets k)) =
        (pocketAreaFrac (pockets k) * pocketDecayDepth (pockets k)) *
          (1 - depthTanh (pockets k).d (pocketDecayDepth (pockets k))) := by ring
    linarith
  let Heff : ℝ := h0 + b0Bar + capFin
  let HeffInf : ℝ := h0 + b0Bar + capInf
  have hHeff_pos : 0 < Heff := by
    dsimp only [Heff]
    linarith
  have hHeff_le : Heff ≤ HeffInf := by
    dsimp only [Heff, HeffInf]
    linarith
  have hHeffInf_pos : 0 < HeffInf := lt_of_lt_of_le hHeff_pos hHeff_le
  have hconj2 : η * U ^ 2 * Atot / HeffInf ≤ η * U ^ 2 * Atot / Heff := by
    rw [div_le_div_iff₀ hHeffInf_pos hHeff_pos]
    exact mul_le_mul_of_nonneg_left hHeff_le (by positivity)
  rcases runner_integrable_and_young_bound hη hIn hu_meas with ⟨hu_int, hrunner_young⟩
  have hslab_eq : clearanceSlab cell h0 = cell ×ˢ Set.Ioo 0 h0 := by
    ext ⟨z, s⟩
    simp [clearanceSlab, Set.mem_prod, Set.mem_Ioo]
  have hslab_vol_lt : volume (clearanceSlab cell h0) < ⊤ := by
    rw [hslab_eq, Measure.volume_eq_prod E2 ℝ, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top volume_periodCell_lt_top ENNReal.ofReal_lt_top
  have hslab_A_int :
      IntegrableOn (fun _ : E3 => frobSq3 (dev3 clearanceStress)) (clearanceSlab cell h0) :=
    integrableOn_const hslab_vol_lt.ne
  have hslab_A_eval :
      (∫ _ in clearanceSlab cell h0, frobSq3 (dev3 clearanceStress)) = 2 * Atot * h0 := by
    rw [frobSq3_dev3_clearanceStress, MeasureTheory.setIntegral_const, smul_eq_mul,
      hslab_eq, Measure.volume_eq_prod E2 ℝ, measureReal_prod_prod]
    change (area2 cell * volume.real (Set.Ioo 0 h0)) * 2 = 2 * Atot * h0
    rw [harea_cell, Real.volume_real_Ioo_of_le hh0.le, sub_zero]
    ring
  have hmaster : ∀ β : ℝ, 0 < β → U * Atot ≤ Atot * Heff / (4 * η * β) + β * Φ3D := by
    intro β hβ
    suffices h_eps : ∀ ε : ℝ, 0 < ε → U * Atot - ε ≤ Atot * Heff / (4 * η * β) + β * Φ3D by
      by_contra hlt
      push Not at hlt
      let ε0 : ℝ := (U * Atot - (Atot * Heff / (4 * η * β) + β * Φ3D)) / 2
      have hε0 : 0 < ε0 := by
        dsimp only [ε0]
        linarith
      have h1 := h_eps ε0 hε0
      dsimp only [ε0] at h1
      linarith
    intro ε hε
    rcases exists_truncation_topCap_le pockets hIn.uExtX_l2_pocket hε with ⟨Z, hZ_pos, hTop_le⟩
    have hgreen :=
      hIn.piecewise_green
        (fun k => optProfileG (pockets k))
        (fun k => optProfileGDeriv (pockets k))
        (fun k => optProfileG_zero (pockets k))
        (fun k ξ _ => hasDerivAt_optProfileG (pockets k) ξ)
        (fun k => ⟨(continuous_optProfileG (pockets k)).continuousOn,
          (continuous_optProfileGDeriv (pockets k)).continuousOn⟩)
        Z hZ_pos
    have hU_split :
        U * Atot =
          (∫ z in cell, (U - (uRunner z).1)) + (∫ z in cell, (uRunner z).1) := by
      have hconstU : IntegrableOn (fun _ : E2 => U) cell :=
        integrableOn_const volume_periodCell_lt_top.ne
      rw [integral_sub hconstU hu_int, MeasureTheory.setIntegral_const, smul_eq_mul]
      change U * Atot = volume.real cell * U - (∫ z in cell, (uRunner z).1) + _
      change U * Atot = area2 cell * U - (∫ z in cell, (uRunner z).1) + _
      rw [harea_cell]
      ring
    have hslab_young :=
      neg_bulk_integral_le_young (S := clearanceSlab cell h0) hη hβ
        (A := fun _ => dev3 clearanceStress)
        (B := fun p => symPart3 (gradU p))
        hslab_A_int hIn.grad_slab_integrable
    rw [hslab_A_eval] at hslab_young
    have hpocket_each : ∀ k : Fin M,
        -(∫ p in {p ∈ pocketPrism h0 (pockets k) | p.2 < h0 + Z},
          matInner3 (dev3 (pocketStress (pocketCentroid (pockets k))
            (optProfileG (pockets k) (p.2 - h0))
            (optProfileGDeriv (pockets k) (p.2 - h0)) p.1.1))
            (symPart3 (gradU p))) ≤
        (1 / (8 * η * β)) *
          (2 * Atot * (pocketAreaFrac (pockets k) * pocketDecayDepth (pockets k) *
            depthTanh (pockets k).d (pocketDecayDepth (pockets k)))) +
        (2 * η * β) *
          (∫ p in pocketPrism h0 (pockets k), frobSq3 (symPart3 (gradU p))) := by
      intro k
      rcases truncPocket_stress_integral_le h0 (pockets k) hZ_pos with ⟨hAk_int, hAk_le⟩
      have hBk_int :
          IntegrableOn (fun p => frobSq3 (symPart3 (gradU p)))
            {p ∈ pocketPrism h0 (pockets k) | p.2 < h0 + Z} :=
        (hIn.grad_pocket_integrable k).mono_set (fun _ hp => hp.1)
      have hyk := neg_bulk_integral_le_young hη hβ hAk_int hBk_int
      have hBk_le :
          (∫ p in {p ∈ pocketPrism h0 (pockets k) | p.2 < h0 + Z},
            frobSq3 (symPart3 (gradU p))) ≤
          ∫ p in pocketPrism h0 (pockets k), frobSq3 (symPart3 (gradU p)) :=
        setIntegral_mono_set (hIn.grad_pocket_integrable k)
          (Eventually.of_forall fun _ => frobSq3_nonneg _)
          (Eventually.of_forall fun _ hp => hp.1)
      have harea_k :
          area2 (pockets k).P_tilde = Atot * pocketAreaFrac (pockets k) := by
        unfold pocketAreaFrac
        dsimp only [Atot]
        field_simp [hAtot.ne']
      have hAk_le' :
          (1 / (8 * η * β)) *
            (∫ p in {p ∈ pocketPrism h0 (pockets k) | p.2 < h0 + Z},
              frobSq3 (dev3 (pocketStress (pocketCentroid (pockets k))
                (optProfileG (pockets k) (p.2 - h0))
                (optProfileGDeriv (pockets k) (p.2 - h0)) p.1.1))) ≤
          (1 / (8 * η * β)) *
            (2 * Atot * (pocketAreaFrac (pockets k) * pocketDecayDepth (pockets k) *
              depthTanh (pockets k).d (pocketDecayDepth (pockets k)))) := by
        have hrew :
            2 * area2 (pockets k).P_tilde * pocketDecayDepth (pockets k) *
              depthTanh (pockets k).d (pocketDecayDepth (pockets k)) =
            2 * Atot * (pocketAreaFrac (pockets k) * pocketDecayDepth (pockets k) *
              depthTanh (pockets k).d (pocketDecayDepth (pockets k))) := by
          rw [harea_k]
          ring
        rw [← hrew]
        exact mul_le_mul_of_nonneg_left hAk_le (by positivity)
      have hBk_le' :
          (2 * η * β) *
            (∫ p in {p ∈ pocketPrism h0 (pockets k) | p.2 < h0 + Z},
              frobSq3 (symPart3 (gradU p))) ≤
          (2 * η * β) *
            (∫ p in pocketPrism h0 (pockets k), frobSq3 (symPart3 (gradU p))) :=
        mul_le_mul_of_nonneg_left hBk_le (by positivity)
      linarith
    have hpocket_sum :
        -(∑ k : Fin M,
          ∫ p in {p ∈ pocketPrism h0 (pockets k) | p.2 < h0 + Z},
            matInner3 (dev3 (pocketStress (pocketCentroid (pockets k))
              (optProfileG (pockets k) (p.2 - h0))
              (optProfileGDeriv (pockets k) (p.2 - h0)) p.1.1))
              (symPart3 (gradU p))) ≤
        (1 / (8 * η * β)) * (2 * Atot * capFin) +
          (2 * η * β) *
            (∑ k : Fin M, ∫ p in pocketPrism h0 (pockets k), frobSq3 (symPart3 (gradU p))) := by
      rw [← Finset.sum_neg_distrib]
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpocket_each k
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      exact hsum
    have hrun := hrunner_young β hβ
    rw [hb0_int_eq] at hrun
    have hgrad_ext :
        (2 * η * β) *
          ((∫ p in clearanceSlab cell h0, frobSq3 (symPart3 (gradU p))) +
            ∑ k : Fin M, ∫ p in pocketPrism h0 (pockets k), frobSq3 (symPart3 (gradU p))) ≤
        (2 * η * β) * (∫ p in D, frobSq3 (symPart3 (gradU p))) :=
      mul_le_mul_of_nonneg_left hIn.energy_zero_ext (by positivity)
    have hcoeff :
        (1 / (8 * η * β)) * (2 * Atot * h0) +
          (1 / (4 * η * β)) * (Atot * b0Bar) +
          (1 / (8 * η * β)) * (2 * Atot * capFin) =
        Atot * Heff / (4 * η * β) := by
      dsimp only [Heff]
      field_simp [hη.ne', hβ.ne']
      ring
    have hΦ_expand :
        β * Φ3D =
          (2 * η * β) * (∫ p in D, frobSq3 (symPart3 (gradU p))) +
            β * η * (∫ z in {z ∈ cell | 0 < b0 z},
              (((uRunner z).1 - U) ^ 2 + ((uRunner z).2) ^ 2) / b0 z) := by
      dsimp only [Φ3D, stokesEnergy3D]
      ring
    linarith
  have hU_pos_imp : 0 < U → 0 < Φ3D ∧ η * U ^ 2 * Atot / Heff ≤ Φ3D := by
    intro hUp
    have hΦ_pos : 0 < Φ3D := by
      refine lt_of_le_of_ne hΦ_nn fun hzero => ?_
      let β0 : ℝ := Heff / (2 * η * U)
      have hβ0 : 0 < β0 := by positivity
      have hm0 := hmaster β0 hβ0
      rw [← hzero, mul_zero, add_zero] at hm0
      have hsimp : Atot * Heff / (4 * η * β0) = (1 / 2) * (U * Atot) := by
        dsimp only [β0]
        field_simp [hη.ne', hUp.ne', hHeff_pos.ne']
        ring
      rw [hsimp] at hm0
      have hUA_pos : 0 < U * Atot := mul_pos hUp hAtot
      linarith
    let β1 : ℝ := U * Atot / (2 * Φ3D)
    have hβ1 : 0 < β1 := by positivity
    have hm1 := hmaster β1 hβ1
    have hsimp1 : Atot * Heff / (4 * η * β1) = Heff * Φ3D / (2 * η * U) := by
      dsimp only [β1]
      field_simp [hη.ne', hUp.ne', hAtot.ne', hΦ_pos.ne']
      ring
    have hsimp2 : β1 * Φ3D = (1 / 2) * (U * Atot) := by
      dsimp only [β1]
      field_simp [hΦ_pos.ne']
    rw [hsimp1, hsimp2] at hm1
    have hhalf : (1 / 2) * (U * Atot) ≤ Heff * Φ3D / (2 * η * U) := by linarith
    have h2ηU : 0 < 2 * η * U := by positivity
    have hmul_le : ((1 / 2) * (U * Atot)) * (2 * η * U) ≤ Heff * Φ3D :=
      (le_div_iff₀ h2ηU).mp hhalf
    have hprod_eq : ((1 / 2) * (U * Atot)) * (2 * η * U) = η * U ^ 2 * Atot := by ring
    rw [hprod_eq] at hmul_le
    refine ⟨hΦ_pos, (div_le_iff₀ hHeff_pos).mpr ?_⟩
    linarith
  have hconj1 : η * U ^ 2 * Atot / Heff ≤ Φ3D := by
    rcases eq_or_lt_of_le hU with rfl | hUp
    · simp [hΦ_nn]
    · exact (hU_pos_imp hUp).2
  refine ⟨hconj1, hconj2, fun hUp => ?_⟩
  rcases hU_pos_imp hUp with ⟨hΦ_pos, hfloor⟩
  have hmul_le : η * U ^ 2 * Atot ≤ Φ3D * Heff := (div_le_iff₀ hHeff_pos).mp hfloor
  have hdiv_Φ : η * U ^ 2 * Atot / Φ3D ≤ Heff :=
    (div_le_iff₀ hΦ_pos).mpr (by linarith)
  refine ⟨hΦ_pos, ?_, hcap_le⟩
  dsimp only [Heff] at hdiv_Φ
  linarith

/-- **Theorem 4(2) (Complementary `H(div)` cavity-eddy floor and infinite-depth slip cap, eq. (25)):**
For `M` pairwise-disjoint non-winding pocket apertures with finite or infinite depths `d_k ∈ (0, ∞]`,
`Φ_{3D} ≥ η U² A_tot / (h_0 + b̄_0 + ∑ φ_k ℓ_k tanh(d_k / ℓ_k)) ≥ η U² A_tot / (h_0 + b̄_0 + ∑ φ_k ℓ_k)`,
and when `U > 0` (so `Φ_{3D} > 0`), the directional slip increment obeys
`b_eff ≤ ∑ φ_k ℓ_k tanh(d_k / ℓ_k) ≤ ∑ φ_k ℓ_k`. -/
theorem thm4_2_cavity_eddy_floor
    {Lx Ly h0 η U : ℝ} {M : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hh0 : 0 < h0) (hη : 0 < η) (hU : 0 ≤ U)
    {D : Set E3} {b0 : E2 → ℝ} (pockets : Fin M → PocketAperture Lx Ly)
    {gradU : E3 → Mat3} {uExtX : E3 → ℝ} {uRunner : E2 → E2}
    (hIn : StokesDualGreenInputs D h0 U b0 pockets gradU uExtX uRunner) :
    let cell := periodCell Lx Ly
    let Atot := Lx * Ly
    let b0Bar := Atot⁻¹ * ∫ z in cell, b0 z
    let Φ3D := stokesEnergy3D D cell η U b0 gradU uRunner
    let capFin := ∑ k : Fin M,
      pocketAreaFrac (pockets k) * pocketDecayDepth (pockets k) *
        depthTanh (pockets k).d (pocketDecayDepth (pockets k))
    let capInf := ∑ k : Fin M,
      pocketAreaFrac (pockets k) * pocketDecayDepth (pockets k)
    η * U ^ 2 * Atot / (h0 + b0Bar + capFin) ≤ Φ3D ∧
    η * U ^ 2 * Atot / (h0 + b0Bar + capInf) ≤ η * U ^ 2 * Atot / (h0 + b0Bar + capFin) ∧
    (0 < U → 0 < Φ3D ∧
      η * U ^ 2 * Atot / Φ3D - h0 - b0Bar ≤ capFin ∧ capFin ≤ capInf) :=
  thm4_2_cavity_eddy_floor_of_meas hLx hLy hh0 hη hU pockets hIn hIn.uRunner_meas

/-! ## Groove and Circular Dimple Decay Scales -/

/-- Exact characteristic decay depth for a transverse groove of width `w > 0`:
`ℓ = w / (4 √3)`. -/
theorem thm4_2_groove_decay_depth {Lx Ly a w : ℝ} (hw : 0 < w) (hLy : 0 < Ly) {d : ℝ≥0∞}
    (hd : 0 < d) (P : PocketAperture Lx Ly) (hP : P.P_tilde = transverseGrooveSet a w Ly) :
    pocketDecayDepth P = w / (4 * Real.sqrt 3) := by
  let _ := hd
  have harea : area2 P.P_tilde = w * Ly := by
    rw [hP]
    unfold area2 transverseGrooveSet
    rw [Measure.volume_eq_prod ℝ ℝ, measureReal_prod_prod,
      Real.volume_real_Ioo_of_le (by linarith : a ≤ a + w),
      Real.volume_real_Ioo_of_le hLy.le]
    ring
  have hx_int : (∫ x in Set.Ioo a (a + w), x) = ((a + w) ^ 2 - a ^ 2) / 2 := by
    have hd1 : ∀ x : ℝ, HasDerivAt (fun t => t ^ 2 / 2) x x := by
      intro x
      exact ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by dsimp; ring)
    rw [setIntegral_Ioo_eq_sub_of_hasDerivAt (by linarith : a ≤ a + w) hd1 continuous_id]
    ring
  have hcent : pocketCentroid P = a + w / 2 := by
    unfold pocketCentroid
    rw [harea, hP]
    unfold transverseGrooveSet
    rw [setIntegral_fst_prod (fun x : ℝ => x), hx_int,
      Real.volume_real_Ioo_of_le hLy.le, sub_zero]
    field_simp [hw.ne', hLy.ne']
    ring
  have hIx : pocketMomentIx P = (w ^ 3 / 12) * Ly := by
    unfold pocketMomentIx
    rw [hcent, hP]
    unfold transverseGrooveSet
    rw [setIntegral_fst_prod (fun x : ℝ => (x - (a + w / 2)) ^ 2),
      setIntegral_Ioo_sub_sq (by linarith : a ≤ a + w),
      Real.volume_real_Ioo_of_le hLy.le, sub_zero]
    ring
  unfold pocketDecayDepth
  rw [hIx, harea]
  have hquot : ((w ^ 3 / 12) * Ly) / (w * Ly) = (w / (2 * Real.sqrt 3)) ^ 2 := by
    have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hw.ne', hLy.ne', hs3_pos.ne']
    rw [hs3]
    ring
  rw [hquot, Real.sqrt_sq (by positivity)]
  ring

private lemma setIntegral_disk0_polar {R : ℝ} (hR : 0 < R) (g : E2 → ℝ) :
    (∫ w in {w : E2 | w.1 ^ 2 + w.2 ^ 2 < R ^ 2}, g w) =
      ∫ p in Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * g (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
  let disk0 : Set E2 := {w : E2 | w.1 ^ 2 + w.2 ^ 2 < R ^ 2}
  let rect : Set (ℝ × ℝ) := Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hdisk0_meas : MeasurableSet disk0 :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hrect_meas : MeasurableSet rect := measurableSet_Ioo.prod measurableSet_Ioo
  have htarg_meas : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  change (∫ w in disk0, g w) =
    ∫ p in rect, p.1 * g (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
  rw [← integral_indicator hdisk0_meas, ← integral_comp_polarCoord_symm (disk0.indicator g),
    ← integral_indicator htarg_meas, ← integral_indicator hrect_meas]
  congr 1
  funext p
  rcases p with ⟨r, θ⟩
  by_cases ht : (r, θ) ∈ polarCoord.target
  · have hr_pos : 0 < r := ht.1
    have hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi := ht.2
    have hsymm : polarCoord.symm (r, θ) = (r * Real.cos θ, r * Real.sin θ) := rfl
    have hmem_iff : polarCoord.symm (r, θ) ∈ disk0 ↔ r < R := by
      rw [hsymm]
      dsimp only [disk0]
      simp only [Set.mem_ofPred_eq]
      have hsq_eq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc
          (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
              r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
          _ = r ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
          _ = r ^ 2 := mul_one _
      rw [hsq_eq]
      have hdiff : R ^ 2 - r ^ 2 = (R - r) * (R + r) := by ring
      constructor
      · intro hlt
        by_contra hge
        push Not at hge
        have hnp : (R - r) * (R + r) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        linarith
      · intro hlt
        have hp : 0 < (R - r) * (R + r) := mul_pos (by linarith) (by linarith)
        linarith
    rw [Set.indicator_of_mem ht]
    by_cases hrR : r < R
    · have hrect : (r, θ) ∈ rect := ⟨⟨hr_pos, hrR⟩, hθ⟩
      rw [Set.indicator_of_mem (hmem_iff.mpr hrR), Set.indicator_of_mem hrect, hsymm, smul_eq_mul]
    · have hrect : (r, θ) ∉ rect := fun h => hrR h.1.2
      rw [Set.indicator_of_notMem (mt hmem_iff.mp hrR), Set.indicator_of_notMem hrect, smul_zero]
  · have hrect : (r, θ) ∉ rect := by
      intro h
      apply ht
      rw [polarCoord_target]
      exact ⟨h.1.1, h.2⟩
    rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hrect]

/-- Exact characteristic decay depth for a circular dimple of diameter `D_diam > 0`:
`ℓ = D_diam / 8`. -/
theorem thm4_2_dimple_decay_depth {Lx Ly xc yc D_diam : ℝ} (hD : 0 < D_diam) {d : ℝ≥0∞}
    (hd : 0 < d) (P : PocketAperture Lx Ly) (hP : P.P_tilde = circularDimpleSet xc yc D_diam) :
    pocketDecayDepth P = D_diam / 8 := by
  let _ := hd
  let R : ℝ := D_diam / 2
  have hR : 0 < R := by
    dsimp only [R]
    positivity
  let S : Set E2 := circularDimpleSet xc yc D_diam
  let disk0 : Set E2 := {w : E2 | w.1 ^ 2 + w.2 ^ 2 < R ^ 2}
  have hS_meas : MeasurableSet S := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hdisk0_meas : MeasurableSet disk0 :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  let c : E2 := (xc, yc)
  have hshift : ∀ g : E2 → ℝ, (∫ z in S, g z) = ∫ w in disk0, g (c + w) := by
    intro g
    rw [← integral_indicator hS_meas, ← integral_indicator hdisk0_meas,
      ← integral_add_left_eq_self (S.indicator g) c]
    congr 1
    funext w
    have hmem : c + w ∈ S ↔ w ∈ disk0 := by
      simp only [S, disk0, circularDimpleSet, R, c, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
        add_sub_cancel_left]
    by_cases hw : w ∈ disk0
    · rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw]
  have hr1 : (∫ r in Set.Ioo 0 R, r) = R ^ 2 / 2 := by
    have hd1 : ∀ r : ℝ, HasDerivAt (fun t => t ^ 2 / 2) r r := by
      intro r
      exact ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by dsimp; ring)
    rw [setIntegral_Ioo_eq_sub_of_hasDerivAt hR.le hd1 continuous_id]
    ring
  have hr3 : (∫ r in Set.Ioo 0 R, r ^ 3) = R ^ 4 / 4 := by
    have hd3 : ∀ r : ℝ, HasDerivAt (fun t => t ^ 4 / 4) (r ^ 3) r := by
      intro r
      exact ((hasDerivAt_pow 4 r).div_const 4).congr_deriv (by dsimp; ring)
    rw [setIntegral_Ioo_eq_sub_of_hasDerivAt hR.le hd3 (continuous_pow 3)]
    ring
  have hcos1 : (∫ θ in Set.Ioo (-Real.pi) Real.pi, Real.cos θ) = 0 := by
    rw [setIntegral_Ioo_eq_sub_of_hasDerivAt
      (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
      (fun θ => Real.hasDerivAt_sin θ) Real.continuous_cos,
      Real.sin_neg, Real.sin_pi]
    ring
  have hcos2 : (∫ θ in Set.Ioo (-Real.pi) Real.pi, (Real.cos θ) ^ 2) = Real.pi := by
    have hdc2 : ∀ θ : ℝ,
        HasDerivAt (fun t => t / 2 + Real.sin t * Real.cos t / 2) ((Real.cos θ) ^ 2) θ := by
      intro θ
      have hraw :=
        ((hasDerivAt_id' θ).div_const 2).add
          (((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).div_const 2)
      refine hraw.congr_deriv ?_
      have htrig := Real.sin_sq_add_cos_sq θ
      have hid :
          1 / 2 + (Real.cos θ * Real.cos θ + Real.sin θ * -Real.sin θ) / 2 =
            (Real.cos θ) ^ 2 + (1 - (Real.sin θ ^ 2 + Real.cos θ ^ 2)) / 2 := by ring
      rw [hid, htrig]
      ring
    rw [setIntegral_Ioo_eq_sub_of_hasDerivAt
      (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
      hdc2 (Real.continuous_cos.pow 2),
      Real.sin_neg, Real.sin_pi]
    ring
  have harea : area2 P.P_tilde = Real.pi * R ^ 2 := by
    have h1 : area2 P.P_tilde = ∫ _ in S, (1 : ℝ) := by
      rw [hP, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
      rfl
    rw [h1, hshift (fun _ => (1 : ℝ)), setIntegral_disk0_polar hR (fun _ => (1 : ℝ))]
    have hmul_eq :
        (fun p : ℝ × ℝ => p.1 * (1 : ℝ)) = (fun p : ℝ × ℝ => p.1 * (fun _ : ℝ => (1 : ℝ)) p.2) :=
      rfl
    rw [hmul_eq, Measure.volume_eq_prod ℝ ℝ,
      setIntegral_prod_mul (fun r : ℝ => r) (fun _ : ℝ => (1 : ℝ)), hr1,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    ring
  have hcent : pocketCentroid P = xc := by
    have hconst_int : IntegrableOn (fun _ : E2 => xc) P.P_tilde :=
      pocket_continuous_integrableOn P continuous_const
    have hsub_int : IntegrableOn (fun z : E2 => z.1 - xc) P.P_tilde :=
      pocket_continuous_integrableOn P (by fun_prop)
    have hsplit : (fun z : E2 => z.1) = (fun z : E2 => xc + (z.1 - xc)) := by
      funext z
      ring
    have hzero_sub : (∫ z in P.P_tilde, (z.1 - xc)) = 0 := by
      rw [hP]
      change (∫ z in S, (z.1 - xc)) = 0
      rw [hshift (fun z : E2 => z.1 - xc)]
      have hsimp : (fun w : E2 => (c + w).1 - xc) = (fun w : E2 => w.1) := by
        funext w
        simp [c]
      rw [hsimp, setIntegral_disk0_polar hR (fun w : E2 => w.1)]
      have hprod :
          (fun p : ℝ × ℝ => p.1 * (p.1 * Real.cos p.2)) =
            (fun p : ℝ × ℝ => (fun r : ℝ => r ^ 2) p.1 * Real.cos p.2) := by
        funext p
        ring
      rw [hprod, Measure.volume_eq_prod ℝ ℝ,
        setIntegral_prod_mul (fun r : ℝ => r ^ 2) Real.cos, hcos1, mul_zero]
    unfold pocketCentroid
    have hint_z1 : (∫ z in P.P_tilde, z.1) = area2 P.P_tilde * xc := by
      rw [hsplit, integral_add hconst_int hsub_int, hzero_sub, add_zero,
        MeasureTheory.setIntegral_const, smul_eq_mul]
      rfl
    rw [hint_z1, inv_mul_cancel_left₀ P.area_pos.ne']
  have hIx : pocketMomentIx P = (Real.pi * R ^ 4) / 4 := by
    unfold pocketMomentIx
    rw [hcent, hP]
    change (∫ z in S, (z.1 - xc) ^ 2) = (Real.pi * R ^ 4) / 4
    rw [hshift (fun z : E2 => (z.1 - xc) ^ 2)]
    have hsimp : (fun w : E2 => ((c + w).1 - xc) ^ 2) = (fun w : E2 => w.1 ^ 2) := by
      funext w
      simp [c]
    rw [hsimp, setIntegral_disk0_polar hR (fun w : E2 => w.1 ^ 2)]
    have hprod :
        (fun p : ℝ × ℝ => p.1 * (p.1 * Real.cos p.2) ^ 2) =
          (fun p : ℝ × ℝ => (fun r : ℝ => r ^ 3) p.1 * (fun θ : ℝ => (Real.cos θ) ^ 2) p.2) := by
      funext p
      ring
    rw [hprod, Measure.volume_eq_prod ℝ ℝ,
      setIntegral_prod_mul (fun r : ℝ => r ^ 3) (fun θ : ℝ => (Real.cos θ) ^ 2), hr3, hcos2]
    ring
  unfold pocketDecayDepth
  rw [hIx, harea]
  have hquot : ((Real.pi * R ^ 4) / 4) / (Real.pi * R ^ 2) = (D_diam / 4) ^ 2 := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    dsimp only [R]
    field_simp [hpi, hD.ne']
    ring
  rw [hquot, Real.sqrt_sq (by positivity)]
  ring

end LubricationLaws
