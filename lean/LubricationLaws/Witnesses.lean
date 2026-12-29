-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LubricationLaws.Defs
public import LubricationLaws.Proofs.H01Calculus

/-!
# Concrete Non-Vacuous Witnesses for `LubricationLaws`

Proves that every core foundation in `LubricationLaws.Defs` is non-vacuous and jointly
consistent on concrete examples (fully proved):
- `unitSquarePad_planarPad` and `area2_unitSquarePad`: `(0, 1)²` is a `PlanarPad` of area `1`.
- `unitIsoviscousLaw` and `unitBarusLaw` (`unitBarusLaw_isBarus`): concrete isoviscous and
  Barus `ConstitutiveLaw` instances.
- `exists_nonzero_testFun_of_planarPad`: every `PlanarPad Ω` admits a strictly nonnegative
  nonzero smooth compactly supported bump function `ψ ∈ C_c^∞(Ω)` inside `H_0^1(Ω)`.
- `parallelPlate_joint_witness`: a concrete parallel-plate film (`h ≡ 1`, `p ≡ 0`, `θ ≡ 1`,
  `U = 1`) on `(0, 1)²` simultaneously satisfies `FilmBounds`, `IsWeakEA`, `IsWeakVI`, and
  `IsLinearReynolds`.
-/

@[expose] public section

noncomputable section

namespace LubricationLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- Concrete non-vacuous witness: the unit square `(0, 1) × (0, 1)` is a `PlanarPad` of area `1`. -/
def unitSquarePad : Set E2 := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1

theorem unitSquarePad_planarPad : PlanarPad unitSquarePad := by
  refine ⟨isOpen_Ioo.prod isOpen_Ioo, ?_, ⟨(1 / 2, 1 / 2), by simp [unitSquarePad]; norm_num⟩⟩
  exact (Metric.isBounded_Ioo (0 : ℝ) 1).prod (Metric.isBounded_Ioo (0 : ℝ) 1)

theorem area2_unitSquarePad : area2 unitSquarePad = 1 := by
  simp [area2, unitSquarePad, Measure.real, Measure.volume_eq_prod, Measure.prod_prod]

/-- Concrete witness for `ConstitutiveLaw`: unit isoviscous incompressible fluid (`η ≡ 1, ρ ≡ 1`). -/
def unitIsoviscousLaw : ConstitutiveLaw where
  η0 := 1
  p_a := 0
  p_c := 0
  ρ := fun _ => 1
  η := fun _ => 1
  m_η := 1
  m_ηρ := 1
  η0_pos := zero_lt_one
  pc_le_pa := le_rfl
  m_η_pos := zero_lt_one
  m_ηρ_pos := zero_lt_one
  ρ_cont := continuousOn_const
  η_cont := continuousOn_const
  ρ_pos := fun _ _ => zero_lt_one
  η_ge := fun _ _ => le_rfl
  ηρ_ge := fun _ _ => by norm_num

/-- Concrete witness for `ConstitutiveLaw` with Barus piezoviscosity `η(s) = exp(s)`, `ρ ≡ 1`,
`p_a = p_c = 0`, `α = 1`. -/
def unitBarusLaw : ConstitutiveLaw where
  η0 := 1
  p_a := 0
  p_c := 0
  ρ := fun _ => 1
  η := fun s => Real.exp s
  m_η := 1
  m_ηρ := 1
  η0_pos := zero_lt_one
  pc_le_pa := le_rfl
  m_η_pos := zero_lt_one
  m_ηρ_pos := zero_lt_one
  ρ_cont := continuousOn_const
  η_cont := Real.continuous_exp.continuousOn
  ρ_pos := fun _ _ => zero_lt_one
  η_ge := fun s hs => by simpa using Real.one_le_exp hs
  ηρ_ge := fun s hs => by simpa using Real.one_le_exp hs

theorem unitBarusLaw_isBarus : IsBarusViscosity unitBarusLaw 1 := by
  refine ⟨zero_lt_one, fun s _ => ?_⟩
  simp [unitBarusLaw]

/-- Concrete non-vacuous smooth bump witness inside any `PlanarPad Ω`: there exists `ψ ∈ C_c^∞(Ω)`
with `IsInH01 Ω ψ (grad2 ψ)`, `ψ ≥ 0`, and `ψ x₀ = 1` at an interior point `x₀ ∈ Ω`. -/
theorem exists_nonzero_testFun_of_planarPad {Ω : Set E2} (hΩ : PlanarPad Ω) :
    ∃ ψ : E2 → ℝ, IsTestFun Ω ψ ∧ IsInH01 Ω ψ (grad2 ψ) ∧ (∀ z, 0 ≤ ψ z) ∧ ∃ z₀ ∈ Ω, ψ z₀ = 1 := by
  rcases hΩ.nonempty with ⟨z₀, hz₀⟩
  rcases Metric.isOpen_iff.mp hΩ.isOpen z₀ hz₀ with ⟨r, hr_pos, hr_sub⟩
  let b : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hsub : tsupport (b : E2 → ℝ) ⊆ Ω := by
    calc tsupport (b : E2 → ℝ) = Metric.closedBall z₀ (r / 2) := b.tsupport_eq
      _ ⊆ Metric.ball z₀ r := Metric.closedBall_subset_ball (by linarith)
      _ ⊆ Ω := hr_sub
  have htf : IsTestFun Ω (b : E2 → ℝ) :=
    ⟨b.contDiff, b.hasCompactSupport, hsub⟩
  exact ⟨b, htf, IsInH01.of_testFun htf, fun z => b.nonneg, z₀, hz₀,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)⟩

/-- Concrete non-vacuous witness of a parallel-plate solution (`h ≡ 1`, `p ≡ 0`, `θ ≡ 1`)
satisfying `FilmBounds`, `IsWeakEA`, `IsWeakVI`, and `IsLinearReynolds` simultaneously on
`unitSquarePad` with `U = 1` (proving joint consistency of the Reynolds formulations). -/
theorem parallelPlate_joint_witness :
    ∃ (h p θ : E2 → ℝ) (gp : E2 → E2),
      FilmBounds unitSquarePad h 1 1 ∧
      IsWeakEA unitSquarePad unitIsoviscousLaw h 1 p gp θ ∧
      IsWeakVI unitSquarePad unitIsoviscousLaw h 1 p gp ∧
      IsLinearReynolds unitSquarePad 1 h 1 p gp := by
  refine ⟨fun _ => 1, fun _ => 0, fun _ => 1, fun _ => (0, 0), ?_, ?_, ?_, ?_⟩
  · refine ⟨zero_lt_one, le_rfl, aestronglyMeasurable_const, ?_⟩
    exact Filter.Eventually.of_forall (fun _ => ⟨le_rfl, by norm_num⟩)
  · have hzero := IsInH01.zero unitSquarePad
    have hvol : volume unitSquarePad < ⊤ := unitSquarePad_planarPad.measure_lt_top
    have : IsFiniteMeasure (volume.restrict unitSquarePad) := ⟨by simp [hvol]⟩
    refine ⟨zero_le_one, by simpa [unitIsoviscousLaw] using hzero,
      Filter.Eventually.of_forall (fun _ => le_rfl),
      aestronglyMeasurable_const,
      Filter.Eventually.of_forall (fun _ => ⟨zero_le_one, le_rfl⟩),
      Filter.Eventually.of_forall (fun _ => by norm_num),
      memLp_const 1,
      by simp [unitIsoviscousLaw],
      by simp [unitIsoviscousLaw],
      ?_⟩
    intro φ gφ hφ
    have h0 : ∫ z in unitSquarePad, (gφ z).1 = 0 :=
      integral_partialX_eq_zero unitSquarePad_planarPad hφ
    simp [unitIsoviscousLaw, dot2, h0]
  · have hzero := IsInH01.zero unitSquarePad
    have hvol : volume unitSquarePad < ⊤ := unitSquarePad_planarPad.measure_lt_top
    have : IsFiniteMeasure (volume.restrict unitSquarePad) := ⟨by simp [hvol]⟩
    refine ⟨zero_le_one, by simpa [unitIsoviscousLaw] using hzero,
      Filter.Eventually.of_forall (fun _ => le_rfl),
      memLp_const 1,
      by simp [unitIsoviscousLaw],
      by simp [unitIsoviscousLaw],
      ?_⟩
    intro v gv hv _
    have h0 : ∫ z in unitSquarePad, (gv z).1 = 0 :=
      integral_partialX_eq_zero unitSquarePad_planarPad hv
    simp [unitIsoviscousLaw, dot2, h0]
  · have hzero := IsInH01.zero unitSquarePad
    refine ⟨zero_lt_one, zero_le_one, hzero, ?_⟩
    intro φ gφ hφ
    have h0 : ∫ z in unitSquarePad, (gφ z).1 = 0 :=
      integral_partialX_eq_zero unitSquarePad_planarPad hφ
    simp [dot2, h0]

end LubricationLaws
