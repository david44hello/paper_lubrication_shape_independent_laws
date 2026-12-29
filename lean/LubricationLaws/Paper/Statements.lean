-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LubricationLaws.Defs
public import LubricationLaws.Witnesses
public import LubricationLaws.Proofs.Thm1_HilbertSphere
public import LubricationLaws.Proofs.Thm2_LoadCeiling
public import LubricationLaws.Proofs.Thm3A_StribeckFloor
public import LubricationLaws.Proofs.Thm3B_CavityCollapse
public import LubricationLaws.Proofs.Thm4_Stokes3D
public import LubricationLaws.Proofs.Thm5_EHL_Squeeze

/-!
# Paper Statements — Universal Variational Laws of Lubrication

Every row of `CLAIM_MAP.tsv` corresponds one-to-one to a theorem exported in this module,
calling the proofs in `LubricationLaws/Proofs/`. All definitions used in these statements
stand in `LubricationLaws/Defs.lean`. Zero custom axioms; published external results and
explicit own-proof PDE/functional-analytic interfaces (`IsLinearReynolds`, `IsSqueezeTorsion`,
`HasPolyaSzegoPosPart`, `HasFlemingRishel2D`, `StokesPrimalInputs`, `StokesDualGreenInputs`,
and `HasHelmholtzSqueezeMin` with `hInt` in Theorem 5(3a)) appear strictly as explicit typed
`Prop` hypotheses documented in `WHAT_TO_READ.md` and `CLAIM_MAP.tsv`.
-/

@[expose] public section

noncomputable section

namespace LubricationLaws.Paper

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- **Theorem 1(1a):** Under `PlanarPad Ω`, `FilmBounds Ω h hMin r`, Elrod–Adams weak solution
`IsWeakEA Ω L h U p gp θ`, linear reference solution `IsLinearReynolds Ω L.η0 h U p_inc gp_inc`,
`HasSobolevChainRule Ω`, and `HasStampacchiaLevelSet Ω`, proves `q ∈ H_0^1(Ω)` and the exact
`h³`-weighted Hilbert-sphere identity (`p_a ≥ p_c`, for every measurable, everywhere bounded
reference profile `h_star : ℝ → ℝ`). -/
theorem theorem_1_1_EA_hilbert_sphere
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r)
    {p : E2 → ℝ} {gp : E2 → E2} {θ : E2 → ℝ}
    (hEA : IsWeakEA Ω L h U p gp θ)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω L.η0 h U p_inc gp_inc)
    (hChain : HasSobolevChainRule Ω)
    (hStamp : HasStampacchiaLevelSet Ω) :
    let q := fun z => kirchhoffQ L (p z)
    let gq := kirchhoffGrad L p gp
    IsInH01 Ω q gq ∧
    (∀ (h_star : ℝ → ℝ) (C : ℝ), Measurable h_star → (∀ y, |h_star y| ≤ C) →
      (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gq z)) =
        6 * L.η0 * U * (∫ z in Ω, (h z - h_star z.2) * (gq z).1) ∧
      6 * L.η0 * U * (∫ z in Ω, (h z - h_star z.2) * (gq z).1) =
        ∫ z in Ω, (h z) ^ 3 * dot2 (gp_inc z) (gq z)) ∧
    (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gq z - (1 / 2 : ℝ) • gp_inc z)) =
      (1 / 4) * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_inc z)) :=
  thm1_1_EA_hilbert_sphere hΩ hh hEA hLIN hChain hStamp

/-- **Theorem 1(1b):** Under `PlanarPad Ω`, `FilmBounds Ω h hMin r`, Reynolds obstacle solution
`IsWeakVI Ω L h U p gp`, linear reference solution `IsLinearReynolds Ω L.η0 h U p_inc gp_inc`,
and `HasSobolevChainRule Ω`, proves `q ∈ H_0^1(Ω)` and the Hilbert-ball inequality (for every
measurable, everywhere bounded `h_star : ℝ → ℝ`, with exact equality when `L.p_a = L.p_c`). -/
theorem theorem_1_1_VI_hilbert_ball
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r)
    {p : E2 → ℝ} {gp : E2 → E2}
    (hVI : IsWeakVI Ω L h U p gp)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω L.η0 h U p_inc gp_inc)
    (hChain : HasSobolevChainRule Ω) :
    let q := fun z => kirchhoffQ L (p z)
    let gq := kirchhoffGrad L p gp
    IsInH01 Ω q gq ∧
    (∀ (h_star : ℝ → ℝ) (C : ℝ), Measurable h_star → (∀ y, |h_star y| ≤ C) →
      (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gq z)) ≤
        6 * L.η0 * U * (∫ z in Ω, (h z - h_star z.2) * (gq z).1) ∧
      6 * L.η0 * U * (∫ z in Ω, (h z - h_star z.2) * (gq z).1) =
        ∫ z in Ω, (h z) ^ 3 * dot2 (gp_inc z) (gq z)) ∧
    (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gq z - (1 / 2 : ℝ) • gp_inc z)) ≤
      (1 / 4) * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_inc z)) ∧
    (L.p_a = L.p_c →
      (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gq z)) =
        ∫ z in Ω, (h z) ^ 3 * dot2 (gp_inc z) (gq z) ∧
      (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gq z - (1 / 2 : ℝ) • gp_inc z)) =
        (1 / 4) * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_inc z))) :=
  thm1_1_VI_hilbert_ball hΩ hh hVI hLIN hChain

/-- **Theorem 1(1c):** Under `PlanarPad Ω`, `FilmBounds Ω h hMin r`, either an `EA` or `VI`
solution `hSol`, `HasSobolevChainRule Ω`, and `HasStampacchiaPosPart Ω`, proves `q_+ ∈ H_0^1(Ω)`
and the exact positive-pressure truncation identity on `Ω_+ = {p > p_a}` (for every measurable,
everywhere bounded `h_star : ℝ → ℝ`). -/
theorem theorem_1_1_qplus
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r)
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    (hChain : HasSobolevChainRule Ω)
    (hPos : HasStampacchiaPosPart Ω) :
    let q := fun z => kirchhoffQ L (p z)
    let gq := kirchhoffGrad L p gp
    let Ωpos := {z ∈ Ω | L.p_a < p z}
    let gqPos := fun z => if 0 < q z then gq z else (0, 0)
    IsInH01 Ω (posPart q) gqPos ∧
    ∀ (h_star : ℝ → ℝ) (C : ℝ), Measurable h_star → (∀ y, |h_star y| ≤ C) →
      (∫ z in Ωpos, (h z) ^ 3 * sqNorm2 (gqPos z)) =
        6 * L.η0 * U * (∫ z in Ωpos, (h z - h_star z.2) * (gqPos z).1) :=
  thm1_1_qplus hΩ hh hSol hChain hPos

/-- **Theorem 1(2a):** Under `PlanarPad Ω`, `FilmBounds Ω h hMin r`, either an `EA` or `VI`
solution `hSol`, linear reference solution `IsLinearReynolds Ω L.η0 h U p_inc gp_inc`,
`HasSobolevChainRule Ω`, and `HasStampacchiaLevelSet Ω`, proves the universal reduced Poiseuille
dominance chain and sharp `1/3` ceiling `Ψ(r)`. -/
theorem theorem_1_2_poiseuille_ceiling
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r)
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω L.η0 h U p_inc gp_inc)
    (hChain : HasSobolevChainRule Ω)
    (hStamp : HasStampacchiaLevelSet Ω) :
    let gq := kirchhoffGrad L p gp
    poiseuilleEnergy Ω L.η0 h gq ≤ poiseuilleEnergy Ω L.η0 h gp_inc ∧
    poiseuilleEnergy Ω L.η0 h gp_inc ≤ 3 * L.η0 * U ^ 2 * sliceVariance Ω h ∧
    3 * L.η0 * U ^ 2 * sliceVariance Ω h ≤ (L.η0 * U ^ 2 * area2 Ω / hMin) * psiBound r :=
  thm1_2_poiseuille_ceiling hΩ hh hSol hLIN hChain hStamp

/-- **Theorem 1(2b):** For `η0 > 0`, `U > 0`, `hMin > 0`, and `r > 1`, proves exact 1D step
attainment of `Ψ(r)` for `1 < r ≤ 4`, and for all `r > 1` and `ε > 0` constructs a wide 2D
rectangle `(0,1) × (0,B)` and `h` satisfying `FilmBounds` (with positive measure on both height
levels) such that every linear solution `IsLinearReynolds` achieves at least `Ψ(r) - ε`. -/
theorem theorem_1_2_poiseuille_sharp
    {η0 U hMin r : ℝ} (hη : 0 < η0) (hU : 0 < U) (hh : 0 < hMin) (hr : 1 < r) :
    (r ≤ 4 →
      let α := r ^ ((3 : ℝ) / 2) / (r ^ ((3 : ℝ) / 2) + 1)
      let h1 := twoLevelStepH 1 hMin r (1 - α)
      let m2 := (1 - α) * hMin⁻¹ ^ 2 + α * (r * hMin)⁻¹ ^ 2
      let m3 := (1 - α) * hMin⁻¹ ^ 3 + α * (r * hMin)⁻¹ ^ 3
      let hstar := m2 / m3
      let p' := fun x => 6 * η0 * U * (h1 x - hstar) / (h1 x) ^ 3
      poiseuilleEnergy1D 1 η0 h1 p' = (η0 * U ^ 2 / hMin) * psiBound r) ∧
    (∀ ε > 0, ∃ (B : ℝ) (h : E2 → ℝ),
      0 < B ∧
      let Ω := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B
      FilmBounds Ω h hMin r ∧
      0 < area2 {z ∈ Ω | h z = hMin} ∧
      0 < area2 {z ∈ Ω | h z = r * hMin} ∧
      ∀ (p_inc : E2 → ℝ) (gp_inc : E2 → E2),
        IsLinearReynolds Ω η0 h U p_inc gp_inc →
        (η0 * U ^ 2 * area2 Ω / hMin) * (psiBound r - ε) ≤
          poiseuilleEnergy Ω η0 h gp_inc) :=
  thm1_2_poiseuille_sharp hη hU hh hr

/-- **Theorem 1(3a):** Under `PlanarPad Ω`, `FilmBounds Ω h hMin r`, either an `EA` or `VI`
solution `hSol`, linear reference solution `IsLinearReynolds Ω L.η0 h U p_inc gp_inc`,
`HasSobolevChainRule Ω`, and `HasStampacchiaLevelSet Ω`, proves the sharp Cassels dissipation
ratio `D_P(q) ≤ 3 ((r-1)/(r+1))² D_C^{full}` (and strict `< 3` ratio when `U > 0`). -/
theorem theorem_1_3_cassels_ratio
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r)
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω L.η0 h U p_inc gp_inc)
    (hChain : HasSobolevChainRule Ω)
    (hStamp : HasStampacchiaLevelSet Ω) :
    let gq := kirchhoffGrad L p gp
    poiseuilleEnergy Ω L.η0 h gq ≤ poiseuilleEnergy Ω L.η0 h gp_inc ∧
    poiseuilleEnergy Ω L.η0 h gp_inc ≤ casselsRatio r * couetteFull Ω L.η0 h U ∧
    (0 < U → poiseuilleEnergy Ω L.η0 h gq / couetteFull Ω L.η0 h U ≤ casselsRatio r ∧
      casselsRatio r < 3) :=
  thm1_3_cassels_ratio hΩ hh hSol hLIN hChain hStamp

/-- **Theorem 1(3b):** For `η0 > 0`, `U > 0`, `hMin > 0`, and `r > 1`, proves exact 1D
attainment of the Cassels ratio `3 ((r-1)/(r+1))²` at `α_C = r² / (r² + 1)`. -/
theorem theorem_1_3_cassels_sharp_1D
    {η0 U hMin r : ℝ} (hη : 0 < η0) (hU : 0 < U) (hh : 0 < hMin) (hr : 1 < r) :
    let α := r ^ 2 / (r ^ 2 + 1)
    let h1 := twoLevelStepH 1 hMin r (1 - α)
    let m2 := (1 - α) * hMin⁻¹ ^ 2 + α * (r * hMin)⁻¹ ^ 2
    let m3 := (1 - α) * hMin⁻¹ ^ 3 + α * (r * hMin)⁻¹ ^ 3
    let hstar := m2 / m3
    let p' := fun x => 6 * η0 * U * (h1 x - hstar) / (h1 x) ^ 3
    poiseuilleEnergy1D 1 η0 h1 p' / couetteFull1D 1 η0 h1 U = casselsRatio r :=
  thm1_3_cassels_sharp_1D hη hU hh hr

/-- **Theorem 2(1):** Under `PlanarPad Ω`, `FilmBounds Ω h hMin r`, `EA` or `VI` solution `hSol`,
linear reference `IsLinearReynolds`, squeeze torsion `IsSqueezeTorsion`, `HasSobolevChainRule Ω`,
and `HasStampacchiaLevelSet Ω`, proves the nonlinear-to-linear load enclosure and (under domain
and pointwise `x`-reflection symmetry about `x0`) `W_inc = 0` and the texture lift bound. -/
theorem theorem_2_1_load_enclosure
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
      |load2D Ω q| ≤ Real.sqrt (3 * L.η0 * weightedTorsion Ω ψ_h * poiseuilleEnergy Ω L.η0 h gp_inc)) :=
  thm2_1_load_enclosure hΩ hh hSol hLIN hSQ hChain hStamp

/-- **Theorem 2(2a):** Under `PlanarPad Ω`, `FilmBounds Ω h hMin r`, `V > 0`, `EA` or `VI`
solution `hSol`, `IsLinearReynolds`, `IsSqueezeTorsion`, `HasSobolevChainRule Ω`, and
`HasStampacchiaLevelSet Ω`, proves the exact slide–squeeze reciprocity inequality chain. -/
theorem theorem_2_2_reciprocity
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
      Real.sqrt ((L.η0 * U ^ 2 * area2 Ω / hMin) * psiBound r * (squeezeLoad Ω L.η0 V ψ_h / V)) :=
  thm2_2_reciprocity hΩ hh hV hSol hLIN hSQ hChain hStamp

/-- **Theorem 2(2b):** Under `PlanarPad Ω`, `V > 0`, `FilmBounds` for the linearly inclined pad
`h(x, y) = h0 - s x`, `IsLinearReynolds`, and `IsSqueezeTorsion`, proves `gp_inc = 6 η0 U s gψ_h`
a.e. and exact 100% slide–squeeze reciprocity equality. -/
theorem theorem_2_2_linear_pad_equality
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {η0 U V h0 s hMin r : ℝ} (hV : 0 < V)
    (hh : FilmBounds Ω (fun z => h0 - s * z.1) hMin r)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω η0 (fun z => h0 - s * z.1) U p_inc gp_inc)
    {ψ_h : E2 → ℝ} {gψ_h : E2 → E2}
    (hSQ : IsSqueezeTorsion Ω (fun z => h0 - s * z.1) ψ_h gψ_h) :
    (∀ᵐ z ∂(volume.restrict Ω), gp_inc z = (6 * η0 * U * s) • gψ_h z) ∧
    |load2D Ω p_inc| =
      Real.sqrt ((squeezeLoad Ω η0 V ψ_h / V) * poiseuilleEnergy Ω η0 (fun z => h0 - s * z.1) gp_inc) :=
  thm2_2_linear_pad_equality hΩ hV hh hLIN hSQ

/-- **Theorem 2(3a):** Under `PlanarPad Ω`, `FilmBounds Ω h hMin r`, `EA` or `VI` solution `hSol`,
given auxiliary `IsLinearReynolds` and `IsSqueezeTorsion`, `HasSobolevChainRule Ω`,
`HasStampacchiaLevelSet Ω`, and `HasPolyaSaintVenant Ω`, proves the universal 2D aspect-ratio,
torsional-rigidity, and Pólya–Rayleigh–Barotropic load and `hMin` ceilings (when `load2D Ω q > 0`). -/
theorem theorem_2_3_polya_load_ceiling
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
        Real.sqrt (L.η0 * U * (area2 Ω) ^ ((3 : ℝ) / 2) / load2D Ω q)) :=
  thm2_3_polya_load_ceiling hΩ hh hSol hLIN hSQ hChain hStamp hPolya

/-- **Theorem 2(3b):** Under `PlanarPad Ω`, `FilmBounds Ω h hMin r`, `EA` or `VI` solution `hSol`,
`HasSobolevChainRule Ω`, `HasStampacchiaPosPart Ω`, and `HasPolyaSzegoPosPart Ω`, proves `W_+ = 0`
when `area2 Ω_+ = 0`, and whenever `area2 Ω_+ > 0` with `0 < hMinPos ≤ h ≤ rPos * hMinPos` a.e.
on `Ω_+` (`1 ≤ rPos`), proves the positive-pressure rearrangement load and `hMinPos` ceilings. -/
theorem theorem_2_3_positive_pressure_ceiling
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
          Real.sqrt (L.η0 * U * (area2 Ωpos) ^ ((3 : ℝ) / 2) / Wpos))) :=
  thm2_3_positive_pressure_ceiling hΩ hh hSol hChain hPos hRearr

/-- **Theorem 3(1):** Under `PlanarPad Ω`, `FilmBounds Ω h hMin r`, `η0 > 0`, `V > 0`,
`IsSqueezeTorsion Ω h ψ_h gψ_h`, and `HasFlemingRishel2D Ω`, proves weighted 2D Fleming–Rishel
squeeze-film isoperimetry for `weightedTorsion` and `squeezeLoad`. -/
theorem theorem_3_1_weighted_squeeze
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {h : E2 → ℝ} {hMin r η0 V : ℝ}
    (hh : FilmBounds Ω h hMin r) (hη : 0 < η0) (hV : 0 < V)
    {ψ_h : E2 → ℝ} {gψ_h : E2 → E2}
    (hSQ : IsSqueezeTorsion Ω h ψ_h gψ_h)
    (hFR : HasFlemingRishel2D Ω) :
    weightedTorsion Ω ψ_h ≤ (area2 Ω / (4 * Real.pi)) * (∫ z in Ω, (h z)⁻¹ ^ 3) ∧
    squeezeLoad Ω η0 V ψ_h ≤ (3 * η0 * V * area2 Ω / Real.pi) * (∫ z in Ω, (h z)⁻¹ ^ 3) :=
  thm3_1_weighted_squeeze hΩ hh hη hV hSQ hFR

/-- **Theorem 3(2):** Under `PlanarPad Ω`, `IsIsoviscous L`, `FilmBounds Ω h hMin r`, `U > 0`,
`0 < θ_min ≤ 1`, `EA` (with `θ ≥ θ_min` a.e.) or `VI` (`θ ≡ 1`) solution `hSol`, given auxiliary
`IsLinearReynolds` and `IsSqueezeTorsion`, `HasSobolevChainRule Ω`, `HasStampacchiaLevelSet Ω`,
and `HasFlemingRishel2D Ω`, proves the explicit universal 2D Stribeck `1/r` floor, Hersey bound
(for `W > 0, r > 1`), `θ_min = 1, r ≥ 2` floor, and `r = 2` lower bound `≥ 2.652`. -/
theorem theorem_3_2_stribeck_floor_2D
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
    ((2652 : ℝ) / 1000 ≤ 16 * Real.sqrt Real.pi / (9 * Real.sqrt (cubicChordC 2))) :=
  thm3_2_stribeck_floor_2D hΩ hIso hh hU hθpos hθle hSol hLIN hSQ hChain hStamp hFR

/-- **Theorem 3(3a-i):** Under `IsIsoviscous L`, `FilmBounds1D Len h hMin r`, `U > 0`,
`0 < θ_min ≤ 1`, 1D `EA` (with `θ ≥ θ_min` a.e.) or `VI` (`θ ≡ 1`) solution `hSol`,
`HasSobolevChainRule1D Len`, and `HasStampacchiaLevelSet1D Len`, proves the universal 1D Stribeck
`1/r` floor (for `W' > 0, r > 1`), `θ_min = 1, r ≥ 2` floor, and `r = 2` bound `≥ 1.496`. -/
theorem theorem_3_3a_1D_floor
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
    ((1496 : ℝ) / 1000 ≤ 16 / (9 * Real.sqrt (cubicChordC 2))) :=
  thm3_3a_1D_floor hIso hh hU hθpos hθle hSol hChain hStamp

/-- **Theorem 3(3a-ii):** Unconditionally proves the exact 1D two-level SOS floor `≥ 3` for all
`r > 1, 0 < ε < 1`, unique attainment at `(r, ε) = (5/2, 2/27)`, large-`r` infimum limit `→ 4`,
and explicit realization by a positive-pressure 1D `H_0^1` Reynolds solution for every
`Len, η0, U, hMin > 0`, `r > 1`, `0 < ε < 1`. -/
theorem theorem_3_3a_two_level_floor_3 :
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
        stribeckTwoLevel1D r ε) :=
  thm3_3a_two_level_floor_3

/-- **Theorem 3(3b):** For any `Len, η0, U, hMin > 0`, unconditionally constructs the 1D
three-level deep-pocket slider (`r > 5`) with `pGauge > 0` on `(0, Len)`, weak Reynolds equation,
`W' > 0`, `F'^2 / (η0 U W') ≤ 32 / r → 0`, and error `|S - (32/r - 160/r^2)| ≤ C / r^3` (`r ≥ 6`). -/
theorem theorem_3_3b_three_level_collapse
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
        (32 / r - 160 / r ^ 2)| ≤ C / r ^ 3) :=
  thm3_3b_three_level_collapse hL hη hU hh

/-- **Theorem 3(3c):** For `R, η0, U, hMin > 0`, `r ≥ 4`, given linear Reynolds solution
`IsLinearReynolds (openDisk2D R) η0 (shroudedDiskH R hMin r) U p_tilde gp_tilde`,
`HasStampacchiaTrunc (openDisk2D R)`, and `HasFlemingRishel2D (openDisk2D R)`, proves the uniform
lower bound on `p_tilde`, friction and load estimates, and `S_2D ≤ 150 π^{3/2} / r` for `r ≥ 88`. -/
theorem theorem_3_3c_2D_disk_collapse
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
        150 * Real.pi ^ ((3 : ℝ) / 2) / r) :=
  thm3_3c_2D_disk_collapse hR hη hU hh hr hLIN hTrunc hFR

/-- **Theorem 4(1):** For `Lx, Ly, η > 0`, `U ≥ 0`, `StokesPrimalInputs` (taking paper Steps
4.1–4.2 reflection-Plancherel and a.e. finite-ray vertical trace formula as hypotheses, with
measurable `firstHitHeight D`), and `firstHitHeight D > 0` a.e., proves the 3D Stokes primal
first-hit floor (for `U > 0`) and Jensen bound (when `firstHitHeight D ≠ ⊤` a.e. and
`(firstHitHeight D).toReal` is integrable on `periodCell Lx Ly`). -/
theorem theorem_4_1_primal_first_hit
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
        ((area2 cell)⁻¹ * ∫ z in cell, ((firstHitHeight D z).toReal + b0 z)) ≤ Φ3D) :=
  thm4_1_primal_first_hit hLx hLy hη hU hIn hPosZ

/-- **Theorem 4(2a):** For `Lx, Ly, h0, η > 0`, `U ≥ 0`, `M` apertures `pockets`, and
`StokesDualGreenInputs` (taking paper Steps 4.3–4.5 zero-extension energy inequality and summed
piecewise `H(div)` Green identity as hypotheses), proves the cavity-eddy drag floor, infinite-depth
floor comparison, and directional slip cap (for `U > 0`). -/
theorem theorem_4_2_cavity_eddy_floor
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
  thm4_2_cavity_eddy_floor hLx hLy hh0 hη hU pockets hIn

/-- **Theorem 4(2b):** Unconditionally proves exact aperture decay depths `w / (4 √3)` for any
`PocketAperture` with `P_tilde = transverseGrooveSet a w Ly` (`w, Ly, d > 0`) and `D_diam / 8`
for `P_tilde = circularDimpleSet xc yc D_diam` (`D_diam, d > 0`). -/
theorem theorem_4_2_groove_and_dimple_caps :
    (∀ {Lx Ly a w : ℝ} {d : ℝ≥0∞}, 0 < w → 0 < Ly → 0 < d →
      ∀ (P : PocketAperture Lx Ly), P.P_tilde = transverseGrooveSet a w Ly →
      pocketDecayDepth P = w / (4 * Real.sqrt 3)) ∧
    (∀ {Lx Ly xc yc D_diam : ℝ} {d : ℝ≥0∞}, 0 < D_diam → 0 < d →
      ∀ (P : PocketAperture Lx Ly), P.P_tilde = circularDimpleSet xc yc D_diam →
      pocketDecayDepth P = D_diam / 8) :=
  ⟨fun hw hLy hd P hP => thm4_2_groove_decay_depth hw hLy hd P hP,
   fun hD hd P hP => thm4_2_dimple_decay_depth hD hd P hP⟩

/-- **Theorem 5(1a):** Under `PlanarPad Ω`, `FilmBounds Ω h hMin r`, `L.p_a < p0`, `EA` or `VI`
solution `hSol`, `HasSobolevChainRule Ω`, `HasStampacchiaPosPart Ω`, `HasPolyaSzegoPosPart Ω`,
and `HasFlemingRishel2D Ω`, proves `W_+ = area2 Ω_H = 0` when `area2 Ω_+ = 0`, and for `area2 Ω_+ > 0`
with `hMin ≤ hMinPos ≤ h ≤ rPos * hMinPos` a.e. on `Ω_+` (`1 ≤ rPos`), proves the general and Barus
(`IsBarusViscosity L α`, `area2 Ω_H > 0`) high-pressure footprint `hMinPos` ceilings. -/
theorem theorem_5_1_ehl_footprint_ceiling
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
            ((1 - Real.exp (-α * (p0 - L.p_a))) * area2 ΩH))))) :=
  thm5_1_ehl_footprint_ceiling hΩ hh hp0 hSol hChain hPos hRearr hFR

/-- **Theorem 5(1b):** For `η0, Apos, AH, Δp > 0` and `U ≥ 0`, unconditionally proves
convergence to the isoviscous minimum-film ceiling as `α ↓ 0`. -/
theorem theorem_5_1_barus_isoviscous_limit
    {η0 U Apos AH Δp : ℝ} (hη : 0 < η0) (hU : 0 ≤ U) (hAp : 0 < Apos) (hAH : 0 < AH) (hdp : 0 < Δp) :
    Tendsto (fun α : ℝ =>
      Real.sqrt ((1 / Real.sqrt (2 * Real.pi)) *
        (η0 * α * U * Apos ^ ((3 : ℝ) / 2) / ((1 - Real.exp (-α * Δp)) * AH))))
      (𝓝[>] 0)
      (𝓝 ((2 * Real.pi) ^ (-(1 : ℝ) / 4) * Real.sqrt (η0 * U * Apos ^ ((3 : ℝ) / 2) / (Δp * AH)))) :=
  thm5_1_barus_isoviscous_limit hη hU hAp hAH hdp

/-- **Theorem 5(2a):** Under `PlanarPad Ω`, `E_star, R_circ > 0`, `HasJung2D Ω R_circ`,
`∀ x₀, HasDiskCap3 x₀ R_circ`, `p_ex ≥ 0` on `Ω`, and `IntegrableOn p_ex Ω`, proves the 3D
Boussinesq–Newtonian capacity, circumradius, and Jung elastic strain-energy floors (and deflection
supremum floors when `W > 0`). -/
theorem theorem_5_2_boussinesq_capacity_floor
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
        ENNReal.ofReal (W / (2 * E_star * R_circ))) :=
  thm5_2_boussinesq_capacity_floor hΩ hE hRc hJung hDiskCap hp_nonneg hp_int

/-- **Theorem 5(2b):** For `E_star > 0`, proves the elliptical (`MeasurableSet Ω`, `0 < b ≤ a`,
`closure Ω = closedEllipse2D a b`, `HasEllipseCap3 a b`, `p_ex ≥ 0`, `IntegrableOn`, `W > 0`) and
circular-disk (`R > 0`, `HasDiskCap3 (0,0) R`, `p_ex ≥ 0`, `IntegrableOn`, `W > 0`) deflection
floors, and the high-pressure footprint load pairing (`MeasurableSet Ω`, `Δp > 0`, `p_ex ≥ 0`,
`IntegrableOn`, `area2 Ω_H > 0`). -/
theorem theorem_5_2_boussinesq_specializations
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
      Δp * area2 ΩH ≤ ∫ z in Ω, p_ex z ∧ 0 < ∫ z in Ω, p_ex z) :=
  thm5_2_boussinesq_specializations hE

/-- **Theorem 5(3a):** Under `PlanarPad Ω`, `η, V > 0`, `ContDiffOn ℝ 2 h Ω`, `h > 0` on `Ω`,
`ContDiffOn ℝ 1 Q Ω`, `div Q = V` on `Ω`, integrability `hInt` of the trial dissipation density,
and `HasHelmholtzSqueezeMin Ω h η V F_sq` (paper Step 5.3 Helmholtz inequality), proves the
non-perturbative finite-slope 3D Stokes squeeze bound eq. (31). -/
theorem theorem_5_3_stokes_squeeze_bound
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {h : E2 → ℝ} {Q : E2 → E2} {η V F_sq : ℝ}
    (hη : 0 < η) (hV : 0 < V)
    (hh_cont : ContDiffOn ℝ 2 h Ω) (hh_pos : ∀ z ∈ Ω, 0 < h z)
    (hQ_cont : ContDiffOn ℝ 1 Q Ω)
    (hQ_div : ∀ z ∈ Ω, (grad2 (fun w => (Q w).1) z).1 + (grad2 (fun w => (Q w).2) z).2 = V)
    (hInt : IntegrableOn
      (fun p => frobSq3 (symPart3 (jac3 (squeezeTrialVel h Q V) p))) (squeezeDomain Ω h))
    (hHelm : HasHelmholtzSqueezeMin Ω h η V F_sq) :
    F_sq * V ≤ ∫ z in Ω, helmholtzSqueezeIntegrand η V h Q z :=
  thm5_3_stokes_squeeze_bound hΩ hη hV hh_cont hh_pos hQ_cont hQ_div hInt hHelm

/-- **Theorem 5(3b):** For `R, h0, η, V > 0` and `HasHelmholtzSqueezeMin (openDisk2D R) (fun _ => h0) η V F_sq`
(paper Step 5.3 Helmholtz inequality), proves the flat circular disk finite-aspect-ratio squeeze
bound eq. (32): `F_sq ≤ (3 π η V R^4 / (2 h0^3)) (1 + (12/5) h0^2 / R^2)`. -/
theorem theorem_5_3_flat_disk_squeeze
    {R h0 η V F_sq : ℝ} (hR : 0 < R) (hh0 : 0 < h0) (hη : 0 < η) (hV : 0 < V)
    (hHelm : HasHelmholtzSqueezeMin (openDisk2D R) (fun _ => h0) η V F_sq) :
    F_sq ≤ (3 * Real.pi * η * V * R ^ 4 / (2 * h0 ^ 3)) * (1 + (12 / 5) * (h0 ^ 2 / R ^ 2)) :=
  thm5_3_flat_disk_squeeze hR hh0 hη hV hHelm

end LubricationLaws.Paper
