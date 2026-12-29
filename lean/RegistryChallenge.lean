-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Standalone Challenge Statements — Universal Variational Laws of Lubrication

Self-contained definitions and all 27 compared theorem statements matching
`LubricationLaws.Defs` and `LubricationLaws.Paper.Statements` verbatim.
-/

@[expose] public section

noncomputable section

namespace LubricationLaws
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
abbrev E2 := ℝ × ℝ
abbrev E3 := E2 × ℝ
def dot2 (u v : E2) : ℝ := u.1 * v.1 + u.2 * v.2
def sqNorm2 (v : E2) : ℝ := v.1 ^ 2 + v.2 ^ 2
def norm2 (v : E2) : ℝ := Real.sqrt (sqNorm2 v)
def sliceY (Ω : Set E2) (y : ℝ) : Set ℝ := {x : ℝ | (x, y) ∈ Ω}
def area2 (Ω : Set E2) : ℝ := volume.real Ω
def grad2 (f : E2 → ℝ) (z : E2) : E2 :=
  (deriv (fun x => f (x, z.2)) z.1, deriv (fun y => f (z.1, y)) z.2)
def IsTestFun (Ω : Set E2) (ψ : E2 → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω
def IsInH01 (Ω : Set E2) (u : E2 → ℝ) (g : E2 → E2) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
  MemLp (fun z => (g z).1) 2 (volume.restrict Ω) ∧
  MemLp (fun z => (g z).2) 2 (volume.restrict Ω) ∧
  ∃ ψ : ℕ → E2 → ℝ,
    (∀ n, IsTestFun Ω (ψ n)) ∧
    Tendsto (fun n => ∫ z in Ω, (ψ n z - u z) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z in Ω, sqNorm2 (grad2 (ψ n) z - g z)) atTop (𝓝 0)
def IsTestFun1D (L : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.Ioo 0 L
def IsInH01_1D (L : ℝ) (u u' : ℝ → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Set.Ioo 0 L)) ∧
  MemLp u' 2 (volume.restrict (Set.Ioo 0 L)) ∧
  ∃ ψ : ℕ → ℝ → ℝ,
    (∀ n, IsTestFun1D L (ψ n)) ∧
    Tendsto (fun n => ∫ x in Set.Ioo 0 L, (ψ n x - u x) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x in Set.Ioo 0 L, (deriv (ψ n) x - u' x) ^ 2) atTop (𝓝 0)
structure PlanarPad (Ω : Set E2) : Prop where
  isOpen : IsOpen Ω
  isBounded : Bornology.IsBounded Ω
  nonempty : Ω.Nonempty
structure FilmBounds (Ω : Set E2) (h : E2 → ℝ) (hMin r : ℝ) : Prop where
  hMin_pos : 0 < hMin
  r_ge_one : 1 ≤ r
  aestronglyMeasurable : AEStronglyMeasurable h (volume.restrict Ω)
  ae_bounds : ∀ᵐ z ∂(volume.restrict Ω), hMin ≤ h z ∧ h z ≤ r * hMin
structure FilmBounds1D (L : ℝ) (h : ℝ → ℝ) (hMin r : ℝ) : Prop where
  L_pos : 0 < L
  hMin_pos : 0 < hMin
  r_ge_one : 1 ≤ r
  aestronglyMeasurable : AEStronglyMeasurable h (volume.restrict (Set.Ioo 0 L))
  ae_bounds : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 L)), hMin ≤ h x ∧ h x ≤ r * hMin
structure ConstitutiveLaw where
  η0 : ℝ
  p_a : ℝ
  p_c : ℝ
  ρ : ℝ → ℝ
  η : ℝ → ℝ
  m_η : ℝ
  m_ηρ : ℝ
  η0_pos : 0 < η0
  pc_le_pa : p_c ≤ p_a
  m_η_pos : 0 < m_η
  m_ηρ_pos : 0 < m_ηρ
  ρ_cont : ContinuousOn ρ (Set.Ici p_c)
  η_cont : ContinuousOn η (Set.Ici p_c)
  ρ_pos : ∀ s, p_c ≤ s → 0 < ρ s
  η_ge : ∀ s, p_c ≤ s → m_η ≤ η s
  ηρ_ge : ∀ s, p_c ≤ s → m_ηρ ≤ η s * ρ s
def kirchhoffQ (L : ConstitutiveLaw) (s : ℝ) : ℝ :=
  ∫ t in L.p_a..s, L.η0 / L.η t
def kirchhoffGrad (L : ConstitutiveLaw) (p : E2 → ℝ) (gp : E2 → E2) (z : E2) : E2 :=
  ((L.η0 / L.η (p z)) * (gp z).1, (L.η0 / L.η (p z)) * (gp z).2)
def enthalpyPhi (L : ConstitutiveLaw) (s : ℝ) : ℝ :=
  ∫ t in L.p_a..s, L.η0 / (L.η t * L.ρ t)
def kirchhoffQExt (L : ConstitutiveLaw) (s : ℝ) : ℝ :=
  if L.p_c ≤ s then kirchhoffQ L s
  else kirchhoffQ L L.p_c + (L.η0 / L.η L.p_c) * (s - L.p_c)
def enthalpyPhiExt (L : ConstitutiveLaw) (s : ℝ) : ℝ :=
  if L.p_c ≤ s then enthalpyPhi L s
  else enthalpyPhi L L.p_c + (L.η0 / (L.η L.p_c * L.ρ L.p_c)) * (s - L.p_c)
def posPart (u : E2 → ℝ) (z : E2) : ℝ := max (u z) 0
def IsBarusViscosity (L : ConstitutiveLaw) (α : ℝ) : Prop :=
  0 < α ∧ ∀ s, L.p_c ≤ s → L.η s = L.η0 * Real.exp (α * (s - L.p_a))
def IsIsoviscous (L : ConstitutiveLaw) : Prop :=
  ∀ s, L.p_c ≤ s → L.η s = L.η0
structure IsWeakEA (Ω : Set E2) (L : ConstitutiveLaw) (h : E2 → ℝ) (U : ℝ)
    (p : E2 → ℝ) (gp : E2 → E2) (θ : E2 → ℝ) : Prop where
  U_nonneg : 0 ≤ U
  p_h01 : IsInH01 Ω (fun z => p z - L.p_a) gp
  p_ge_pc : ∀ᵐ z ∂(volume.restrict Ω), L.p_c ≤ p z
  θ_meas : AEStronglyMeasurable θ (volume.restrict Ω)
  θ_bounds : ∀ᵐ z ∂(volume.restrict Ω), 0 ≤ θ z ∧ θ z ≤ 1
  complementarity : ∀ᵐ z ∂(volume.restrict Ω), (1 - θ z) * (p z - L.p_c) = 0
  ρ_memLp : MemLp (fun z => L.ρ (p z)) 2 (volume.restrict Ω)
  flux1_memLp : MemLp (fun z => (L.ρ (p z) / L.η (p z)) * (gp z).1) 2 (volume.restrict Ω)
  flux2_memLp : MemLp (fun z => (L.ρ (p z) / L.η (p z)) * (gp z).2) 2 (volume.restrict Ω)
  weak_eq : ∀ (φ : E2 → ℝ) (gφ : E2 → E2), IsInH01 Ω φ gφ →
    ∫ z in Ω, ((h z) ^ 3 * L.ρ (p z) / L.η (p z)) * dot2 (gp z) (gφ z) =
      6 * U * ∫ z in Ω, θ z * L.ρ (p z) * h z * (gφ z).1
structure IsWeakVI (Ω : Set E2) (L : ConstitutiveLaw) (h : E2 → ℝ) (U : ℝ)
    (p : E2 → ℝ) (gp : E2 → E2) : Prop where
  U_nonneg : 0 ≤ U
  p_h01 : IsInH01 Ω (fun z => p z - L.p_a) gp
  p_ge_pc : ∀ᵐ z ∂(volume.restrict Ω), L.p_c ≤ p z
  ρ_memLp : MemLp (fun z => L.ρ (p z)) 2 (volume.restrict Ω)
  flux1_memLp : MemLp (fun z => (L.ρ (p z) / L.η (p z)) * (gp z).1) 2 (volume.restrict Ω)
  flux2_memLp : MemLp (fun z => (L.ρ (p z) / L.η (p z)) * (gp z).2) 2 (volume.restrict Ω)
  weak_vi : ∀ (v : E2 → ℝ) (gv : E2 → E2), IsInH01 Ω (fun z => v z - L.p_a) gv →
    (∀ᵐ z ∂(volume.restrict Ω), L.p_c ≤ v z) →
    ∫ z in Ω, ((h z) ^ 3 * L.ρ (p z) / L.η (p z)) * dot2 (gp z) (gv z - gp z) ≥
      6 * U * ∫ z in Ω, L.ρ (p z) * h z * ((gv z).1 - (gp z).1)
structure IsLinearReynolds (Ω : Set E2) (η0 : ℝ) (h : E2 → ℝ) (U : ℝ)
    (p_inc : E2 → ℝ) (gp_inc : E2 → E2) : Prop where
  η0_pos : 0 < η0
  U_nonneg : 0 ≤ U
  h01 : IsInH01 Ω p_inc gp_inc
  weak_eq : ∀ (φ : E2 → ℝ) (gφ : E2 → E2), IsInH01 Ω φ gφ →
    ∫ z in Ω, (h z) ^ 3 * dot2 (gp_inc z) (gφ z) =
      6 * η0 * U * ∫ z in Ω, h z * (gφ z).1
structure IsSqueezeTorsion (Ω : Set E2) (h : E2 → ℝ)
    (ψ_h : E2 → ℝ) (gψ_h : E2 → E2) : Prop where
  h01 : IsInH01 Ω ψ_h gψ_h
  weak_eq : ∀ (φ : E2 → ℝ) (gφ : E2 → E2), IsInH01 Ω φ gφ →
    ∫ z in Ω, (h z) ^ 3 * dot2 (gψ_h z) (gφ z) = ∫ z in Ω, φ z
structure IsWeakEA1D (Len : ℝ) (L : ConstitutiveLaw) (h : ℝ → ℝ) (U : ℝ)
    (p p' θ : ℝ → ℝ) : Prop where
  U_nonneg : 0 ≤ U
  p_h01 : IsInH01_1D Len (fun x => p x - L.p_a) p'
  p_ge_pc : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 Len)), L.p_c ≤ p x
  θ_meas : AEStronglyMeasurable θ (volume.restrict (Set.Ioo 0 Len))
  θ_bounds : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 Len)), 0 ≤ θ x ∧ θ x ≤ 1
  complementarity : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 Len)), (1 - θ x) * (p x - L.p_c) = 0
  ρ_memLp : MemLp (fun x => L.ρ (p x)) 2 (volume.restrict (Set.Ioo 0 Len))
  flux_memLp : MemLp (fun x => (L.ρ (p x) / L.η (p x)) * p' x) 2 (volume.restrict (Set.Ioo 0 Len))
  weak_eq : ∀ (φ φ' : ℝ → ℝ), IsInH01_1D Len φ φ' →
    ∫ x in Set.Ioo 0 Len, ((h x) ^ 3 * L.ρ (p x) / L.η (p x)) * (p' x * φ' x) =
      6 * U * ∫ x in Set.Ioo 0 Len, θ x * L.ρ (p x) * h x * φ' x
structure IsWeakVI1D (Len : ℝ) (L : ConstitutiveLaw) (h : ℝ → ℝ) (U : ℝ)
    (p p' : ℝ → ℝ) : Prop where
  U_nonneg : 0 ≤ U
  p_h01 : IsInH01_1D Len (fun x => p x - L.p_a) p'
  p_ge_pc : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 Len)), L.p_c ≤ p x
  ρ_memLp : MemLp (fun x => L.ρ (p x)) 2 (volume.restrict (Set.Ioo 0 Len))
  flux_memLp : MemLp (fun x => (L.ρ (p x) / L.η (p x)) * p' x) 2 (volume.restrict (Set.Ioo 0 Len))
  weak_vi : ∀ (v v' : ℝ → ℝ), IsInH01_1D Len (fun x => v x - L.p_a) v' →
    (∀ᵐ x ∂(volume.restrict (Set.Ioo 0 Len)), L.p_c ≤ v x) →
    ∫ x in Set.Ioo 0 Len, ((h x) ^ 3 * L.ρ (p x) / L.η (p x)) * (p' x * (v' x - p' x)) ≥
      6 * U * ∫ x in Set.Ioo 0 Len, L.ρ (p x) * h x * (v' x - p' x)
def poiseuilleEnergy (Ω : Set E2) (η0 : ℝ) (h : E2 → ℝ) (gq : E2 → E2) : ℝ :=
  (1 / (12 * η0)) * ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gq z)
def couetteFull (Ω : Set E2) (η0 : ℝ) (h : E2 → ℝ) (U : ℝ) : ℝ :=
  η0 * U ^ 2 * ∫ z in Ω, (h z)⁻¹
def couetteCav (Ω : Set E2) (η0 : ℝ) (h : E2 → ℝ) (U : ℝ) (θ : E2 → ℝ) : ℝ :=
  η0 * U ^ 2 * ∫ z in Ω, θ z * (h z)⁻¹
def load2D (Ω : Set E2) (q : E2 → ℝ) : ℝ := ∫ z in Ω, q z
def weightedTorsion (Ω : Set E2) (ψ_h : E2 → ℝ) : ℝ := ∫ z in Ω, ψ_h z
def squeezeLoad (Ω : Set E2) (η0 V : ℝ) (ψ_h : E2 → ℝ) : ℝ :=
  12 * η0 * V * weightedTorsion Ω ψ_h
def torsionalRigidity (Ω : Set E2) : ℝ :=
  sSup { t : ℝ | ∃ φ gφ, IsInH01 Ω φ gφ ∧
    0 < (∫ z in Ω, sqNorm2 (gφ z)) ∧
    t = (∫ z in Ω, φ z) ^ 2 / (∫ z in Ω, sqNorm2 (gφ z)) }
def sliceOptH (Ω : Set E2) (h : E2 → ℝ) (y : ℝ) : ℝ :=
  (∫ x in sliceY Ω y, (h (x, y))⁻¹ ^ 2) / (∫ x in sliceY Ω y, (h (x, y))⁻¹ ^ 3)
def sliceVariance (Ω : Set E2) (h : E2 → ℝ) : ℝ :=
  (∫ z in Ω, (h z)⁻¹) -
    ∫ y, (if 0 < volume.real (sliceY Ω y) then
      (∫ x in sliceY Ω y, (h (x, y))⁻¹ ^ 2) ^ 2 / (∫ x in sliceY Ω y, (h (x, y))⁻¹ ^ 3)
    else 0)
def psiBound (r : ℝ) : ℝ :=
  if r ≤ 4 then 3 * ((r - 1) / (r ^ ((3 : ℝ) / 2) + 1)) ^ 2 else 1 / 3
def casselsRatio (r : ℝ) : ℝ := 3 * ((r - 1) / (r + 1)) ^ 2
def cubicChordC (r : ℝ) : ℝ :=
  4 * (r ^ 2 + r + 1) ^ 3 / (27 * r ^ 2 * (r + 1) ^ 2)
def betaEff (r θ_min : ℝ) : ℝ := (3 / θ_min) * ((r - 1) / (r + 1)) ^ 2
def kappaStribeck (r θ_min : ℝ) : ℝ :=
  if betaEff r θ_min < 1 / 3 then
    (Real.sqrt 3 / Real.sqrt Real.pi) *
      (Real.sqrt (cubicChordC r) * Real.sqrt (betaEff r θ_min) / (1 + betaEff r θ_min) ^ 2)
  else
    (9 / (16 * Real.sqrt Real.pi)) * Real.sqrt (cubicChordC r)
def runnerFriction2D (Ω : Set E2) (η0 : ℝ) (h : E2 → ℝ) (U : ℝ)
    (θ : E2 → ℝ) (gp : E2 → E2) : ℝ :=
  ∫ z in Ω, (θ z * (η0 * U / h z) + (h z / 2) * (gp z).1)
def poiseuilleEnergy1D (Len η0 : ℝ) (h p' : ℝ → ℝ) : ℝ :=
  (1 / (12 * η0)) * ∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x) ^ 2
def couetteFull1D (Len η0 : ℝ) (h : ℝ → ℝ) (U : ℝ) : ℝ :=
  η0 * U ^ 2 * ∫ x in Set.Ioo 0 Len, (h x)⁻¹
def load1D (Len : ℝ) (q : ℝ → ℝ) : ℝ := ∫ x in Set.Ioo 0 Len, q x
def runnerFriction1D (Len η0 : ℝ) (h : ℝ → ℝ) (U : ℝ) (θ p' : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioo 0 Len, (θ x * (η0 * U / h x) + (h x / 2) * p' x)
def twoLevelStepH (L hMin r ε : ℝ) (x : ℝ) : ℝ :=
  if x < (1 - ε) * L then r * hMin else hMin
def stribeckTwoLevel1D (r ε : ℝ) : ℝ :=
  let m1 := ε + (1 - ε) * r⁻¹
  let m2 := ε + (1 - ε) * r⁻¹ ^ 2
  let m3 := ε + (1 - ε) * r⁻¹ ^ 3
  let W := 3 * ε * (1 - ε) * (r - 1) / (ε * r ^ 3 + (1 - ε))
  let F := 4 * m1 - 3 * m2 ^ 2 / m3
  F ^ 2 / W
def threeLevelPocketH (L hMin r : ℝ) (x : ℝ) : ℝ :=
  if x < (4 / r) * L then 2 * hMin
  else if x < (1 - 1 / r) * L then r * hMin
  else hMin
def threeLevelHStar (hMin r : ℝ) : ℝ :=
  let m2 := 2 / r + 1 / r ^ 2 - 5 / r ^ 3
  let m3 := 3 / (2 * r) + 1 / r ^ 3 - 5 / r ^ 4
  hMin * (m2 / m3)
def threeLevelPressureGauge (L η0 U hMin r : ℝ) (x : ℝ) : ℝ :=
  let h := threeLevelPocketH L hMin r
  let hstar := threeLevelHStar hMin r
  ∫ t in (0 : ℝ)..x, 6 * η0 * U * (h t - hstar) / (h t) ^ 3
def openDisk2D (R : ℝ) : Set E2 := {z : E2 | sqNorm2 z < R ^ 2}
def shroudedDiskH (R hMin r : ℝ) (z : E2) : ℝ :=
  let a := (1 - 1 / r) * R
  if sqNorm2 z < a ^ 2 then r * hMin
  else if z.1 < 0 then 2 * hMin
  else hMin
def HasSobolevChainRule (Ω : Set E2) : Prop :=
  ∀ (u : E2 → ℝ) (g : E2 → E2) (F : ℝ → ℝ) (K : NNReal),
    IsInH01 Ω u g →
    ContDiff ℝ 1 F →
    LipschitzWith K F →
    F 0 = 0 →
    IsInH01 Ω (fun z => F (u z))
      (fun z => (deriv F (u z) * (g z).1, deriv F (u z) * (g z).2))
def HasStampacchiaLevelSet (Ω : Set E2) : Prop :=
  ∀ (u : E2 → ℝ) (g : E2 → E2) (c : ℝ),
    IsInH01 Ω u g →
    ∀ᵐ z ∂(volume.restrict Ω), u z = c → g z = (0, 0)
def HasStampacchiaPosPart (Ω : Set E2) : Prop :=
  ∀ (u : E2 → ℝ) (g : E2 → E2),
    IsInH01 Ω u g →
    IsInH01 Ω (posPart u) (fun z => if 0 < u z then g z else (0, 0))
def HasStampacchiaTrunc (Ω : Set E2) : Prop :=
  ∀ (u : E2 → ℝ) (g : E2 → E2) (k : ℝ),
    IsInH01 Ω u g →
    0 ≤ k →
    IsInH01 Ω (fun z => max (u z - k) 0) (fun z => if k < u z then g z else (0, 0))
def HasSobolevChainRule1D (Len : ℝ) : Prop :=
  ∀ (u u' : ℝ → ℝ) (F : ℝ → ℝ) (K : NNReal),
    IsInH01_1D Len u u' →
    ContDiff ℝ 1 F →
    LipschitzWith K F →
    F 0 = 0 →
    IsInH01_1D Len (fun x => F (u x)) (fun x => deriv F (u x) * u' x)
def HasStampacchiaLevelSet1D (Len : ℝ) : Prop :=
  ∀ (u u' : ℝ → ℝ) (c : ℝ),
    IsInH01_1D Len u u' →
    ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 Len)), u x = c → u' x = 0
def HasPolyaSaintVenant (Ω : Set E2) : Prop :=
  ∀ (φ : E2 → ℝ) (gφ : E2 → E2), IsInH01 Ω φ gφ →
    (∫ z in Ω, φ z) ^ 2 ≤ ((area2 Ω) ^ 2 / (8 * Real.pi)) * (∫ z in Ω, sqNorm2 (gφ z))
def HasPolyaSzegoPosPart (Ω : Set E2) : Prop :=
  ∀ (u : E2 → ℝ) (gu : E2 → E2), IsInH01 Ω u gu →
    (∀ᵐ z ∂(volume.restrict Ω), 0 ≤ u z) →
    let Ωpos := {z ∈ Ω | 0 < u z}
    0 < area2 Ωpos →
    (∫ z in Ωpos, u z) ^ 2 ≤
      ((area2 Ωpos) ^ 2 / (8 * Real.pi)) * (∫ z in Ωpos, sqNorm2 (gu z))
def HasFlemingRishel2D (Ω : Set E2) : Prop :=
  ∀ (φ : E2 → ℝ) (gφ : E2 → E2), IsInH01 Ω φ gφ →
    ∫ z in Ω, (φ z) ^ 2 ≤ (1 / (4 * Real.pi)) * (∫ z in Ω, norm2 (gφ z)) ^ 2
abbrev Mat3 := Fin 3 → Fin 3 → ℝ
def symPart3 (M : Mat3) : Mat3 := fun i j => (1 / 2) * (M i j + M j i)
def trace3 (M : Mat3) : ℝ := M 0 0 + M 1 1 + M 2 2
def dev3 (M : Mat3) : Mat3 :=
  fun i j => M i j - if i = j then trace3 M / 3 else 0
def matInner3 (A B : Mat3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j
def frobSq3 (M : Mat3) : ℝ := matInner3 M M
def periodCell (Lx Ly : ℝ) : Set E2 := Set.Ico 0 Lx ×ˢ Set.Ico 0 Ly
def firstHitHeight (D : Set E3) (z : E2) : ℝ≥0∞ :=
  sInf { t : ℝ≥0∞ | ∃ s : ℝ, 0 < s ∧ ENNReal.ofReal s = t ∧ (z, s) ∉ D }
def stokesEnergy3D (D : Set E3) (cell : Set E2) (η U : ℝ)
    (b0 : E2 → ℝ) (gradU : E3 → Mat3) (uRunner : E2 → E2) : ℝ :=
  2 * η * (∫ p in D, frobSq3 (symPart3 (gradU p))) +
    η * (∫ z in {z ∈ cell | 0 < b0 z},
      (((uRunner z).1 - U) ^ 2 + ((uRunner z).2) ^ 2) / b0 z)
structure PocketAperture (Lx Ly : ℝ) where
  P_tilde : Set E2
  d : ℝ≥0∞
  isOpen : IsOpen P_tilde
  isBounded : Bornology.IsBounded P_tilde
  area_pos : 0 < area2 P_tilde
  d_pos : 0 < d
def pocketCentroid {Lx Ly : ℝ} (P : PocketAperture Lx Ly) : ℝ :=
  (area2 P.P_tilde)⁻¹ * ∫ z in P.P_tilde, z.1
def pocketMomentIx {Lx Ly : ℝ} (P : PocketAperture Lx Ly) : ℝ :=
  ∫ z in P.P_tilde, (z.1 - pocketCentroid P) ^ 2
def pocketDecayDepth {Lx Ly : ℝ} (P : PocketAperture Lx Ly) : ℝ :=
  (1 / 2) * Real.sqrt (pocketMomentIx P / area2 P.P_tilde)
def depthTanh (d : ℝ≥0∞) (ℓ : ℝ) : ℝ :=
  if d = ⊤ then 1 else Real.tanh (d.toReal / ℓ)
def pocketAreaFrac {Lx Ly : ℝ} (P : PocketAperture Lx Ly) : ℝ :=
  area2 P.P_tilde / (Lx * Ly)
def clearanceSlab (cell : Set E2) (h0 : ℝ) : Set E3 :=
  { p : E3 | p.1 ∈ cell ∧ 0 < p.2 ∧ p.2 < h0 }
def pocketPrism {Lx Ly : ℝ} (h0 : ℝ) (P : PocketAperture Lx Ly) : Set E3 :=
  { p : E3 | p.1 ∈ P.P_tilde ∧ h0 < p.2 ∧ ENNReal.ofReal (p.2 - h0) < P.d }
def clearanceStress : Mat3 :=
  fun i j => if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
def pocketStress (xc : ℝ) (gVal gDeriv : ℝ) (x : ℝ) : Mat3 :=
  let sxx := -(x - xc) * gDeriv
  fun i j =>
    if i = 0 ∧ j = 0 then sxx
    else if i = 1 ∧ j = 1 then (1 / 2) * sxx
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then gVal
    else 0
structure StokesPrimalInputs (D : Set E3) (cell : Set E2) (U : ℝ)
    (b0 : E2 → ℝ) (gradU : E3 → Mat3) (uRunner : E2 → E2) : Prop where
  D_meas : MeasurableSet D
  firstHit_meas : Measurable (firstHitHeight D)
  reflection_plancherel :
    2 * (∫ p in D, frobSq3 (symPart3 (gradU p))) = ∫ p in D, frobSq3 (gradU p)
  vertical_ray_ftc :
    ∀ᵐ z ∂(volume.restrict cell), firstHitHeight D z ≠ ⊤ →
      (uRunner z).1 = - ∫ s in Set.Ioo 0 (firstHitHeight D z).toReal, (gradU (z, s)) 0 2
  uRunner_meas : AEStronglyMeasurable (fun z => (uRunner z).1) (volume.restrict cell)
  grad_xz_meas : AEStronglyMeasurable (fun p => (gradU p) 0 2) (volume.restrict D)
  noslip_runner :
    ∀ᵐ z ∂(volume.restrict cell), b0 z = 0 → uRunner z = (U, 0)
  b0_nonneg : ∀ᵐ z ∂(volume.restrict cell), 0 ≤ b0 z
  b0_integrable : IntegrableOn b0 cell
  runner_integrable :
    IntegrableOn (fun z => (((uRunner z).1 - U) ^ 2 + ((uRunner z).2) ^ 2) / b0 z)
      {z ∈ cell | 0 < b0 z}
  grad_integrable : IntegrableOn (fun p => frobSq3 (gradU p)) D
structure StokesDualGreenInputs {Lx Ly : ℝ} {M : ℕ}
    (D : Set E3) (h0 U : ℝ) (b0 : E2 → ℝ) (pockets : Fin M → PocketAperture Lx Ly)
    (gradU : E3 → Mat3) (uExtX : E3 → ℝ) (uRunner : E2 → E2) : Prop where
  D_meas : MeasurableSet D
  trace_free : ∀ p, trace3 (symPart3 (gradU p)) = 0
  grad_integrable : IntegrableOn (fun p => frobSq3 (symPart3 (gradU p))) D
  energy_zero_ext :
    (∫ p in clearanceSlab (periodCell Lx Ly) h0, frobSq3 (symPart3 (gradU p))) +
      ∑ k : Fin M, (∫ p in pocketPrism h0 (pockets k), frobSq3 (symPart3 (gradU p))) ≤
      ∫ p in D, frobSq3 (symPart3 (gradU p))
  uExtX_l2_pocket : ∀ k : Fin M,
    IntegrableOn (fun p => (uExtX p) ^ 2) (pocketPrism h0 (pockets k))
  uExtX_slice_int : ∀ (k : Fin M) (Z : ℝ), 0 < Z →
    IntegrableOn (fun z => uExtX (z, h0 + Z)) (pockets k).P_tilde
  uRunner_meas : AEStronglyMeasurable (fun z => (uRunner z).1) (volume.restrict (periodCell Lx Ly))
  noslip_runner :
    ∀ᵐ z ∂(volume.restrict (periodCell Lx Ly)), b0 z = 0 → uRunner z = (U, 0)
  b0_nonneg : ∀ᵐ z ∂(volume.restrict (periodCell Lx Ly)), 0 ≤ b0 z
  b0_integrable : IntegrableOn b0 (periodCell Lx Ly)
  runner_integrable :
    IntegrableOn (fun z => (((uRunner z).1 - U) ^ 2 + ((uRunner z).2) ^ 2) / b0 z)
      {z ∈ periodCell Lx Ly | 0 < b0 z}
  grad_slab_meas : ∀ i j,
    AEStronglyMeasurable (fun p => (gradU p) i j)
      (volume.restrict (clearanceSlab (periodCell Lx Ly) h0))
  grad_pocket_meas : ∀ k : Fin M, ∀ i j,
    AEStronglyMeasurable (fun p => (gradU p) i j)
      (volume.restrict (pocketPrism h0 (pockets k)))
  grad_slab_integrable :
    IntegrableOn (fun p => frobSq3 (symPart3 (gradU p))) (clearanceSlab (periodCell Lx Ly) h0)
  grad_pocket_integrable : ∀ k : Fin M,
    IntegrableOn (fun p => frobSq3 (symPart3 (gradU p))) (pocketPrism h0 (pockets k))
  piecewise_green :
    ∀ (g g' : Fin M → ℝ → ℝ),
      (∀ k, g k 0 = 1) →
      (∀ k ξ, 0 ≤ ξ → HasDerivAt (g k) (g' k ξ) ξ) →
      (∀ k, ContinuousOn (g k) (Set.Ici 0) ∧ ContinuousOn (g' k) (Set.Ici 0)) →
      ∀ Z : ℝ, 0 < Z →
        (∫ p in clearanceSlab (periodCell Lx Ly) h0,
          matInner3 (dev3 clearanceStress) (symPart3 (gradU p))) +
        ∑ k : Fin M,
          (∫ p in {p ∈ pocketPrism h0 (pockets k) | p.2 < h0 + Z},
            matInner3 (dev3 (pocketStress (pocketCentroid (pockets k))
              (g k (p.2 - h0)) (g' k (p.2 - h0)) p.1.1)) (symPart3 (gradU p))) =
        -(∫ z in periodCell Lx Ly, (uRunner z).1) +
        ∑ k : Fin M,
          (if ENNReal.ofReal Z < (pockets k).d then
            ∫ z in (pockets k).P_tilde, g k Z * uExtX (z, h0 + Z)
          else 0)
def transverseGrooveSet (a w Ly : ℝ) : Set E2 := Set.Ioo a (a + w) ×ˢ Set.Ioo 0 Ly
def circularDimpleSet (xc yc D_diam : ℝ) : Set E2 :=
  { z : E2 | (z.1 - xc) ^ 2 + (z.2 - yc) ^ 2 < (D_diam / 2) ^ 2 }
def newtonianEnergy2D (μ : Measure E2) : ℝ≥0∞ :=
  ∫⁻ x, (∫⁻ y, (ENNReal.ofReal (norm2 (x - y)))⁻¹ ∂μ) ∂μ
def cap3Inv (K : Set E2) : ℝ≥0∞ :=
  sInf { e : ℝ≥0∞ | ∃ ν : Measure E2, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧
    e = newtonianEnergy2D ν }
def cap3 (K : Set E2) : ℝ := ((cap3Inv K).toReal)⁻¹
def boussinesqK (Ω : Set E2) (E_star : ℝ) (p_ex : E2 → ℝ) (x : E2) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.pi * E_star)⁻¹) *
    ∫⁻ y in Ω, ENNReal.ofReal (p_ex y) * (ENNReal.ofReal (norm2 (x - y)))⁻¹
def elasticStrainEnergy (Ω : Set E2) (E_star : ℝ) (p_ex : E2 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 2) * ∫⁻ x in Ω, ENNReal.ofReal (p_ex x) * boussinesqK Ω E_star p_ex x
def closedDisk2D (x₀ : E2) (R : ℝ) : Set E2 := {x : E2 | norm2 (x - x₀) ≤ R}
def closedEllipse2D (a b : ℝ) : Set E2 := {z : E2 | (z.1 / a) ^ 2 + (z.2 / b) ^ 2 ≤ 1}
def completeEllipticK (e : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - e ^ 2 * (Real.sin θ) ^ 2))⁻¹
def HasDiskCap3 (x₀ : E2) (R : ℝ) : Prop :=
  0 < R → cap3Inv (closedDisk2D x₀ R) = ENNReal.ofReal (Real.pi / (2 * R))
def HasEllipseCap3 (a b : ℝ) : Prop :=
  0 < b → b ≤ a →
    cap3Inv (closedEllipse2D a b) =
      ENNReal.ofReal (completeEllipticK (Real.sqrt (1 - b ^ 2 / a ^ 2)) / a)
def planarDiam (Ω : Set E2) : ℝ :=
  sSup { d : ℝ | ∃ x ∈ Ω, ∃ y ∈ Ω, d = norm2 (x - y) }
def HasJung2D (Ω : Set E2) (R_circ : ℝ) : Prop :=
  (∃ x₀ : E2, closure Ω ⊆ closedDisk2D x₀ R_circ) ∧ R_circ ≤ planarDiam Ω / Real.sqrt 3
def squeezeDomain (Ω : Set E2) (h : E2 → ℝ) : Set E3 :=
  { p : E3 | p.1 ∈ Ω ∧ 0 < p.2 ∧ p.2 < h p.1 }
abbrev Mat2 := Fin 2 → Fin 2 → ℝ
def symPart2 (M : Mat2) : Mat2 := fun i j => (1 / 2) * (M i j + M j i)
def trace2 (M : Mat2) : ℝ := M 0 0 + M 1 1
def matInner2 (A B : Mat2) : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, A i j * B i j
def frobSq2 (M : Mat2) : ℝ := matInner2 M M
def polyP0 (ζ : ℝ) : ℝ := 6 * (1 - 2 * ζ)
def polyP1 (ζ : ℝ) : ℝ := 6 * ζ * (1 - ζ)
def polyP2 (ζ : ℝ) : ℝ := 6 * ζ * (2 - 3 * ζ)
def polyR1 (ζ : ℝ) : ℝ := 6 * ζ ^ 2 * (1 - ζ)
def polyR2 (ζ : ℝ) : ℝ := -6 * ζ ^ 2 * (2 - 3 * ζ)
def squeezeAlpha (h : E2 → ℝ) (Q : E2 → E2) (z : E2) : ℝ :=
  dot2 (Q z) (grad2 h z) / h z
def squeezeTrialVel (h : E2 → ℝ) (Q : E2 → E2) (V : ℝ) (p : E3) : E3 :=
  let ζ := p.2 / h p.1
  let v1 := (6 * (Q p.1).1 / h p.1) * ζ * (1 - ζ)
  let v2 := (6 * (Q p.1).2 / h p.1) * ζ * (1 - ζ)
  let vz := -V * (3 * ζ ^ 2 - 2 * ζ ^ 3) + 6 * squeezeAlpha h Q p.1 * ζ ^ 2 * (1 - ζ)
  ((v1, v2), vz)
def jac3 (v : E3 → E3) (p : E3) : Mat3 :=
  let comp : Fin 3 → E3 → ℝ := fun i q =>
    if i = 0 then (v q).1.1 else if i = 1 then (v q).1.2 else (v q).2
  let part : Fin 3 → (E3 → ℝ) → ℝ := fun j f =>
    if j = 0 then deriv (fun x => f ((x, p.1.2), p.2)) p.1.1
    else if j = 1 then deriv (fun y => f ((p.1.1, y), p.2)) p.1.2
    else deriv (fun z => f (p.1, z)) p.2
  fun i j => part j (comp i)
def squeezeMatA (h : E2 → ℝ) (Q : E2 → E2) (z : E2) : Mat2 :=
  let g1 := grad2 (fun w => (Q w).1) z
  let g2 := grad2 (fun w => (Q w).2) z
  fun i j => (h z)⁻¹ *
    (if i = 0 then (if j = 0 then g1.1 else g1.2)
     else (if j = 0 then g2.1 else g2.2))
def squeezeMatB (h : E2 → ℝ) (Q : E2 → E2) (z : E2) : Mat2 :=
  let gh := grad2 h z
  let qv := Q z
  fun i j => ((h z) ^ 2)⁻¹ * (if i = 0 then qv.1 else qv.2) *
    (if j = 0 then gh.1 else gh.2)
def squeezeVecQ (h : E2 → ℝ) (Q : E2 → E2) (z : E2) : E2 :=
  ((Q z).1 / (h z) ^ 2, (Q z).2 / (h z) ^ 2)
def squeezeVecW1 (h : E2 → ℝ) (Q : E2 → E2) (V : ℝ) (z : E2) : E2 :=
  let gh := grad2 h z
  let ga := grad2 (squeezeAlpha h Q) z
  ((V / h z) * gh.1 + ga.1, (V / h z) * gh.2 + ga.2)
def squeezeVecW2 (h : E2 → ℝ) (Q : E2 → E2) (z : E2) : E2 :=
  let gh := grad2 h z
  let a := squeezeAlpha h Q z
  ((a / h z) * gh.1, (a / h z) * gh.2)
def helmholtzSqueezeIntegrand (η V : ℝ) (h : E2 → ℝ) (Q : E2 → E2) (z : E2) : ℝ :=
  let A := squeezeMatA h Q z
  let B := squeezeMatB h Q z
  let As := symPart2 A
  let Bs := symPart2 B
  let qv := squeezeVecQ h Q z
  let w1 := squeezeVecW1 h Q V z
  let w2 := squeezeVecW2 h Q z
  12 * η * sqNorm2 (Q z) / (h z) ^ 3 +
    η * h z * (
      (6 / 5) * (2 * frobSq2 As + 2 * (trace2 A) ^ 2 - 2 * matInner2 As Bs -
        2 * trace2 A * trace2 B + 8 * frobSq2 Bs + 8 * (trace2 B) ^ 2) +
      (1 / 35) * (-42 * dot2 qv w1 - 294 * dot2 qv w2 + 12 * sqNorm2 w1 +
        12 * dot2 w1 w2 + 108 * sqNorm2 w2))
def HasHelmholtzSqueezeMin (Ω : Set E2) (h : E2 → ℝ) (η V F_sq : ℝ) : Prop :=
  ∀ v : E3 → E3,
    ContinuousOn v {p : E3 | p.1 ∈ Ω ∧ 0 ≤ p.2 ∧ p.2 ≤ h p.1} →
    ContDiffOn ℝ 1 v (squeezeDomain Ω h) →
    (∀ p ∈ squeezeDomain Ω h, trace3 (jac3 v p) = 0) →
    (∀ z ∈ Ω, v (z, 0) = ((0, 0), 0)) →
    (∀ z ∈ Ω, v (z, h z) = ((0, 0), -V)) →
    IntegrableOn (fun p => frobSq3 (symPart3 (jac3 v p))) (squeezeDomain Ω h) →
    F_sq * V ≤ 2 * η * ∫ p in squeezeDomain Ω h, frobSq3 (symPart3 (jac3 v p))
end LubricationLaws

namespace LubricationLaws.Paper
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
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
      (1 / 4) * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_inc z)) := by sorry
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
        (1 / 4) * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_inc z))) := by sorry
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
        6 * L.η0 * U * (∫ z in Ωpos, (h z - h_star z.2) * (gqPos z).1) := by sorry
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
    3 * L.η0 * U ^ 2 * sliceVariance Ω h ≤ (L.η0 * U ^ 2 * area2 Ω / hMin) * psiBound r := by sorry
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
          poiseuilleEnergy Ω η0 h gp_inc) := by sorry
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
      casselsRatio r < 3) := by sorry
theorem theorem_1_3_cassels_sharp_1D
    {η0 U hMin r : ℝ} (hη : 0 < η0) (hU : 0 < U) (hh : 0 < hMin) (hr : 1 < r) :
    let α := r ^ 2 / (r ^ 2 + 1)
    let h1 := twoLevelStepH 1 hMin r (1 - α)
    let m2 := (1 - α) * hMin⁻¹ ^ 2 + α * (r * hMin)⁻¹ ^ 2
    let m3 := (1 - α) * hMin⁻¹ ^ 3 + α * (r * hMin)⁻¹ ^ 3
    let hstar := m2 / m3
    let p' := fun x => 6 * η0 * U * (h1 x - hstar) / (h1 x) ^ 3
    poiseuilleEnergy1D 1 η0 h1 p' / couetteFull1D 1 η0 h1 U = casselsRatio r := by sorry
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
      |load2D Ω q| ≤ Real.sqrt (3 * L.η0 * weightedTorsion Ω ψ_h * poiseuilleEnergy Ω L.η0 h gp_inc)) := by sorry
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
      Real.sqrt ((L.η0 * U ^ 2 * area2 Ω / hMin) * psiBound r * (squeezeLoad Ω L.η0 V ψ_h / V)) := by sorry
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
      Real.sqrt ((squeezeLoad Ω η0 V ψ_h / V) * poiseuilleEnergy Ω η0 (fun z => h0 - s * z.1) gp_inc) := by sorry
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
        Real.sqrt (L.η0 * U * (area2 Ω) ^ ((3 : ℝ) / 2) / load2D Ω q)) := by sorry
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
          Real.sqrt (L.η0 * U * (area2 Ωpos) ^ ((3 : ℝ) / 2) / Wpos))) := by sorry
theorem theorem_3_1_weighted_squeeze
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {h : E2 → ℝ} {hMin r η0 V : ℝ}
    (hh : FilmBounds Ω h hMin r) (hη : 0 < η0) (hV : 0 < V)
    {ψ_h : E2 → ℝ} {gψ_h : E2 → E2}
    (hSQ : IsSqueezeTorsion Ω h ψ_h gψ_h)
    (hFR : HasFlemingRishel2D Ω) :
    weightedTorsion Ω ψ_h ≤ (area2 Ω / (4 * Real.pi)) * (∫ z in Ω, (h z)⁻¹ ^ 3) ∧
    squeezeLoad Ω η0 V ψ_h ≤ (3 * η0 * V * area2 Ω / Real.pi) * (∫ z in Ω, (h z)⁻¹ ^ 3) := by sorry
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
    ((2652 : ℝ) / 1000 ≤ 16 * Real.sqrt Real.pi / (9 * Real.sqrt (cubicChordC 2))) := by sorry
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
    ((1496 : ℝ) / 1000 ≤ 16 / (9 * Real.sqrt (cubicChordC 2))) := by sorry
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
        stribeckTwoLevel1D r ε) := by sorry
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
        (32 / r - 160 / r ^ 2)| ≤ C / r ^ 3) := by sorry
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
        150 * Real.pi ^ ((3 : ℝ) / 2) / r) := by sorry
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
        ((area2 cell)⁻¹ * ∫ z in cell, ((firstHitHeight D z).toReal + b0 z)) ≤ Φ3D) := by sorry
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
      η * U ^ 2 * Atot / Φ3D - h0 - b0Bar ≤ capFin ∧ capFin ≤ capInf) := by sorry
theorem theorem_4_2_groove_and_dimple_caps :
    (∀ {Lx Ly a w : ℝ} {d : ℝ≥0∞}, 0 < w → 0 < Ly → 0 < d →
      ∀ (P : PocketAperture Lx Ly), P.P_tilde = transverseGrooveSet a w Ly →
      pocketDecayDepth P = w / (4 * Real.sqrt 3)) ∧
    (∀ {Lx Ly xc yc D_diam : ℝ} {d : ℝ≥0∞}, 0 < D_diam → 0 < d →
      ∀ (P : PocketAperture Lx Ly), P.P_tilde = circularDimpleSet xc yc D_diam →
      pocketDecayDepth P = D_diam / 8) := by sorry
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
            ((1 - Real.exp (-α * (p0 - L.p_a))) * area2 ΩH))))) := by sorry
theorem theorem_5_1_barus_isoviscous_limit
    {η0 U Apos AH Δp : ℝ} (hη : 0 < η0) (hU : 0 ≤ U) (hAp : 0 < Apos) (hAH : 0 < AH) (hdp : 0 < Δp) :
    Tendsto (fun α : ℝ =>
      Real.sqrt ((1 / Real.sqrt (2 * Real.pi)) *
        (η0 * α * U * Apos ^ ((3 : ℝ) / 2) / ((1 - Real.exp (-α * Δp)) * AH))))
      (𝓝[>] 0)
      (𝓝 ((2 * Real.pi) ^ (-(1 : ℝ) / 4) * Real.sqrt (η0 * U * Apos ^ ((3 : ℝ) / 2) / (Δp * AH)))) := by sorry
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
        ENNReal.ofReal (W / (2 * E_star * R_circ))) := by sorry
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
      Δp * area2 ΩH ≤ ∫ z in Ω, p_ex z ∧ 0 < ∫ z in Ω, p_ex z) := by sorry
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
    F_sq * V ≤ ∫ z in Ω, helmholtzSqueezeIntegrand η V h Q z := by sorry
theorem theorem_5_3_flat_disk_squeeze
    {R h0 η V F_sq : ℝ} (hR : 0 < R) (hh0 : 0 < h0) (hη : 0 < η) (hV : 0 < V)
    (hHelm : HasHelmholtzSqueezeMin (openDisk2D R) (fun _ => h0) η V F_sq) :
    F_sq ≤ (3 * Real.pi * η * V * R ^ 4 / (2 * h0 ^ 3)) * (1 + (12 / 5) * (h0 ^ 2 / R ^ 2)) := by sorry
end LubricationLaws.Paper
