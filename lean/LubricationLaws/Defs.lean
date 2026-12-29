-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Core Definitions for Universal Variational Laws of Lubrication

All mathematical definitions, weak formulations, physical and reduced observables, and explicit
typed input predicates used by Theorems 1–5 live in this file. Every theorem is stated on
genuine Mathlib `MeasureTheory` and calculus objects with zero custom axioms; published external
results and explicit own-proof PDE/functional-analytic interfaces (`IsLinearReynolds`,
`IsSqueezeTorsion`, `HasPolyaSzegoPosPart`, `HasFlemingRishel2D`, `StokesPrimalInputs`,
`StokesDualGreenInputs` including extension regularity/integrability, and `HasHelmholtzSqueezeMin`
with `hInt` in Theorem 5(3a)) appear strictly as explicit typed `Prop` hypotheses. See
`WHAT_TO_READ.md` for the complete accounting of every hypothesis.
-/

@[expose] public section

noncomputable section

namespace LubricationLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-! ## 1. Planar Geometry, Elementary Norms, and Genuine Sobolev Space `H_0^1(Ω)` -/

/-- Two-dimensional planar coordinates `(x, y) ∈ ℝ × ℝ` with streamwise coordinate `x = z.1`
and transverse coordinate `y = z.2`, endowed with product Lebesgue measure `volume`. -/
abbrev E2 := ℝ × ℝ

/-- Three-dimensional Euclidean coordinates `((x, y), z) ∈ E2 × ℝ`. -/
abbrev E3 := E2 × ℝ

/-- Euclidean inner product on `E2`. -/
def dot2 (u v : E2) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Squared Euclidean norm on `E2`. -/
def sqNorm2 (v : E2) : ℝ := v.1 ^ 2 + v.2 ^ 2

/-- Euclidean norm on `E2`. -/
def norm2 (v : E2) : ℝ := Real.sqrt (sqNorm2 v)

/-- Horizontal slice `Ω_y = {x ∈ ℝ : (x, y) ∈ Ω}`. -/
def sliceY (Ω : Set E2) (y : ℝ) : Set ℝ := {x : ℝ | (x, y) ∈ Ω}

/-- Two-dimensional Lebesgue area `A = |Ω|`. -/
def area2 (Ω : Set E2) : ℝ := volume.real Ω

/-- Coordinate partial derivatives `(∂_x f, ∂_y f)` of a scalar function `f : E2 → ℝ`. -/
def grad2 (f : E2 → ℝ) (z : E2) : E2 :=
  (deriv (fun x => f (x, z.2)) z.1, deriv (fun y => f (z.1, y)) z.2)

/-- Smooth compactly supported test functions `C_c^∞(Ω)` on an open planar domain `Ω ⊂ ℝ²`.
Note: uses `ContDiff ℝ ∞` (smooth `C^∞`), never `ContDiff ℝ ⊤` (analytic). -/
def IsTestFun (Ω : Set E2) (ψ : E2 → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω

/-- Genuine Sobolev space `H_0^1(Ω)` defined canonically as the `H^1(Ω)`-closure of `C_c^∞(Ω)`.
`IsInH01 Ω u g` asserts that `u ∈ L²(Ω)`, `g ∈ L²(Ω; ℝ²)`, and there is a sequence
`ψ_n ∈ C_c^∞(Ω)` with `ψ_n → u` in `L²(Ω)` and `∇ψ_n → g` in `L²(Ω; ℝ²)`. -/
def IsInH01 (Ω : Set E2) (u : E2 → ℝ) (g : E2 → E2) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
  MemLp (fun z => (g z).1) 2 (volume.restrict Ω) ∧
  MemLp (fun z => (g z).2) 2 (volume.restrict Ω) ∧
  ∃ ψ : ℕ → E2 → ℝ,
    (∀ n, IsTestFun Ω (ψ n)) ∧
    Tendsto (fun n => ∫ z in Ω, (ψ n z - u z) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z in Ω, sqNorm2 (grad2 (ψ n) z - g z)) atTop (𝓝 0)

/-- Smooth compactly supported 1D test functions `C_c^∞(0, L)`. -/
def IsTestFun1D (L : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.Ioo 0 L

/-- Genuine 1D Sobolev space `H_0^1(0, L)` as the `H^1`-closure of `C_c^∞(0, L)`. -/
def IsInH01_1D (L : ℝ) (u u' : ℝ → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Set.Ioo 0 L)) ∧
  MemLp u' 2 (volume.restrict (Set.Ioo 0 L)) ∧
  ∃ ψ : ℕ → ℝ → ℝ,
    (∀ n, IsTestFun1D L (ψ n)) ∧
    Tendsto (fun n => ∫ x in Set.Ioo 0 L, (ψ n x - u x) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x in Set.Ioo 0 L, (deriv (ψ n) x - u' x) ^ 2) atTop (𝓝 0)

/-! ## 2. Standing Domain, Film Thickness, and Constitutive Laws (Section 2) -/

/-- Standing domain hypotheses: `Ω ⊂ ℝ²` is nonempty, bounded, and open (hence `0 < area2 Ω`). -/
structure PlanarPad (Ω : Set E2) : Prop where
  isOpen : IsOpen Ω
  isBounded : Bornology.IsBounded Ω
  nonempty : Ω.Nonempty

/-- Standing film-thickness bounds: `h ∈ L^∞(Ω)` with `0 < hMin ≤ h ≤ r * hMin` a.e. on `Ω`. -/
structure FilmBounds (Ω : Set E2) (h : E2 → ℝ) (hMin r : ℝ) : Prop where
  hMin_pos : 0 < hMin
  r_ge_one : 1 ≤ r
  aestronglyMeasurable : AEStronglyMeasurable h (volume.restrict Ω)
  ae_bounds : ∀ᵐ z ∂(volume.restrict Ω), hMin ≤ h z ∧ h z ≤ r * hMin

/-- Standing 1D film-thickness bounds on `(0, L)`. -/
structure FilmBounds1D (L : ℝ) (h : ℝ → ℝ) (hMin r : ℝ) : Prop where
  L_pos : 0 < L
  hMin_pos : 0 < hMin
  r_ge_one : 1 ≤ r
  aestronglyMeasurable : AEStronglyMeasurable h (volume.restrict (Set.Ioo 0 L))
  ae_bounds : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 L)), hMin ≤ h x ∧ h x ≤ r * hMin

/-- Constitutive law (Section 2, eq. (1)): barotropic density `ρ` and piezoviscous viscosity `η`
continuous on `[p_c, ∞)` with uniform strict positivity lower bounds `m_η > 0`, `m_ηρ > 0`. -/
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

/-- Kirchhoff reduced pressure `q(s) = ∫_{p_a}^s (η_0 / η(t)) dt` (eq. (2)). -/
def kirchhoffQ (L : ConstitutiveLaw) (s : ℝ) : ℝ :=
  ∫ t in L.p_a..s, L.η0 / L.η t

/-- Kirchhoff reduced gradient `∇q(p) = (η_0 / η(p)) ∇p`. -/
def kirchhoffGrad (L : ConstitutiveLaw) (p : E2 → ℝ) (gp : E2 → E2) (z : E2) : E2 :=
  ((L.η0 / L.η (p z)) * (gp z).1, (L.η0 / L.η (p z)) * (gp z).2)

/-- Enthalpy test potential `Φ(s) = ∫_{p_a}^s (η_0 / (η(t) ρ(t))) dt` (eq. (2)). -/
def enthalpyPhi (L : ConstitutiveLaw) (s : ℝ) : ℝ :=
  ∫ t in L.p_a..s, L.η0 / (L.η t * L.ρ t)

/-- Linear extension of `q` below `p_c` so `q_ext ∈ C^1(ℝ)` is globally Lipschitz with
`q_ext(p_a) = 0` and agrees with `kirchhoffQ L` on `[p_c, ∞)`. -/
def kirchhoffQExt (L : ConstitutiveLaw) (s : ℝ) : ℝ :=
  if L.p_c ≤ s then kirchhoffQ L s
  else kirchhoffQ L L.p_c + (L.η0 / L.η L.p_c) * (s - L.p_c)

/-- Linear extension of `Φ` below `p_c` so `Φ_ext ∈ C^1(ℝ)` is globally Lipschitz with
`Φ_ext(p_a) = 0` and agrees with `enthalpyPhi L` on `[p_c, ∞)`. -/
def enthalpyPhiExt (L : ConstitutiveLaw) (s : ℝ) : ℝ :=
  if L.p_c ≤ s then enthalpyPhi L s
  else enthalpyPhi L L.p_c + (L.η0 / (L.η L.p_c * L.ρ L.p_c)) * (s - L.p_c)

/-- Positive-pressure part `u_+(z) = max(u(z), 0)`. -/
def posPart (u : E2 → ℝ) (z : E2) : ℝ := max (u z) 0

/-- Barus exponential piezoviscous law `η(s) = η_0 exp(α (s - p_a))` for `α > 0`. -/
def IsBarusViscosity (L : ConstitutiveLaw) (α : ℝ) : Prop :=
  0 < α ∧ ∀ s, L.p_c ≤ s → L.η s = L.η0 * Real.exp (α * (s - L.p_a))

/-- Isoviscous constitutive law `η(s) = η_0` on `[p_c, ∞)`. -/
def IsIsoviscous (L : ConstitutiveLaw) : Prop :=
  ∀ s, L.p_c ≤ s → L.η s = L.η0

/-! ## 3. Weak Reynolds Formulations (EA), (VI), (LIN), (SQ) -/

/-- Mass-conserving Elrod–Adams (JFO) weak formulation (eq. (3)). -/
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

/-- Reynolds obstacle variational inequality (VI) (eq. (4)). -/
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

/-- Linear incompressible uncavitated Reynolds weak equation (eq. (5)).
Weak solutions `(p_inc, gp_inc)` are taken as given hypotheses (Lax–Milgram existence,
Section 2 of the paper, is not formalized in Lean). -/
structure IsLinearReynolds (Ω : Set E2) (η0 : ℝ) (h : E2 → ℝ) (U : ℝ)
    (p_inc : E2 → ℝ) (gp_inc : E2 → E2) : Prop where
  η0_pos : 0 < η0
  U_nonneg : 0 ≤ U
  h01 : IsInH01 Ω p_inc gp_inc
  weak_eq : ∀ (φ : E2 → ℝ) (gφ : E2 → E2), IsInH01 Ω φ gφ →
    ∫ z in Ω, (h z) ^ 3 * dot2 (gp_inc z) (gφ z) =
      6 * η0 * U * ∫ z in Ω, h z * (gφ z).1

/-- Weighted squeeze-film torsion problem (eq. (6)).
Weak solutions `(ψ_h, gψ_h)` are taken as given hypotheses (Lax–Milgram existence,
Section 2 of the paper, is not formalized in Lean). -/
structure IsSqueezeTorsion (Ω : Set E2) (h : E2 → ℝ)
    (ψ_h : E2 → ℝ) (gψ_h : E2 → E2) : Prop where
  h01 : IsInH01 Ω ψ_h gψ_h
  weak_eq : ∀ (φ : E2 → ℝ) (gφ : E2 → E2), IsInH01 Ω φ gφ →
    ∫ z in Ω, (h z) ^ 3 * dot2 (gψ_h z) (gφ z) = ∫ z in Ω, φ z

/-- 1D mass-conserving Elrod–Adams weak formulation on `(0, L)`. -/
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

/-- 1D Reynolds obstacle variational inequality on `(0, L)`. -/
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

/-! ## 4. Reduced and Physical Observables and Universal Constants -/

/-- Reduced Poiseuille energy `D_P(q) = (1 / (12 η_0)) ∫_Ω h³ |∇q|² dA`. -/
def poiseuilleEnergy (Ω : Set E2) (η0 : ℝ) (h : E2 → ℝ) (gq : E2 → E2) : ℝ :=
  (1 / (12 * η0)) * ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gq z)

/-- Full-film Couette dissipation `D_C^{full} = η_0 U² ∫_Ω h⁻¹ dA`. -/
def couetteFull (Ω : Set E2) (η0 : ℝ) (h : E2 → ℝ) (U : ℝ) : ℝ :=
  η0 * U ^ 2 * ∫ z in Ω, (h z)⁻¹

/-- Cavitated Couette dissipation `D_C^{cav} = η_0 U² ∫_Ω θ h⁻¹ dA`. -/
def couetteCav (Ω : Set E2) (η0 : ℝ) (h : E2 → ℝ) (U : ℝ) (θ : E2 → ℝ) : ℝ :=
  η0 * U ^ 2 * ∫ z in Ω, θ z * (h z)⁻¹

/-- Reduced-pressure load `W_q = ∫_Ω q dA`. -/
def load2D (Ω : Set E2) (q : E2 → ℝ) : ℝ := ∫ z in Ω, q z

/-- Weighted torsional rigidity `T_h(Ω) = ∫_Ω ψ_h dA`. -/
def weightedTorsion (Ω : Set E2) (ψ_h : E2 → ℝ) : ℝ := ∫ z in Ω, ψ_h z

/-- Thin-film squeeze load `W_sq = 12 η_0 V T_h(Ω)`. -/
def squeezeLoad (Ω : Set E2) (η0 V : ℝ) (ψ_h : E2 → ℝ) : ℝ :=
  12 * η0 * V * weightedTorsion Ω ψ_h

/-- Classical Saint-Venant torsional rigidity
`T(Ω) = sup_{φ ∈ H_0^1(Ω), ‖∇φ‖_2 > 0} (∫_Ω φ)² / ∫_Ω |∇φ|²`. -/
def torsionalRigidity (Ω : Set E2) : ℝ :=
  sSup { t : ℝ | ∃ φ gφ, IsInH01 Ω φ gφ ∧
    0 < (∫ z in Ω, sqNorm2 (gφ z)) ∧
    t = (∫ z in Ω, φ z) ^ 2 / (∫ z in Ω, sqNorm2 (gφ z)) }

/-- Slice harmonic-cubic mean `h_*^{opt}(y) = (∫_{Ω_y} h⁻² dx) / (∫_{Ω_y} h⁻³ dx)` (eq. (7)). -/
def sliceOptH (Ω : Set E2) (h : E2 → ℝ) (y : ℝ) : ℝ :=
  (∫ x in sliceY Ω y, (h (x, y))⁻¹ ^ 2) / (∫ x in sliceY Ω y, (h (x, y))⁻¹ ^ 3)

/-- Slice harmonic-cubic variance `V(h)` (eq. (7)). -/
def sliceVariance (Ω : Set E2) (h : E2 → ℝ) : ℝ :=
  (∫ z in Ω, (h z)⁻¹) -
    ∫ y, (if 0 < volume.real (sliceY Ω y) then
      (∫ x in sliceY Ω y, (h (x, y))⁻¹ ^ 2) ^ 2 / (∫ x in sliceY Ω y, (h (x, y))⁻¹ ^ 3)
    else 0)

/-- Sharp Poiseuille ceiling function `Ψ(r)` (Theorem 1(2), eq. (11)). -/
def psiBound (r : ℝ) : ℝ :=
  if r ≤ 4 then 3 * ((r - 1) / (r ^ ((3 : ℝ) / 2) + 1)) ^ 2 else 1 / 3

/-- Sharp Cassels dissipation ratio factor `3 ((r - 1)/(r + 1))²` (Theorem 1(3), eq. (12)). -/
def casselsRatio (r : ℝ) : ℝ := 3 * ((r - 1) / (r + 1)) ^ 2

/-- Sharp cubic chord-moment factor `C(r) = 4 (r² + r + 1)³ / (27 r² (r + 1)²)` (Theorem 3(2)). -/
def cubicChordC (r : ℝ) : ℝ :=
  4 * (r ^ 2 + r + 1) ^ 3 / (27 * r ^ 2 * (r + 1) ^ 2)

/-- Effective Cassels parameter `β_eff(r, θ_min) = (3 / θ_min) ((r - 1)/(r + 1))²`. -/
def betaEff (r θ_min : ℝ) : ℝ := (3 / θ_min) * ((r - 1) / (r + 1)) ^ 2

/-- Universal 2D Stribeck coefficient `κ(r, θ_min)` (Theorem 3(2), eq. (18)). -/
def kappaStribeck (r θ_min : ℝ) : ℝ :=
  if betaEff r θ_min < 1 / 3 then
    (Real.sqrt 3 / Real.sqrt Real.pi) *
      (Real.sqrt (cubicChordC r) * Real.sqrt (betaEff r θ_min) / (1 + betaEff r θ_min) ^ 2)
  else
    (9 / (16 * Real.sqrt Real.pi)) * Real.sqrt (cubicChordC r)

/-- Runner sliding friction force `F = ∫_Ω (θ η_0 U / h + (h / 2) ∂_x p) dA` (Theorem 3). -/
def runnerFriction2D (Ω : Set E2) (η0 : ℝ) (h : E2 → ℝ) (U : ℝ)
    (θ : E2 → ℝ) (gp : E2 → E2) : ℝ :=
  ∫ z in Ω, (θ z * (η0 * U / h z) + (h z / 2) * (gp z).1)

/-- 1D Poiseuille energy `D_P' = (1 / (12 η_0)) ∫_0^L h³ (p')² dx`. -/
def poiseuilleEnergy1D (Len η0 : ℝ) (h p' : ℝ → ℝ) : ℝ :=
  (1 / (12 * η0)) * ∫ x in Set.Ioo 0 Len, (h x) ^ 3 * (p' x) ^ 2

/-- 1D full-film Couette dissipation `D_C'^{full} = η_0 U² ∫_0^L h⁻¹ dx`. -/
def couetteFull1D (Len η0 : ℝ) (h : ℝ → ℝ) (U : ℝ) : ℝ :=
  η0 * U ^ 2 * ∫ x in Set.Ioo 0 Len, (h x)⁻¹

/-- 1D load per unit width `W' = ∫_0^L (p - p_a) dx`. -/
def load1D (Len : ℝ) (q : ℝ → ℝ) : ℝ := ∫ x in Set.Ioo 0 Len, q x

/-- 1D runner friction per unit width `F' = ∫_0^L (θ η_0 U / h + (h / 2) p') dx`. -/
def runnerFriction1D (Len η0 : ℝ) (h : ℝ → ℝ) (U : ℝ) (θ p' : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioo 0 Len, (θ x * (η0 * U / h x) + (h x / 2) * p' x)

/-- Two-level 1D step slider profile on `(0, L)` with pocket height `r hMin` on `(0, (1 - ε) L)`
and land height `hMin` on `((1 - ε) L, L)`. -/
def twoLevelStepH (L hMin r ε : ℝ) (x : ℝ) : ℝ :=
  if x < (1 - ε) * L then r * hMin else hMin

/-- Closed-form dimensionless Stribeck ratio `(F')² / (η_0 U W')` for the 1D incompressible
uncavitated two-level step slider with clearance ratio `r > 1` and land fraction `ε ∈ (0, 1)`. -/
def stribeckTwoLevel1D (r ε : ℝ) : ℝ :=
  let m1 := ε + (1 - ε) * r⁻¹
  let m2 := ε + (1 - ε) * r⁻¹ ^ 2
  let m3 := ε + (1 - ε) * r⁻¹ ^ 3
  let W := 3 * ε * (1 - ε) * (r - 1) / (ε * r ^ 3 + (1 - ε))
  let F := 4 * m1 - 3 * m2 ^ 2 / m3
  F ^ 2 / W

/-- Three-level 1D deep-pocket slider profile on `(0, L)` (`r > 5`):
inlet land `2 hMin` on `(0, (4/r) L)`, pocket `r hMin` on `((4/r) L, (1 - 1/r) L)`,
outlet land `hMin` on `((1 - 1/r) L, L)`. -/
def threeLevelPocketH (L hMin r : ℝ) (x : ℝ) : ℝ :=
  if x < (4 / r) * L then 2 * hMin
  else if x < (1 - 1 / r) * L then r * hMin
  else hMin

/-- Exact flux parameter `h_* = m_2 / m_3` for the 1D three-level deep-pocket slider (`r > 5`). -/
def threeLevelHStar (hMin r : ℝ) : ℝ :=
  let m2 := 2 / r + 1 / r ^ 2 - 5 / r ^ 3
  let m3 := 3 / (2 * r) + 1 / r ^ 3 - 5 / r ^ 4
  hMin * (m2 / m3)

/-- Exact closed-form gauge pressure `p(x) - p_a` for the 1D three-level slider on `(0, L)`. -/
def threeLevelPressureGauge (L η0 U hMin r : ℝ) (x : ℝ) : ℝ :=
  let h := threeLevelPocketH L hMin r
  let hstar := threeLevelHStar hMin r
  ∫ t in (0 : ℝ)..x, 6 * η0 * U * (h t - hstar) / (h t) ^ 3

/-- Open circular disk `B_R(0) = {(x, y) ∈ ℝ² : x² + y² < R²}`. -/
def openDisk2D (R : ℝ) : Set E2 := {z : E2 | sqNorm2 z < R ^ 2}

/-- Shrouded deep-pocket texture on `B_R(0)` (Theorem 3(3)(c), eq. (22)):
`r hMin` on the inner disk `s < (1 - 1/r) R`, `2 hMin` on the left annulus `x < 0`,
and `hMin` on the right annulus `x ≥ 0`. -/
def shroudedDiskH (R hMin r : ℝ) (z : E2) : ℝ :=
  let a := (1 - 1 / r) * R
  if sqNorm2 z < a ^ 2 then r * hMin
  else if z.1 < 0 then 2 * hMin
  else hMin

/-! ## 5. Explicit Input Predicates (Sobolev, Isoperimetric, Rearrangement) -/

/-- **Marcus & Mizel 1972 (Thm. 1); Gilbarg & Trudinger 2001 (Lemma 7.5):**
Globally Lipschitz `C^1` composition chain rule on `H_0^1(Ω)`. -/
def HasSobolevChainRule (Ω : Set E2) : Prop :=
  ∀ (u : E2 → ℝ) (g : E2 → E2) (F : ℝ → ℝ) (K : NNReal),
    IsInH01 Ω u g →
    ContDiff ℝ 1 F →
    LipschitzWith K F →
    F 0 = 0 →
    IsInH01 Ω (fun z => F (u z))
      (fun z => (deriv F (u z) * (g z).1, deriv F (u z) * (g z).2))

/-- **Kinderlehrer & Stampacchia 1980 (Ch. II, Lemma A.4, p. 53):**
Weak gradient vanishes a.e. on every level set `{u = c}`. -/
def HasStampacchiaLevelSet (Ω : Set E2) : Prop :=
  ∀ (u : E2 → ℝ) (g : E2 → E2) (c : ℝ),
    IsInH01 Ω u g →
    ∀ᵐ z ∂(volume.restrict Ω), u z = c → g z = (0, 0)

/-- **Kinderlehrer & Stampacchia 1980 (Ch. II, Cor. A.5, p. 54);
Gilbarg & Trudinger 2001 (Lemma 7.7):** Positive-part truncation preserves `H_0^1(Ω)` with
`∇(u_+) = 1_{u > 0} ∇u` a.e. -/
def HasStampacchiaPosPart (Ω : Set E2) : Prop :=
  ∀ (u : E2 → ℝ) (g : E2 → E2),
    IsInH01 Ω u g →
    IsInH01 Ω (posPart u) (fun z => if 0 < u z then g z else (0, 0))

/-- **Kinderlehrer & Stampacchia 1980 (Ch. II, Cor. A.5, p. 54);
Gilbarg & Trudinger 2001 (Lemma 7.6):** Shifted positive-part truncation `G_k(u) = max(u - k, 0)`
for any `k ≥ 0` preserves `H_0^1(Ω)` with `∇(max(u - k, 0)) = 1_{u > k} ∇u` a.e. -/
def HasStampacchiaTrunc (Ω : Set E2) : Prop :=
  ∀ (u : E2 → ℝ) (g : E2 → E2) (k : ℝ),
    IsInH01 Ω u g →
    0 ≤ k →
    IsInH01 Ω (fun z => max (u z - k) 0) (fun z => if k < u z then g z else (0, 0))

/-- 1D analogs of Marcus–Mizel and Stampacchia on `(0, L)` for Theorem 3(3)(a). -/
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

/-- **Pólya 1948 (p. 268); Pólya & Szegő 1951 (§1.13):**
Saint-Venant torsional rigidity isoperimetric inequality `T(Ω) ≤ A² / (8π)` in variational form. -/
def HasPolyaSaintVenant (Ω : Set E2) : Prop :=
  ∀ (φ : E2 → ℝ) (gφ : E2 → E2), IsInH01 Ω φ gφ →
    (∫ z in Ω, φ z) ^ 2 ≤ ((area2 Ω) ^ 2 / (8 * Real.pi)) * (∫ z in Ω, sqNorm2 (gφ z))

/-- **Step 2.4 rearrangement–torsion consequence (Pólya & Szegő 1951, §5.2–5.4; Lieb & Loss 2001,
Lemma 7.17):** Combined consequence of the Pólya–Szegő symmetric decreasing rearrangement
inequality on `Ω_+ = {u > 0}` and the torsional rigidity of the equimeasurable disk
`T(B_{R_+}) = A_+² / (8π)`. This combined inequality is taken as an explicit hypothesis. -/
def HasPolyaSzegoPosPart (Ω : Set E2) : Prop :=
  ∀ (u : E2 → ℝ) (gu : E2 → E2), IsInH01 Ω u gu →
    (∀ᵐ z ∂(volume.restrict Ω), 0 ≤ u z) →
    let Ωpos := {z ∈ Ω | 0 < u z}
    0 < area2 Ωpos →
    (∫ z in Ωpos, u z) ^ 2 ≤
      ((area2 Ωpos) ^ 2 / (8 * Real.pi)) * (∫ z in Ωpos, sqNorm2 (gu z))

/-- **Fleming & Rishel 1960; Maz'ya 2011 (Thm. 2.2.2); Evans & Gariepy 2015 (Thm. 5.10):**
Sharp 2D Sobolev–isoperimetric inequality `‖φ‖_{L²(Ω)}² ≤ (1/(4π)) ‖∇φ‖_{L¹(Ω)}²`, assumed
already transferred to `H_0^1(Ω)` via the Step 3.1 zero-extension argument. -/
def HasFlemingRishel2D (Ω : Set E2) : Prop :=
  ∀ (φ : E2 → ℝ) (gφ : E2 → E2), IsInH01 Ω φ gφ →
    ∫ z in Ω, (φ z) ^ 2 ≤ (1 / (4 * Real.pi)) * (∫ z in Ω, norm2 (gφ z)) ^ 2

/-! ## 6. 3D Periodic Stokes Cavity Objects and External Inputs (Theorem 4, §5) -/

/-- Real `3 × 3` matrix represented as `Fin 3 → Fin 3 → ℝ`. -/
abbrev Mat3 := Fin 3 → Fin 3 → ℝ

/-- Symmetric part `D = (1/2) (M + Mᵀ)`. -/
def symPart3 (M : Mat3) : Mat3 := fun i j => (1 / 2) * (M i j + M j i)

/-- Trace of a `3 × 3` matrix. -/
def trace3 (M : Mat3) : ℝ := M 0 0 + M 1 1 + M 2 2

/-- Deviatoric (trace-free) part `dev(M) = M - (1/3) (tr M) I`. -/
def dev3 (M : Mat3) : Mat3 :=
  fun i j => M i j - if i = j then trace3 M / 3 else 0

/-- Frobenius inner product `A : B = ∑_{i,j} A_{ij} B_{ij}`. -/
def matInner3 (A B : Mat3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

/-- Squared Frobenius norm `|M|² = M : M`. -/
def frobSq3 (M : Mat3) : ℝ := matInner3 M M

/-- Period cell `[0, L_x) × [0, L_y)` of area `A_tot = L_x L_y`. -/
def periodCell (Lx Ly : ℝ) : Set E2 := Set.Ico 0 Lx ×ˢ Set.Ico 0 Ly

/-- First-hit height `z_+(x, y) = inf {z > 0 : ((x, y), z) ∉ D}` in `ℝ≥0∞` (value `⊤` if the
entire vertical ray lies inside `D`). -/
def firstHitHeight (D : Set E3) (z : E2) : ℝ≥0∞ :=
  sInf { t : ℝ≥0∞ | ∃ s : ℝ, 0 < s ∧ ENNReal.ofReal s = t ∧ (z, s) ∉ D }

/-- Total 3D viscous plus flat-runner Navier-slip dissipation functional `E_D(u)` (Theorem 4). -/
def stokesEnergy3D (D : Set E3) (cell : Set E2) (η U : ℝ)
    (b0 : E2 → ℝ) (gradU : E3 → Mat3) (uRunner : E2 → E2) : ℝ :=
  2 * η * (∫ p in D, frobSq3 (symPart3 (gradU p))) +
    η * (∫ z in {z ∈ cell | 0 < b0 z},
      (((uRunner z).1 - U) ^ 2 + ((uRunner z).2) ^ 2) / b0 z)

/-- A single connected non-winding pocket aperture `P_k` given via its bounded open Lipschitz lift
`P_tilde ⊂ ℝ_x × [0, L_y)` of positive area `A_{P_k}` and depth `d_k ∈ (0, ∞]`. -/
structure PocketAperture (Lx Ly : ℝ) where
  P_tilde : Set E2
  d : ℝ≥0∞
  isOpen : IsOpen P_tilde
  isBounded : Bornology.IsBounded P_tilde
  area_pos : 0 < area2 P_tilde
  d_pos : 0 < d

/-- Streamwise centroid `x_{c,k} = A_{P_k}⁻¹ ∫_{P̃_k} x dA`. -/
def pocketCentroid {Lx Ly : ℝ} (P : PocketAperture Lx Ly) : ℝ :=
  (area2 P.P_tilde)⁻¹ * ∫ z in P.P_tilde, z.1

/-- Streamwise second central moment `I_{x,k} = ∫_{P̃_k} (x - x_{c,k})² dA`. -/
def pocketMomentIx {Lx Ly : ℝ} (P : PocketAperture Lx Ly) : ℝ :=
  ∫ z in P.P_tilde, (z.1 - pocketCentroid P) ^ 2

/-- Characteristic eddy decay depth `ℓ_k = (1/2) √(I_{x,k} / A_{P_k})`. -/
def pocketDecayDepth {Lx Ly : ℝ} (P : PocketAperture Lx Ly) : ℝ :=
  (1 / 2) * Real.sqrt (pocketMomentIx P / area2 P.P_tilde)

/-- Finite- or infinite-depth hyperbolic-tangent factor `tanh(d / ℓ)` with `tanh(∞) = 1`. -/
def depthTanh (d : ℝ≥0∞) (ℓ : ℝ) : ℝ :=
  if d = ⊤ then 1 else Real.tanh (d.toReal / ℓ)

/-- Area fraction `φ_k = A_{P_k} / (L_x L_y)`. -/
def pocketAreaFrac {Lx Ly : ℝ} (P : PocketAperture Lx Ly) : ℝ :=
  area2 P.P_tilde / (Lx * Ly)

/-- Enclosure domain `D̂ = (cell × (0, h0)) ∪ ⋃_k (P̃_k × (0, h0 + d_k))` (represented on lifts). -/
def clearanceSlab (cell : Set E2) (h0 : ℝ) : Set E3 :=
  { p : E3 | p.1 ∈ cell ∧ 0 < p.2 ∧ p.2 < h0 }

/-- Pocket prism `D_k = P̃_k × (h0, h0 + d_k)` for finite or infinite depth `d_k`. -/
def pocketPrism {Lx Ly : ℝ} (h0 : ℝ) (P : PocketAperture Lx Ly) : Set E3 :=
  { p : E3 | p.1 ∈ P.P_tilde ∧ h0 < p.2 ∧ ENNReal.ofReal (p.2 - h0) < P.d }

/-- Piecewise trial stress `σ` on the clearance slab (`σ_{xz} = σ_{zx} = 1`) and inside each
pocket prism `D_k` generated by a profile `g_k : ℝ → ℝ` with `g_k(0) = 1` (Step 4.4). -/
def clearanceStress : Mat3 :=
  fun i j => if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0

/-- Trial stress tensor inside pocket `k` with profile `g_k(ξ)` and derivative `g_k'(ξ)` at
`ξ = z - h0` (Step 4.4): `σ_{xz} = σ_{zx} = g_k`, `σ_{xx} = -(x - x_c) g_k'`,
`σ_{yy} = (1/2) σ_{xx}`, all other entries `0`. -/
def pocketStress (xc : ℝ) (gVal gDeriv : ℝ) (x : ℝ) : Mat3 :=
  let sxx := -(x - xc) * gDeriv
  fun i j =>
    if i = 0 ∧ j = 0 then sxx
    else if i = 1 ∧ j = 1 then (1 / 2) * sxx
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then gVal
    else 0

/-- **Primal 3D Stokes interface (Steps 4.1 and 4.2 trace formula of the paper):**
Takes as explicit hypotheses the paper's reflection–zero-extension Plancherel identity
`2 ∫_D |D(u)|² dV = ∫_D |∇u|² dV` (Step 4.1) and the ACL vertical-ray trace formula
`u_x(x,y,0) = -∫_0^{z_+} ∂_z u_x(x,y,s) ds` along a.e. finite first-hit ray (Step 4.2),
together with measurability/integrability and no-slip conditions. Theorem 4(1) proves the
first-hit height floor and Jensen bound from `StokesPrimalInputs` onward. -/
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

/-- **Complementary `H(div)` 3D Stokes interface (Steps 4.3–4.5 of the paper; Keller–Rubenfeld–
Molyneux 1967; Temam 2001):** Takes as explicit hypotheses the zero-extension regularity and
integrability fields (`uExtX_l2_pocket`, `uExtX_slice_int`, `grad_slab_integrable`,
`grad_pocket_integrable`, Step 4.3/4.5), the zero-extension energy inequality `energy_zero_ext`
(Step 4.3), and the summed piecewise Green boundary-flux identity `piecewise_green` for the
paper's trial stress on the clearance slab and truncated pocket prisms (Steps 4.4–4.5). Theorem
4(2a) proves the variational lower bound and energy estimate for the chosen cosh/exponential
profiles from these hypotheses onward. -/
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

/-- Transverse groove aperture `(a, a + w) × (0, L_y)` of width `w > 0`. -/
def transverseGrooveSet (a w Ly : ℝ) : Set E2 := Set.Ioo a (a + w) ×ˢ Set.Ioo 0 Ly

/-- Circular dimple aperture `B_{D/2}(x_c, y_c)` of diameter `D > 0`. -/
def circularDimpleSet (xc yc D_diam : ℝ) : Set E2 :=
  { z : E2 | (z.1 - xc) ^ 2 + (z.2 - yc) ^ 2 < (D_diam / 2) ^ 2 }

/-! ## 7. Newtonian Capacity, Boussinesq Deflection, and 3D Stokes Squeeze (Theorem 5, §§5–6) -/

/-- 3D Newtonian mutual energy `I(μ) = ∬ |x - y|⁻¹ dμ(x) dμ(y)` of a planar measure `μ`
(identifying `E2` with `E2 × {0} ⊂ ℝ³`, where `|x - y| = norm2 (x - y)`). -/
def newtonianEnergy2D (μ : Measure E2) : ℝ≥0∞ :=
  ∫⁻ x, (∫⁻ y, (ENNReal.ofReal (norm2 (x - y)))⁻¹ ∂μ) ∂μ

/-- Reciprocal 3D Newtonian capacity `Cap_3(K × {0})⁻¹ = inf_{ν ∈ P(K)} I(ν)` (Landkof 1972). -/
def cap3Inv (K : Set E2) : ℝ≥0∞ :=
  sInf { e : ℝ≥0∞ | ∃ ν : Measure E2, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧
    e = newtonianEnergy2D ν }

/-- 3D Newtonian capacity `Cap_3(K × {0})` as a real number `(cap3Inv K).toReal⁻¹`. -/
def cap3 (K : Set E2) : ℝ := ((cap3Inv K).toReal)⁻¹

/-- Boussinesq elastic half-space deflection operator
`(K p_ex)(x) = (1 / (π E*)) ∫_Ω p_ex(y) / |x - y| dA(y)` (in `ℝ≥0∞`, extended-real sense). -/
def boussinesqK (Ω : Set E2) (E_star : ℝ) (p_ex : E2 → ℝ) (x : E2) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.pi * E_star)⁻¹) *
    ∫⁻ y in Ω, ENNReal.ofReal (p_ex y) * (ENNReal.ofReal (norm2 (x - y)))⁻¹

/-- Boussinesq elastic strain energy `E_el = (1/2) ∫_Ω p_ex(x) (K p_ex)(x) dA(x)` in `ℝ≥0∞`. -/
def elasticStrainEnergy (Ω : Set E2) (E_star : ℝ) (p_ex : E2 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 2) * ∫⁻ x in Ω, ENNReal.ofReal (p_ex x) * boussinesqK Ω E_star p_ex x

/-- Closed Euclidean disk `{x ∈ E2 : norm2 (x - x₀) ≤ R}`. -/
def closedDisk2D (x₀ : E2) (R : ℝ) : Set E2 := {x : E2 | norm2 (x - x₀) ≤ R}

/-- Closed ellipse `{(x, y) : (x/a)² + (y/b)² ≤ 1}` with semi-axes `a ≥ b > 0`. -/
def closedEllipse2D (a b : ℝ) : Set E2 := {z : E2 | (z.1 / a) ^ 2 + (z.2 / b) ^ 2 ≤ 1}

/-- Complete elliptic integral of the first kind `K(e) = ∫_0^{π/2} (1 - e² sin² θ)^{-1/2} dθ`. -/
def completeEllipticK (e : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - e ^ 2 * (Real.sin θ) ^ 2))⁻¹

/-- **Landkof 1972 (Ch. II); Sneddon 1965; Johnson 1985:**
Equilibrium Newtonian capacity of the closed circular disk `Cap_3(B_R × {0}) = 2 R / π`. -/
def HasDiskCap3 (x₀ : E2) (R : ℝ) : Prop :=
  0 < R → cap3Inv (closedDisk2D x₀ R) = ENNReal.ofReal (Real.pi / (2 * R))

/-- **Landkof 1972; Johnson 1985:**
Equilibrium Newtonian capacity of an elliptical disk `Cap_3 = a / K(e)`. -/
def HasEllipseCap3 (a b : ℝ) : Prop :=
  0 < b → b ≤ a →
    cap3Inv (closedEllipse2D a b) =
      ENNReal.ofReal (completeEllipticK (Real.sqrt (1 - b ^ 2 / a ^ 2)) / a)

/-- Euclidean diameter of a planar set `Ω ⊂ E2` using `norm2`. -/
def planarDiam (Ω : Set E2) : ℝ :=
  sSup { d : ℝ | ∃ x ∈ Ω, ∃ y ∈ Ω, d = norm2 (x - y) }

/-- **Jung 1901:** Every bounded nonempty planar set `Ω ⊂ ℝ²` is contained
in a closed disk of radius `R_circ ≤ diam(Ω) / √3`. -/
def HasJung2D (Ω : Set E2) (R_circ : ℝ) : Prop :=
  (∃ x₀ : E2, closure Ω ⊆ closedDisk2D x₀ R_circ) ∧ R_circ ≤ planarDiam Ω / Real.sqrt 3

/-- 3D squeeze fluid domain `D_h = {(x, y, z) : (x, y) ∈ Ω, 0 < z < h(x, y)}`. -/
def squeezeDomain (Ω : Set E2) (h : E2 → ℝ) : Set E3 :=
  { p : E3 | p.1 ∈ Ω ∧ 0 < p.2 ∧ p.2 < h p.1 }

/-- `2 × 2` real matrix represented as `Fin 2 → Fin 2 → ℝ`. -/
abbrev Mat2 := Fin 2 → Fin 2 → ℝ

def symPart2 (M : Mat2) : Mat2 := fun i j => (1 / 2) * (M i j + M j i)
def trace2 (M : Mat2) : ℝ := M 0 0 + M 1 1
def matInner2 (A B : Mat2) : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, A i j * B i j
def frobSq2 (M : Mat2) : ℝ := matInner2 M M

/-- Basis polynomials in `ζ = z / h ∈ [0, 1]` for the cubic 3D Stokes squeeze trial field
(Theorem 5(3), Step 5.3). -/
def polyP0 (ζ : ℝ) : ℝ := 6 * (1 - 2 * ζ)
def polyP1 (ζ : ℝ) : ℝ := 6 * ζ * (1 - ζ)
def polyP2 (ζ : ℝ) : ℝ := 6 * ζ * (2 - 3 * ζ)
def polyR1 (ζ : ℝ) : ℝ := 6 * ζ ^ 2 * (1 - ζ)
def polyR2 (ζ : ℝ) : ℝ := -6 * ζ ^ 2 * (2 - 3 * ζ)

/-- Auxiliary scalar `α_sq(x, y) = (Q · ∇_⊥ h) / h` (Theorem 5(3)). -/
def squeezeAlpha (h : E2 → ℝ) (Q : E2 → E2) (z : E2) : ℝ :=
  dot2 (Q z) (grad2 h z) / h z

/-- Divergence-free cubic 3D Stokes squeeze trial velocity field `v(x, y, z)` (Step 5.3). -/
def squeezeTrialVel (h : E2 → ℝ) (Q : E2 → E2) (V : ℝ) (p : E3) : E3 :=
  let ζ := p.2 / h p.1
  let v1 := (6 * (Q p.1).1 / h p.1) * ζ * (1 - ζ)
  let v2 := (6 * (Q p.1).2 / h p.1) * ζ * (1 - ζ)
  let vz := -V * (3 * ζ ^ 2 - 2 * ζ ^ 3) + 6 * squeezeAlpha h Q p.1 * ζ ^ 2 * (1 - ζ)
  ((v1, v2), vz)

/-- Pointwise coordinate Jacobian `∇v(p)` of a smooth 3D velocity field `v : E3 → E3`. -/
def jac3 (v : E3 → E3) (p : E3) : Mat3 :=
  let comp : Fin 3 → E3 → ℝ := fun i q =>
    if i = 0 then (v q).1.1 else if i = 1 then (v q).1.2 else (v q).2
  let part : Fin 3 → (E3 → ℝ) → ℝ := fun j f =>
    if j = 0 then deriv (fun x => f ((x, p.1.2), p.2)) p.1.1
    else if j = 1 then deriv (fun y => f ((p.1.1, y), p.2)) p.1.2
    else deriv (fun z => f (p.1, z)) p.2
  fun i j => part j (comp i)

/-- Auxiliary matrix `A = (1/h) ∇_⊥ Q` (Theorem 5(3)). -/
def squeezeMatA (h : E2 → ℝ) (Q : E2 → E2) (z : E2) : Mat2 :=
  let g1 := grad2 (fun w => (Q w).1) z
  let g2 := grad2 (fun w => (Q w).2) z
  fun i j => (h z)⁻¹ *
    (if i = 0 then (if j = 0 then g1.1 else g1.2)
     else (if j = 0 then g2.1 else g2.2))

/-- Auxiliary matrix `B = (1/h²) Q ⊗ ∇_⊥ h` (Theorem 5(3)). -/
def squeezeMatB (h : E2 → ℝ) (Q : E2 → E2) (z : E2) : Mat2 :=
  let gh := grad2 h z
  let qv := Q z
  fun i j => ((h z) ^ 2)⁻¹ * (if i = 0 then qv.1 else qv.2) *
    (if j = 0 then gh.1 else gh.2)

/-- Auxiliary vectors `q = Q / h²`, `w_1 = (V/h) ∇_⊥ h + ∇_⊥ α_sq`, `w_2 = (α_sq/h) ∇_⊥ h`. -/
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

/-- Closed-form integrand of Theorem 5(3), eq. (31). -/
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

/-- **Helmholtz 3D Stokes squeeze minimum-dissipation hypothesis (Step 5.3 of the paper;
Helmholtz 1868; Kim & Karrila 1991, §2.2):** Takes as an explicit hypothesis that the scalar
squeeze force `F_sq` satisfies `F_sq * V ≤ 2 η ∫_{D_h} |D(v)|² dV` for every interior `C^1`,
face-continuous, divergence-free trial velocity field `v` matching `v|_{z=0} = 0` and
`v|_{z=h} = (0, 0, -V)` with integrable `|D(v)|²` on `D_h`. That the actual Stokes squeeze force
with zero lateral total traction satisfies this bound (first half of Step 5.3) is assumed; in
`theorem_5_3_stokes_squeeze_bound` trial-field strain-energy integrability `hInt` is also taken
as a hypothesis, while Lean proves the remaining conditions of `HasHelmholtzSqueezeMin`, `hInt`
on the flat disk, Jacobian evaluation, and eqs. (31)–(32). -/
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
