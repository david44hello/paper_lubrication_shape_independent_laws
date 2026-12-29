<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Core assertions of all five main theorems of the paper (27 declarations: 5 wholly unconditional, 1 mixed, and 21 conditional) are proved in Lean 4 with zero custom axioms, given cited theorems from the literature and explicit steps/hypotheses of this paper's own proof (listed below; selected further clauses — including 2D Cassels sharpness, inclined-pad full-film admissibility and nonzero load, prescribed-load collapse rescaling, and flat-punch `L^1` attainment — are not formalized).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked every proof with only its three standard kernel axioms (alongside the stated mathematical hypotheses) | passed |
| nanoda | an independent proof checker replayed the exported proofs from an empty environment | passed |
| Comparator | the theorems that are proved are exactly the ones we state (`RegistryChallenge.lean`) | passed |

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_lubrication_shape_independent_laws/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization — Universal Variational Laws of Hydrodynamic, Cavitation, Textured-Bearing, and Elastohydrodynamic Lubrication

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_lubrication_shape_independent_laws).

## Summary of Results

All 27 headline declarations in `LubricationLaws/Paper/Statements.lean` (matching `CLAIM_MAP.tsv` and `RegistryChallenge.lean`) compile with zero custom axioms, using only Lean's three permitted kernel axioms together with the stated mathematical hypotheses:

| Paper Theorem | Lean Declarations | Status |
| --- | --- | --- |
| Theorem 1 (Hilbert-sphere identity, sharp 1/3 Poiseuille ceiling, Cassels ratio) | `theorem_1_1_EA_hilbert_sphere`, `theorem_1_1_VI_hilbert_ball`, `theorem_1_1_qplus`, `theorem_1_2_poiseuille_ceiling`, `theorem_1_2_poiseuille_sharp`, `theorem_1_3_cassels_ratio`, `theorem_1_3_cassels_sharp_1D` | Core inequalities and 1D attainments proved (1 wholly unconditional; 1 mixed; 5 conditional; 2D Cassels sharpness as `B/L -> infty` and `r = 1, U = 0` endpoints not formalized) |
| Theorem 2 (Load enclosure, slide–squeeze reciprocity, Pólya ceiling) | `theorem_2_1_load_enclosure`, `theorem_2_2_reciprocity`, `theorem_2_2_linear_pad_equality`, `theorem_2_3_polya_load_ceiling`, `theorem_2_3_positive_pressure_ceiling` | Core enclosures, reciprocity, and ceilings proved (5 conditional; starved-film example, inclined-pad isoviscous/Barus full-film admissibility, and `U > 0` nonzero load not formalized) |
| Theorem 3 (Weighted squeeze isoperimetry, 1D/2D Stribeck floors, 2-level floor 3, 1D/2D `O(1/r)` collapse) | `theorem_3_1_weighted_squeeze`, `theorem_3_2_stribeck_floor_2D`, `theorem_3_3a_1D_floor`, `theorem_3_3a_two_level_floor_3`, `theorem_3_3b_three_level_collapse`, `theorem_3_3c_2D_disk_collapse` | Principal inequalities and fixed-scale collapse estimates proved (2 unconditional; 4 conditional; floor asymptotics, normalized-friction infimum, prescribed-load 3-level rescaling, and disk EA/VI conclusion not formalized) |
| Theorem 4 (3D Stokes primal first-hit floor, complementary `H(div)` cavity-eddy floor & slip caps) | `theorem_4_1_primal_first_hit`, `theorem_4_2_cavity_eddy_floor`, `theorem_4_2_groove_and_dimple_caps` | Core drag floors and exact aperture scales proved (1 unconditional; 2 conditional on Steps 4.1–4.5 interfaces) |
| Theorem 5 (Barus EHL footprint ceiling, Newtonian capacity/Jung deflection floor, 3D Stokes squeeze bound) | `theorem_5_1_ehl_footprint_ceiling`, `theorem_5_1_barus_isoviscous_limit`, `theorem_5_2_boussinesq_capacity_floor`, `theorem_5_2_boussinesq_specializations`, `theorem_5_3_stokes_squeeze_bound`, `theorem_5_3_flat_disk_squeeze` | Core ceilings, floors, and squeeze bounds proved (1 unconditional; 5 conditional; flat-punch `L^1` attainment omitted; Theorem 5(3a) also assumes trial-field energy integrability `hInt`) |

## Explicit Assumptions and Scope

No custom `axiom` declarations are used. Five entire declarations (`theorem_1_3_cassels_sharp_1D`, `theorem_3_3a_two_level_floor_3`, `theorem_3_3b_three_level_collapse`, `theorem_4_2_groove_and_dimple_caps`, and `theorem_5_1_barus_isoviscous_limit`) and the 1D part of a sixth (`theorem_1_2_poiseuille_sharp`, whose 2D part is universally quantified over any supplied `IsLinearReynolds` solution) require no outside inputs. The remaining 21 declarations take explicit typed `Prop` hypotheses of two kinds:

1. **Cited published theorems from the literature:**
   - `HasSobolevChainRule` / `HasSobolevChainRule1D` (Marcus & Mizel 1972; Gilbarg & Trudinger 2001)
   - `HasStampacchiaLevelSet` / `HasStampacchiaLevelSet1D`, `HasStampacchiaPosPart`, `HasStampacchiaTrunc` (Kinderlehrer & Stampacchia 1980; Gilbarg & Trudinger 2001)
   - `HasPolyaSaintVenant` (Pólya 1948; Pólya & Szegő 1951)
   - `HasDiskCap3`, `HasEllipseCap3`, `HasJung2D` (Landkof 1972; Sneddon 1965; Johnson 1985; Jung 1901)
2. **Steps and interface hypotheses from this paper's own proof taken as explicit typed hypotheses in Lean** (detailed inventory in [WHAT_TO_READ.md](WHAT_TO_READ.md)):
   - `IsLinearReynolds` and `IsSqueezeTorsion` (Section 2): Lax–Milgram existence of weak solutions `p_inc` and `psi_h` is not formalized in Lean; where these appear as auxiliary or reference solutions, they are passed as explicit hypotheses.
   - `HasPolyaSzegoPosPart` (Step 2.4; `theorem_2_3_positive_pressure_ceiling`, `theorem_5_1_ehl_footprint_ceiling`): combines the Pólya–Szegő rearrangement inequality with the torsional rigidity of the equimeasurable disk.
   - `HasFlemingRishel2D` (Step 3.1; `theorem_3_1_weighted_squeeze`, `theorem_3_2_stribeck_floor_2D`, `theorem_3_3c_2D_disk_collapse`, `theorem_5_1_ehl_footprint_ceiling`): assumes the Fleming–Rishel Sobolev–isoperimetric inequality already transferred to `H_0^1(Omega)` by the Step 3.1 zero-extension argument.
   - `StokesPrimalInputs` (Steps 4.1–4.2; `theorem_4_1_primal_first_hit`): assumes reflection–zero-extension Plancherel (`reflection_plancherel`) and the a.e. finite-ray vertical trace formula (`vertical_ray_ftc`), with measurable a.e. positive `firstHitHeight D` (and a.e. finite/integrable for Jensen); Lean proves the first-hit floor (for `U > 0`) and Jensen bound from them onward.
   - `StokesDualGreenInputs` (Steps 4.3–4.5; `theorem_4_2_cavity_eddy_floor`): assumes zero-extension admissibility and integrability (`uExtX_l2_pocket`, `uExtX_slice_int`, `grad_slab_integrable`, `grad_pocket_integrable`), the energy comparison (`energy_zero_ext`), and the summed piecewise `H(div)` Green flux identity (`piecewise_green`); Lean proves the cavity-eddy floor, energy estimate for the chosen cosh/exponential profiles, and (for `U > 0`) infinite-depth directional slip cap from them onward.
   - `HasHelmholtzSqueezeMin` and `hInt` (Step 5.3; `theorem_5_3_stokes_squeeze_bound`, `theorem_5_3_flat_disk_squeeze`): assumes `F_sq * V <= 2 * eta * int |D(v)|^2` and (in `theorem_5_3_stokes_squeeze_bound`) trial-field strain-energy integrability `hInt`; Lean proves the remaining conditions of `HasHelmholtzSqueezeMin`, `hInt` on the flat disk, Jacobian evaluation, and eqs. (31)–(32).

Among the paper's further clauses not formalized in Lean are: 2D bounded-pad Cassels sharpness as `B/L -> infty` (Theorem 1(3)), the `r = 1` and `U = 0` sharpness endpoints (Theorem 1(2)), the starved-film example, inclined-pad isoviscous/Barus full-film admissibility and `U > 0` nonzero load (Theorem 2(2)), floor asymptotics, normalized-friction infimum, prescribed-load three-level collapse rescaling, and disk EA/VI conclusion (Theorem 3), and flat-punch `L^1` attainment of the circular-disk capacity bound (Theorem 5(2)).

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the guide to definitions, proofs, concrete non-vacuous witnesses (`LubricationLaws/Witnesses.lean`), and verification details, and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the row-by-row mapping.

## How to Verify

Install [elan](https://github.com/leanprover/elan) (which selects Lean `v4.37.1` from `lean-toolchain`), then from this `lean/` directory run:

```bash
lake build LubricationLaws RegistrySolution && lake env lean PrintAxioms.lean && bash scripts/check.sh --scan-only && python3 scripts/audit.py
```

Expected final output:

```text
SOURCE SCAN PASSED
...
AUDIT PASSED: 27/27 theorems use only Lean standard axioms.
```

To run Comparator against the standalone challenge file `RegistryChallenge.lean`:

```bash
lake --no-cache comparator --config=comparator.json
```

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See root `LICENSE`.
