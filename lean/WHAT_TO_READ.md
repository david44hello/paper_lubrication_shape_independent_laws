# Proof Guide (`WHAT_TO_READ.md`)

This guide documents the Lean 4 formalization of *Universal Variational Laws of Hydrodynamic, Cavitation, Textured-Bearing, and Elastohydrodynamic Lubrication* (version 1 of the paper): file layout, theorem mapping, published external theorems and own-proof hypotheses taken as inputs, omitted secondary clauses, concrete non-vacuous witnesses, and verification commands.

## How to Read Comments in This Library

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## 1. Repository Layout

- `LubricationLaws/Defs.lean` — All mathematical definitions, weak formulations (`IsWeakEA`, `IsWeakVI`, `IsLinearReynolds`, `IsSqueezeTorsion`, 1D analogues), physical and reduced observables (`kirchhoffQ`, `poiseuilleEnergy`, `sliceVariance`, `psiBound`, `casselsRatio`, `load2D`, `weightedTorsion`, `squeezeLoad`, `runnerFriction2D`, `stokesEnergy3D`, `elasticStrainEnergy`, `boussinesqK`, `helmholtzSqueezeIntegrand`), and explicit typed `Prop` input predicates and structures.
- `LubricationLaws/Witnesses.lean` — Concrete compiled non-vacuous witnesses demonstrating joint consistency of the core definitions: `unitSquarePad_planarPad` (`area2 = 1`), `unitIsoviscousLaw`, `unitBarusLaw` (`IsBarusViscosity`), `exists_nonzero_testFun_of_planarPad` (smooth compactly supported bump function inside any `PlanarPad`), and `parallelPlate_joint_witness` (simultaneous witness for `FilmBounds`, `IsWeakEA`, `IsWeakVI`, and `IsLinearReynolds` on `(0, 1)^2` with `U = 1`). In addition, `theorem_3_3a_two_level_floor_3` and `theorem_3_3b_three_level_collapse` construct non-degenerate positive-pressure, positive-load 1D `H_0^1` Reynolds solutions explicitly in Lean.
- `LubricationLaws/Proofs/H01Calculus.lean` — Elementary calculus in `H_0^1(Omega)` and `H_0^1(0, L)` proved directly from Mathlib (`IsInH01` linearity, uses the defining test-function approximation, `integral_partialX_eq_zero`, `integral_linear_mul_partialX`, and weak-derivative algebra).
- `LubricationLaws/Proofs/Thm1_HilbertSphere.lean` — Proofs of Theorem 1 (7 headline declarations): Kirchhoff–enthalpy Hilbert-sphere identity (`EA`), Hilbert-ball inequality (`VI`), positive-pressure truncation identity (`q_+`, for measurable everywhere bounded `h_*`), universal reduced Poiseuille dominance and `Psi(r)` ceiling (the explicit bound `Psi(r) <= 1/3` is proved in `Thm2_LoadCeiling.lean`, `aux_psi_le`), 1D/2D sharpness of `Psi(r)` (`eta_0, U, h_min > 0, r > 1`), sharp Cassels ratio `3 ((r - 1)/(r + 1))^2` (sum-of-squares proof directly in Lean), and exact 1D Cassels attainment (`eta_0, U, h_min > 0, r > 1`; 2D bounded-pad Cassels sharpness as `B/L -> infty` is not formalized).
- `LubricationLaws/Proofs/Thm2_LoadCeiling.lean` — Proofs of Theorem 2 (5 headline declarations): nonlinear-to-linear load enclosure and `x`-symmetric texture lift bound (`x`-reflection symmetry on `IsInH01` and `W_inc = 0` proved), exact slide–squeeze reciprocity (`V > 0`), 100% reciprocity equality for `p_inc` on linearly inclined 2D pads (`V > 0`), universal Pólya–Rayleigh–Barotropic load ceiling (and `h_min` ceiling when `W_q > 0`), and positive-pressure rearrangement load ceiling on `Omega_+ = {p > p_a}` (and `h_min,+` ceiling when `W_{q,+} > 0`).
- `LubricationLaws/Proofs/Thm3A_StribeckFloor.lean` — Proofs of Theorem 3(1), 3(2), and 3(3)(a) (4 headline declarations): weighted 2D Fleming–Rishel squeeze-film isoperimetry (`eta_0, V > 0`), universal 2D Stribeck `1/r` floor (isoviscous `L`, `U > 0`, `0 < theta_min <= 1`, ratios for `W > 0, r > 1`, `theta_min = 1` floor for `r >= 2` and `r = 2 >= 2.652`), universal 1D `1/r` Stribeck floor (`r = 2 >= 1.496`), and the exact 1D two-level sum-of-squares floor `3` (uniquely attained at `r = 5/2, eps = 2/27`, with large-`r` infimum over `eps` tending to `4`).
- `LubricationLaws/Proofs/Thm3B_CavityCollapse.lean` — Proofs of Theorem 3(3)(b) and 3(3)(c) (2 headline declarations): constructive fixed-scale 1D three-level deep-pocket collapse `32/r - 160/r^2 + O(1/r^3) -> 0` with `p > p_a`, and 2D shrouded circular disk collapse (`p_tilde >= -24 eta_0 U R / h_min^2`, separate dimensional friction and load estimates, and `S_2D <= 150 pi^(3/2) / r` for `r >= 88`).
- `LubricationLaws/Proofs/Thm4_Stokes3D.lean` — Proofs of Theorem 4 (3 headline declarations): non-perturbative 3D Stokes primal first-hit height floor (measurable a.e. positive `firstHitHeight D`, plus Jensen bound when `firstHitHeight D` is a.e. finite and integrable), complementary `H(div)` cavity-eddy floor and (for `U > 0`) infinite-depth directional slip cap, and exact aperture decay scales `w / (4 sqrt 3)` (transverse grooves) and `D / 8` (circular dimples).
- `LubricationLaws/Proofs/Thm5_EHL_Squeeze.lean` — Proofs of Theorem 5 (6 headline declarations): general and Barus EHL high-pressure footprint `h_min,+` ceiling (`p_0 > p_a`, `area2 Omega_H > 0`), convergence to the isoviscous ceiling as `alpha -> 0+`, 3D Boussinesq–Newtonian capacity/circumradius/Jung elastic strain-energy and deflection floors (integrable nonnegative `p_ex`, deflection for `W > 0`), elliptical and circular-disk specializations with high-pressure load pairing, Helmholtz 3D Stokes finite-slope squeeze bound eq. (31) (`eta, V > 0`, `h > 0`), and flat circular disk specialization eq. (32) (`R, h_0, eta, V > 0`).
- `LubricationLaws/Paper/Statements.lean` — Public statement sheet exporting all 27 headline theorems matching `CLAIM_MAP.tsv` and `comparator.json`.
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json` — Standalone challenge declarations and Comparator configuration matching all 27 public theorems verbatim.
- `PrintAxioms.lean` — Public `#check` and `#print axioms` audit across all 27 headline theorems.
- `CLAIM_MAP.tsv` — One-to-one mapping from paper labels to Lean declarations, status, and explicit inputs.
- `scripts/check.sh`, `scripts/audit.py` — Source hygiene and standard-axiom audit scripts.

## 2. Kernel Axioms and Inventory of Explicit Hypotheses

Zero custom `axiom` declarations appear anywhere in this repository. Every declaration in `LubricationLaws` compiles with only Lean's three permitted standard kernel axioms, alongside the explicit mathematical hypotheses stated in each theorem signature.

All external theorems and PDE/functional-analytic interfaces are passed explicitly as typed `Prop` hypotheses. We separate them into **two groups**: (A) classical published theorems from the literature, and (B) explicit steps and interface hypotheses from the paper's own derivations taken as hypotheses in Lean rather than proved from scratch.

### Group A: Classical Published External Theorems (Explicit `Prop` Hypotheses)

1. **`HasSobolevChainRule` / `HasSobolevChainRule1D`** — Globally Lipschitz `C^1` composition chain rule on `H_0^1(Omega)` / `H_0^1(0, L)` for `F` with `F(0) = 0` (Marcus & Mizel 1972, Thm. 1; Gilbarg & Trudinger 2001, Lemma 7.5). Used in Theorems 1(1)–1(3), 2(1)–2(3), 3(2), 3(3)(a), 5(1).
2. **`HasStampacchiaLevelSet` / `HasStampacchiaLevelSet1D`** — Weak gradient vanishes a.e. on every level set `{u = c}` (Kinderlehrer & Stampacchia 1980, Ch. II, Lemma A.4, p. 53). Used in Theorems 1(1a), 1(2a), 1(3a), 2(1), 2(2a), 2(3a), 3(2), 3(3)(a).
3. **`HasStampacchiaPosPart` / `HasStampacchiaTrunc`** — Positive-part and shifted positive-part truncation (`k >= 0`) preserve `H_0^1(Omega)` with weak gradient `1_{u > k} grad u` a.e. (Kinderlehrer & Stampacchia 1980, Ch. II, Cor. A.5, p. 54; Gilbarg & Trudinger 2001, Lemmas 7.6–7.7). Used in Theorems 1(1c), 2(3b), 3(3c), 5(1a).
4. **`HasPolyaSaintVenant`** — Saint-Venant torsional rigidity isoperimetric inequality `T(Omega) <= A^2 / (8 pi)` in variational form (Pólya 1948, p. 268; Pólya & Szegő 1951, §1.13). Used in Theorem 2(3a).
5. **`HasDiskCap3`, `HasEllipseCap3`, `HasJung2D`** — 3D Newtonian equilibrium capacities of a circular disk (`2 R / pi`, quantified over all centers `x_0` in Theorem 5(2a)) and an ellipse (`a / K(e)`) (Landkof 1972, Ch. II; Sneddon 1965; Johnson 1985, §3.4), and Jung's planar circumradius bound `R_circ <= diam(Omega) / sqrt 3` (Jung 1901, p. 241). Used in Theorems 5(2a)–5(2b).

*(Note: The Cassels/Bhatia–Davis variance bound used in Theorem 1(3) is proved directly in Lean by an algebraic sum-of-squares argument, with no external hypothesis.)*

### Group B: Steps and Interface Hypotheses from This Paper's Own Proof Assumed in Lean

In addition to the published theorems in Group A, the following steps and interface hypotheses from the paper's own arguments are taken as explicit typed hypotheses in Lean (so the Lean proofs establish the conclusions *from those hypotheses onward*):

1. **Existence of linear Reynolds solution `p_inc` (`IsLinearReynolds`, Section 2):** Weak-solution existence via Lax–Milgram is not formalized in Lean; `p_inc` is passed as an explicit hypothesis in Theorems 1(1a), 1(1b), 1(2a), 1(3a), 2(1), 2(2a), 2(2b), 2(3a), 3(2), and 3(3c) (and universally quantified in the 2D part of Theorem 1(2b)).
2. **Existence of squeeze-torsion solution `psi_h` (`IsSqueezeTorsion`, Section 2):** Weak-solution existence via Lax–Milgram is not formalized in Lean; `psi_h` is passed as an explicit hypothesis in Theorems 2(1), 2(2a), 2(2b), 2(3a), 3(1), and 3(2).
3. **Rearrangement–torsion combination (`HasPolyaSzegoPosPart`, Step 2.4):** Used in Theorems 2(3b) and 5(1a). For `u >= 0` a.e. in `H_0^1(Omega)` with positive support area `area2 Omega_+ > 0`, takes the combined consequence `(int_{Omega_+} u)^2 <= (A_+^2 / (8 pi)) int_{Omega_+} |grad u|^2` of the Pólya–Szegő rearrangement inequality and equimeasurable-disk torsional rigidity directly as a hypothesis.
4. **Domain transfer of Fleming–Rishel (`HasFlemingRishel2D`, Step 3.1):** Used in Theorems 3(1), 3(2), 3(3c), and 5(1a). Assumes the sharp 2D Fleming–Rishel Sobolev–isoperimetric inequality (`Fleming & Rishel 1960; Maz'ya 2011; Evans & Gariepy 2015`) already transferred from `W^{1,1}(R^2)` to `H_0^1(Omega)` by the Step 3.1 zero-extension argument.
5. **Theorem 4(1) (`StokesPrimalInputs`, Steps 4.1–4.2):** Assumes the reflection–zero-extension Plancherel identity `reflection_plancherel` (`2 int_D |D(u)|^2 = int_D |grad u|^2`, Step 4.1) and the vertical-ray trace formula `vertical_ray_ftc` (`u_x(z, 0) = -int_0^{z_+} d_z u_x` a.e. on finite first-hit rays, Step 4.2), together with measurable `firstHitHeight D` and integrability/no-slip conditions. Lean proves the first-hit floor for `U > 0` (deriving integrability of `(z_+ + b_0)^(-1)` from finite energy) and the Jensen bound for `U >= 0` (when `firstHitHeight D` is a.e. finite and integrable) from `StokesPrimalInputs` onward.
6. **Theorem 4(2a) (`StokesDualGreenInputs`, Steps 4.3–4.5):** Assumes zero-extension admissibility and integrability (`uExtX_l2_pocket` on every pocket including infinite-depth pockets, `uExtX_slice_int` on every positive-height horizontal section `z = h_0 + Z`, `grad_slab_integrable`, `grad_pocket_integrable`, plus measurability/no-slip), the zero-extension energy comparison `energy_zero_ext` (Step 4.3), and the summed piecewise `H(div)` Green boundary-flux identity `piecewise_green` (Steps 4.4–4.5). Lean proves the variational lower bound, the energy estimate for the chosen cosh/exponential profiles, and (for `U > 0`) the infinite-depth directional slip cap from them onward. (Theorem 4(2b), the exact groove and dimple decay scales `w / (4 sqrt 3)` and `D / 8`, has no external or own-proof hypotheses.)
7. **Theorem 5(3) (`HasHelmholtzSqueezeMin` and `hInt`, Step 5.3):** Assumes `HasHelmholtzSqueezeMin` (`F_sq V <= 2 eta int_{D_h} |D(v)|^2` for interior `C^1`, face-continuous, divergence-free trial velocity fields `v` matching `v|_{z=0} = 0` and `v|_{z=h} = (0, 0, -V)` with integrable squared symmetric gradient; first half of Step 5.3, invoking Helmholtz 1868 / Kim & Karrila 1991, §2.2), and in `theorem_5_3_stokes_squeeze_bound` also assumes `hInt` (`IntegrableOn` of `|D(squeezeTrialVel h Q V)|^2` on `squeezeDomain Omega h`). Lean proves the remaining conditions of `HasHelmholtzSqueezeMin`, proves `hInt` directly on the flat disk in `theorem_5_3_flat_disk_squeeze`, computes the exact 3D Jacobian and symmetric gradient, and proves eqs. (31)–(32).

### Selected Further Clauses of the Paper Not Formalized in Lean

Among the paper's further clauses not formalized in Lean are:
- **Theorem 1(2) endpoints:** `r = 1` and `U = 0` degenerate cases in `theorem_1_2_poiseuille_sharp`.
- **Theorem 1(3):** 2D bounded-pad supremum approach to the Cassels ratio as `B/L -> infty` (`theorem_1_3_cassels_sharp_1D` proves the exact 1D step attainment).
- **Theorem 2(2):** starved-film example, automatic `s > 0` isoviscous lower threshold, Barus upper-threshold admissibility (`ess sup p_inc < 1/alpha`), and `U > 0` nonzero load on linearly inclined 2D pads (`theorem_2_2_linear_pad_equality` proves exact 100% reciprocity equality for `p_inc`).
- **Theorem 3:** floor asymptotics, normalized-friction infimum, prescribed-load rescaling of the 1D three-level collapse (Lean proves fixed-scale collapse), and the EA/VI conclusion on the shrouded circular disk (Lean proves the linear disk estimates).
- **Theorem 5(2):** flat-punch `L^1` attainment of the circular-disk capacity equality (`theorem_5_2_boussinesq_capacity_floor` and `theorem_5_2_boussinesq_specializations` prove the lower bounds).

### Minor Technical Normalizations

- In `theorem_2_1_load_enclosure`, the `x`-reflection symmetry condition `h (x0 - z.1, z.2) = h z` is stated pointwise on `Omega` (whereas `L^infty` functions in the paper are defined a.e.; modifying `h` on a null set preserves all integrals).
- In `theorem_5_2_boussinesq_capacity_floor` and `theorem_5_2_boussinesq_specializations`, `0 <= p_ex z` is stated pointwise on `Omega` rather than a.e. (modifying `p_ex` on a null set preserves all integrals and deflections).

### Unconditional vs. Mixed vs. Conditional Breakdown

- **5 wholly unconditional declarations** (no external theorems, no own-proof hypotheses, no quantified PDE solutions): `theorem_1_3_cassels_sharp_1D`, `theorem_3_3a_two_level_floor_3`, `theorem_3_3b_three_level_collapse`, `theorem_4_2_groove_and_dimple_caps`, and `theorem_5_1_barus_isoviscous_limit`.
- **1 mixed declaration:** `theorem_1_2_poiseuille_sharp` (unconditional in 1D; the 2D wide-rectangle part is universally quantified over any supplied `IsLinearReynolds` solution without proving existence).
- **21 conditional declarations:** all remaining headline theorems, each naming its explicit `Prop` hypotheses in its signature.

## 3. Verification and Independent Kernel Checkers

All commands run from the `lean/` directory under Lean `v4.37.1` (pinned in `lean-toolchain` and `lake-manifest.json`):

1. **Build and standard-axiom audit:**
   ```bash
   lake build LubricationLaws RegistrySolution
   lake env lean PrintAxioms.lean
   bash scripts/check.sh --scan-only
   python3 scripts/audit.py
   ```
   Expected result: `lake build` exits `0` with zero errors and zero warnings; `audit.py` prints `AUDIT PASSED: 27/27 theorems use only Lean standard axioms.`

2. **Comparator statement check:**
   `lake --no-cache comparator --config=comparator.json` verifies that every one of the 27 theorems proved in `RegistrySolution` (`LubricationLaws`) has the exact same type and definitional structure as the standalone statements in `RegistryChallenge.lean`, and depends only on Lean's three standard kernel axioms.

3. **Independent kernel replay (`nanoda`):**
   Exporting the environment and replaying all declarations from an empty environment with the independent Rust kernel `nanoda` (bundled `nanoda_bin 0.4.31` and standalone `nanoda_bin 0.4.32`) independently validates every proof term without trusting Lean's C++ kernel.

## 4. Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See root `LICENSE`.
