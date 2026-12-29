# Reynolds' (1886) Lubrication Theory Caps Load for Every Bearing Shape but Sets No Universal Friction Floor

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/FBVBS.ZGDXT  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25747842  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25747841

## Abstract

A thin film of liquid or gas carries the load in bearings, seals, and joints. We prove five laws for such films that hold for every pad shape and every surface texture in their class, for all weak solutions that exist. A pad of area A stands above a surface that slides at speed U; the fluid has reference viscosity η₀; the film has smallest thickness h_min and ratio r of largest to smallest thickness. (1) An exact identity places the gradient of the reduced pressure on a sphere in a weighted Hilbert space, for liquids and gases, for pressure-dependent viscosity, and with mass-conserving cavitation. It gives the sharp ceiling η₀ U² A / (3 h_min) for the dissipation of the reduced pressure, and ratios r above 4 do not raise this ceiling. (2) The load of the reduced pressure is at most (2π)^(−1/2) η₀ U A^(3/2) / h_min². For constant viscosity, (1) and (2) bound the physical dissipation by pressure-driven flow and the physical load. (3) For constant viscosity and a full film, the friction F and the load W > 0 satisfy F² / (η₀ U √A W) ≥ c(r) with an explicit c(r) that decays like 8.187/r. The order 1/r is sharp, by explicit textures on a disk and in one dimension. So in Reynolds' theory no positive constant bounds this friction number from below for all textures. (4) In three-dimensional Stokes flow driven by shear over a periodic texture, even infinitely deep pockets that do not widen below their openings add at most the slip length φ w / (4√3) for transverse grooves of width w, and φ D / 8 for circular dimples of diameter D, where φ is the area fraction of the openings. (5) For elastic surfaces and Barus viscosity we bound the smallest film thickness from above in terms of the area that carries high pressure. For nonnegative excess pressure we bound the elastic deflection from below by the load. We also bound the squeeze force in three-dimensional Stokes flow at any finite slope of the gap. Numerical solutions in 104 multidimensional cases agree with selected statements of all five laws, and we compare selected bounds with four experimental data sets under stated modeling assumptions.

## Contents

- `paper/lubrication_shape_independent_laws_v1.pdf`: the paper (v1, 37 pages).
- `paper/lubrication_shape_independent_laws_v1.tex`: its LaTeX source.
- `paper/fig1_reynolds_hilbert_polya.pdf, paper/fig2_stribeck_dichotomy.pdf, paper/fig3_stokes3d_ehl_squeeze.pdf, paper/fig4_experimental_benchmarks.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 10:06:13 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 10:06 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
