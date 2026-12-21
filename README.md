# 2D Flocks and Spins Beat Mermin–Wagner (1966) Only Above an Exact Dissipation Floor

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Preprint (v1):** [`nonequilibrium_mermin_wagner_dissipation_floor_v1.pdf`](nonequilibrium_mermin_wagner_dissipation_floor_v1.pdf) · [`nonequilibrium_mermin_wagner_dissipation_floor_v1.tex`](nonequilibrium_mermin_wagner_dissipation_floor_v1.tex)  
**Zenodo DOI:** [https://doi.org/10.5281/zenodo.25465772](https://doi.org/10.5281/zenodo.25465772) (v1: [https://doi.org/10.5281/zenodo.25465773](https://doi.org/10.5281/zenodo.25465773))  
**Timestamp proofs:** [https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/tree/main/timestamps](https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/tree/main/timestamps)

## Summary

Directly from the stationary Fokker–Planck equation for finite-dimensional stochastic O(n) (n >= 2) lattice spin systems and off-lattice active aligning particle fluids—without assuming detailed balance, reciprocity, or linear response—this paper proves exact, epsilon-free closed-form entropy-production lower bounds for low-dimensional continuous symmetry breaking (including the 2D exponential bound with asymptotic Z^2 Watson constant 1024 / pi^4, unconditional finite-cutoff 1D algebraic bounds, power-law 1/r^nu bounds, and hard-core / density-weighted soft-core off-lattice fluid bounds), a conserved-current white-noise no-go theorem, a single-layer zero-sum spectral stabilization balance versus off-lattice positional mutual-information flow identity, and an asymptotic factor-4 constructive attainment in two-mode linear nonreciprocal Gaussian dynamics alongside aligned two-layer NRXY Goldstone enhancement. The analytical proofs are complemented by high-precision three-spin spectral Fokker–Planck PDE benchmarks (cross-checked by a sixth-order finite-difference sparse LU solver) and double-precision GPU Langevin simulation suites across 1D/2D O(2) and O(3) lattices, conserved-torque versus conserved-noise dynamics, and field-pinned active repulsive flocks.

## Companion Code and Data Archive

The companion numerical verification, spectral PDE, and simulation archive (`nonequilibrium_mermin_wagner_dissipation_floor_v1_archive.tar.gz`) is hosted alongside the preprint on Zenodo.

## Contents

- `nonequilibrium_mermin_wagner_dissipation_floor_v1.pdf` — Preprint manuscript (v1, 23 pages).
- `nonequilibrium_mermin_wagner_dissipation_floor_v1.tex` — Complete LaTeX source.
- `figures/` — Figures 1–4 (`fig1_bounds_and_saturation.pdf`, `fig2_conserved_current_vs_noise.pdf`, `fig3_2d_flocking_bogoliubov_infoflow.pdf`, `fig4_nrxy_chasing_and_1d_o3.pdf`).
- `SHA256SUMS` — SHA-256 checksums of all files in this release.

## Copyright

Copyright (C) Dave Goel 2026. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (4 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 23:12:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980991** (`2026-12-20 23:33:28 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
