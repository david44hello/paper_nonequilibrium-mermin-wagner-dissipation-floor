# 2D Flocks and Spins Beat Mermin-Wagner (1966) Only Above an Exact Dissipation Floor

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/DNNXO.LOMKB  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25555098  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25465772

## Abstract

The Hohenberg-Mermin-Wagner (HMW) theorem forbids spontaneous breaking of continuous symmetries in one- and two-dimensional short-range systems at thermal equilibrium, yet active flocks, nonreciprocal spin mixtures, and driven-dissipative systems exhibit apparent long-range orientational or phase order in two dimensions. Because equilibrium proofs rely on the Boltzmann-Gibbs measure, no exact nonperturbative theorem has previously established the minimum thermodynamic dissipation required to sustain low-dimensional continuous long-range order. Here we prove a model-independent nonequilibrium Mermin-Wagner theorem directly from the stationary Fokker-Planck equation for finite-dimensional short-range and power-law stochastic O(n) (n >= 2) lattice spin systems and off-lattice active aligning particle fluids, without assuming detailed balance, reciprocity, or linear response. Combining the exact score-drift-current identity with Fourier Cramer-Rao susceptibility bounds, an exact O(n) Killing-field current-norm identity, and an elementary pointwise quadratic water-filling inequality, we establish five main results. First, for any fixed-M-layer two-dimensional short-range O(n) lattice sustaining spontaneous magnetization m in (0,1) under isotropic white noise D and uniform quadratic force stiffness C_F, the mean-subtracted orientational entropy production rate per spin sigma_fluct satisfies the exact closed-form exponential lower bound sigma_fluct >= [(n-1) C_F Lambda^4 / (2 pi M)] [exp(8 pi M C_F (1-m^2)/((n-1) D m^2)) - 1]^{-1} (asymptotically amplified by the square-lattice Watson constant 1024/pi^4 approx 10.5124 on Z^2 under nearest-neighbor dispersion), alongside an unconditional finite-cutoff algebraic lower bound in d=1 scaling as (D^3/C_F^2)[(1-m^2)/((n-1)m^2) + D/(pi M C_F Lambda)]^{-3}, power-law 1/r^nu bounds (including marginal nu=d+2 logarithmic cases), an unweighted orientational dissipation bound sigma_s for hard-core off-lattice fluids, and a density-weighted orientational dissipation bound sigma_{s, w_Lambda} for soft-core fluids, recovering the equilibrium HMW no-go continuously as dissipation vanishes. Second, on any fixed-multiplicity d <= 2 lattice with uniform quadratic stiffness and isotropic white noise D > 0, a uniform current-spectrum bound S_{v,alpha}(k) <= C_v |k|^2 forbids spontaneous order (limsup_{h->0+} limsup_{N->infty} |m_{N,h}| = 0) even at arbitrarily large dissipation. Third, on any single-layer (M=1) autonomous fixed O(2) lattice (and across any complete layer-resolved basis for M >= 1), the mode-resolved stabilization power obeys an exact zero-sum balance sum_k P(k) = 0, whereas in coupled off-lattice fluids its real-space counterpart equals the positional mutual-information flow rate I_dot_{r->theta}. Fourth, a constructive two-mode linear nonreciprocal Gaussian model attains our per-mode quadratic bound asymptotically within an exact factor of 4 as R = a chi / D -> 0+ (ratio (1-R)/4), while aligned two-layer upper-triangular NRXY dynamics enhance infrared Goldstone fluctuations. Fifth, we benchmark the three-spin nonreciprocal Fokker-Planck PDE (N_g = 31, relative equilibrium Gibbs density error 3.5e-14, cross-checked by a sixth-order 18^3 finite-difference sparse LU solver) and complement the proofs with double-precision GPU Langevin simulations across 1D/2D O(2) and O(3) lattices, conserved-torque versus conserved-noise dynamics, and field-pinned (h > 0) active repulsive flocks.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/tree/v2/lean (the 43 main statements checked with lake comparator using nanoda 0.4.32; Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000090&version=1). 86 statements, covering Lemma 3.2, Theorems 3.1, 3.3, 3.5, 3.6, and 3.7, and Corollary 3.4, are proved under their stated hypotheses using only Lean's three standard axioms. No result from the literature is assumed. Two steps of the paper, the uniform packing bound in Theorem 3.3(4) and the first equality in (26), enter some statements as hypotheses and are proved in others. The theorems are about probability densities and their currents: the stochastic differential equations themselves are not formalized, and the Stratonovich average in Theorem 3.6(2) is written through the current, with a constant matrix D_r. Also not formalized are the inequality σ_tot ≥ σ_s, three sufficient conditions named as examples (a summable spatial second moment and a bounded local pair density in Theorem 3.3(4), summable bond-current correlations in Theorem 3.5), and the numerical results of Sections 4 and 5.

## Contents

- `paper/nonequilibrium_mermin_wagner_dissipation_floor_v2.pdf`: the paper (v2, 24 pages).
- `paper/nonequilibrium_mermin_wagner_dissipation_floor_v2.tex`: its LaTeX source.
- `paper/figures/fig1_bounds_and_saturation.pdf, paper/figures/fig2_conserved_current_vs_noise.pdf, paper/figures/fig3_2d_flocking_bogoliubov_infoflow.pdf, paper/figures/fig4_nrxy_chasing_and_1d_o3.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/blob/main/timestamps/v1/SHA256SUMS.txt) (4 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 23:12:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980991** (`2026-12-20 23:33:28 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/blob/main/timestamps/v2/SHA256SUMS.txt) (67 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-23 07:40:43 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981288** (`2026-12-23 08:04:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
