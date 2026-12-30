# 2D Flocks and Spins Must Dissipate Above an Explicit Floor to Beat Mermin-Wagner (1966)

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/DNNXO.LOMKB  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25770566  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25465772  
**Hexagon Math:** https://hexagonmath.org/2612.06463

## Abstract

Hohenberg, Mermin and Wagner proved that a one- or two-dimensional system with short-range interactions cannot break a continuous internal symmetry in thermal equilibrium at positive temperature. Flocks and other driven systems seem to escape, and how far from equilibrium they must be to do so was open. We prove that the escape has a price. Under Langevin dynamics with independent white noise and smooth short-range forces that respect rotations of the spins, O(n) spins with n >= 2 on a lattice and aligning particles with a hard core can order in these dimensions only if they produce entropy above an explicit positive rate, set by the degree of order, the noise, the stiffness of the forces and the packing. For particles in the plane that may overlap, a similar bound holds with a density weight, as long as the local density stays bounded on average. We assume neither detailed balance nor reciprocal forces. Dissipation alone is not enough: if the spectrum of the transverse probability current on a lattice vanishes at least quadratically at long wavelengths, uniformly in the system size and the aligning field, then no amount of dissipation produces order.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/tree/main/lean (the 43 main statements checked with lake comparator using nanoda 0.4.32; Palomar entry: [PALOMAR-2026-12-23-000090](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000090&version=1)). 86 statements, covering Lemma 3.2, Theorems 3.1, 3.3, 3.5, 3.6, and 3.7, and Corollary 3.4, are proved under their stated hypotheses using only Lean's three standard axioms. No result from the literature is assumed. Two steps of the paper, the uniform packing bound in Theorem 3.3(4) and the first equality in (26), enter some statements as hypotheses and are proved in others. The theorems are about probability densities and their currents: the stochastic differential equations themselves are not formalized, and the Stratonovich average in Theorem 3.6(2) is written through the current, with a constant matrix D_r. Also not formalized are the inequality σ_tot ≥ σ_s, three sufficient conditions named as examples (a summable spatial second moment and a bounded local pair density in Theorem 3.3(4), summable bond-current correlations in Theorem 3.5), and the numerical results of Sections 4 and 5.

**Version 3 of the paper and the Lean formalization.** The numbers of the theorems in Section 3 are the same in all versions, and their statements have the same content. Version 3 moves some parts to other places:

- The bounds for power-law interactions in Theorem 3.3(3) are stated in full in Appendix B.
- The conditions of Theorem 3.6(2), on integrability and on the hard core, stand in Appendix A.4. They are the conditions that Lean uses.
- The exchange example of Theorem 3.1(3), with side length 2 included, stands in Appendix A.1.
- The remarks on when the hypotheses of Theorem 3.3 hold stand in Appendix B.

**What version 3 adds is not formalized in `lean/`:**

- Theorem 1.1 (planar spins on the square lattice) and Theorem 1.2 (flocks with a hard core). They are special cases of Theorem 3.3, parts (1) and (4). The short steps from the general theorem to these cases are proved in the paper and not in Lean: the bound on the stiffness, the count of neighbors, and, for Theorem 1.1, the existence of the stationary density.
- The statement after Theorem 3.7 that more hidden variables do not lower the current. Lean proves the minimum for two modes.
- The condition on the mean density that implies the hypotheses of Theorem 3.3(4) for particles that may overlap.
- The linear theory of rows at random speeds in Section 6 and Appendix C, and all numerical results.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_nonequilibrium-mermin-wagner-dissipation-floor/

## Contents

- `paper/nonequilibrium_mermin_wagner_dissipation_floor_v3.pdf`: the paper (v3, 31 pages).
- `paper/nonequilibrium_mermin_wagner_dissipation_floor_v3.tex`: its LaTeX source.
- `paper/fig_order_against_dissipation.pdf, paper/fig_spectrum_against_dissipation.pdf, paper/fig_idea.pdf, paper/fig1_bounds_and_saturation.pdf, paper/fig2_conserved_current_vs_noise.pdf, paper/fig3_2d_flocking_bogoliubov_infoflow.pdf, paper/fig4_nrxy_chasing_and_1d_o3.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/blob/main/timestamps/v1/SHA256SUMS.txt) (4 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 23:12:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980991** (`2026-12-20 23:33:28 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/blob/main/timestamps/v2/SHA256SUMS.txt) (67 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-23 07:40:43 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981288** (`2026-12-23 08:04:39 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 23:20:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982224** (`2026-12-30 00:04:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
