# Notes on the audit

- `AUDIT.md` is written by `python3 scripts/audit.py --markdown` from Lean's own axiom reports. Every theorem of `CLAIM_MAP.tsv` depends on `propext`, `Classical.choice` and `Quot.sound` only.
- **Values that Lean fills in.** In Lean an integral or a sum that does not converge is 0, and so is the real supremum of an unbounded set. The table says why this does not happen for systems with at least one spin in dimension `d ≥ 1`.

| Value | Where | Why it is a real value |
|---|---|---|
| Expectation `ex` | all theorems | `Model.Admissible` contains the integrability conditions of the paper. The observables are square integrable: `Model.memLp_score`, `Model.memLp_vel`, `Model.memLp_coord`, `Model.memLp_four`. The entries of `K` are integrable: `Model.integrable_cos_mul` with `dF_integrable`. |
| `liminf`, `limsup` of `m` | `HasOrder`, Theorem 3.5 | The magnetization is bounded by 1: `Model.abs_mag_le`. |
| `limsup` of dissipation rates and stiffness constants | `sigLim` | It is taken in the extended real numbers, where every limsup exists. |
| Supremum `lamMax` | `CFavg`, `CFsharp` | It is a supremum of a quadratic form over unit vectors, which is bounded. `CFsharp` itself has values in `[0, ∞]`. |
| Supremum `sigZ2` | Corollary 3.4 | It is finite for `0 < m < 1`: `bddAbove_PhiZ` with `sigZ2_eq`. |
| Sum `wHatC` | Theorem 3.3(4) | The Gaussian window is summable: `summable_wG`. |
| Integrals of `wf`, `c1` and over the zone | Theorem 3.3, Corollary 3.4 | The integrands are continuous and the domains are bounded. |
| Packing density `packing` and its averages `sigW`, `Mperp` | Theorem 3.3(4) | For a finite system the packing density is at most `N ŵ_Λ(0)`, so the averages are real integrals. |
| Rate `sdotTheta` | Theorem 3.6(2) | The integrand is `D` times score times velocity plus the squared velocity, and both are square integrable. |
| Marginal density `pth` | Theorem 3.6(2) | The total mass is one, so the integral over the positions is finite and positive for almost all angles. |
| Inverse of `D_r` | `theorem_3_6_2_total` | The matrix is positive definite, so it is invertible. |
| Gaussian integrals `Sv2` and moments | Theorem 3.7(1) | The covariance matrix is positive definite. |
| Derivatives `deriv`, `fderiv`, `gradient` | all theorems | `Model.Admissible` and `StationaryFluid` ask for the smoothness. `theorem_3_7_2_matrix` proves differentiability. |
| Integrals over angles and positions | Theorem 3.6(2) | `StationaryFluid` contains the integrability conditions of the paper. In `theorem_3_6_2_total` the hypothesis `hv` says that the positional velocity is square integrable. The first version of the paper uses this without saying it, version 2 prints it. |

- **Empty cases.** The paper does not mean them, and the statements exclude them by a hypothesis. `theorem_3_1_1`, `theorem_3_1_2` and the parts of Theorem 3.1(3) ask for at least one spin, `theorem_3_6_1_basis` for `M > 0`, `theorem_3_1_3_stiffness` and `theorem_3_7_2_infrared` for `d > 0`, `theorem_3_3_limsup` for a lattice family (admissible systems with at least one layer), and the three bounds of Theorem 3.3(4) for at least one particle in every system. The proofs do not need these hypotheses.
- **The hypotheses can hold.** `example_lattice_hypotheses` proves that there is an admissible lattice family with order `m` in `(0, 1)`, with `K = 0` and with finite limiting dissipation. The proof takes zero drift and a density proportional to `exp(s_{j,1})` for every spin. In general this density is not stationary (it is at the field `h = D`), and the lattice bounds do not ask for it.
- Sections 4 and 5 of the paper report simulations and numerical benchmarks. They are not formalized.
