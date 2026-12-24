<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-23-000090](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000090&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_nonequilibrium-mermin-wagner-dissipation-floor/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: 2D Flocks and Spins Beat Mermin–Wagner (1966) Only Above an Exact Dissipation Floor

This folder proves Theorems 3.1, 3.3, 3.5, 3.6 and 3.7, Lemma 3.2 and Corollary 3.4 of the paper. The paper's link is on the front page of this repository.

- **No outside result is assumed.** All proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The facts that the paper quotes without proof, such as the asymptotics of the Green's function of the square lattice, are proved here too.
- **The objects are the real ones:** spins on spheres with the surface measure, a density, its probability current, the Fourier observables, and limits of sequences of finite systems.
- **One statement has a more detailed hypothesis than the first version of the paper (December 20, 2026).** In Theorem 3.6(2) on hard-core domains that version asks for a pointwise no-flux condition on the boundary. This condition says nothing useful at points where several particles touch. The Lean theorem `theorem_3_6_2_hard` assumes the following instead: the core diameter is less than half the side of the box, the positional current is bounded, it extends continuously to every configuration with exactly one contact, and it has no normal component there. In the final integral the angles are integrated first. So Lean does not prove that part as the first version prints it. Version 2 of the paper prints the condition that Lean uses. The full torus and Theorem 3.6(1) are not affected.
- **One more hypothesis is not printed in the first version of the paper.** In Theorem 3.6(2) the balance for the positional entropy production (`theorem_3_6_2_total`) assumes that the positional velocity is square integrable. Version 2 prints it.
- **The hypotheses can hold.** `example_lattice_hypotheses` proves that the hypotheses of the lattice bounds in Theorem 3.3 hold together for a family with order. In general the density in the proof is not stationary (it is at the field `h = D`), and the bounds do not ask for it.
- The simulations and the numerical benchmarks of Sections 4 and 5 are not part of the formalization.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` lists the numbered results and their parts, each with its Lean theorem. The one file with open proofs is `RegistryChallenge.lean`. It states the main theorems for an independent check with `lake comparator`.

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the library, the challenge and the solution, and compares the axiom reports with `AUDIT.md`. It ends with `PASS Build, source scan and mapped declaration audit.` The comparator checks that the library proves exactly the statements of `RegistryChallenge.lean`. It ends with `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
