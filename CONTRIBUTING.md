# Working with the repository

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain is pinned in
[`lean-toolchain`](lean-toolchain), and Lake fetches the dependencies.

```bash
lake exe cache get   # prebuilt mathlib
lake build
```

The source dependencies have no prebuilt cache, so the first build compiles them as well as the
library. They are public repositories, pinned in [`lake-manifest.json`](lake-manifest.json):

- [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess) at `666cda029098a1106914fc9fa7abd1727573284a`;
- [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining) at `310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be`;
- [HighContrastHomogenization](https://github.com/scottnarmstrong/HighContrastHomogenization) at `7a13dbcd8d6609264a713373f5c69ceeac870472`;
- [EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean) at `1e29da02bcc6e3c2359a5b8e0559e76d02ec4002`;
- [SuperdiffusionCLT](https://github.com/scottnarmstrong/SuperdiffusionCLT) at `86a3370af08834e804bbb307b6f10e9157036dbe`;
- [subdiffusive-process](https://github.com/nitromannitol/subdiffusive-process) at `4c6b8fa60357a07fd5713e5104a6cc70f8e432dc`;
- [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at `4813e841be22ce80bb1ad2d24ba606a63eb98b8a`;
- [Quantitative-Stochastic-Homogenization](https://github.com/nitromannitol/Quantitative-Stochastic-Homogenization) at `8ffd2793799b2ce352ff91cbe1eaaa1343197822`.

To reproduce the axiom reports:

```bash
lake env lean EinsteinFullAudit/Axioms.lean 2>&1 | tee .lake/axioms-audit.log
python3 scripts/check_axioms.py .lake/axioms-audit.log
```

To build the paper, run `latexmk -pdf main.tex` in [`paper/`](paper/).

## Checks

[`EinsteinFullAudit/Axioms.lean`](EinsteinFullAudit/Axioms.lean) prints the axioms of the audited theorems, and
[`scripts/check_axioms.py`](scripts/check_axioms.py) fails on any axiom other than `propext`, `Classical.choice` and
`Quot.sound`, on `sorryAx`, and on a missing report. [`ClosingAudit.lean`](EinsteinFull/Dec19/ClosingAudit.lean) checks
the axioms of the theorems of `Closing.lean` when it is built.

There are four comparator pairs in [`EinsteinFullAudit/`](EinsteinFullAudit/README.md). `Dec19` states the 25 theorems
of `EinsteinFull/Dec19/Closing.lean`; `UniformSmallForceExpansion`, `MobilityRate` and `SharpExample` belong to the
earlier text in `paper/`. Each challenge file contains one intentional `sorry` for each theorem that it states, and the
matching solution proves that theorem. The **CI** workflow builds the library and checks the axiom report; the
**Comparator audit** workflow runs the four pairs after each successful CI run on `main`. The project in
`first-version/` has its own two workflows.

## Running the comparators

Each comparator pair has a configuration `EinsteinFullAudit/<Pair>/comparator.json`. To run the
four pairs locally with the tools bundled with the pinned Lean toolchain:

```bash
./scripts/run_comparators.sh --palomar
```

This needs `bubblewrap` and, on Linux, a memory-mapping limit of at least 131072
(`sudo sysctl -w vm.max_map_count=262144`). Logs are kept under `.lake/comparator-logs/`.

## Repository layout

```text
EinsteinFull.lean          the root module
EinsteinFull/
  MainTheorems.lean        imports the twenty-one numbered results of the paper in paper/
  Frozen/                  the statements of these results and the definitions they use
  Proofs/                  the proofs of these results
  Dec19/                   the statements and proofs of the revised version (the theorems of the README)
  External/                the results of other works that the proofs use, and their proofs
  Blueprint/, Closures/    the steps of the proofs in the paper and their composition
  Calculus/, Work/, Regeneration/, PhysicalRegeneration/, StroockVaradhan/, Homogenization/,
  WhiteNoise/              supporting theory
vendor/EinsteinRelation/   the shared library: environments, diffusions, generators
EinsteinFullAudit/         the axiom report and the comparator pairs, with their vocabulary
paper/                     an earlier text of the paper: source, bibliography, figure, PDF
CORRESPONDENCE.md          where a result of another work is stated or proved differently from its source
scripts/                   the axiom check and the comparator runner
first-version/             the first version: a separate Lake project (Lean v4.26.0)
```
