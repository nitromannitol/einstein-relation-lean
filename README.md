# Quantitative Einstein relation for reversible diffusions in a random environment

[![CI](https://github.com/nitromannitol/einstein-relation-lean/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/einstein-relation-lean/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/einstein-relation-lean/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/einstein-relation-lean/actions/workflows/comparator.yml)

A Lean 4 formalization of the paper

> Ahmed Bou-Rabee and Ruizhe Xu,
> [*Quantitative Einstein relation for reversible diffusions in a random environment*](https://arxiv.org/abs/2605.26082),
> arXiv:2605.26082.

All twenty-one numbered results of the paper are stated and proved in Lean, for every random
environment that satisfies Assumptions 1.1 and 1.2 of the paper. The proofs have no `sorry` and use
only the standard axioms. The results of other works that the proofs use are proved in Lean as well,
so nothing beyond the setting of the paper is assumed.

The paper's source, bibliography, figure and PDF are in [`paper/`](paper/).

## Two versions of the paper

The repository holds two formalizations. Each is a separate Lake project with its own toolchain and
workflows.

- **Current version** (this directory, Lean v4.35.0-rc2): the expansion of the velocity through the
  critical order `d + 1` (Theorem 1.1) and every other numbered result. The rest of this file
  describes it.
- **First version** ([`first-version/`](first-version/), Lean v4.26.0): the first version of the
  paper, whose main result is the quantitative Einstein relation `|ℓ_X(λ)/λ − Σ_X e₁| ≤ Cλ` and its
  optimality. Its theorems take results from the literature as explicit hypotheses;
  [`first-version/README.md`](first-version/README.md) lists them.

## The paper

A particle diffuses in a random medium in `ℝᵈ`, `d ≥ 2`. The medium is a random symmetric matrix
field `a₀` and a random potential `V`. Without force, the particle is the reversible diffusion with
generator

> `𝓛⁰ f = ½ e^{2V} ∇·(e^{−2V} a₀ ∇f)`.

A force `λ ∈ ℝ` in the direction `e₁` adds the drift `λ a₀ e₁`, giving the generator
`𝓛^λ f = 𝓛⁰ f + λ a₀ e₁·∇f`. Write `X^λ` for this diffusion started at the origin.

The hypotheses on the medium are the following.

- **Assumption 1.1.** Almost surely, `a₀` is symmetric with `Λ₀⁻¹|ξ|² ≤ ξ·a₀(x)ξ ≤ Λ₀|ξ|²`,
  `|V| ≤ Λ₀`, and `a₀` and `V` are `Λ₀`-Lipschitz. The law of `(a₀, V)` is invariant under
  translations, and its restrictions to two sets at distance more than `r₀` are independent.
- **Assumption 1.2.** Almost surely, `a₀` and `V` are smooth, and their derivatives of order `k` are
  bounded by deterministic constants `Λ_k`.

The *structural data* are `𝒟 = (d, Λ₀, r₀, (Λ_k)_{k ≥ 1})`.

Without force, the particle satisfies an invariance principle: `εX⁰(ε⁻²t)` converges to a Brownian
motion with a deterministic covariance matrix `Σ_X`, the *diffusivity*. For `λ ≠ 0` the particle has
a deterministic *velocity* `ℓ_X(λ) = lim X^λ(t)/t`. The *Einstein relation* says that the mobility
`ℓ_X(λ)/λ` tends to `Σ_X e₁` as `λ → 0`. The paper expands the velocity in `λ` up to the first
order at which the expansion stops being a polynomial.

Let `ω(s) = exp(−√(log(1/s)))`, and let `S_d(λ) = λ^{d+1} log(1/|λ|)` for even `d` and
`S_d(λ) = λ|λ|ᵈ` for odd `d`.

**Theorem 1.1.** For every `d ≥ 2` and structural data `𝒟` there are `C < ∞` and
`λ_* ∈ (0, e⁻¹]` with the following property. Every law satisfying Assumptions 1.1 and 1.2 has
deterministic vectors `b₁, …, b_{d+1}, c` with `b₁ = Σ_X e₁` and `Σⱼ |bⱼ| + |c| ≤ C`, such that for
`0 < |λ| ≤ λ_*`

> `|ℓ_X(λ) − Σ_{j=1}^{d+1} bⱼ λʲ − c S_d(λ)| ≤ C |λ|^{d+1} ω(|λ|)`.

**Theorem 1.2.** Under Assumptions 1.1 and 1.2 there are `C` and `λ_* > 0`, depending only on `𝒟`,
such that `|ℓ_X(λ)/λ − Σ_X e₁| ≤ Cλ` for `0 < λ ≤ λ_*`.

**Proposition 7.1.** The order of Theorem 1.2 is optimal. For every `d ≥ 2` there are smooth
environments satisfying both assumptions and `c₀ > 0` with
`((ℓ_X(λ)/λ − Σ_X e₁)·e₁)/λ → c₀` as `λ ↓ 0`.

## The main theorems in Lean

Each numbered result is stated in its own file under [`EinsteinFull/Frozen/`](EinsteinFull/Frozen/),
and [`EinsteinFull/MainTheorems.lean`](EinsteinFull/MainTheorems.lean) imports all of them. Their only
hypotheses are the setting of the paper.

| Paper | Lean declaration | File |
| --- | --- | --- |
| Theorem 1.1 | `EinsteinFull.Frozen.uniform_small_force_expansion` | [`UniformSmallForceExpansion.lean`](EinsteinFull/Frozen/UniformSmallForceExpansion.lean) |
| Theorem 1.2 | `EinsteinFull.Frozen.mobility_rate` | [`MobilityRate.lean`](EinsteinFull/Frozen/MobilityRate.lean) |
| Proposition 7.1 | `EinsteinFull.Frozen.sharp_example` | [`SharpExample.lean`](EinsteinFull/Frozen/SharpExample.lean) |

How to read the statements:

- A law satisfying Assumption 1.1 is a structure `EinsteinRelation.EnvironmentLaw d Λ₀ r₀`.
  Assumption 1.2 is `EinsteinFull.HasSmoothBounds D Q`, and the structural data `𝒟` are
  `EinsteinFull.StructuralData d`.
- The diffusion is given by its martingale problem. A family `P` of path laws satisfies
  `EinsteinFull.IsSignedPhysicalFamily` when, for every force `λ` and almost every environment, the
  law started at the origin solves the martingale problem of `𝓛^λ`.
- The diffusivity and the velocity are defined by their limit properties, `HasDiffusivity` and
  `HasQuenchedVelocity`. The theorems hold for every such family `P`, every diffusivity and every
  velocity.
- The constants `C` and `λ_*` are chosen from `𝒟` before the law. In Theorem 1.1 the coefficients
  `bⱼ` and `c` are chosen from the law before the diffusion and the force. The term `S_d(λ)` is
  `EinsteinFull.criticalVelocityTerm`, and `ω` is `EinsteinFull.expansionModulus`.

## All numbered results

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Theorem 1.1 | `EinsteinFull.Frozen.uniform_small_force_expansion` | The expansion of the velocity through order `d + 1`, with the critical term `c S_d(λ)` and error `C\|λ\|^{d+1} ω(\|λ\|)`. |
| Theorem 1.2 | `EinsteinFull.Frozen.mobility_rate` | The quantitative Einstein relation `\|ℓ_X(λ)/λ − Σ_X e₁\| ≤ Cλ`. |
| Proposition 2.1 | `EinsteinFull.Frozen.response` | Exact response: the resolvent averages `ν_{λ,s}` and the velocity through time correlations of local fields. |
| Lemma 3.1 | `EinsteinFull.Frozen.environmental_factorization` | Environmental factorization at the first regeneration time. |
| Lemma 3.2 | `EinsteinFull.Frozen.uniform_lattice_renewal` | The uniform lattice renewal estimate and exponential moments of the regeneration times. |
| Proposition 3.3 | `EinsteinFull.Frozen.local_mixing` | Covariance mixing: `\|𝔼[F P_t^λ G]\| ≤ C e^{CA − cλ²t} ‖F‖_p ‖G‖_p` for fields measurable in `B_{A/\|λ\|}`. |
| Proposition 3.4 | `EinsteinFull.Frozen.correlation_tail` | Exponential tail of the time correlations of the commutator and the clock. |
| Proposition 4.1 | `EinsteinFull.Frozen.gauge` | The unitary gauge `U_λ f = e^{λx₁} f` and the conjugated forced generator. |
| Proposition 4.2 | `EinsteinFull.Frozen.forced_scalar_decay` | Decay of forced scalar fields in `Lᵖ`, `2 ≤ p < ∞`. |
| Lemma 4.3 | `EinsteinFull.Frozen.forced_local_estimates` | Local estimates with force for the evolved endpoints. |
| Lemma 4.4 | `EinsteinFull.Frozen.forced_weak_flux` | The centered weak flux of the forced solution. |
| Proposition 5.1 | `EinsteinFull.Frozen.covariance_scaling` | The joint covariance of the commutator and the clock: a white-noise limit with a power rate. |
| Proposition 6.1 | `EinsteinFull.Frozen.forced_comparison` | Comparison with the homogeneous drift–diffusion under force. |
| Proposition 6.2 | `EinsteinFull.Frozen.late_force_replacement` | Late force replacement. |
| Lemma 6.3 | `EinsteinFull.Frozen.finite_time_unforced_commutator` | The finite-time unforced commutator. |
| Lemma 6.4 | `EinsteinFull.Frozen.late_homogeneous_propagation` | Late homogeneous propagation. |
| Proposition 6.5 | `EinsteinFull.Frozen.endpoint_comparison` | Endpoint comparison at the late intermediate time. |
| Proposition 6.6 | `EinsteinFull.Frozen.correlation_profile` | The Gaussian profile `t^{−1−d/2}(u₀ + u₂z²)e^{−γz²}` of the correlations, `z = λ√t`. |
| Proposition 6.7 | `EinsteinFull.Frozen.kernel_integration` | Integration of the correlation kernel: the ordinary coefficients and the critical term. |
| Proposition 7.1 | `EinsteinFull.Frozen.sharp_example` | Smooth environments for which `((ℓ_X(λ)/λ − Σ_X e₁)·e₁)/λ → c₀ > 0`. |
| Lemma A.1 | `EinsteinFull.Frozen.regeneration_factorization` | Regeneration factorization for supports growing on the scale `\|λ\|⁻¹`. |

<a id="literature-inputs"></a>

## Results of other works

The proofs use results of four works: AKM, S. Armstrong, T. Kuusi and J.-C. Mourrat, *Quantitative
Stochastic Homogenization and Large-Scale Regularity*, Springer, 2019; GMP, N. Gantert, P. Mathieu
and A. Piatnitski, Comm. Pure Appl. Math. 65 (2012), 187–228; DFGW, A. De Masi, P. A. Ferrari,
S. Goldstein and W. D. Wick, J. Stat. Phys. 55 (1989), 787–855; and Bass, R. F. Bass, *Diffusions
and Elliptic Operators*, Springer, 1997. Each result is stated in
[`EinsteinFull/External/`](EinsteinFull/External/), with its source in the docstring, and proved in
Lean. The last seven are proved from the formalization of the book of Armstrong, Kuusi and Mourrat
in [Quantitative-Stochastic-Homogenization](https://github.com/nitromannitol/Quantitative-Stochastic-Homogenization),
a pinned dependency; the others are proved here.

| Source | Lean theorem | Content |
| --- | --- | --- |
| DFGW, Theorem 2.2 | `EinsteinFull.External.dfgw_invariance` | The invariance principle for the unforced diffusion. |
| GMP, Section 2.3 and Proposition 5.9 | `EinsteinFull.External.gmp_velocity` | The deterministic velocity, with positive component along the force. |
| GMP, Lemma 5.8 | `EinsteinFull.External.gantert_regeneration_tail_holds` | The no-return bound and the exponential tail of the first regeneration time. |
| Bass, Chapter VI, Theorem 4.3 | `EinsteinFull.External.bass_continuous_elliptic_well_posed` | Well-posedness of the martingale problem with a continuous elliptic diffusion matrix and a bounded drift. |
| AKM, Lemma 3.17, Lemma 6.1 and Proposition 6.2 | `EinsteinFull.External.akm_sublinear_correctors` | Sublinearity of the correctors, existence of the flux corrector and its oscillation bound. |
| AKM, Proposition 5.14 | `EinsteinFull.External.akm_white_noise_exists` | Existence of scalar white noise. |
| AKM, Theorem 4.1, (4.2) | `EinsteinFull.External.akm_averaged_corrector` | Spatial averages of the corrector gradient on the scale `r` are `O_1(C r^{−d/2})`. |
| AKM, Lemma 5.24 | `EinsteinFull.External.akm_coarsened_coefficient_estimates` | Bounds on the coarsened coefficients and the flux defect. |
| AKM, (5.85) | `EinsteinFull.External.akm_localized_energy` | Localization of the energy `J₁`. |
| AKM, (4.126) | `EinsteinFull.External.akm_negative_sobolev` | Negative Sobolev bounds on the corrector gradient and the centered flux. |
| AKM, Lemma 5.29 (i) | `EinsteinFull.External.akm_block_clt` | The centered block averages of the localized energy over a cube of side `R` are `O_s(C R^{−d/2})`. |
| AKM, Lemma 5.29 (ii) | `EinsteinFull.External.akm_block_boundary` | Over a boundary layer of width `R^β`, they are `O_s(C R^{−d/2−(1−β)/2})`. |
| AKM, Lemma 5.29 (iii) | `EinsteinFull.External.akm_block_change` | Changing the inner scale from `R^η` to `r` changes them by `O_s(C R^{−d/2−ε})`. |

Some of these are stated in the form that the proofs use. For example, four results of AKM are
stated with stochastic exponent `s = 1`, where the book has every `0 < s < 2`. [`CORRESPONDENCE.md`](CORRESPONDENCE.md) records each such difference and each place
where a Lean proof departs from the source.

## Corrections

The Lean statements follow the paper in [`paper/main.tex`](paper/main.tex).

The formalization found an error in a cited work. The energy bound (4.4) of AKM, Theorem 4.1, fails as
printed, with its constant chosen before the law, for a planar law of unit range of dependence. The
paper cites (4.4) for moment bounds in the proof of Proposition 5.1. Those bounds are true, and the
Lean proof obtains them from the bound (4.2) instead. [`CORRESPONDENCE.md`](CORRESPONDENCE.md) gives
the counterexample.

## Scope

- **The diffusion.** The diffusion is specified by its martingale problem, and no stochastic
  differential equation appears. The statements do not assert that the velocity and the diffusivity
  exist; they hold for every velocity and diffusivity with the defining limit properties.
- **Sections 3 to 6.** Their results are stated, as in the paper, under both assumptions.
- **Norms.** Vectors and matrices are measured in the Euclidean norm and the Euclidean operator norm.
- **Total functions.** Lean's real-valued definitions are total: division by zero, `Real.log 0` and
  non-integrable integrals have conventional values. So the analytic statements carry their
  positivity, integrability and measurability hypotheses explicitly.

## Checking the proofs

- **No `sorry`.** The library has none, and it declares no `axiom`. Each of the three comparator
  challenges under [`EinsteinFullAudit/`](EinsteinFullAudit/) contains one intentional `sorry`, which
  the matching solution proves.
- **Standard axioms only.** [`EinsteinFullAudit/Axioms.lean`](EinsteinFullAudit/Axioms.lean) prints
  the axioms of the twenty-one numbered results. [`scripts/check_axioms.py`](scripts/check_axioms.py)
  fails on any axiom other than `propext`, `Classical.choice` and `Quot.sound`, on `sorryAx`, and on a
  missing report.
- **Independent check of the statements.** Theorems 1.1 and 1.2 and Proposition 7.1 each have a
  comparator pair in [`EinsteinFullAudit/`](EinsteinFullAudit/). The challenge restates the result
  using mathlib alone, with a shared vocabulary that restates every definition the statement uses
  under its library name. The solution proves it from the library.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the statements and
  every definition agree, that only the standard axioms are used, and replays the proof through
  independent implementations of the Lean kernel. See
  [`EinsteinFullAudit/README.md`](EinsteinFullAudit/README.md).
- **Continuous integration.** The **CI** workflow builds the library and checks the axiom reports.
  The **Comparator audit** workflow runs the three pairs after each successful CI run on `main`. The
  first version has its own two workflows.

The library has 3,279 Lean files with 794,065 lines (`EinsteinFull/`, `EinsteinFull.lean` and
`vendor/`), built on mathlib and the libraries below.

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
- [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at `721505023bc12a20241c73449ec33339fcf4555f`;
- [Quantitative-Stochastic-Homogenization](https://github.com/nitromannitol/Quantitative-Stochastic-Homogenization) at `8ffd2793799b2ce352ff91cbe1eaaa1343197822`.

To reproduce the axiom reports:

```bash
lake env lean EinsteinFullAudit/Axioms.lean 2>&1 | tee .lake/axioms-audit.log
python3 scripts/check_axioms.py .lake/axioms-audit.log
```

To build the paper, run `latexmk -pdf main.tex` in [`paper/`](paper/).

## Running the comparators

Each comparator pair has a configuration `EinsteinFullAudit/<Pair>/comparator.json`. To run the
three pairs locally with the tools bundled with the pinned Lean toolchain:

```bash
./scripts/run_comparators.sh --palomar
```

This needs `bubblewrap` and, on Linux, a memory-mapping limit of at least 131072
(`sudo sysctl -w vm.max_map_count=262144`). Logs are kept under `.lake/comparator-logs/`.

## Repository layout

```text
EinsteinFull.lean          the root module
EinsteinFull/
  MainTheorems.lean        imports the twenty-one numbered results
  Frozen/                  the statements of the numbered results and the definitions they use
  Proofs/                  the proofs of the numbered results
  External/                the results of other works that the proofs use, and their proofs
  Blueprint/, Closures/    the steps of the proofs in the paper and their composition
  Calculus/, Work/, Regeneration/, PhysicalRegeneration/, StroockVaradhan/, Homogenization/,
  WhiteNoise/              supporting theory
vendor/EinsteinRelation/   the shared library: environments, diffusions, generators
EinsteinFullAudit/         the axiom report and the comparator pairs, with their vocabulary
paper/                     the paper: source, bibliography, figure, PDF
CORRESPONDENCE.md          where a result of another work is stated or proved differently from its source
scripts/                   the axiom check and the comparator runner
first-version/             the first version: a separate Lake project (Lean v4.26.0)
```

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude) and OpenAI (GPT)
and, for some auxiliary lemmas, Mistral (Leanstral), under the direction of the authors. Every proof
is checked by the Lean kernel. The models, tooling and review process are disclosed in
[`formalization.yaml`](formalization.yaml), following the
[mathlib-initiative](https://github.com/mathlib-initiative/formalization.yaml) standard.

## Authors and citation

The paper and the Lean development are by **Ahmed Bou-Rabee** and **Ruizhe Xu**. To cite them, use
[`CITATION.cff`](CITATION.cff).

## License

The Lean development is licensed under the Apache License 2.0; see [`LICENSE`](LICENSE). The paper in
[`paper/`](paper/) is included with its authors' permission; its publication licence is not set by
this software licence.
