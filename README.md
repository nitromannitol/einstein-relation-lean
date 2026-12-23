# Quantitative Einstein relation for reversible diffusions in a random environment

[![CI](https://github.com/nitromannitol/einstein-relation-lean/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/einstein-relation-lean/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/einstein-relation-lean/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/einstein-relation-lean/actions/workflows/comparator.yml)

A Lean 4 formalization of the paper

> Ahmed Bou-Rabee and Ruizhe Xu,
> [*Quantitative Einstein relation for reversible diffusions in a random environment*](https://arxiv.org/abs/2605.26082),
> arXiv:2605.26082.

A reversible diffusion in a stationary random medium acquires a velocity under a small constant force $\lambda$.
The Einstein relation identifies the linear term in the velocity with the diffusivity of the unforced particle. The paper gives the expansion through order $d+1$.
Lean proves all twenty-one numbered results. The paper assumes a uniformly elliptic coefficient field and bounded potential with a finite range of dependence, and uniform bounds on their derivatives.
These are the results of the paper in [`paper/`](paper/). Lean also proves the numbered results of a
revised version of the paper, whose text is not in this repository.

## Which statements belong to which text

- **The paper in [`paper/`](paper/).** Its twenty-one numbered results are stated in
  [`EinsteinFull/Frozen/`](EinsteinFull/Frozen/), and
  [`EinsteinFull/MainTheorems.lean`](EinsteinFull/MainTheorems.lean) imports them with their proofs.
  The comparator pairs `UniformSmallForceExpansion`, `MobilityRate` and `SharpExample` belong to this
  text. The sections "The paper", "The main theorems in Lean" and "All numbered results" below are
  about this text only, and so are the numbers of the results in this README.
- **The revised version of the paper.** Its text is not in this repository. Its numbered results are
  stated in [`EinsteinFull/Dec19/Statements.lean`](EinsteinFull/Dec19/Statements.lean), and
  [`EinsteinFull/Dec19/Closing.lean`](EinsteinFull/Dec19/Closing.lean) contains a proof of each. The
  comparator pair `Dec19` belongs to this text and states every theorem of `Closing.lean`. The section
  "The revised version" below is about this text only.

Some results of the two texts have similar names in Lean, for example `Frozen.local_mixing` and
`Dec19.Closing.localMixing`. They are different statements.

## The revised version

The files are in [`EinsteinFull/Dec19/`](EinsteinFull/Dec19/). The file
[`Statements.lean`](EinsteinFull/Dec19/Statements.lean) contains the numbered results of the revised
version and some facts used between them, each as a definition `… : Prop`, with the definitions they
need in [`Definitions.lean`](EinsteinFull/Dec19/Definitions.lean). Such a definition states a result
and does not prove it. A result is proved when there is a theorem whose type is this proposition.

Every numbered result of the revised version has such a theorem, and
[`Closing.lean`](EinsteinFull/Dec19/Closing.lean) lists them in the order of the text. The files
are part of the default target; `lake build EinsteinFull.Dec19.Closing` builds these theorems and
what they need. [`ClosingAudit.lean`](EinsteinFull/Dec19/ClosingAudit.lean) checks when it is built
that they use no axioms other than `propext`, `Classical.choice` and `Quot.sound`. The axiom report
in [`EinsteinFullAudit/Axioms.lean`](EinsteinFullAudit/Axioms.lean) contains them too.

The statement on the solution for the localized coefficients gives a measurable value of this
solution at the centre of the localization. The theorem `localizedSolution_everywhere` in
[`LocalizedSolutionEverywhere.lean`](EinsteinFull/Dec19/LocalizedSolutionEverywhere.lean) proves the
same with a measurable value at every point; the axiom report contains it as well.

[`ReflectionSymmetry.lean`](EinsteinFull/Dec19/ReflectionSymmetry.lean) contains a consequence of the
expansion for environments whose law is invariant under the reflection `x ↦ -x`, which the revised
version mentions in its introduction. The velocity is then an odd function of the force, the coefficients of
its even powers in the expansion vanish, and the velocity divided by the force differs from the
diffusivity in the direction of the force by at most a constant times `λ² log (1 / |λ|)` in dimension
two and `λ²` in higher dimensions. The axiom report contains these three theorems.

[`NoTaylorExpansion.lean`](EinsteinFull/Dec19/NoTaylorExpansion.lean) contains a consequence of the
expansion in odd dimension `d`, also mentioned in that introduction. If the coefficient of the
critical term is not zero, then no polynomial of degree at most `d + 1` approximates the velocity up
to `o(λ^(d+1))` as `λ` tends to zero from both sides. Whether the coefficient is zero is not decided
here. The axiom report contains the two theorems of this file.

[`MainTheorem.lean`](EinsteinFull/Dec19/MainTheorem.lean) derives the expansion of the velocity and
the mobility estimate from the profile and the tail of the correlation kernels. The profile rests on
`smoothedFluxDecay_proved`, `covarianceScaling_proved` and `fieldComparison_proved`, the tail on
`localizedSolution_proved` and `localMixing_proved`. All these proofs use lemmas from the
proofs for the paper in `paper/`, and some of their steps are theorems of that paper.

For some results the main part of the proof is a theorem of the paper in `paper/`, adapted to the
statement of the revised version: `correlationRepresentation_proved`, `evolvedFieldAnalytic_proved`,
`localEnergy_proved`, `localMixing_proved`, `regenerationFactorization`, `renewalMoment_proved` and
`sharpExample_proved`.

The theorems of `Root.lean`, `ClosingFromProfileTail.lean`, `ClosingFromEstimates.lean`,
`VelocityFamilyCorollary.lean`, `CorrelationProfileFromFields.lean` and
`CorrelationTailFromLocalMixing.lean` have statements of `Statements.lean` as hypotheses; they show
how the results follow from each other.

The expansion of the velocity, the mobility estimate and the example for the optimal order are also
theorems of the paper in `paper/`. `velocityExpansion_proved`, `mobilityRate_proved` and
`sharpExample_proved` restate them and are not new proofs.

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
a deterministic *velocity* `ℓ_X(λ) = lim X^λ(t)/t`. The *Einstein relation* says that the *mobility*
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

The companion [`exists_physical_einstein_family`](EinsteinFull/Proofs/PhysicalEinsteinFamily.lean)
constructs one signed physical diffusion family for each smooth environment law. Its unforced
diffusivity and quenched velocities give the expansion and mobility bounds on the same family,
including the mobility estimate at negative force.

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
| Lemma 3.2 | `EinsteinFull.Proofs.uniform_lattice_renewal_with_summability` | The uniform lattice renewal estimate, exponential moments of the regeneration times, and convergence of the defining series with mean at least two. |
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

The reduced regeneration results use Assumption 1.1. The companion for Lemma A.1 is
`EinsteinFull.Proofs.exists_reduced_regeneration_factorization_of_environmentLaw`. It supplies the
split coupling, positive no-return probability, and both factorization identities on the same laws.
For Lemma 3.1, `EinsteinFull.Proofs.environmental_factorization_of_environmentLaw` gives the
first-slice identity and a local version of the restricted past kernel for each terminal point.
For Lemma 3.2, `EinsteinFull.Proofs.uniform_lattice_renewal_of_environmentLaw` supplies the coupling,
the exponential bounds, and convergence of both defining series, with mean at least two.
For Proposition 3.3, `EinsteinFull.Proofs.forced_evolution_local_mixing_of_environmentLaw`
gives growing-support covariance mixing for the canonical reduced evolution under Assumption 1.1.
The constant in the decay rate is uniform in the support radius.

The proofs also use results of De Masi, Ferrari, Goldstein and Wick, of Gantert, Mathieu and Piatnitski,
of Bass, and of Armstrong, Kuusi and Mourrat. All are proved in [`EinsteinFull/External/`](EinsteinFull/External/),
and [`CORRESPONDENCE.md`](CORRESPONDENCE.md) records where a proof differs from its source.

## Corrections

The statements in `EinsteinFull/Frozen/` follow the paper as written in [`paper/`](paper/).

The formalization found an error in a cited work: the energy bound (4.4) of Theorem 4.1 of
Armstrong, Kuusi and Mourrat fails as printed for a planar law of unit range of dependence, and
[`CORRESPONDENCE.md`](CORRESPONDENCE.md) gives the counterexample. The paper cites (4.4) for true
moment bounds in the proof of Proposition 5.1, and the Lean proof obtains them from the bound (4.2)
instead.

## Scope

- **Three versions.** This directory formalizes the paper in `paper/` and the revised version, whose
  text is not here (Lean v4.35.0-rc2).
  [`first-version/`](first-version/) is a separate Lake project (Lean v4.26.0) with its own
  workflows. It formalizes the first version of the paper, whose main result is the quantitative
  Einstein relation `|ℓ_X(λ)/λ − Σ_X e₁| ≤ Cλ` and its optimality. Its theorems take results from
  the literature as explicit hypotheses, which [`first-version/README.md`](first-version/README.md)
  lists.
- **The diffusion.** The diffusion is specified by its martingale problem, and no stochastic
  differential equation appears. The main theorems do not assert that the velocity and the diffusivity
  exist; they hold for every velocity and diffusivity with the defining limit properties.
- **Sections 3 to 6 of the paper in `paper/`.** Their results are stated, as in the paper, under both
  assumptions.
- **Norms.** Vectors and matrices are measured in the Euclidean norm and the Euclidean operator norm.
- **Total functions.** Lean's real-valued definitions are total: division by zero, `Real.log 0` and
  non-integrable integrals have conventional values. So the analytic statements carry their
  positivity, integrability and measurability hypotheses explicitly.

## Checking the proofs

- **No `sorry`.** The library has none, and it declares no `axiom`. The comparator
  challenges under [`EinsteinFullAudit/`](EinsteinFullAudit/) contain one intentional `sorry` for each
  theorem that they state, and the matching solution proves that theorem.
- **Standard axioms only.** [`EinsteinFullAudit/Axioms.lean`](EinsteinFullAudit/Axioms.lean) prints
  the axioms of the twenty-one numbered results, the strengthened renewal theorem, the theorems of
  `EinsteinFull/Dec19/Closing.lean` and six further theorems on the revised version. [`scripts/check_axioms.py`](scripts/check_axioms.py)
  fails on any axiom other than `propext`, `Classical.choice` and `Quot.sound`, on `sorryAx`, and on a
  missing report.
- **Independent check of the statements.** Theorems 1.1 and 1.2 and Proposition 7.1 each have a
  comparator pair in [`EinsteinFullAudit/`](EinsteinFullAudit/), and a fourth pair states the 25
  theorems of the revised version. A challenge restates results using mathlib alone, with a shared
  vocabulary that restates every definition that the statements use under its library name. The
  solution proves them from the library.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the statements and
  every definition agree, that only the standard axioms are used, and replays the proof through
  independent implementations of the Lean kernel. See
  [`EinsteinFullAudit/README.md`](EinsteinFullAudit/README.md).
- **Continuous integration.** The **CI** workflow builds the library and checks the axiom reports.
  The **Comparator audit** workflow runs the four pairs after each successful CI run on `main`. The
  first version has its own two workflows.

The library has 3,417 Lean files with 833,938 lines (`EinsteinFull/`, `EinsteinFull.lean` and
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
- [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at `4813e841be22ce80bb1ad2d24ba606a63eb98b8a`;
- [Quantitative-Stochastic-Homogenization](https://github.com/nitromannitol/Quantitative-Stochastic-Homogenization) at `8ffd2793799b2ce352ff91cbe1eaaa1343197822`.

To reproduce the axiom reports:

```bash
lake env lean EinsteinFullAudit/Axioms.lean 2>&1 | tee .lake/axioms-audit.log
python3 scripts/check_axioms.py .lake/axioms-audit.log
```

To build the paper, run `latexmk -pdf main.tex` in [`paper/`](paper/).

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
  Dec19/                   the statements and proofs of the revised version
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

The Lean library, software, documentation and included paper are distributed under the
[Apache License 2.0](LICENSE). Cited third-party works and dependencies retain their own licenses.
