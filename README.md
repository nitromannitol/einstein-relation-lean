# Quantitative Einstein relation for reversible diffusions in a random environment

[![CI](https://github.com/nitromannitol/einstein-relation-lean/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/einstein-relation-lean/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/einstein-relation-lean/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/einstein-relation-lean/actions/workflows/comparator.yml)

A Lean 4 formalization of results of the paper

> Ahmed Bou-Rabee and Ruizhe Xu,
> *Quantitative Einstein relation for reversible diffusions in a random environment*.

The main Lean project follows the [revised paper](paper/main.pdf) ([LaTeX source](paper/main.tex)).
The [separate first-version project](first-version/) follows the [original paper](first-version/paper/main.pdf) ([arXiv:2605.26082v1](https://arxiv.org/abs/2605.26082v1)).

**The model.** A particle diffuses in a stationary random medium in `ℝᵈ`, `d ≥ 2`, with a finite range of dependence.
A small constant force `λ` in the direction `e₁` gives it a deterministic velocity `ℓ_X(λ)`. Without force the particle
behaves on large scales like a Brownian motion with a covariance matrix `Σ_X`, the diffusivity.

**The question.** The Einstein relation says that `ℓ_X(λ)/λ` tends to `Σ_X e₁` as the force tends to zero. How fast, and
what is the expansion of the velocity in powers of the force?

**The answer proved here.** The velocity is a polynomial in `λ` of degree `d + 1`, plus one non-polynomial term of order
`|λ|^(d+1)` (with a logarithm in even dimension), plus an error of smaller order. In particular
`|ℓ_X(λ)/λ − Σ_X e₁| ≤ C|λ|` in every dimension `d ≥ 2`, and the order `|λ|` cannot be improved. Nothing from the
literature is assumed.

## The theorems

### The medium and the diffusion

The medium is a random pair `(a, V)`: a field `a` of symmetric `d × d` matrices and a potential `V` on `ℝᵈ`. Fix
*structural data* `𝒟 = (d, Λ₀, r₀, (Λ_k)_{k ≥ 1})` with `Λ₀ ≥ 1` and `r₀ ≥ 1`. A law of `(a, V)` is **admissible** for
`𝒟` if:

- almost surely `Λ₀⁻¹|ξ|² ≤ ξ·a(x)ξ ≤ Λ₀|ξ|²` and `|V(x)| ≤ Λ₀` for all `x` and `ξ`, and `a` and `V` are
  `Λ₀`-Lipschitz;
- the law is invariant under all translations of `ℝᵈ`;
- the restrictions of `(a, V)` to two measurable sets are independent whenever all distances between the two sets are at
  least some `s > r₀`;
- almost surely `a` and `V` are smooth and, for every `k ≥ 1`, their derivatives of order `k` are bounded in operator
  norm by constants with sum at most `Λ_k`.

For a force `λ ∈ ℝ`, write `X^λ` for the diffusion from the origin whose
generator is

> `L^λ f = ½ e^{2V} ∇·(e^{−2V} a ∇f) + λ (a e₁)·∇f`,

defined by its martingale problem. The diffusivity `Σ_X` is the covariance of the Brownian motion to which
`ε X⁰(t/ε²)` converges in law, averaged over the medium. The velocity `ℓ_X(λ)` is the limit of `X^λ(t)/t`, for almost
every medium and almost every path. These objects exist: for every admissible law there are such diffusions, a
diffusivity, and a deterministic velocity for every `λ ≠ 0` (with `ℓ_X(0) = 0`).

### Expansion of the velocity

Let `ω(s) = exp(−√(log(1/s)))`, and let `S_d(λ) = λ^(d+1) log(1/|λ|)` for even `d` and `S_d(λ) = λ|λ|ᵈ` for odd `d`.

**Theorem 1.** For every `d ≥ 2` and structural data `𝒟` there are `C > 0` and `λ_* ∈ (0, e⁻¹]` such that the following
holds for every admissible law. There are vectors `b₁, …, b_{d+1}, c ∈ ℝᵈ`, chosen from the law, with
`|b₁| + … + |b_{d+1}| + |c| ≤ C` and `b₁ = Σ_X e₁`, such that for all `0 < |λ| ≤ λ_*`

> `|ℓ_X(λ) − (b₁λ + b₂λ² + … + b_{d+1}λ^(d+1)) − c S_d(λ)| ≤ C |λ|^(d+1) ω(|λ|)`.

**Theorem 2 (Einstein relation with a rate).** For every `d ≥ 2` and `𝒟` there are `C > 0` and `λ_* > 0` such that for
every admissible law and all `0 < |λ| ≤ λ_*`

> `|ℓ_X(λ)/λ − Σ_X e₁| ≤ C|λ|`.

**Theorem 3 (the rate is optimal).** For every `d ≥ 2` there are structural data `𝒟`, a law admissible for `𝒟` and
`c₀ > 0` such that

> `((ℓ_X(λ)/λ − Σ_X e₁)·e₁)/λ → c₀` as `λ ↓ 0`.

### Laws invariant under reflection

Suppose in addition that the pair `x ↦ (a(−x), V(−x))` has the same law as `(a, V)`.

**Theorem 4.** For every `d ≥ 2` and every law admissible for `𝒟` with this symmetry:

- `ℓ_X(−λ) = −ℓ_X(λ)` for every `λ ≠ 0`;
- the expansion of Theorem 1 holds with `b_j = 0` for every even `j`;
- there are `C` and `λ_* > 0`, depending only on `𝒟`, such that for `0 < |λ| ≤ λ_*`,
  `|ℓ_X(λ)/λ − Σ_X e₁|` is at most `Cλ² log(1/|λ|)` if `d = 2` and at most `Cλ²` if `d ≥ 3`.

### No Taylor expansion in odd dimension

**Theorem 5.** Let `d ≥ 3` be odd, take an admissible law, and let `b_j` and `c` be as in Theorem 1. If `c ≠ 0`, then
there are no vectors `a₀, …, a_{d+1}` with

> `ℓ_X(λ) − (a₀ + a₁λ + … + a_{d+1}λ^(d+1)) = o(|λ|^(d+1))` as `λ → 0`, `λ ≠ 0`.

Whether `c ≠ 0` for some law is not decided here.

## The theorems in Lean

The constants `C` and `λ_*` are chosen from `𝒟` before the law, and the coefficients `b_j` and `c` from the law before
the diffusion and the force. Theorems 1 to 5 are in [`EinsteinFull/Dec19/`](EinsteinFull/Dec19/).

| Result | Lean theorem | Statement | Proof |
| --- | --- | --- | --- |
| Theorem 1 | `EinsteinFull.Dec19.Closing.velocityExpansion` | [`Statements.lean`](EinsteinFull/Dec19/Statements.lean) | [`Closing.lean`](EinsteinFull/Dec19/Closing.lean) |
| Theorem 2 | `EinsteinFull.Dec19.Closing.mobilityRate` | [`Statements.lean`](EinsteinFull/Dec19/Statements.lean) | [`Closing.lean`](EinsteinFull/Dec19/Closing.lean) |
| Theorem 3 | `EinsteinFull.Dec19.Closing.sharpExample` | [`Statements.lean`](EinsteinFull/Dec19/Statements.lean) | [`Closing.lean`](EinsteinFull/Dec19/Closing.lean) |
| Theorem 4 | `EinsteinFull.Dec19.velocityOdd`, `reflectionExpansion`, `reflectionMobilityRate` | [`ReflectionSymmetry.lean`](EinsteinFull/Dec19/ReflectionSymmetry.lean) | same file |
| Theorem 5 | `EinsteinFull.Dec19.velocity_no_taylorExpansion` | [`NoTaylorExpansion.lean`](EinsteinFull/Dec19/NoTaylorExpansion.lean) | same file |
| Existence of the diffusions, `Σ_X` and `ℓ_X` | `EinsteinFull.Proofs.exists_physical_einstein_family` | [`PhysicalEinsteinFamily.lean`](EinsteinFull/Proofs/PhysicalEinsteinFamily.lean) | same file |

To read the statements:

- A law satisfying the first three conditions is `EinsteinRelation.EnvironmentLaw d Λ₀ r₀`. The smoothness condition is
  `EinsteinFull.HasSmoothBounds D Q`, and `𝒟` is `EinsteinFull.StructuralData d`.
- The diffusions, the diffusivity and the velocity enter through their defining properties
  (`IsSignedPhysicalFamily`, `HasDiffusivity`, `HasQuenchedVelocity`). The theorems hold for every choice of them; their
  existence is the last line of the table.
- `S_d` is `criticalVelocityTerm` and `ω` is `expansionModulus`.

The other numbered results of the revised version, and some facts used between them, are steps of the proof, with
theorems in [`Closing.lean`](EinsteinFull/Dec19/Closing.lean). Except for `smoothedFluxDecay_and_fieldComparison`, which
joins two of them, each is a definition `…Statement : Prop` in [`Statements.lean`](EinsteinFull/Dec19/Statements.lean),
proved by the theorem of the same name without `Statement`:

| Subject | Theorems in `EinsteinFull.Dec19.Closing` |
| --- | --- |
| Time correlations of the fields | `correlationRepresentation`, `correlationProfile`, `correlationTail`, `correlationIntegralExpansion` |
| Regeneration and mixing | `regenerationStructure`, `regenerationFactorization`, `renewal`, `localMixing` |
| Estimates for the evolved fields | `evolvedFieldAnalytic`, `smoothedFieldDecay`, `smoothedFluxDecay`, `fieldComparison`, `smoothedFluxDecay_and_fieldComparison`, `covarianceScaling`, `localizedSolution`, `localEnergy`, `gaussianOscillation`, `averagedFlux` |
| Identities and bounds for the leading fields | `pathFormula`, `leadingTestFunctionBound`, `leadingFieldRescaling`, `leadingProfileForm` |

## Checking the proofs

The proofs contain no `sorry`, declare no `axiom`, and use only the axioms `propext`, `Classical.choice` and
`Quot.sound`. Results of other works that are needed are proved here or in the libraries that Lake fetches.

[`EinsteinFullAudit/Dec19/Challenge.lean`](EinsteinFullAudit/Dec19/Challenge.lean) states the theorems of `Closing.lean`
again with definitions written over Mathlib alone, for
[leanprover/comparator](https://github.com/leanprover/comparator). It covers Theorems 1 to 3; Theorems 4 and 5 and the
existence theorem are checked by the axiom report, not by the comparator.

## Building

```bash
lake exe cache get
lake build
```

[`CONTRIBUTING.md`](CONTRIBUTING.md) describes the pinned libraries, the checks and the layout.

## Other texts in this repository

[`paper/`](paper/) with [`EinsteinFull/Frozen/`](EinsteinFull/Frozen/) is an earlier text of the paper and the Lean
statements of its results. That folder also holds definitions which the theorems above use.
[`first-version/`](first-version/) is a separate Lake project for the first version; its theorems take results from the
literature as explicit hypotheses. The theorem numbers there do not refer to the theorems above.

## A cited estimate

The energy bound (4.4) of Theorem 4.1 of Armstrong, Kuusi and Mourrat fails as printed for a planar law of unit range of
dependence; [`CORRESPONDENCE.md`](CORRESPONDENCE.md) gives the counterexample. The proofs here do not assume it.

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude) and OpenAI (GPT) and, for some
auxiliary lemmas, Mistral (Leanstral), under the direction of the authors. Every proof is checked by the Lean kernel. The
authors have not reviewed every Lean statement themselves, and no person has yet compared the Lean statements of the
revised version with the paper. The models, tooling and review process for the work on the
earlier text are disclosed in [`formalization.yaml`](formalization.yaml), following the
[mathlib-initiative](https://github.com/mathlib-initiative/formalization.yaml) standard.

## Authors and citation

The paper and the Lean development are by **Ahmed Bou-Rabee** and **Ruizhe Xu**. To cite them, use
[`CITATION.cff`](CITATION.cff).

## License

The Lean library, software, documentation and included paper are distributed under the [Apache License 2.0](LICENSE).
Cited third-party works and dependencies retain their own licenses.
