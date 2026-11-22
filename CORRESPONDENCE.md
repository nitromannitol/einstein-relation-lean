# Correspondence with the cited sources

This file records where a literature input of the library departs from the printed statement of
its source. The inputs are listed in the [README](README.md#assumed-literature-inputs) and stated
in `EinsteinFull/External/`.

## AKM Theorem 4.1: `akm_averaged_corrector`

Source: S. Armstrong, T. Kuusi and J.-C. Mourrat, *Quantitative Stochastic Homogenization and
Large-Scale Regularity*, Grundlehren 352, Springer, 2019, Theorem 4.1, p. 124.

**The input.** `EinsteinFull.External.akm_averaged_corrector` has the statement
`EinsteinFull.External.Draft.akmAveragedCorrectorStmt`, the bound (4.2) of Theorem 4.1 with the
stochastic exponent `s = 1`: for `d ≥ 2` and `K > 1` there is a constant `C`, chosen before the law,
such that every law satisfying (0.10)–(0.11) (with independence assumed at separations greater than `1`, where AKM's (0.11) has `≥ 1`; the bound still follows from AKM, by the dilation `x ↦ 2x` for `r ≥ 2` and the unit-scale gradient bounds for `1 ≤ r < 2`) has source correctors `φ_e` and a homogenized matrix
(characterized by the Dirichlet-energy limit of Definition 1.2 and (1.22)) with `Φ_{z,r} ∇φ_e`
integrable almost surely and `|∫ Φ_{z,r} ∇φ_e| ≤ O_1(C r^{-d/2})` for every `|e| < 1`, `z ∈ ℝ^d` and
`r ≥ 1`. This is the part of the theorem that the proofs use. Up to the names of the objects, whose
definitions agree, it is the statement `QSH.Frozen.averagedCorrectorGradient` of the Lean
formalization of the book in the repository Quantitative-Stochastic-Homogenization.

**Departure from the printed theorem.** The energy bound (4.4) is not assumed, and neither are the
flux bound (4.3) and the bounds (4.5)–(4.7) of the scalar potential, which the proofs do not use. An
earlier statement of this input contained (4.2)–(4.4) for every `0 < s < 2`, and (4.5)–(4.7). The
energy bound (4.4) in that form, with the constant chosen from `s`, `d` and `K` before the law, does
not hold. Take `d = 2`, `K = 16`, `s = 3/2`, `e = (1/2, 0)`, center `0` and `r = 1`. For a large
integer `R`, let `A_R` be the radial field that is `4I` on the unit disk and outside the disk of
radius `R` and has eigenvalues `16` and `1` on the annulus between, as in Meyers' example (AKM,
Section 3.1). The law that installs on each square `j + [0, 1/2)²`, independently, either `4I` or
one of the fragments of `A_R` is lattice stationary, has unit range of dependence and satisfies the
hypotheses of the input. The radial change of variables that carries `4I` to `A_R` fixes the circle
of radius `R`, is the dilation by `R^{3/4}` on the unit disk, and maps the solutions for `4I` on the
disk of radius `R` to the solutions for `A_R` with the same boundary values. The law realizes `A_R`
on that disk with probability at least `exp(-C₁ R² log R)`, and then, for at least half of the
exterior configurations, the energy of `e · x + φ_e` on the unit disk is at least `c R^{3/2}`. Hence
the deviation of the Gaussian energy average from `e · ā e / 2` exceeds `c R^{3/2}` with at least
this probability, while (4.4) with `s = 3/2` bounds it by `2 exp(-(c/C)^{3/2} R^{9/4})`. The same
law contradicts (4.4) as printed, whose constant `C(s, d, Λ)` also precedes the law.

**The paper.** The paper (`paper/main.tex`, Step 1, coarse coefficients and the commutator: the sentence citing
"the energy estimate of [AKM (4.4)]" for fixed-scale moment bounds) still cites (4.4) at that step. The moment
bounds used there are true, but the Lean proof does not obtain them from (4.4): it uses only the gradient bound (4.2)
at `s = 1` stated above. The paper text is left as the authors wrote it.
