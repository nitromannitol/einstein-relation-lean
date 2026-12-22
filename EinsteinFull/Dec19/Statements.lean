import EinsteinFull.Dec19.Definitions
import EinsteinFull.Frozen.CriticalKernelTerm
import EinsteinFull.Frozen.CriticalVelocityTerm
import EinsteinFull.Frozen.ExpansionModulus
import EinsteinFull.Frozen.SignedPhysicalFamily
import EinsteinFull.Frozen.ReducedClockRate
import EinsteinFull.Frozen.ComplexLocalObservation
import Mathlib.Probability.IdentDistrib

/-!
# Statements for the second version of the paper

Every declaration in this file is a proposition that is only stated here. A theorem whose type is
one of these propositions proves it. In all statements the constants depend on the dimension and on
the structural data (ellipticity, range of dependence, bounds of the derivatives) and not on the
law of the environment.
-/

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

/-! ## Expansion of the velocity -/

/-- Expansion of the limiting velocity in powers of the force up to order `d + 1`, with the critical
term of order `d + 1` and the coefficient of the first order given by the diffusivity. -/
def VelocityExpansionStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
  ∃ (C lamStar : ℝ), 0 < C ∧ 0 < lamStar ∧ ∃ hstar : lamStar ≤ Real.exp (-1),
  ∀ Q : EnvironmentLaw d D.ellipticity D.dependenceRange, HasSmoothBounds D Q →
  ∃ (b : Fin (d + 1) → Vec d) (c : Vec d),
    (∑ j, euclideanNorm (b j)) + euclideanNorm c ≤ C ∧
    ∀ P : DiffusionFamily d, IsSignedPhysicalFamily (firstDir hd) Q P →
    ∀ covariance : Mat d, HasDiffusivity Q.measure (originLaw (P 0)) covariance →
      b 0 = covariance.mulVec (unitVector (firstDir hd)) ∧
      ∀ velocity : ℝ → Vec d,
        (∀ lam ≠ 0, HasQuenchedVelocity Q.measure (originLaw (P lam)) (velocity lam)) →
      ∀ (lam : ℝ) (hlam : 0 < |lam|) (hsmall : |lam| ≤ lamStar),
        euclideanNorm (velocity lam - (∑ j : Fin (d + 1), lam ^ (j.val + 1) • b j) -
            criticalVelocityTerm d lam (abs_pos.mp hlam) • c) ≤
          C * |lam| ^ (d + 1) * expansionModulus |lam| hlam (hsmall.trans hstar)

/-- The velocity divided by the force differs from the diffusivity in the direction of the force
by at most a constant times the force. -/
def MobilityRateStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
  ∃ (C lamStar : ℝ), 0 < C ∧ 0 < lamStar ∧ lamStar ≤ Real.exp (-1) ∧
  ∀ Q : EnvironmentLaw d D.ellipticity D.dependenceRange, HasSmoothBounds D Q →
  ∀ P : DiffusionFamily d, IsSignedPhysicalFamily (firstDir hd) Q P →
  ∀ covariance : Mat d, HasDiffusivity Q.measure (originLaw (P 0)) covariance →
  ∀ velocity : ℝ → Vec d,
    (∀ lam ≠ 0, HasQuenchedVelocity Q.measure (originLaw (P lam)) (velocity lam)) →
  ∀ lam : ℝ, 0 < |lam| → |lam| ≤ lamStar →
    euclideanNorm (lam⁻¹ • velocity lam - covariance.mulVec (unitVector (firstDir hd))) ≤
      C * |lam|

/-! ## Correlation kernels -/

/-- For real nonzero force, the reduced diffusion has a limiting velocity and its clock has a
limiting rate, and both are given by the damped time integrals of the correlation kernels, as the damping tends to zero. -/
def CorrelationRepresentationStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
  ∀ P : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
    IsForcedSemigroupFamily hd Q P →
  ∀ lam : ℝ, lam ≠ 0 →
  ∀ Y : QuenchedPathLaws d,
    (∀ᵐ ω ∂Q.measure,
      SolvesMartingaleProblem (reducedGenerator (firstDir hd) ω lam) 0 (Y (0, ω))) →
  (∃ velocity : Vec d, HasQuenchedVelocity Q.measure (originLaw Y) velocity) ∧
  (∃ η : ℝ, HasReducedClockRate Q Y η) ∧
  ∀ velocity : Vec d, HasQuenchedVelocity Q.measure (originLaw Y) velocity →
  ∀ η : ℝ, HasReducedClockRate Q Y η →
  ∃ (k : Fin d → ℝ) (j : ℝ),
    (∀ i : Fin d, Tendsto (fun s : ℝ => ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-s * t) : ℂ) * correlationKernel hd Q P β a μ (some i) t (lam : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (k i : ℂ))) ∧
    Tendsto (fun s : ℝ => ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-s * t) : ℂ) * correlationKernel hd Q P β a μ none t (lam : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (j : ℂ)) ∧
    (∀ i : Fin d, velocity i =
      lam * (∫ ω, (a (firstDir hd) i ω).re ∂reducedLaw Q) - 2 * lam * k i) ∧
    η = (∫ ω, (μ ω).re ∂reducedLaw Q) - 2 * j

/-- Up to times slightly larger than the inverse square of the force, the correlation kernels are
close to Gaussian profiles. -/
def CorrelationProfileStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
  ∃ (κ C : ℝ) (CM : ℝ → ℝ), 0 < κ ∧ 0 < C ∧ (∀ M, 0 < CM M) ∧
  ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q),
  ∃ (u v : Fin d → ℝ) (w : ℝ), (∀ i, |u i| ≤ C ∧ |v i| ≤ C) ∧ |w| ≤ C ∧
  ∀ (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
  ∀ P : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
    IsForcedSemigroupFamily hd Q P →
  ∀ M : ℝ, 2 ≤ M → ∀ t : ℝ, 1 ≤ t →
  ∀ ζ : ℂ, ‖ζ‖ * Real.sqrt t ≤ M * Real.log (2 + t) ^ (1 / 4 : ℝ) →
    ‖correlationVector hd Q P β a μ t ζ -
        ((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) •
          profileVector u v w (homogenizedCoefficient Q (firstDir hd) (firstDir hd) / 2)
            (ζ * (Real.sqrt t : ℂ))‖ ≤
      CM M * Real.exp (CM M * ‖ζ‖ ^ 2 * t) * t ^ (-1 - (d : ℝ) / 2 - κ)

/-- Beyond times of order the inverse square of the force, the correlation kernels decay
exponentially on this time scale. -/
def CorrelationTailStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
  ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
  ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
  ∀ P : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
    IsForcedSemigroupFamily hd Q P →
  ∀ lam : ℝ, 0 < |lam| → |lam| ≤ Real.exp (-1) → ∀ t : ℝ, C / |lam| ^ 2 ≤ t →
    ‖correlationVector hd Q P β a μ t (lam : ℂ)‖ ≤
      C * |lam| ^ (d + 2) *
        Real.exp (C * Real.sqrt (Real.log (1 / |lam|)) - c * lam ^ 2 * t)

/-- Expansion in the force of the time integrals of the correlation kernels, with the integrability
of the kernels at zero force and at small nonzero force. -/
def CorrelationIntegralExpansionStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
  ∃ (C lam₀ : ℝ), 0 < C ∧ 0 < lam₀ ∧ ∃ h₀ : lam₀ ≤ Real.exp (-1),
  ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
  ∀ P : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
    IsForcedSemigroupFamily hd Q P →
  ∀ κ : Option (Fin d),
    IntegrableOn (fun t => correlationKernel hd Q P β a μ κ t 0) (Set.Ioi 0) ∧
    ∃ (k : Fin d → ℝ) (kStar : ℝ), (∀ j, |k j| ≤ C) ∧ |kStar| ≤ C ∧
    ∀ (lam : ℝ) (hlam : 0 < |lam|) (hsmall : |lam| ≤ lam₀),
      IntegrableOn (fun t => correlationKernel hd Q P β a μ κ t (lam : ℂ)) (Set.Ioi 0) ∧
      ‖(∫ t in Set.Ioi (0 : ℝ), correlationKernel hd Q P β a μ κ t (lam : ℂ)) -
          (∫ t in Set.Ioi (0 : ℝ), correlationKernel hd Q P β a μ κ t 0) -
          (((∑ j : Fin d, k j * lam ^ (j.val + 1)) +
            kStar * criticalKernelTerm d lam (abs_pos.mp hlam) : ℝ) : ℂ)‖ ≤
        C * |lam| ^ d * expansionModulus |lam| hlam (hsmall.trans h₀)

/-! ## Regeneration -/

/-- Structure of the regeneration times and moment bounds. For every sufficiently large `r₁` there
is a coupling, and for every coupling: the regeneration times are finite multiples of the grid step
and the increments are at least two grid steps; the regeneration blocks are independent and all
except the first have the law of the first block conditioned on no return; the event of no return
has probability bounded below, and the first regeneration time has exponential moments. -/
def RegenerationStructureStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
  ∃ rStar : ℝ, 0 < rStar ∧ D.dependenceRange < 2 * rStar ∧ ∀ r₁ : ℝ, rStar ≤ r₁ →
  (∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ RegenerationCouplingExists hd D r₁ δ₀) ∧
  ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < 1 → ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
  ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange), HasSmoothBounds D Q →
  ∀ (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1)
    (Y : QuenchedPathLaws d) (K : Regeneration.CoupledQuenchedLaws d),
    IsRegenerationCoupling hd Q lam r₁ δ₀ h₀.le h₁ Y K →
    (∀ᵐ ωz ∂annealedLaw Q K, ∀ k : ℕ,
      (∃ n : ℕ, regenerationTime hd lam r₁ k ωz.2 =
        (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)) ∧
      regenerationTime hd lam r₁ k ωz.2 < ⊤ ∧
      2 * (Regeneration.Renewal.regenDelta lam : ℝ≥0∞) ≤ regenerationIncrement hd lam r₁ k ωz.2) ∧
    (ProbabilityTheory.iIndepFun (fun k ωz => regenerationBlock hd lam r₁ k ωz.2)
        (annealedLaw Q K) ∧
      ∀ k : ℕ, 1 ≤ k →
        ProbabilityTheory.IdentDistrib (fun ωz => regenerationBlock hd lam r₁ k ωz.2)
          (fun ωz => regenerationBlock hd lam r₁ 0 ωz.2) (annealedLaw Q K)
          (noReturnLaw hd Q lam r₁ K)) ∧
    (ENNReal.ofReal C⁻¹ ≤ annealedLaw Q K (regenerationNoReturn hd (r₁ / lam)) ∧
      (∫⁻ ωz, expTime c (regenerationTime hd lam r₁ 1 ωz.2 /
          (Regeneration.Renewal.regenDelta lam : ℝ≥0∞)) ∂annealedLaw Q K) +
        (∫⁻ ωz, expTime c (regenerationTime hd lam r₁ 1 ωz.2 /
          (Regeneration.Renewal.regenDelta lam : ℝ≥0∞)) ∂noReturnLaw hd Q lam r₁ K) ≤
        ENNReal.ofReal C)

/-- Exponential moments of all regeneration times. -/
def RenewalMomentStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
  ∃ rStar : ℝ, 0 < rStar ∧ D.dependenceRange < 2 * rStar ∧ ∀ r₁ : ℝ, rStar ≤ r₁ →
  (∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ RegenerationCouplingExists hd D r₁ δ₀) ∧
  ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < 1 → ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
  ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange), HasSmoothBounds D Q →
  ∀ (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1)
    (Y : QuenchedPathLaws d) (K : Regeneration.CoupledQuenchedLaws d),
    IsRegenerationCoupling hd Q lam r₁ δ₀ h₀.le h₁ Y K →
  ∀ j : ℕ, 1 ≤ j →
    (∫⁻ ωz, expTime c (regenerationTime hd lam r₁ j ωz.2 /
        (Regeneration.Renewal.regenDelta lam : ℝ≥0∞)) ∂annealedLaw Q K) +
      (∫⁻ ωz, expTime c (regenerationTime hd lam r₁ j ωz.2 /
        (Regeneration.Renewal.regenDelta lam : ℝ≥0∞)) ∂noReturnLaw hd Q lam r₁ K) ≤
      ENNReal.ofReal (C ^ j)

/-- For every sufficiently large `r₁` there is a coupling, and for every coupling the generating
function of the tail of the first regeneration time converges and is analytic near the closed disc
of radius `1 + ρ`, and its absolute value is bounded below there. The numbers `ρ` and `c` do not
depend on the law and on the force. -/
def RenewalGeneratingFunctionStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
  ∃ rStar : ℝ, 0 < rStar ∧ D.dependenceRange < 2 * rStar ∧ ∀ r₁ : ℝ, rStar ≤ r₁ →
  (∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ RegenerationCouplingExists hd D r₁ δ₀) ∧
  ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < 1 → ∃ (ρ c : ℝ), 0 < ρ ∧ 0 < c ∧
  ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange), HasSmoothBounds D Q →
  ∀ (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1)
    (Y : QuenchedPathLaws d) (K : Regeneration.CoupledQuenchedLaws d),
    IsRegenerationCoupling hd Q lam r₁ δ₀ h₀.le h₁ Y K →
    AnalyticOnNhd ℂ (tailGeneratingFunction hd Q lam r₁ K) (Metric.closedBall 0 (1 + ρ)) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 + ρ →
      Summable (fun n : ℕ => ‖(regenerationTail hd Q lam r₁ K n : ℂ) * z ^ n‖) ∧
      c ≤ ‖tailGeneratingFunction hd Q lam r₁ K z‖

/-- Both results on the distribution of the regeneration times. -/
def RenewalStatement : Prop :=
  RenewalMomentStatement ∧ RenewalGeneratingFunctionStatement

/-- Factorization at a regeneration time. On the event that the `k`-th regeneration time is `n` grid
steps, the environment to the right of the path, the path after this time and the Bernoulli variables
after this time are independent of the environment to the left and of the history up to one grid step
before, and they have the law of the same record at time zero conditioned on no return. The identity
holds under the annealed law and under the annealed law conditioned on no return. -/
def RegenerationFactorizationStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
  ∃ rStar : ℝ, 0 < rStar ∧ D.dependenceRange < 2 * rStar ∧ ∀ r₁ : ℝ, rStar ≤ r₁ →
  (∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ RegenerationCouplingExists hd D r₁ δ₀) ∧
  ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < 1 →
  ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange), HasSmoothBounds D Q →
  ∀ (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1)
    (Y : QuenchedPathLaws d) (K : Regeneration.CoupledQuenchedLaws d),
    IsRegenerationCoupling hd Q lam r₁ δ₀ h₀.le h₁ Y K →
  ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, 2 * k ≤ n →
  ∀ F : FieldPair d → ℝ,
    Measurable[localSigma {x : Vec d | x (firstDir hd) ≤ (10 * (k : ℝ) - 4) * (r₁ / lam)}] F →
    Regeneration.BoundedRealTest F →
  ∀ H : Regeneration.CoupledSample d → ℝ,
    Measurable[Regeneration.finiteHistorySigma (Regeneration.Renewal.regenDelta lam) (n - 1)] H →
    Regeneration.BoundedRealTest H →
  ∀ Φ : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (r₁ / lam) → ℝ,
    Measurable Φ → Regeneration.BoundedRealTest Φ →
  ∀ μ ∈ ({annealedLaw Q K, noReturnLaw hd Q lam r₁ K} :
      Set (Measure (FieldPair d × Regeneration.CoupledSample d))),
    (∫ ωz in {ωz | regenerationTime hd lam r₁ k ωz.2 =
        (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)},
      F ωz.1 * H ωz.2 * Φ (regenerationRecord hd lam r₁ k ωz) ∂μ) =
    (∫ ωz in {ωz | regenerationTime hd lam r₁ k ωz.2 =
        (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)},
      F ωz.1 * H ωz.2 ∂μ) *
    ∫ ωz, Φ (regenerationRecord hd lam r₁ 0 ωz) ∂noReturnLaw hd Q lam r₁ K

/-! ## Mixing -/

/-- Exponential decay of the correlations of two observables that are local in a ball of radius
`L / |lam|`, on the time scale `lam⁻²`. -/
def LocalMixingStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
  ∃ (p c C : ℝ), 2 ≤ p ∧ 0 < c ∧ 0 < C ∧
  ∀ Q : EnvironmentLaw d D.ellipticity D.dependenceRange, HasSmoothBounds D Q →
  ∀ lam : ℝ, 0 < |lam| → |lam| ≤ 1 →
  ∀ P : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
    IsComplexEnvironmentSemigroup Q (firstDir hd) (lam : ℂ) P →
  ∀ L : ℝ, 1 ≤ L → ∀ F G : Lp ℂ 2 (reducedLaw Q),
    IsComplexLocalObservation Q (L / |lam|) F → IsComplexLocalObservation Q (L / |lam|) G →
    MemLp (F : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) →
    MemLp (G : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) →
    (∫ ω, F ω ∂reducedLaw Q) = 0 → ∀ s : ℝ≥0,
    ‖∫ ω, F ω * P s G ω ∂reducedLaw Q‖ ≤
      C * Real.exp (C * L - c * lam ^ 2 * (s : ℝ)) *
        (eLpNorm (F : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal *
        (eLpNorm (G : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal

/-! ## Optimality -/

/-- In every dimension there is a law with smooth bounds for which the first component of the
velocity divided by the force differs from its limit by a positive multiple of the force, up to a
smaller error. -/
def SharpExampleStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d),
  ∃ (D : StructuralData d) (Q : EnvironmentLaw d D.ellipticity D.dependenceRange),
    HasSmoothBounds D Q ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ P : DiffusionFamily d, IsSignedPhysicalFamily (firstDir hd) Q P →
    ∀ covariance : Mat d, HasDiffusivity Q.measure (originLaw (P 0)) covariance →
    ∀ velocity : ℝ → Vec d,
      (∀ lam : ℝ, 0 < lam → HasQuenchedVelocity Q.measure (originLaw (P lam)) (velocity lam)) →
      Tendsto (fun lam : ℝ =>
        dot (lam⁻¹ • velocity lam - covariance.mulVec (unitVector (firstDir hd)))
          (unitVector (firstDir hd)) / lam) (𝓝[>] (0 : ℝ)) (𝓝 c₀)

/-! ## Decay of the evolved fields and comparison with their approximation -/

/-- The evolved fields are entire functions of the force with values in `L²`, and their `L^p` norms
are bounded for bounded times and bounded forces. -/
def EvolvedFieldAnalyticStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) (p : ℝ), 2 ≤ p → ∀ T M : ℝ, ∃ C : ℝ, 0 < C ∧
  ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
  ∀ P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
    IsEvolutionPair hd Q P Pdag → ∀ (ν : EndpointIndex d) (t : ℝ≥0),
    Differentiable ℂ (fun ζ : ℂ => indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) ∧
    ((t : ℝ) ≤ T → ∀ ζ : ℂ, ‖ζ‖ ≤ M →
      eLpNorm (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t : FieldPair d → ℂ)
        (ENNReal.ofReal p) (reducedLaw Q) ≤ ENNReal.ofReal C)

/-- Decay of the Gaussian averages of the evolved fields in `L^p`. The constant may depend
on `p`. -/
def SmoothedFieldDecayStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) (p : ℝ), 2 ≤ p → ∃ C : ℝ, 0 < C ∧
  ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
  ∀ P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
    IsEvolutionPair hd Q P Pdag →
  ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 2 → ∀ t s : ℝ≥0,
    eLpNorm (gaussianSemigroup hd Q s
        (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) : FieldPair d → ℂ)
      (ENNReal.ofReal p) (reducedLaw Q) ≤
      ENNReal.ofReal (C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * (1 + ‖ζ‖ * Real.sqrt (s : ℝ)) *
        (1 + (t : ℝ) + (s : ℝ)) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))

/-- Decay of the Gaussian averages of the centered fluxes in `L²`, with an exponent `δ` that depends
only on the data. -/
def SmoothedFluxDecayStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
  ∃ (δ C : ℝ), 0 < δ ∧ δ < 1 / 2 ∧ 0 < C ∧
  ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
  ∀ P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
    IsEvolutionPair hd Q P Pdag → SmoothedFluxDecay hd Q P Pdag β a μ δ C

/-- Comparison of the evolved fields with their approximation. The exponent `δ` and the constant
`C₀` are those of a bound for the averaged centered fluxes that the law is assumed to satisfy. -/
def FieldComparisonStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) (δ C₀ : ℝ), 0 < δ → δ < 1 / 2 → 0 < C₀ →
  ∃ C : ℝ, 0 < C ∧
  ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
  ∀ P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
    IsEvolutionPair hd Q P Pdag → SmoothedFluxDecay hd Q P Pdag β a μ δ C₀ →
  ∀ Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q), IsJointObservation Q Z →
  ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 2 → ∀ (t : ℝ≥0) (ht : 4 ≤ (t : ℝ)),
    ‖indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ (t / 2) -
        modelEndpoint hd Q Z ν ((t : ℝ) / 2) (by linarith) ζ‖ ≤
      C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) *
        (t : ℝ) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ))

/-! ## Covariance at large scales -/

/-- The covariance of the rescaled field `Z` converges to a deterministic symmetric positive
semidefinite matrix, with a rate and with the `L¹` norms of the derivatives of the test functions up
to order `d + 1`. The products are bilinear. -/
def CovarianceScalingStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ D : StructuralData d,
  ∃ (δ₂ C : ℝ), 0 < δ₂ ∧ 0 < C ∧
  ∀ Q : EnvironmentLaw d D.ellipticity D.dependenceRange, HasSmoothBounds D Q →
  ∃ covariance : Matrix (JointObservationIndex d) (JointObservationIndex d) ℝ,
    covariance.PosSemidef ∧
    (∀ ξ : EuclideanSpace ℝ (JointObservationIndex d),
      ‖WithLp.toLp 2 (covariance.mulVec (WithLp.ofLp ξ))‖ ≤ C * ‖ξ‖) ∧
    ∀ Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q), IsJointObservation Q Z →
    ∀ (R : ℝ) (hR : 2 ≤ R)
      (F G : SchwartzMap (Vec d) (EuclideanSpace ℂ (JointObservationIndex d))),
      ‖(∫ ω, scaledJointPairing Q R (by linarith) Z F ω *
          scaledJointPairing Q R (by linarith) Z G ω ∂reducedLaw Q) -
        ∫ x : Vec d, ∑ k : JointObservationIndex d, ∑ l : JointObservationIndex d,
          F x k * (covariance k l : ℂ) * G x l‖ ≤
        C * R ^ (-δ₂) * derivativeL1Norm (d + 1) F * derivativeL1Norm (d + 1) G

end EinsteinFull.Dec19
