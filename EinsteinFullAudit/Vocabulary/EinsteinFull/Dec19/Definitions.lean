import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Topology.List
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Probability.ConditionalProbability
import EinsteinFullAudit.Vocabulary.EinsteinFull.Calculus.C1ForcedLocalityClosureSupport
import EinsteinFullAudit.Vocabulary.EinsteinFull.Calculus.PhysicalComplexEvolution
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ClockCorrelation
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ComplexEnvironmentSemigroup
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ComplexGaussianProfile
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ComplexTransposeSemigroup
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.EndpointWeakFlux
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.GaussianAverage
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.LocalSpatialEnergy
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ModelClockEndpoint
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ModelTransposeEndpoint
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ModelVelocityEndpoint
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ReducedClockObservation
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ReducedCoefficientObservation
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ReducedDriftObservation
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.RegenerationNoReturn
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.RegenerationRecord
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.RegenerationTime
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ScaledJointPairing
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.UncenteredEndpoint
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.VelocityCorrelation

/-! Vocabulary for `EinsteinFull.Dec19.Definitions`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory Filter

open scoped Topology NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- The first coordinate, which is the direction of the force. -/
abbrev firstDir {d : ℕ} (hd : 2 ≤ d) : Fin d := ⟨0, by omega⟩

/-- `β`, `a` and `μ` are the drift, the coefficient matrix and the clock density at the origin,
as elements of `L²` of the reduced law. -/
structure IsObservationTriple {d : ℕ} {D : StructuralData d}
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)) : Prop where
  drift : IsReducedDriftObservation Q hQ β
  coefficient : IsReducedCoefficientObservation Q a
  clock : IsReducedClockObservation Q μ

/-- `P ζ` is the semigroup of the environment seen from the particle with complex force `ζ`
in the first direction, for every `ζ`. -/
def IsForcedSemigroupFamily {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (P : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)) : Prop :=
  ∀ ζ : ℂ, IsComplexEnvironmentSemigroup Q (firstDir hd) ζ (P ζ)

/-- The correlation kernels as functions of time and force. The index `some i` gives the kernel of
the `i`-th component of the drift, the index `none` gives the kernel of the clock. -/
noncomputable def correlationKernel {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (P : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)) : Option (Fin d) → ℝ → ℂ → ℂ
  | none => fun t ζ => clockCorrelation Q (firstDir hd) ζ (P ζ) β μ t.toNNReal
  | some i => fun t ζ => velocityCorrelation Q (firstDir hd) i ζ (P ζ) β a t.toNNReal

/-- The vector of all correlation kernels at time `t` and force `ζ`. -/
noncomputable def correlationVector {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (P : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)) (t : ℝ) (ζ : ℂ) : EuclideanSpace ℂ (Option (Fin d)) :=
  WithLp.toLp 2 fun κ => correlationKernel hd Q P β a μ κ t ζ

/-- The vector of Gaussian profiles: `(u i + v i * z ^ 2) * exp (-γ * z ^ 2)` in the component
`some i` and `w * z ^ 2 * exp (-γ * z ^ 2)` in the component `none`. -/
noncomputable def profileVector {d : ℕ} (u v : Fin d → ℝ) (w γ : ℝ) (z : ℂ) :
    EuclideanSpace ℂ (Option (Fin d)) :=
  WithLp.toLp 2 fun κ => complexGaussianProfile (κ.elim 0 u) (κ.elim w v) γ z

/-- The annealed law of the environment, the path and the Bernoulli variables. -/
noncomputable abbrev annealedLaw {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (K : Regeneration.CoupledQuenchedLaws d) : Measure (FieldPair d × Regeneration.CoupledSample d) :=
  Regeneration.annealedCoupledLaw Q.measure K

/-- The annealed law conditioned on the event that the first coordinate of the path never falls
by `r₁ / lam` or more below its starting value. -/
noncomputable def noReturnLaw {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (lam r₁ : ℝ) (K : Regeneration.CoupledQuenchedLaws d) :
    Measure (FieldPair d × Regeneration.CoupledSample d) :=
  ProbabilityTheory.cond (annealedLaw Q K) (regenerationNoReturn hd (r₁ / lam))

/-- The time between the `k`-th and the next regeneration time. -/
noncomputable def regenerationIncrement {d : ℕ} (hd : 2 ≤ d) (lam r₁ : ℝ) (k : ℕ)
    (z : Regeneration.CoupledSample d) : ℝ≥0∞ :=
  regenerationTime hd lam r₁ (k + 1) z - regenerationTime hd lam r₁ k z

/-- The path `u ↦ γ (min (s + u) t) - γ s`: the path from time `s` on, stopped at time `t`. -/
def stoppedSegment {d : ℕ} (γ : Path d) (s t : ℝ≥0) : Path d where
  toFun u := γ (min (s + u) t) - γ s
  continuous_toFun := by fun_prop

/-- The `k`-th regeneration block: the path from the `k`-th regeneration time on, stopped one grid
step before the next one, the displacement between the two times, and the time between them. -/
noncomputable def regenerationBlock {d : ℕ} (hd : 2 ≤ d) (lam r₁ : ℝ) (k : ℕ)
    (z : Regeneration.CoupledSample d) : Path d × Vec d × ℝ≥0∞ :=
  let s := (regenerationTime hd lam r₁ k z).toNNReal
  let t := (regenerationTime hd lam r₁ (k + 1) z).toNNReal
  (stoppedSegment z.1 s (t - Regeneration.Renewal.regenDelta lam), z.1 t - z.1 s,
    regenerationIncrement hd lam r₁ k z)

/-- `exp (c * t)` for an extended nonnegative number `t`, with the value `∞` at `t = ∞`. -/
noncomputable def expTime (c : ℝ) (t : ℝ≥0∞) : ℝ≥0∞ :=
  if t = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (c * t.toReal))

/-- There is a coupling with parameters `r₁` and `δ₀` for every law and every force in `(0, 1]`. -/
def RegenerationCouplingExists {d : ℕ} (hd : 2 ≤ d) (D : StructuralData d) (r₁ δ₀ : ℝ) : Prop :=
  ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1),
    ∃ (Y : QuenchedPathLaws d) (K : Regeneration.CoupledQuenchedLaws d),
      IsRegenerationCoupling hd Q lam r₁ δ₀ h₀.le h₁ Y K

/-- The probability, conditioned on no return, that the first regeneration time exceeds `n` grid
steps. -/
noncomputable def regenerationTail {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (lam r₁ : ℝ) (K : Regeneration.CoupledQuenchedLaws d) (n : ℕ) : ℝ :=
  (noReturnLaw hd Q lam r₁ K).real {ωz |
    (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞) <
      regenerationTime hd lam r₁ 1 ωz.2}

/-- The generating function of the numbers `regenerationTail`. -/
noncomputable def tailGeneratingFunction {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (lam r₁ : ℝ) (K : Regeneration.CoupledQuenchedLaws d) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (regenerationTail hd Q lam r₁ K n : ℂ) * z ^ n

/-- `P ζ` is the semigroup with complex force `ζ` and `Pdag ζ` is its transpose, for every `ζ`. -/
structure IsEvolutionPair {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)) : Prop where
  forward : IsForcedSemigroupFamily hd Q P
  transpose : ∀ ζ : ℂ, IsComplexTransposeSemigroup Q (P ζ) (Pdag ζ)

/-- The Gaussian average with the covariance matrix `s` times the homogenized matrix, and the
identity for `s = 0`. -/
noncomputable def gaussianSemigroup {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (s : ℝ≥0) (F : Lp ℂ 2 (reducedLaw Q)) : Lp ℂ 2 (reducedLaw Q) :=
  if hs : 0 < (s : ℝ) then gaussianAverage hd Q s hs F else F

/-- The approximation of the evolved field with index `ν` at time `T`, which is the homogenized
evolution of the field `Z`. -/
noncomputable def modelEndpoint {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q)) (ν : EndpointIndex d)
    (T : ℝ) (hT : 0 < T) (ζ : ℂ) : Lp ℂ 2 (reducedLaw Q) :=
  match ν with
  | .inl i => modelVelocityEndpoint hd Q Z i T hT ζ
  | .inr true => modelTransposeEndpoint hd Q Z T hT ζ
  | .inr false => modelClockEndpoint hd Q Z T hT ζ

/-- For every index, every force of absolute value at most two and every time, the evolved field
has a gradient, and the Gaussian averages of its centered flux satisfy the bound with the exponent
`δ` and the constant `C`. -/
def SmoothedFluxDecay {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)) (δ C : ℝ) : Prop :=
  ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 2 → ∀ t : ℝ≥0,
    (∃ G J : Fin d → Lp ℂ 2 (reducedLaw Q), IsEndpointWeakFlux hd Q ν ζ a
      (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) G J) ∧
    ∀ G J : Fin d → Lp ℂ 2 (reducedLaw Q), IsEndpointWeakFlux hd Q ν ζ a
      (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) G J → ∀ s : ℝ≥0,
      Real.sqrt (∑ j : Fin d, ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J j))‖ ^ 2) ≤
        C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * (1 + (t : ℝ)) ^ (-1 : ℝ) *
          min ((1 + (t : ℝ)) ^ (-((d : ℝ) / 4)))
            ((1 + (t : ℝ)) ^ (-δ) * (1 + (s : ℝ)) ^ (-((d : ℝ) / 4)))

/-- The sum of the `L¹` norms of all partial derivatives of order at most `N`. -/
noncomputable def derivativeL1Norm {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (F : Vec d → E) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), ∑ dirs : Fin k → Fin d,
    ∫ x : Vec d, ‖iteratedFDeriv ℝ k F x (fun j => unitVector (dirs j))‖

/-- A smooth function with values in `[0, 1]` that equals one in the ball of radius one and has
compact support in the open ball of radius two. -/
structure IsUnitCutoff {d : ℕ} (χ : C(Vec d, ℝ)) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) (χ : Vec d → ℝ)
  tsupport_subset : tsupport (χ : Vec d → ℝ) ⊆ {y | euclideanNorm y < 2}
  mem_unit : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1
  eq_one : ∀ y, euclideanNorm y ≤ 1 → χ y = 1

/-- The coefficients `(I, 1) + χ((y - x) / ρ) (a(y) - I, μ(y) - 1)`. -/
noncomputable def localizedPair {d : ℕ} (χ : C(Vec d, ℝ)) (ρ : ℝ) (x : Vec d)
    (ω : FieldPair d) : FieldPair d :=
  ForcedLocality.retainedPair
    ⟨fun y => χ (ρ⁻¹ • (y - x)),
      χ.continuous.comp ((continuous_id.sub continuous_const).const_smul ρ⁻¹)⟩ ω

/-- The initial datum of the solution with index `ν` for the coefficients `b`. -/
noncomputable def spatialInitialDatum {d : ℕ} (hd : 2 ≤ d) (b : FieldPair d)
    (ν : EndpointIndex d) (ζ : ℂ) (y : Vec d) : ℂ :=
  match ν with
  | .inl i => (((1 / 2 : ℝ) * ∑ j, coordinateDerivative j (fun x => b.1 x j i) y : ℝ) : ℂ) +
      ζ * (b.1 y (firstDir hd) i : ℂ)
  | .inr true =>
      (((1 / 2 : ℝ) * ∑ j, coordinateDerivative j (fun x => b.1 x j (firstDir hd)) y : ℝ) : ℂ)
  | .inr false => ζ * (b.2 y : ℂ)

/-- The value of the initial datum where the coefficients are `(I, 1)`. The solution has the same
value at infinity for all times. -/
noncomputable def initialDatumAtInfinity {d : ℕ} (hd : 2 ≤ d) (ν : EndpointIndex d) (ζ : ℂ) : ℂ :=
  match ν with
  | .inl i => if i = firstDir hd then ζ else 0
  | .inr true => 0
  | .inr false => ζ

/-- For coefficients `b` that are `(I, 1)` outside a bounded set, the solution with index `ν` is the
constant `initialDatumAtInfinity hd ν ζ` plus the field `w t`, which is the evolution in
`L²(ℝᵈ)` of the difference between the initial datum and that constant. -/
def IsSpatialEvolution {d : ℕ} (hd : 2 ≤ d) (b : FieldPair d) (ν : EndpointIndex d) (ζ : ℂ)
    (w : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d))) : Prop :=
  ∃ (S Sdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Vec d)))
    (g : Lp ℂ 2 (volume : Measure (Vec d))),
    IsPhysicalComplexSemigroup b.1 (firstDir hd) ζ S ∧
    IsPhysicalComplexTransposeSemigroup b.1 (firstDir hd) ζ S Sdag ∧
    ((g : Vec d → ℂ) =ᵐ[volume] fun y =>
      spatialInitialDatum hd b ν ζ y - initialDatumAtInfinity hd ν ζ) ∧
    ∀ t : ℝ≥0, w t = match ν with
      | .inr true => Sdag t g
      | _ => S t g

/-- The open Euclidean ball. -/
def openBall {d : ℕ} (x : Vec d) (r : ℝ) : Set (Vec d) := {y | euclideanNorm (y - x) < r}

/-- `c` is the limit of the averages of `w` over the balls with center `x` when the radius tends
to zero. -/
def HasPointValue {d : ℕ} (w : Vec d → ℂ) (x : Vec d) (c : ℂ) : Prop :=
  Tendsto (fun r : ℝ => ⨍ y in openBall x r, w y) (𝓝[>] 0) (𝓝 c)

/-- The first coordinate of the martingale part of the path `γ` for the time-changed coefficient
`a`, without force. -/
noncomputable def firstMartingale {d : ℕ} (hd : 2 ≤ d) (a : Vec d → Mat d) (t : ℝ≥0)
    (γ : Path d) : ℝ :=
  γ t (firstDir hd) - γ 0 (firstDir hd) - ∫ s in (0 : ℝ)..(t : ℝ),
    (1 / 2 : ℝ) * ∑ j, coordinateDerivative j (fun x => a x j (firstDir hd)) (γ s.toNNReal)

/-- The quadratic variation of `firstMartingale`. -/
noncomputable def firstQuadraticVariation {d : ℕ} (hd : 2 ≤ d) (a : Vec d → Mat d) (t : ℝ≥0)
    (γ : Path d) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), a (γ s.toNNReal) (firstDir hd) (firstDir hd)

/-- The complex exponential weight with force `ζ`. -/
noncomputable def exponentialWeight {d : ℕ} (hd : 2 ≤ d) (a : Vec d → Mat d) (ζ : ℂ) (t : ℝ≥0)
    (γ : Path d) : ℂ :=
  Complex.exp (ζ * (firstMartingale hd a t γ : ℂ) -
    ζ ^ 2 / 2 * (firstQuadraticVariation hd a t γ : ℂ))

/-- The homogenized Gaussian kernel at time `1/2` with center `(z / 2) A e₁`, where `A` is the
homogenized matrix. -/
noncomputable def shiftedHalfKernel {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (z : ℂ) (x : Vec d) : ℂ :=
  homogenizedGaussianKernel Q (firstDir hd) (1 / 2) one_half_pos z x

/-- The test function that gives the leading field with index `ν` when it is paired with the
rescaled field of the coefficients, at the rescaled force `z`. -/
noncomputable def leadingTestFunction {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (ν : EndpointIndex d) (z : ℂ) (x : Vec d) :
    EuclideanSpace ℂ (JointObservationIndex d) :=
  WithLp.toLp 2 fun k => match ν, k with
    | .inr true, .inl (j, l) => if l = firstDir hd then
        -(1 / 2 : ℂ) * fderiv ℝ (shiftedHalfKernel hd Q (-z)) x (unitVector j) else 0
    | .inl i, .inl (j, l) => if l = i then
        -(1 / 2 : ℂ) * fderiv ℝ (shiftedHalfKernel hd Q z) x (unitVector j) +
          (if j = firstDir hd then z * shiftedHalfKernel hd Q z x else 0) else 0
    | .inr false, .inr _ => z * shiftedHalfKernel hd Q z x
    | _, _ => 0

/-- The bilinear covariance form of the test functions with index `∗` and `ν`. -/
noncomputable def leadingProfile {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (covariance : Matrix (JointObservationIndex d) (JointObservationIndex d) ℝ)
    (ν : EndpointIndex d) (z : ℂ) : ℂ :=
  ∫ x : Vec d, ∑ k : JointObservationIndex d, ∑ l : JointObservationIndex d,
    leadingTestFunction hd Q (.inr true) z x k * (covariance k l : ℂ) *
      leadingTestFunction hd Q ν z x l

end EinsteinFull.Dec19
