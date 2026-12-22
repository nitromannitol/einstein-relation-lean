import EinsteinFull.Frozen.ComplexTransposeSemigroup
import EinsteinFull.Frozen.IndexedEndpoint
import EinsteinFull.Frozen.UncenteredEndpoint
import EinsteinFull.Frozen.EndpointWeakFlux
import EinsteinFull.Frozen.GaussianAverage
import EinsteinFull.Frozen.ModelVelocityEndpoint
import EinsteinFull.Frozen.ModelTransposeEndpoint
import EinsteinFull.Frozen.ModelClockEndpoint
import EinsteinFull.Frozen.JointCovariance
import EinsteinFull.Frozen.SmoothEnvironment
import EinsteinFull.Frozen.ComplexEnvironmentSemigroup
import EinsteinFull.Frozen.ReducedCoefficientObservation
import EinsteinFull.Frozen.ReducedDriftObservation
import EinsteinFull.Frozen.ReducedClockObservation
import EinsteinFull.Frozen.VelocityCorrelation
import EinsteinFull.Frozen.ClockCorrelation
import EinsteinFull.Frozen.HomogenizedCoefficient
import EinsteinFull.Frozen.ComplexGaussianProfile
import EinsteinFull.Frozen.RegenerationCoupling
import EinsteinFull.Frozen.RegenerationNoReturn
import EinsteinFull.Frozen.RegenerationTime
import EinsteinFull.Frozen.RegenerationRecord

/-!
# Definitions for the second version of the paper

The environment, the reduced law, the semigroup of the environment seen from the particle and the
regeneration times are those of `EinsteinFull.Frozen`. This file adds the objects that the
statements in `EinsteinFull.Dec19.Statements` use in addition.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

/-! ## The setting -/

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

/-! ## Correlation kernels and their Gaussian profiles -/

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

/-! ## Regeneration -/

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

/-! ## Evolved fields, their fluxes and their approximation -/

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

end EinsteinFull.Dec19
