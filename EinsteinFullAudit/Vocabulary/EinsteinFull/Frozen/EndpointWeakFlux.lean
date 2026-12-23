import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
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
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ComplexHorizontalGradient
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.HomogenizedCoefficient
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.IndexedEndpoint
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ReducedLawStationary

/-! Vocabulary for `EinsteinFull.Frozen.EndpointWeakFlux`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory

namespace EinsteinFull

open EinsteinRelation

/-- The actual centered-weak-flux precursor: (a-A)Du forward and
(a-A)(Du-2*zeta*e_1*u) transpose. The gradient relation is literal;
this predicate contains no norm or approximation estimate. -/
def IsEndpointWeakFlux {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (ν : EndpointIndex d) (ζ : ℂ)
    (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (U : Lp ℂ 2 (reducedLaw Q)) (G J : Fin d → Lp ℂ 2 (reducedLaw Q)) : Prop :=
  HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) U G ∧
  ∀ j : Fin d, (J j : FieldPair d → ℂ) =ᵐ[reducedLaw Q] fun ω =>
    ∑ k : Fin d, (a j k ω - (homogenizedCoefficient Q j k : ℂ)) *
      (G k ω - match ν with
        | .inr true => 2 * ζ * (unitVector (⟨0, by omega⟩ : Fin d) k : ℂ) * U ω
        | _ => 0)

end EinsteinFull
