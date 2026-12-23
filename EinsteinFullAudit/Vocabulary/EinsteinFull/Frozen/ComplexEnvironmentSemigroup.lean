import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Analysis.Complex.Basic
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ComplexGeneratorGraph

/-! Vocabulary for `EinsteinFull.Frozen.ComplexEnvironmentSemigroup`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory Filter

open scoped Topology NNReal

namespace EinsteinFull

open EinsteinRelation

/-- The `C₀` semigroup of the paper's complex generator, specified by equality
of its complete infinitesimal-generator graph with the actual weak-form graph.
This predicate includes no force analyticity, growth estimate, decay estimate,
locality, corrector, covariance, or response conclusion. -/
def IsComplexEnvironmentSemigroup {d : ℕ} {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (i : Fin d) (ζ : ℂ)
    (P : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)) : Prop :=
  P 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (reducedLaw Q)) ∧
  (∀ s t : ℝ≥0, P (s + t) = (P s).comp (P t)) ∧
  (∀ f : Lp ℂ 2 (reducedLaw Q), Continuous (fun t : ℝ≥0 => P t f)) ∧
  ∀ f g : Lp ℂ 2 (reducedLaw Q),
    Tendsto (fun t : ℝ≥0 => ((t : ℝ) : ℂ)⁻¹ • (P t f - f))
      (𝓝[>] (0 : ℝ≥0)) (𝓝 g) ↔ IsComplexGeneratorPair Q i ζ f g

end EinsteinFull
