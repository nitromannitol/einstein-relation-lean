import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Complex.Basic
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ReducedLaw

/-! Vocabulary for `EinsteinFull.Frozen.ReducedClockObservation`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory

namespace EinsteinFull

open EinsteinRelation

/-- The clock density of the reduced pair, viewed in complex `L²`. -/
def IsReducedClockObservation {d : ℕ} {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (μ : Lp ℂ 2 (reducedLaw Q)) : Prop :=
  (μ : FieldPair d → ℂ) =ᵐ[reducedLaw Q] fun ω => (ω.2 0 : ℂ)

end EinsteinFull
