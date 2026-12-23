import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ReducedLaw

/-! Vocabulary for `EinsteinFull.Frozen.ReducedLawStationary`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory

namespace EinsteinFull

open EinsteinRelation

/-- Translation covariance of the literal time change preserves the actual
stationary law; this supplies the horizontal calculus on reduced pairs. -/
theorem reducedLaw_stationary {d : ℕ} {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) : IsStationary (reducedLaw Q) := by
  intro x
  rw [reducedLaw, Measure.map_map (Probability.measurable_translate x)
    Probability.measurable_reduce]
  have hcomp : translate x ∘ reduce = reduce ∘ translate x := by
    funext ω
    exact (reduce_translate ω x).symm
  rw [hcomp, ← Measure.map_map Probability.measurable_reduce
    (Probability.measurable_translate x), Q.stationary x]

end EinsteinFull
