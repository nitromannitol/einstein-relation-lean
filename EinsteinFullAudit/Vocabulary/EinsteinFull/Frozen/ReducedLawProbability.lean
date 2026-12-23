import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ReducedLaw

/-! Vocabulary for `EinsteinFull.Frozen.ReducedLawProbability`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory

namespace EinsteinFull

open EinsteinRelation

/-- The literal time-change pushforward is a probability law. -/
theorem reducedLaw_probability {d : ℕ} {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) : IsProbabilityMeasure (reducedLaw Q) := by
  unfold reducedLaw
  infer_instance

end EinsteinFull
