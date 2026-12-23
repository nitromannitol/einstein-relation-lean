import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Environment.Basic

/-! Vocabulary for `EinsteinRelation.Clock.PathClock`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory

open scoped NNReal

namespace EinsteinRelation.Clock

/-- The additive clock obtained by integrating a spatial density along a path. -/
noncomputable def pathClock {d : ℕ} (μ : Vec d → ℝ)
    (γ : C(ℝ≥0, Vec d)) (t : ℝ≥0) : ℝ :=
  ∫ u in (0 : ℝ)..(t : ℝ), μ (γ u.toNNReal)

end EinsteinRelation.Clock
