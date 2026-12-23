import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Ring
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Clock.PhysicalClock

/-! Vocabulary for `EinsteinRelation.Clock.ClockSpeedMeaningSupport`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open Filter MeasureTheory

open scoped NNReal Topology

namespace EinsteinRelation.Clock.PhysicalClockSpeedMeaningV5

/-- The clock rate of a reduced path in its original nonnegative time variable. -/
def HasClockSpeed {d : ℕ} (ω : FieldPair d) (γ : Path d) (η : ℝ) : Prop :=
  Tendsto (fun t : ℝ≥0 =>
    (physicalPathClock ω γ t : ℝ) / (t : ℝ)) atTop (𝓝 η)

end EinsteinRelation.Clock.PhysicalClockSpeedMeaningV5
