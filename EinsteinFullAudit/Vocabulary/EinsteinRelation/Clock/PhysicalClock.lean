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
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Clock.PathClock
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Diffusion.Basic
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Environment.Bounds

/-! Vocabulary for `EinsteinRelation.Clock.PhysicalClock`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open Filter MeasureTheory

open scoped NNReal Topology

namespace EinsteinRelation.Clock

/-- The physical clock as a map on nonnegative time. -/
noncomputable def physicalPathClock {d : ℕ} (ω : FieldPair d) (γ : Path d)
    (t : ℝ≥0) : ℝ≥0 :=
  ⟨pathClock (clockDensity ω) γ t,
    intervalIntegral.integral_nonneg t.property
      (fun u _ => (clockDensity_pos ω (γ u.toNNReal)).le)⟩

end EinsteinRelation.Clock
