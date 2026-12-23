import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Ring
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Topology.List
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Probability.ConditionalProbability
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.RegenerationCoupling

/-! Vocabulary for `EinsteinFull.Frozen.RegenerationRecord`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

namespace EinsteinFull

open EinsteinRelation

/-- The shifted path, future coins and BOTH reduced fields on x₁ ≥ -2R.
The blueprint's finite-time fallback is used only on the null infinite-time
event under the source coupling and its cited regeneration tail bound. -/
noncomputable def regenerationRecord {d : ℕ} (hd : 2 ≤ d) (lam l : ℝ)
    (k : ℕ) (ωz : FieldPair d × Regeneration.CoupledSample d) :
    Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (l / lam) :=
  Regeneration.Renewal.cycleRecord hd lam l k ωz

end EinsteinFull
