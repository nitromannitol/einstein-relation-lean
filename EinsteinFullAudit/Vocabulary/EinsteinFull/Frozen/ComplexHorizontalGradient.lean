import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Analysis.Complex.Basic
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ComplexHorizontalDerivative

/-! Vocabulary for `EinsteinFull.Frozen.ComplexHorizontalGradient`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory

namespace EinsteinFull

open EinsteinRelation

/-- The actual horizontal `H¹` gradient relation of Section 2. No representative
or gradient is selected, and no estimate is included in this predicate. -/
def HasComplexHorizontalGradient {d : ℕ} (Q : Measure (FieldPair d))
    (hQ : IsStationary Q) (f : Lp ℂ 2 Q) (G : Fin d → Lp ℂ 2 Q) : Prop :=
  ∀ i : Fin d, HasComplexHorizontalDerivative Q hQ i f (G i)

end EinsteinFull
