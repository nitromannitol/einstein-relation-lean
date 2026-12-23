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
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ComplexTranslation

/-! Vocabulary for `EinsteinFull.Frozen.ComplexHorizontalDerivative`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory Filter

open scoped Topology

namespace EinsteinFull

open EinsteinRelation

/-- The domain/value relation for the horizontal generator in direction `e_i`:
the two-sided strong derivative of the actual complex `L²` translation group. -/
def HasComplexHorizontalDerivative {d : ℕ} (Q : Measure (FieldPair d))
    (hQ : IsStationary Q) (i : Fin d) (f g : Lp ℂ 2 Q) : Prop :=
  Tendsto (fun t : ℝ => (t : ℂ)⁻¹ •
    (complexTranslation Q hQ (t • unitVector i) f - f))
    (𝓝[≠] (0 : ℝ)) (𝓝 g)

end EinsteinFull
