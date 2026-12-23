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
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Calculus.HorizontalTranslationLp

/-! Vocabulary for `EinsteinFull.Frozen.ComplexTranslation`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory

namespace EinsteinFull

open EinsteinRelation

/-- The actual complex `L²` translation action from Section 2, on the canonical
joint coefficient-pair space with its stationary law. -/
noncomputable def complexTranslation {d : ℕ} (Q : Measure (FieldPair d))
    (hQ : IsStationary Q) (x : Vec d) : Lp ℂ 2 Q →ₗᵢ[ℂ] Lp ℂ 2 Q :=
  Lp.compMeasurePreservingₗᵢ ℂ (translate x) (measurePreserving_translate Q hQ x)

end EinsteinFull
