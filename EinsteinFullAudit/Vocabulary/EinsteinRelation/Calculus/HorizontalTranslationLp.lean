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
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Environment.CoefficientRestriction
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Probability.LocalSigma

/-! Vocabulary for `EinsteinRelation.Calculus.HorizontalTranslationLp`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory

noncomputable section

namespace EinsteinRelation

theorem measurePreserving_translate {d : ℕ} (Q : Measure (FieldPair d))
    (hQ : IsStationary Q) (x : Vec d) : MeasurePreserving (translate x) Q Q :=
  ⟨Probability.measurable_translate x, hQ x⟩

def translationLp {d : ℕ} (Q : Measure (FieldPair d)) (hQ : IsStationary Q)
    (x : Vec d) : Lp ℝ 2 Q →ₗᵢ[ℝ] Lp ℝ 2 Q :=
  Lp.compMeasurePreservingₗᵢ ℝ (translate x) (measurePreserving_translate Q hQ x)

end EinsteinRelation
