import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Congr
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ReducedLaw
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.SmoothEnvironment
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Calculus.Generator
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Environment.CoefficientRestriction

/-! Vocabulary for `EinsteinFull.Calculus.C1ForcedLocalityClosureSupport`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory Filter

open scoped Topology

namespace EinsteinFull.ForcedLocality

open EinsteinRelation

/-- Apply the same deterministic cutoff to both coordinates of the environment. -/
def retainedPair {d : ℕ} (χ : C(Vec d, ℝ)) (ω : FieldPair d) : FieldPair d :=
  (⟨fun x => χ x • ω.1 x + (1 - χ x) • (1 : Mat d),
    (χ.continuous.smul ω.1.continuous).add
      ((continuous_const.sub χ.continuous).smul continuous_const)⟩,
   ⟨fun x => χ x * ω.2 x + (1 - χ x),
    (χ.continuous.mul ω.2.continuous).add (continuous_const.sub χ.continuous)⟩)

end EinsteinFull.ForcedLocality
