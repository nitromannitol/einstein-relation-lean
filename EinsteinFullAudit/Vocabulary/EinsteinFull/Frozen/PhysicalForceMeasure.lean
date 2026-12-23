import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Environment.Basic

/-! Vocabulary for `EinsteinFull.Frozen.PhysicalForceMeasure`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory

namespace EinsteinFull

open EinsteinRelation

/-- Physical-space measure exp(2*lambda*x_i) dx, with no environment-law weight. -/
noncomputable def physicalForceMeasure {d : ℕ} (i : Fin d) (lam : ℝ) : Measure (Vec d) :=
  volume.withDensity (fun x => ENNReal.ofReal (Real.exp (2 * lam * x i)))

end EinsteinFull
