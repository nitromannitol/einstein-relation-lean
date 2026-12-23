import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Environment.Reduction

/-! Vocabulary for `EinsteinRelation.Environment.CoefficientRestriction`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

namespace EinsteinRelation

/-- Canonical continuous matrix fields, with the compact-open Borel structure. -/
abbrev CoefficientField (d : ℕ) := C(Vec d, Mat d)

/-- The actual reduced matrix field of a physical environment. -/
noncomputable def reducedMatrixField {d : ℕ} (ω : FieldPair d) : CoefficientField d :=
  (reduce ω).1

end EinsteinRelation
