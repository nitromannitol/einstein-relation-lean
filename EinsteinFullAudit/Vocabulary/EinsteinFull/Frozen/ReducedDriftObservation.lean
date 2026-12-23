import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Complex.Basic
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ReducedLaw
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.SmoothEnvironment
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Calculus.Generator

/-! Vocabulary for `EinsteinFull.Frozen.ReducedDriftObservation`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory

namespace EinsteinFull

open EinsteinRelation

/-- The literal smooth reduced drift `β_i = (1/2) ∑_j ∂_j a_{ji}` at the
origin. The smooth-law domain makes the displayed spatial derivatives actual
derivatives on an almost-everywhere set; no derivative is selected. -/
def IsReducedDriftObservation {d : ℕ} {D : StructuralData d}
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange)
    (_hQ : HasSmoothBounds D Q) (β : Fin d → Lp ℂ 2 (reducedLaw Q)) : Prop :=
  ∀ i, (β i : FieldPair d → ℂ) =ᵐ[reducedLaw Q] fun ω =>
    ((1 / 2 : ℝ) * ∑ j, coordinateDerivative j (fun x => ω.1 x j i) 0 : ℝ)

end EinsteinFull
