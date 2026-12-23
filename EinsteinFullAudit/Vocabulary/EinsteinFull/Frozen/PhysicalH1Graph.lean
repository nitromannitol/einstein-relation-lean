import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Complex.Basic
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.PhysicalForceMeasure
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Calculus.Weak

/-! Vocabulary for `EinsteinFull.Frozen.PhysicalH1Graph`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory

namespace EinsteinFull

open EinsteinRelation

/-- The full complex physical H1 graph: L2 classes whose actual representatives
have the displayed distributional derivatives. The reference weak derivative
is with respect to dx. The public reference measure is Lebesgue measure or
one of the source physical gauge measures; arbitrary singular measures are excluded. -/
def IsPhysicalH1Graph {d : ℕ} (m : Measure (Vec d))
    (_hm : m = volume ∨ ∃ (i : Fin d) (lam : ℝ), m = physicalForceMeasure i lam)
    (u : Lp ℂ 2 m) (G : Fin d → Lp ℂ 2 m) : Prop :=
  (∀ j : Fin d, HasWeakPartialDerivative Set.univ j
    (fun x => (u x).re) (fun x => (G j x).re)) ∧
  (∀ j : Fin d, HasWeakPartialDerivative Set.univ j
    (fun x => (u x).im) (fun x => (G j x).im))

end EinsteinFull
