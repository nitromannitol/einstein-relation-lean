import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Calculus.HorizontalSobolev

/-! Vocabulary for `EinsteinRelation.Correctors.HorizontalH1GradientLinear`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory

namespace EinsteinRelation

theorem horizontalH1Gradient_add {d : ℕ} (Q : Measure (FieldPair d)) (hQ : IsStationary Q)
    (f g : horizontalH1 Q hQ) (i : Fin d) :
    horizontalH1Gradient Q hQ (f + g) i =
      horizontalH1Gradient Q hQ f i + horizontalH1Gradient Q hQ g i := by
  have hadd : ∀ j : Fin d, HasHorizontalLpDerivative Q hQ j ((f + g : horizontalH1 Q hQ) : Lp ℝ 2 Q)
      (horizontalH1Gradient Q hQ f j + horizontalH1Gradient Q hQ g j) := fun j => by
    rw [Submodule.coe_add]
    exact (hasHorizontalLpDerivative_horizontalH1Gradient Q hQ f j).add
      (hasHorizontalLpDerivative_horizontalH1Gradient Q hQ g j)
  exact congrFun (horizontalH1Gradient_eq_of_hasHorizontalLpDerivative Q hQ (f + g)
    (fun j => horizontalH1Gradient Q hQ f j + horizontalH1Gradient Q hQ g j) hadd) i

theorem horizontalH1Gradient_smul {d : ℕ} (Q : Measure (FieldPair d)) (hQ : IsStationary Q)
    (c : ℝ) (f : horizontalH1 Q hQ) (i : Fin d) :
    horizontalH1Gradient Q hQ (c • f) i = c • horizontalH1Gradient Q hQ f i := by
  have hsmul : ∀ j : Fin d,
      HasHorizontalLpDerivative Q hQ j ((c • f : horizontalH1 Q hQ) : Lp ℝ 2 Q)
        (c • horizontalH1Gradient Q hQ f j) := fun j => by
    rw [Submodule.coe_smul]
    exact (hasHorizontalLpDerivative_horizontalH1Gradient Q hQ f j).smul c
  exact congrFun (horizontalH1Gradient_eq_of_hasHorizontalLpDerivative Q hQ (c • f)
    (fun j => c • horizontalH1Gradient Q hQ f j) hsmul) i

end EinsteinRelation
