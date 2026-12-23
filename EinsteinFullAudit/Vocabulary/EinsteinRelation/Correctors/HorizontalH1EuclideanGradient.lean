import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Calculus.HorizontalSobolev
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Correctors.EuclideanLpCoordinateAssembly

/-! Vocabulary for `EinsteinRelation.Correctors.HorizontalH1EuclideanGradient`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory

namespace EinsteinRelation.Correctors

theorem exists_euclidean_horizontalH1Gradient {d : ℕ} (Q : Measure (FieldPair d))
    (hQ : IsStationary Q) (f : horizontalH1 Q hQ) :
    ∃ g : Lp (EuclideanSpace ℝ (Fin d)) 2 Q,
      (∀ i : Fin d, (fun ω => g ω i) =ᵐ[Q] (horizontalH1Gradient Q hQ f i : FieldPair d → ℝ)) ∧
      ‖g‖^2 = ∑ i : Fin d, ‖horizontalH1Gradient Q hQ f i‖^2 :=
  exists_Lp_euclidean_of_coordinates Q (horizontalH1Gradient Q hQ f)

end EinsteinRelation.Correctors
