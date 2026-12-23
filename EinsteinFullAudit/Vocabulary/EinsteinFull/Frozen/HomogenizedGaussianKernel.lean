import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.L2Space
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
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.HomogenizedCoefficient

/-! Vocabulary for `EinsteinFull.Frozen.HomogenizedGaussianKernel`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

namespace EinsteinFull

open EinsteinRelation

/-- The Gaussian kernel of (1/2) A:D² + zeta (A e_i).D, with its
bilinear entire continuation in the force. A is the actual homogenized matrix. -/
noncomputable def homogenizedGaussianKernel {d : ℕ} {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (i : Fin d) (s : ℝ) (_hs : 0 < s)
    (ζ : ℂ) (x : Vec d) : ℂ :=
  let A := homogenizedCoefficient Q
  let v := A.mulVec (unitVector i)
  let w : Fin d → ℂ := fun j => (x j : ℂ) - ζ * (s : ℂ) * (v j : ℂ)
  (((2 * Real.pi * s) ^ (-(d : ℝ) / 2) / Real.sqrt A.det : ℝ) : ℂ) *
    Complex.exp (-(∑ j : Fin d, ∑ k : Fin d,
      w j * ((A⁻¹) j k : ℂ) * w k) / (2 * (s : ℂ)))

end EinsteinFull
