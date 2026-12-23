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
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.PhysicalH1Graph

/-! Vocabulary for `EinsteinFull.Calculus.PhysicalComplexEvolution`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory Filter

open scoped Topology NNReal BigOperators

namespace EinsteinFull

open EinsteinRelation

def IsPhysicalComplexGeneratorPair {d : ℕ} (a : Vec d → Mat d)
    (i : Fin d) (ζ : ℂ)
    (f g : Lp ℂ 2 (volume : Measure (Vec d))) : Prop :=
  ∃ Gf : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
    IsPhysicalH1Graph volume (Or.inl rfl) f Gf ∧
    ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
      (Gv : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) v Gv →
      (∫ x, g x * v x) =
        -(1 / 2 : ℂ) * (∫ x,
          ∑ j, ∑ k, (a x j k : ℂ) * Gf k x * Gv j x) +
        ζ * (∫ x, (∑ j, (a x j i : ℂ) * Gf j x) * v x)

/-- The physical bilinear transpose graph, without complex conjugation.
The drift is in divergence form: `-zeta div(a e_i f)`. -/
def IsPhysicalComplexTransposeGeneratorPair {d : ℕ} (a : Vec d → Mat d)
    (i : Fin d) (ζ : ℂ)
    (f g : Lp ℂ 2 (volume : Measure (Vec d))) : Prop :=
  ∃ Gf : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
    IsPhysicalH1Graph volume (Or.inl rfl) f Gf ∧
    ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
      (Gv : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) v Gv →
      (∫ x, g x * v x) =
        -(1 / 2 : ℂ) * (∫ x,
          ∑ j, ∑ k, (a x k j : ℂ) * Gf k x * Gv j x) +
        ζ * (∫ x, f x * (∑ j, (a x j i : ℂ) * Gv j x))

/-- C0 evolution on physical L2(dx), identified by equality of its complete
infinitesimal-generator graph with the actual physical weak graph. -/
def IsPhysicalComplexSemigroup {d : ℕ} (a : Vec d → Mat d)
    (i : Fin d) (ζ : ℂ)
    (P : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Vec d))) : Prop :=
  P 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (Vec d))) ∧
  (∀ s t : ℝ≥0, P (s + t) = (P s).comp (P t)) ∧
  (∀ f : Lp ℂ 2 (volume : Measure (Vec d)), Continuous (fun t : ℝ≥0 => P t f)) ∧
  ∀ f g : Lp ℂ 2 (volume : Measure (Vec d)),
    Tendsto (fun t : ℝ≥0 => ((t : ℝ) : ℂ)⁻¹ • (P t f - f))
      (𝓝[>] (0 : ℝ≥0)) (𝓝 g) ↔ IsPhysicalComplexGeneratorPair a i ζ f g

/-- The physical C0 transpose evolution, with its complete weak generator
graph and the bilinear dx pairing. No analytic or kernel estimate is assumed. -/
def IsPhysicalComplexTransposeSemigroup {d : ℕ} (a : Vec d → Mat d)
    (i : Fin d) (ζ : ℂ)
    (P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Vec d))) : Prop :=
  Pdag 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (Vec d))) ∧
  (∀ s t : ℝ≥0, Pdag (s + t) = (Pdag s).comp (Pdag t)) ∧
  (∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
    Continuous (fun t : ℝ≥0 => Pdag t f)) ∧
  (∀ f g : Lp ℂ 2 (volume : Measure (Vec d)),
    Tendsto (fun t : ℝ≥0 => ((t : ℝ) : ℂ)⁻¹ • (Pdag t f - f))
      (𝓝[>] (0 : ℝ≥0)) (𝓝 g) ↔
      IsPhysicalComplexTransposeGeneratorPair a i ζ f g) ∧
  ∀ (t : ℝ≥0) (f g : Lp ℂ 2 (volume : Measure (Vec d))),
    (∫ x, P t f x * g x) = ∫ x, f x * Pdag t g x

end EinsteinFull
