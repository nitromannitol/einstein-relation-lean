import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.ClockEndpoint
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.EndpointIndex
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.TransposeEndpoint
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.VelocityEndpoint

/-! Vocabulary for `EinsteinFull.Frozen.IndexedEndpoint`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory

open scoped NNReal

namespace EinsteinFull

open EinsteinRelation

/-- The actual d+2 stationary endpoints, retaining which equation each solves. -/
noncomputable def indexedEndpoint {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (ν : EndpointIndex d) (ζ : ℂ)
    (P Pdag : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (β : Fin d → Lp ℂ 2 (reducedLaw Q))
    (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q)) (μ : Lp ℂ 2 (reducedLaw Q))
    (t : ℝ≥0) : Lp ℂ 2 (reducedLaw Q) :=
  match ν with
  | .inl i => velocityEndpoint Q ⟨0, by omega⟩ i ζ P β a t
  | .inr true => transposeEndpoint Q ⟨0, by omega⟩ Pdag β t
  | .inr false => clockEndpoint Q ζ P μ t

end EinsteinFull
