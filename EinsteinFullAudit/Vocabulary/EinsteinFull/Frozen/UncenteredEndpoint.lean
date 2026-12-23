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
import EinsteinFullAudit.Vocabulary.EinsteinFull.Frozen.IndexedEndpoint

/-! Vocabulary for `EinsteinFull.Frozen.UncenteredEndpoint`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

open MeasureTheory

open scoped NNReal

namespace EinsteinFull

open EinsteinRelation

/-- The uncentered scalar underlying each displayed stationary endpoint. -/
noncomputable def uncenteredEndpoint {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (ν : EndpointIndex d) (ζ : ℂ)
    (P Pdag : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (β : Fin d → Lp ℂ 2 (reducedLaw Q))
    (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q)) (μ : Lp ℂ 2 (reducedLaw Q))
    (t : ℝ≥0) : Lp ℂ 2 (reducedLaw Q) :=
  match ν with
  | .inl i => P t (β i + ζ • a ⟨0, by omega⟩ i)
  | .inr true => transposeEndpoint Q ⟨0, by omega⟩ Pdag β t
  | .inr false => ζ • P t μ

end EinsteinFull
