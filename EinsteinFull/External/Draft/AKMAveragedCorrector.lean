import EinsteinRelation.External.AKMEnergyDensitySources
import EinsteinRelation.External.AKMCorrectorOscillation

open MeasureTheory

namespace EinsteinFull.External.Draft
open EinsteinRelation
open EinsteinRelation.Environment.AKMTestIntegralSupport
open EinsteinRelation.External.AKM

/-- DRAFT for graph leaf `external:AKM#4.1`: AKM Theorem 4.1, printed p. 124,
the bound (4.2) on the spatial Gaussian average of the corrector gradient, with
stochastic exponent `s = 1`, which is the part of the theorem that the proofs use.
The kernel has variance `2 r²`, the direction lies in the open Euclidean unit
ball, `r ≥ 1`, and the constant depends only on `d` and `K` and precedes the law,
direction, center and scale. Source objects are existentially selected on the
source law, and the homogenized matrix is characterized by the source
Dirichlet-energy limit. The flux and energy bounds (4.3)–(4.4) and the bounds
(4.5)–(4.7) of the scalar potential are not part of this statement.
This proposition is not an admitted literature axiom. -/
def akmAveragedCorrectorStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ K : ℝ, 1 < K →
    ∃ C : ℝ, 0 < C ∧
    ∀ (P : Measure (Coefficient d K)), LawHypotheses P →
      ∃ S : SourceObjects P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • (S.corrector e).grad a y) volume) ∧
        OsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • (S.corrector e).grad a y))
          1 (C * r ^ (-(d : ℝ) / 2))

end EinsteinFull.External.Draft
