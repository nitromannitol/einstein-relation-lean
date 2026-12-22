import EinsteinFull.Dec19.GaussianBallAverage
import EinsteinFull.Dec19.FluxBallAverage

/-!
# Gaussian averages of the weak flux at scales below the diffusive scale

For `s ≤ t` the Gaussian average at scale `s` of the centred weak flux of an evolved field is
bounded in `L^p` of the environment by `t^(-1/2) (t/s)^(d/4)` times the field at time `t / 8`. The
average is first bounded by the root mean square of the flux over balls of radius `√t`, and these
are bounded by the field.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull

open EinsteinRelation

/-- The `L^p` norm of the Gaussian average at scale `s ≤ t` of the centred weak flux of an evolved
field at time `t ≥ 1`, in terms of the field at time `t / 8`. The constant depends on `d`, `D` and
`p`. -/
theorem exists_eLpNorm_flux_average_le_of_small_scale (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d)
    (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)), Dec19.IsObservationTriple Q hQ β a μ →
    ∀ (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)),
      Dec19.IsEvolutionPair hd Q P Pdag →
    ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 2 → ∀ t : ℝ≥0, 1 ≤ (t : ℝ) →
    ∀ G J : Fin d → Lp ℂ 2 (reducedLaw Q),
      IsEndpointWeakFlux hd Q ν ζ a (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) G J →
    ∀ (s : ℝ) (hs : 0 < s), s ≤ t → ∀ j : Fin d,
      eLpNorm (gaussianAverage hd Q s hs (centeredComplexLp Q (J j)) : FieldPair d → ℂ)
          (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal (C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * (t : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((t : ℝ) / s) ^ ((d : ℝ) / 4)) *
          eLpNorm (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ (t / 8) : FieldPair d → ℂ)
            (ENNReal.ofReal p) (reducedLaw Q) := by
  obtain ⟨A, hA, hball⟩ := exists_eLpNorm_gaussianAverage_le_of_ball_average d hd D.ellipticity
  obtain ⟨K, hK, hflux⟩ := exists_eLpNorm_flux_ball_average_le d hd D p hp
  refine ⟨max (A * K) K, lt_max_of_lt_right hK, ?_⟩
  intro Q hQ β a μ hobs P Pdag hP ν ζ hζ t ht G J hJ s hs hst j
  have ht0 : 0 < (t : ℝ) := zero_lt_one.trans_le ht
  refine (hball D.dependenceRange Q p hp (J j) s t hs hst _
    (hflux Q hQ β a μ hobs P Pdag hP ν ζ hζ t ht G J hJ j)).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr ENNReal.ofReal ?_ * _
  have hexp : Real.exp (K * ‖ζ‖ ^ 2 * (t : ℝ)) ≤
      Real.exp (max (A * K) K * ‖ζ‖ ^ 2 * (t : ℝ)) := by
    gcongr
    exact le_max_right _ _
  have hAK : A * K ≤ max (A * K) K := le_max_left _ _
  calc A * ((t : ℝ) / s) ^ ((d : ℝ) / 4) *
        (K * Real.exp (K * ‖ζ‖ ^ 2 * (t : ℝ)) * (t : ℝ) ^ (-(1 / 2 : ℝ)))
      = (A * K) * Real.exp (K * ‖ζ‖ ^ 2 * (t : ℝ)) * (t : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((t : ℝ) / s) ^ ((d : ℝ) / 4) := by ring
    _ ≤ max (A * K) K * Real.exp (max (A * K) K * ‖ζ‖ ^ 2 * (t : ℝ)) *
          (t : ℝ) ^ (-(1 / 2 : ℝ)) * ((t : ℝ) / s) ^ ((d : ℝ) / 4) := by
      gcongr

end EinsteinFull
