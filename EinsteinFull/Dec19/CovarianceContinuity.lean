import EinsteinFull.Frozen.GaussianAverage
import EinsteinFull.Calculus.SpatialPairingSupport
import EinsteinFull.Calculus.C4SmoothedDuhamelSupport
import EinsteinFull.Calculus.ComplexTranslationSupport

/-!
# Continuity of the covariance of two stationary fields

The covariance of two square integrable stationary fields, one of them shifted,
is a continuous function of the shift and is bounded by the product of the
two norms.
-/

open MeasureTheory EinsteinRelation

namespace EinsteinFull

/-- Cauchy and Schwarz for the bilinear pairing without conjugation: the
integral of the product of two square integrable complex functions is bounded
by the product of their norms. -/
theorem norm_integral_mul_le_of_L2 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : Lp ℂ 2 μ) : ‖∫ ω, f ω * g ω ∂μ‖ ≤ ‖f‖ * ‖g‖ := by
  have h1 : ∫ ω, f ω * g ω ∂μ =
      L1.integral ((ContinuousLinearMap.mul ℂ ℂ).holder 1 f g) := by
    rw [L1.integral_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) f g] with x hx
    rw [hx, ContinuousLinearMap.mul_apply']
  rw [h1]
  refine (L1.norm_integral_le _).trans ?_
  refine ((ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le f g).trans ?_
  have hm := ContinuousLinearMap.opNorm_mul_le ℂ ℂ
  have hfg : 0 ≤ ‖f‖ * ‖g‖ := mul_nonneg (norm_nonneg f) (norm_nonneg g)
  calc ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖f‖ * ‖g‖
      = ‖ContinuousLinearMap.mul ℂ ℂ‖ * (‖f‖ * ‖g‖) := by ring
    _ ≤ 1 * (‖f‖ * ‖g‖) := mul_le_mul_of_nonneg_right hm hfg
    _ = ‖f‖ * ‖g‖ := one_mul _

/-- The covariance of two stationary fields is a continuous function of the
shift, and it is bounded by the product of the norms. -/
theorem continuous_integral_mul_translation {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (Θ₁ Θ₂ : Lp ℂ 2 (reducedLaw Q)) :
    Continuous (fun z : Vec d => ∫ ω, Θ₁ ω *
      (complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) z Θ₂ :
        Lp ℂ 2 (reducedLaw Q)) ω ∂reducedLaw Q) ∧
    ∀ z : Vec d, ‖∫ ω, Θ₁ ω *
      (complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) z Θ₂ :
        Lp ℂ 2 (reducedLaw Q)) ω ∂reducedLaw Q‖ ≤ ‖Θ₁‖ * ‖Θ₂‖ := by
  letI := reducedLaw_probability Q
  refine ⟨?_, fun z => ?_⟩
  · -- The shifted field depends continuously on the shift, and the pairing
    -- with a fixed field is a continuous linear map.
    have hT : Continuous (fun z : Vec d =>
        complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) z Θ₂) :=
      (continuous_complexTranslation _ _).comp (continuous_id.prodMk continuous_const)
    have h := (c4EndpointPairing Q Θ₁).continuous.comp hT
    simpa only [Function.comp_def, c4EndpointPairing_apply] using h
  · -- Cauchy and Schwarz, and the shift preserves the norm.
    refine (norm_integral_mul_le_of_L2 _ Θ₁ _).trans ?_
    simp only [norm_complexTranslation, le_refl]

end EinsteinFull
