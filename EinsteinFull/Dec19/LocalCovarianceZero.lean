import EinsteinFull.Blueprint.G3.Proofs.S3LocalAvCov

/-!
# Covariance of two separated local observations

Let `Θ₁` and `Θ₂` be square-integrable observations of the reduced joint law that depend only on
the environment in the Euclidean ball of radius `R` around the origin, and let `Θ₂` be centered.
If `z` is farther from the origin than `2 R` plus the range of dependence, then the observation
`Θ₁` and the translate of `Θ₂` by `z` depend on the environment in two balls that are far apart,
hence they are independent, and the integral of their product vanishes.
-/

open MeasureTheory EinsteinRelation

namespace EinsteinFull

open S3LocalAv

/-- Two local observations, the second one centered, are uncorrelated once the second one is
translated by a vector longer than twice their range plus the range of dependence. -/
theorem integral_mul_translation_eq_zero_of_local {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    {R Rc : ℝ} (hRc : 2 * R + (|r₀| + 1) ≤ Rc) (Θ₁ Θ₂ : Lp ℂ 2 (reducedLaw Q))
    (h₂ : ∫ ω, Θ₂ ω ∂reducedLaw Q = 0) (hloc₁ : Blueprint.IsLocalRep Q R Θ₁)
    (hloc₂ : Blueprint.IsLocalRep Q R Θ₂) (z : Vec d) (hz : Rc ≤ euclideanNorm z) :
    ∫ ω, Θ₁ ω * (complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) z Θ₂ :
      Lp ℂ 2 (reducedLaw Q)) ω ∂reducedLaw Q = 0 := by
  letI := reducedLaw_probability Q
  obtain ⟨g₁, hg₁, hgf₁⟩ := hloc₁
  obtain ⟨g₂, hg₂, hgf₂⟩ := hloc₂
  have hst := reducedLaw_stationary Q
  have hmp : MeasurePreserving (translate z) (reducedLaw Q) (reducedLaw Q) :=
    measurePreserving_translate (reducedLaw Q) hst z
  -- the translate of the second representative only sees the ball of radius `R` around `z`
  have hgm : Measurable[localSigma {p : Vec d | euclideanNorm (p - z) < R}]
      (fun ω => g₂ (translate z ω)) := by
    refine hg₂.comp (measurable_translate_localSigma z ?_)
    intro u hu
    show euclideanNorm (z + u - z) < R
    rw [add_sub_cancel_left]
    exact hu
  -- it represents the translated class
  have hTz : complexTranslation (reducedLaw Q) hst z Θ₂ =ᵐ[reducedLaw Q]
      fun ω => g₂ (translate z ω) := by
    have h1 := coeFn_complexTranslation (reducedLaw Q) hst z Θ₂
    have h2 : (fun ω => g₂ (translate z ω)) =ᵐ[reducedLaw Q]
        fun ω => (Θ₂ : FieldPair d → ℂ) (translate z ω) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hgf₂
    exact h1.trans h2.symm
  -- by stationarity, the translated representative is centered
  have hmean : ∫ ω, g₂ (translate z ω) ∂reducedLaw Q = 0 := by
    have h1 : ∫ ω, g₂ (translate z ω) ∂reducedLaw Q =
        ∫ ω, (Θ₂ : FieldPair d → ℂ) (translate z ω) ∂reducedLaw Q :=
      integral_congr_ae (hmp.quasiMeasurePreserving.ae_eq_comp hgf₂)
    have h2 := integral_map (μ := reducedLaw Q) hmp.measurable.aemeasurable
      (f := (Θ₂ : FieldPair d → ℂ)) (by rw [hst z]; exact Lp.aestronglyMeasurable Θ₂)
    rw [hst z] at h2
    rw [h1, ← h2, h₂]
  -- the integral equals the integral of the product of the representatives
  have hprod : ∫ ω, Θ₁ ω * (complexTranslation (reducedLaw Q) hst z Θ₂ :
      Lp ℂ 2 (reducedLaw Q)) ω ∂reducedLaw Q =
        ∫ ω, g₁ ω * g₂ (translate z ω) ∂reducedLaw Q := by
    apply integral_congr_ae
    filter_upwards [hgf₁, hTz] with ω h1 h2
    rw [h1, h2]
  -- the two balls are separated by more than the range of dependence
  have hsep : ∀ p ∈ {p : Vec d | euclideanNorm p < R},
      ∀ q ∈ {p : Vec d | euclideanNorm (p - z) < R}, |r₀| + 1 ≤ euclideanNorm (p - q) := by
    intro p hp q hq
    have hp' : euclideanNorm p < R := hp
    have hq' : euclideanNorm (z - q) < R := by
      rw [euclideanNorm_sub_comm']
      exact hq
    have hpq : euclideanNorm (q - p) = euclideanNorm (p - q) := euclideanNorm_sub_comm' q p
    have e1 : z = ((z - q) + (q - p)) + p := by abel
    have h1 := TimeChange.euclideanNorm_add_le ((z - q) + (q - p)) p
    have h2 := TimeChange.euclideanNorm_add_le (z - q) (q - p)
    have h3 : Rc ≤ euclideanNorm (((z - q) + (q - p)) + p) := by rw [← e1]; exact hz
    linarith
  have hU : MeasurableSet {p : Vec d | euclideanNorm p < R} :=
    (isOpen_lt continuous_euclideanNorm' continuous_const).measurableSet
  have hi := reducedLaw_hasFiniteRange Q _ _ hU (measurableSet_euclideanBall z R)
    ⟨|r₀| + 1, by linarith [le_abs_self r₀], hsep⟩
  have hind : ProbabilityTheory.IndepFun g₁ (fun ω => g₂ (translate z ω)) (reducedLaw Q) :=
    ProbabilityTheory.indep_of_indep_of_le_right
      (ProbabilityTheory.indep_of_indep_of_le_left hi hg₁.comap_le) hgm.comap_le
  have hA_ae : AEStronglyMeasurable g₁ (reducedLaw Q) :=
    (Lp.aestronglyMeasurable Θ₁).congr hgf₁.symm
  have hB_ae : AEStronglyMeasurable (fun ω => g₂ (translate z ω)) (reducedLaw Q) :=
    (Lp.aestronglyMeasurable (complexTranslation (reducedLaw Q) hst z Θ₂)).congr hTz
  rw [hprod, hind.integral_fun_mul_eq_mul_integral hA_ae hB_ae, hmean, mul_zero]

end EinsteinFull
