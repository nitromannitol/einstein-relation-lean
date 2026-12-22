import EinsteinFull.Dec19.FieldComparisonFlux
import EinsteinFull.Dec19.FieldComparisonSource
import EinsteinFull.Calculus.C4SmoothedDuhamelSupport
import EinsteinFull.Calculus.C8UnforcedDriftGaussianDecay
import EinsteinFull.Calculus.ComplexHorizontalMeanSupport
import EinsteinFull.Calculus.ComplexOperatorAnalyticSupport
import EinsteinFull.Calculus.ComplexTransposeSupport

/-!
# The model endpoint as the homogenized evolution plus the integrated flux at force zero

The model endpoint at time `T` is the homogenized evolution of the initial field, plus the source
operator at time `T` applied to the integral over all times of the centered flux at force zero.
Three facts are taken as hypotheses: the homogenized average of the drift is the derivative average
of the centered coefficient, the transposed field at force zero is the velocity field in the
direction of the force, and the integral of the centered flux at force zero.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull.Blueprint

/-- The homogenized average of the drift is half the sum of the derivative averages of the centered
entries of the coefficient matrix. -/
def DriftDivergenceIdentity : Prop :=
  ∀ (d : ℕ) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q)),
    IsReducedDriftObservation Q hQ β → IsReducedCoefficientObservation Q a →
    ∀ (e : Fin d) (s : ℝ) (hs : 0 < s) (w : ℂ) (i : Fin d),
      homogeneousAverage Q e s hs w (β i) =
        (1 / 2 : ℂ) • ∑ j : Fin d,
          homogeneousDerivativeAverage Q e s hs w 1 (fun _ => j) (centeredComplexLp Q (a j i))

/-- At force zero the transposed field is the velocity field in the direction of the force. -/
def ZeroForceTranspose : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
    ∀ (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)),
      IsEvolutionPair hd Q P Pdag → ∀ t : ℝ≥0,
      indexedEndpoint hd Q (.inr true) 0 (P 0) (Pdag 0) β a μ t =
        indexedEndpoint hd Q (.inl (firstDir hd)) 0 (P 0) (Pdag 0) β a μ t

/-- The centered flux of the velocity field at force zero is integrable in time, and its integral
is the joint field minus the centered coefficient. -/
def ZeroForceFluxIntegral : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
    ∀ (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)),
      IsEvolutionPair hd Q P Pdag →
    ∀ Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q), IsJointObservation Q Z →
    ∀ (i : Fin d) (G J : ℝ≥0 → Fin d → Lp ℂ 2 (reducedLaw Q)),
      (∀ r : ℝ≥0, 0 < (r : ℝ) → IsEndpointWeakFlux hd Q (.inl i) 0 a
        (indexedEndpoint hd Q (.inl i) 0 (P 0) (Pdag 0) β a μ r) (G r) (J r)) →
      ∀ j : Fin d,
        IntegrableOn (fun r : ℝ => centeredComplexLp Q (J r.toNNReal j)) (Ioi 0) ∧
          (∫ r in Ioi (0 : ℝ), centeredComplexLp Q (J r.toNNReal j)) =
            Z (.inl (j, i)) - centeredComplexLp Q (a j i)

theorem model_eq_evolution_add_flux_integral
    (hDrift : DriftDivergenceIdentity) (hTr : ZeroForceTranspose)
    (hInt : ZeroForceFluxIntegral)
    {d : ℕ} (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)) (hobs : IsObservationTriple Q hQ β a μ)
    (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (hPair : IsEvolutionPair hd Q P Pdag)
    (Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q)) (hZ : IsJointObservation Q Z)
    (ν : EndpointIndex d) (ζ : ℂ) (G J : ℝ≥0 → Fin d → Lp ℂ 2 (reducedLaw Q))
    (hflux : ∀ r : ℝ≥0, IsEndpointWeakFlux hd Q ν 0 a
      (indexedEndpoint hd Q ν 0 (P 0) (Pdag 0) β a μ r) (G r) (J r))
    (T : ℝ) (hT : 0 < T) :
    IntegrableOn (fun r : ℝ => fun k => centeredComplexLp Q (J r.toNNReal k)) (Ioi 0) ∧
      modelEndpoint hd Q Z ν T hT ζ =
        homogeneousAverage Q (firstDir hd) T hT ((endpointDriftSign ν : ℂ) * ζ)
            (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ 0) +
          sourceOp hd Q ((endpointDriftSign ν : ℂ) * ζ) (c4EndpointSourceCoefficient ν ζ) T
            (∫ r in Ioi (0 : ℝ), fun k => centeredComplexLp Q (J r.toNNReal k)) := by
  have := reducedLaw_probability Q
  have hHadd : ∀ (w : ℂ) (f g : Lp ℂ 2 (reducedLaw Q)),
      homogeneousAverage Q (firstDir hd) T hT w (f + g) =
        homogeneousAverage Q (firstDir hd) T hT w f +
          homogeneousAverage Q (firstDir hd) T hT w g :=
    fun w f g => (homogeneousAverageCLM Q (firstDir hd) T hT w).map_add f g
  have hHsub : ∀ (w : ℂ) (f g : Lp ℂ 2 (reducedLaw Q)),
      homogeneousAverage Q (firstDir hd) T hT w (f - g) =
        homogeneousAverage Q (firstDir hd) T hT w f -
          homogeneousAverage Q (firstDir hd) T hT w g :=
    fun w f g => (homogeneousAverageCLM Q (firstDir hd) T hT w).map_sub f g
  have hHsmul : ∀ (w c : ℂ) (f : Lp ℂ 2 (reducedLaw Q)),
      homogeneousAverage Q (firstDir hd) T hT w (c • f) =
        c • homogeneousAverage Q (firstDir hd) T hT w f :=
    fun w c f => (homogeneousAverageCLM Q (firstDir hd) T hT w).map_smul c f
  have hDsub : ∀ (w : ℂ) (j : Fin d) (f g : Lp ℂ 2 (reducedLaw Q)),
      homogeneousDerivativeAverage Q (firstDir hd) T hT w 1 (fun _ => j) (f - g) =
        homogeneousDerivativeAverage Q (firstDir hd) T hT w 1 (fun _ => j) f -
          homogeneousDerivativeAverage Q (firstDir hd) T hT w 1 (fun _ => j) g := by
    intro w j f g
    simp only [← UnforcedIdentification.homogeneousDerivativeAverageCLM_apply, map_sub]
  cases ν with
  | inl i =>
    have h := hInt d hd D Q hQ β a μ hobs P Pdag hPair Z hZ i G J (fun r _ => hflux r)
    refine ⟨Integrable.of_eval fun k => (h k).1, ?_⟩
    have hI : (∫ r in Ioi (0 : ℝ), fun k => centeredComplexLp Q (J r.toNNReal k)) =
        fun k => Z (.inl (k, i)) - centeredComplexLp Q (a k i) := by
      funext k
      rw [eval_integral (fun k => (h k).1) k]
      exact (h k).2
    have hmean : centeredComplexLp Q (β i) = β i := by
      change β i - Lp.const 2 (reducedLaw Q) (∫ ω, β i ω ∂reducedLaw Q) = β i
      rw [c8_integral_drift_zero hobs.drift i, map_zero, sub_zero]
    have hU : indexedEndpoint hd Q (.inl i) ζ (P ζ) (Pdag ζ) β a μ 0 =
        β i + ζ • centeredComplexLp Q (a (firstDir hd) i) := by
      change centeredComplexLp Q (P ζ 0 (β i + ζ • a (firstDir hd) i)) = _
      rw [(hPair.forward ζ).1, ContinuousLinearMap.id_apply,
        ← centeredComplexLpCLM_apply, map_add, map_smul, centeredComplexLpCLM_apply,
        centeredComplexLpCLM_apply, hmean]
    have hσ : (endpointDriftSign (Sum.inl i : EndpointIndex d) : ℂ) * ζ = ζ := by
      simp [endpointDriftSign]
    have hc : c4EndpointSourceCoefficient (Sum.inl i : EndpointIndex d) ζ = ζ := rfl
    change (1 / 2 : ℂ) • (∑ j : Fin d,
          homogeneousDerivativeAverage Q (firstDir hd) T hT ζ 1 (fun _ => j) (Z (.inl (j, i)))) +
        ζ • homogeneousAverage Q (firstDir hd) T hT ζ (Z (.inl (firstDir hd, i))) = _
    rw [hσ, hc, hU, hI, sourceOp_apply hd Q _ _ T hT, hHadd, hHsmul,
      hDrift d D Q hQ β a hobs.drift hobs.coefficient (firstDir hd) T hT ζ i]
    simp only [hDsub, hHsub, Finset.sum_sub_distrib, smul_sub]
    abel
  | inr b =>
    cases b with
    | true =>
      have hflux' : ∀ r : ℝ≥0, IsEndpointWeakFlux hd Q (.inl (firstDir hd)) 0 a
          (indexedEndpoint hd Q (.inl (firstDir hd)) 0 (P 0) (Pdag 0) β a μ r) (G r) (J r) := by
        intro r
        have h := hflux r
        rw [hTr d hd D Q hQ β a μ hobs P Pdag hPair r] at h
        refine ⟨h.1, fun j => ?_⟩
        have hj : (J r j : FieldPair d → ℂ) =ᵐ[reducedLaw Q] fun ω =>
            ∑ k : Fin d, (a j k ω - (homogenizedCoefficient Q j k : ℂ)) *
              (G r k ω - 2 * (0 : ℂ) * (unitVector (firstDir hd) k : ℂ) *
                indexedEndpoint hd Q (.inl (firstDir hd)) 0 (P 0) (Pdag 0) β a μ r ω) := h.2 j
        filter_upwards [hj] with ω hω
        rw [hω]
        simp only [mul_zero, zero_mul]
      have h := hInt d hd D Q hQ β a μ hobs P Pdag hPair Z hZ (firstDir hd) G J
        (fun r _ => hflux' r)
      refine ⟨Integrable.of_eval fun k => (h k).1, ?_⟩
      have hI : (∫ r in Ioi (0 : ℝ), fun k => centeredComplexLp Q (J r.toNNReal k)) =
          fun k => Z (.inl (k, firstDir hd)) - centeredComplexLp Q (a k (firstDir hd)) := by
        funext k
        rw [eval_integral (fun k => (h k).1) k]
        exact (h k).2
      have hU : indexedEndpoint hd Q (.inr true) ζ (P ζ) (Pdag ζ) β a μ 0 = β (firstDir hd) := by
        change Pdag ζ 0 (β (firstDir hd)) = _
        rw [(hPair.transpose ζ).zero (hPair.forward ζ), ContinuousLinearMap.id_apply]
      have hσ : (endpointDriftSign (Sum.inr true : EndpointIndex d) : ℂ) * ζ = -ζ := by
        simp [endpointDriftSign]
      have hc : c4EndpointSourceCoefficient (Sum.inr true : EndpointIndex d) ζ = 0 := rfl
      change (1 / 2 : ℂ) • (∑ j : Fin d,
          homogeneousDerivativeAverage Q (firstDir hd) T hT (-ζ) 1 (fun _ => j)
            (Z (.inl (j, firstDir hd)))) = _
      rw [hσ, hc, hU, hI, sourceOp_apply hd Q _ _ T hT, zero_smul, add_zero,
        hDrift d D Q hQ β a hobs.drift hobs.coefficient (firstDir hd) T hT (-ζ) (firstDir hd)]
      simp only [hDsub, Finset.sum_sub_distrib, smul_sub]
      abel
    | false =>
      have hJ : ∀ (r : ℝ≥0) (k : Fin d), J r k = 0 := by
        intro r k
        have hU0 : indexedEndpoint hd Q (.inr false) 0 (P 0) (Pdag 0) β a μ r = 0 := by
          change (0 : ℂ) • centeredComplexLp Q (P 0 r μ) = 0
          rw [zero_smul]
        have h := hflux r
        rw [hU0] at h
        have hzero : IsEndpointWeakFlux hd Q (.inr false) 0 a 0 (fun _ => 0) (fun _ => 0) := by
          refine ⟨?_, fun j => ?_⟩
          · have hg := hasComplexHorizontalGradient_const (reducedLaw Q) (reducedLaw_stationary Q) 0
            rwa [map_zero] at hg
          · filter_upwards [Lp.coeFn_zero ℂ 2 (reducedLaw Q)] with ω hω
            simp only [hω, Pi.zero_apply, sub_zero, mul_zero, Finset.sum_const_zero]
        exact congrFun (endpointWeakFlux_unique hd h hzero).2 k
      have hfun : (fun r : ℝ => fun k => centeredComplexLp Q (J r.toNNReal k)) = fun _ => 0 := by
        funext r k
        rw [hJ, ← centeredComplexLpCLM_apply, map_zero]
        rfl
      refine ⟨by rw [hfun]; exact integrableOn_zero, ?_⟩
      have hZμ : Z (.inr ()) = centeredComplexLp Q μ := by
        refine Lp.ext ?_
        have hmean : (∫ ω, μ ω ∂reducedLaw Q) = ((∫ ω, ω.2 0 ∂reducedLaw Q : ℝ) : ℂ) := by
          rw [← integral_complex_ofReal]
          exact integral_congr_ae hobs.clock
        filter_upwards [hZ.2, hobs.clock,
          Lp.coeFn_sub μ (Lp.const 2 (reducedLaw Q) (∫ ω, μ ω ∂reducedLaw Q)),
          Lp.coeFn_const (p := 2) (μ := reducedLaw Q) (∫ ω, μ ω ∂reducedLaw Q)]
          with ω h1 h2 h3 h4
        change _ = (μ - Lp.const 2 (reducedLaw Q) (∫ ω, μ ω ∂reducedLaw Q) :
          Lp ℂ 2 (reducedLaw Q)) ω
        rw [h1, h3, Pi.sub_apply, h4, Function.const_apply, h2, hmean, Complex.ofReal_sub]
      have hU : indexedEndpoint hd Q (.inr false) ζ (P ζ) (Pdag ζ) β a μ 0 =
          ζ • centeredComplexLp Q μ := by
        change ζ • centeredComplexLp Q (P ζ 0 μ) = _
        rw [(hPair.forward ζ).1, ContinuousLinearMap.id_apply]
      have hσ : (endpointDriftSign (Sum.inr false : EndpointIndex d) : ℂ) * ζ = ζ := by
        simp [endpointDriftSign]
      change ζ • homogeneousAverage Q (firstDir hd) T hT ζ (Z (.inr ())) = _
      rw [hσ, hU, hfun, integral_zero, map_zero, add_zero, hHsmul, hZμ]

end EinsteinFull.Dec19
