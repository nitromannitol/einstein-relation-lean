import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.FieldComparisonFlux
import EinsteinFull.Blueprint.G3.Proofs.W4Queue0420_1
import EinsteinFull.Closures.RootClosuresS3
import EinsteinFull.Work.W2.CorrectorReuseSupport
import EinsteinFull.Calculus.ComplexOperatorAnalyticSupport
import EinsteinFull.Calculus.ComplexGeneratorUniquenessSupport

/-!
# The weak flux at zero force

At zero force the evolution is symmetric, so the transpose endpoint coincides with the velocity
endpoint in the direction of the force. The centered flux of the velocity endpoint in direction `i`
is a bounded linear image of the gradient of the evolved drift; its time integral is therefore the
same linear image of the corrector gradient, and this is the centered commutator `Ξ_{ji}`.
-/

open MeasureTheory Set
open scoped NNReal

namespace EinsteinFull.Dec19
open EinsteinRelation

/-- At zero force the transpose endpoint equals the velocity endpoint in the direction of the
force. -/
theorem indexedEndpoint_transpose_zeroForce {d : ℕ} (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)) (hobs : IsObservationTriple Q hQ β a μ)
    (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (hPair : IsEvolutionPair hd Q P Pdag) (t : ℝ≥0) :
    indexedEndpoint hd Q (.inr true) 0 (P 0) (Pdag 0) β a μ t =
      indexedEndpoint hd Q (.inl (firstDir hd)) 0 (P 0) (Pdag 0) β a μ t :=
  Blueprint.UnforcedIdentification.transposeEndpoint_zero hd Q (P 0) (Pdag 0)
    (hPair.forward 0) (hPair.transpose 0) β hobs.drift a t

/-- The bounded operator `h ↦ Π (a_{jk} h - ā_{jk} h)`: the centered flux of a field in the
direction `j`, produced by the `k`-th component of its gradient. -/
noncomputable def zeroForceFluxMap {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (j k : Fin d) : Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q) :=
  (centeredComplexLpCLM Q).comp
    (complexCoefficientMul Q j k -
      ((homogenizedCoefficient Q j k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _)

theorem zeroForceFluxMap_apply {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (j k : Fin d) (h : Lp ℂ 2 (reducedLaw Q)) :
    zeroForceFluxMap Q j k h = centeredComplexLp Q
      (complexCoefficientMul Q j k h - ((homogenizedCoefficient Q j k : ℝ) : ℂ) • h) := by
  rw [← centeredComplexLpCLM_apply]
  rfl

/-- The commutator `Ξ_{ji}` is the coefficient `a_{ji} - ā_{ji}` plus the flux of the corrector
gradient, and after centering only the centered coefficient and the centered flux remain. -/
theorem commutator_eq_centered {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q)) (ha : IsReducedCoefficientObservation Q a)
    (Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q)) (hZ : IsJointObservation Q Z)
    (i j : Fin d) (L : Fin d → Lp ℂ 2 (reducedLaw Q))
    (hL : ∀ k, (L k : FieldPair d → ℂ) =ᵐ[reducedLaw Q]
      fun ω => (correctorGradient Q i ω k : ℂ)) :
    ∑ k, zeroForceFluxMap Q j k (L k) = Z (.inl (j, i)) - centeredComplexLp Q (a j i) := by
  have := reducedLaw_probability Q
  have hc : ∀ h : Lp ℂ 2 (reducedLaw Q), centeredComplexLp Q h =
      h - Lp.const 2 (reducedLaw Q) (∫ ω, h ω ∂reducedLaw Q) := fun h => rfl
  -- Centering a constant gives zero.
  have hconst : ∀ c : ℂ, centeredComplexLp Q (Lp.const 2 (reducedLaw Q) c) = 0 := by
    intro c
    have h : (∫ ω, (Lp.const 2 (reducedLaw Q) c : FieldPair d → ℂ) ω ∂reducedLaw Q) = c := by
      rw [integral_congr_ae (Lp.coeFn_const (p := 2) (μ := reducedLaw Q) c)]
      simp
    rw [hc, h, sub_self]
  -- The commutator is the coefficient minus its homogenized value plus the corrector flux.
  have hZeq : Z (.inl (j, i)) = a j i -
      Lp.const 2 (reducedLaw Q) ((homogenizedCoefficient Q j i : ℝ) : ℂ) +
        ClockAnalyticity.flux Q L j := by
    apply Lp.ext
    filter_upwards [hZ.1 j i, ClockAnalyticity.fluxCoe a ha L j, ha j i,
      ae_all_iff.mpr (fun k => ha j k), ae_all_iff.mpr hL,
      Lp.coeFn_add (a j i -
        Lp.const 2 (reducedLaw Q) ((homogenizedCoefficient Q j i : ℝ) : ℂ))
        (ClockAnalyticity.flux Q L j),
      Lp.coeFn_sub (a j i)
        (Lp.const 2 (reducedLaw Q) ((homogenizedCoefficient Q j i : ℝ) : ℂ)),
      Lp.coeFn_const (p := 2) (μ := reducedLaw Q) ((homogenizedCoefficient Q j i : ℝ) : ℂ)]
      with ω hZω hF haji hak hLk h1 h2 h3
    rw [hZω, h1, Pi.add_apply, h2, Pi.sub_apply, h3, hF, haji, Function.const_apply]
    simp only [hak, hLk, commutatorObservation]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [unitVector]
    · intro k _ hk
      simp [unitVector, Pi.single_eq_of_ne hk]
    · simp
  -- The commutator has mean zero, so centering leaves it unchanged.
  have hmean : (∫ ω, Z (.inl (j, i)) ω ∂reducedLaw Q) = 0 := by
    rw [integral_congr_ae (hZ.1 j i), integral_complex_ofReal,
      integral_commutatorObservation Q j i, Complex.ofReal_zero]
  have hZc : centeredComplexLp Q (Z (.inl (j, i))) = Z (.inl (j, i)) := by
    rw [hc, hmean, map_zero, sub_zero]
  have hsum : ∑ k, zeroForceFluxMap Q j k (L k) =
      centeredComplexLp Q (ClockAnalyticity.flux Q L j) := by
    rw [← centeredComplexLpCLM_apply, ClockAnalyticity.flux, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [centeredComplexLpCLM_apply, zeroForceFluxMap_apply]
  have hF : ClockAnalyticity.flux Q L j = Z (.inl (j, i)) - a j i +
      Lp.const 2 (reducedLaw Q) ((homogenizedCoefficient Q j i : ℝ) : ℂ) := by
    rw [hZeq]
    abel
  rw [hsum, hF, ← centeredComplexLpCLM_apply, map_add, map_sub]
  simp only [centeredComplexLpCLM_apply]
  rw [hconst, hZc, add_zero]

/-- At zero force and positive time, the centered flux of the velocity endpoint in direction `i`
is the image of the gradient of the evolved drift under the maps `zeroForceFluxMap`. -/
theorem centered_flux_eq_zeroForce {d : ℕ} (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)) (hobs : IsObservationTriple Q hQ β a μ)
    (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (hPair : IsEvolutionPair hd Q P Pdag) (i : Fin d) (r : ℝ≥0)
    (G J H : Fin d → Lp ℂ 2 (reducedLaw Q))
    (hflux : IsEndpointWeakFlux hd Q (.inl i) 0 a
      (indexedEndpoint hd Q (.inl i) 0 (P 0) (Pdag 0) β a μ r) G J)
    (hH : HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q)
      (P 0 r (β i)) H) (j : Fin d) :
    centeredComplexLp Q (J j) = ∑ k, zeroForceFluxMap Q j k (H k) := by
  have hU : indexedEndpoint hd Q (.inl i) 0 (P 0) (Pdag 0) β a μ r = P 0 r (β i) :=
    Blueprint.UnforcedIdentification.velocityEndpoint_zero hd Q (P 0) (hPair.forward 0) β
      hobs.drift a r i
  rw [hU] at hflux
  have hG : G = H := HasComplexHorizontalGradient.unique hflux.1 hH
  rw [endpointWeakFlux_eq hd Q (.inl i) 0 a hobs.coefficient _ G J hflux j,
    if_neg (by intro h; cases h), sub_zero, hG, ← centeredComplexLpCLM_apply,
    ClockAnalyticity.flux, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [centeredComplexLpCLM_apply, zeroForceFluxMap_apply]

/-- At zero force, the centered flux of the velocity endpoint in direction `i` is integrable in
time, and its time integral is the centered commutator `Ξ_{ji} - Π a_{ji}`. -/
theorem integral_centered_flux_zeroForce {d : ℕ} (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)) (hobs : IsObservationTriple Q hQ β a μ)
    (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (hPair : IsEvolutionPair hd Q P Pdag)
    (Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q)) (hZ : IsJointObservation Q Z)
    (i : Fin d) (G J : ℝ≥0 → Fin d → Lp ℂ 2 (reducedLaw Q))
    (hflux : ∀ r : ℝ≥0, 0 < (r : ℝ) → IsEndpointWeakFlux hd Q (.inl i) 0 a
      (indexedEndpoint hd Q (.inl i) 0 (P 0) (Pdag 0) β a μ r) (G r) (J r))
    (j : Fin d) :
    IntegrableOn (fun r : ℝ => centeredComplexLp Q (J r.toNNReal j)) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), centeredComplexLp Q (J r.toNNReal j)) =
        Z (.inl (j, i)) - centeredComplexLp Q (a j i) := by
  obtain ⟨H, hH, hLall⟩ :=
    Blueprint.cls3_cl_node_l_u3A_finite_u2D_xi_u23_potential_u2D_identification d hd D Q hQ β
      hobs.drift (P 0) (hPair.forward 0)
  obtain ⟨L, hLae, -, hLint⟩ := hLall i
  have hJ : ∀ r ∈ Ioi (0 : ℝ), centeredComplexLp Q (J r.toNNReal j) =
      ∑ k, zeroForceFluxMap Q j k (H r.toNNReal i k) := by
    intro r hr
    have hr' : 0 < ((r.toNNReal : ℝ≥0) : ℝ) := by
      rw [Real.coe_toNNReal _ (le_of_lt hr)]
      exact hr
    exact centered_flux_eq_zeroForce hd D Q hQ β a μ hobs P Pdag hPair i r.toNNReal
      (G r.toNNReal) (J r.toNNReal) (H r.toNNReal i) (hflux _ hr') (hH _ i) j
  have hInt : ∀ k, Integrable (fun r : ℝ => H r.toNNReal i k) (volume.restrict (Ioi 0)) :=
    fun k => (hLint k).1.mono_set Ioi_subset_Ici_self
  have hSum : IntegrableOn
      (fun r : ℝ => ∑ k, zeroForceFluxMap Q j k (H r.toNNReal i k)) (Ioi 0) :=
    integrable_finset_sum _ fun k _ => (zeroForceFluxMap Q j k).integrable_comp (hInt k)
  refine ⟨hSum.congr_fun (fun r hr => (hJ r hr).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hJ, integral_finset_sum _
    fun k _ => (zeroForceFluxMap Q j k).integrable_comp (hInt k)]
  rw [← commutator_eq_centered Q a hobs.coefficient Z hZ i j L hLae]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.integral_comp_comm _ (hInt k), ← integral_Ici_eq_integral_Ioi,
    (hLint k).2.1]

end EinsteinFull.Dec19
