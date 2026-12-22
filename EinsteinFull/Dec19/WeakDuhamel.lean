import EinsteinFull.Dec19.FieldComparisonFlux
import EinsteinFull.Dec19.WeakDuhamelIntegrable
import EinsteinFull.Calculus.C3SmoothedDuhamelClosureSupport
import EinsteinFull.Calculus.GaussianModelTestScalingSupport
import EinsteinFull.Closures.RootClosuresS3

/-!
# The weak variation-of-constants formula for the endpoint fields

The difference between an endpoint field at time `T` and the homogeneous Gaussian
evolution of its initial value is the time integral of the Gaussian averages, and
of their first derivatives, of the centered flux.

The identity is obtained by differentiating, in the intermediate time `u`, the
bilinear pairing of the endpoint field at time `u` with the backward Gaussian
evolution of a test field over the time `T - u`.
-/

open MeasureTheory Set
open scoped NNReal

namespace EinsteinFull.Dec19
open EinsteinRelation EinsteinFull.Blueprint EinsteinFull.Blueprint.UnforcedIdentification

private theorem duhamel_pairing_eq {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (f g : Lp ℂ 2 (reducedLaw Q)) :
    c4EndpointPairing Q f g = fieldPairing Q f g := by
  rw [c4EndpointPairing_apply, fieldPairing_apply]

/-- The flux functional of the backward test is the pairing of the source with the
test field. -/
private theorem duhamel_flux_pairing {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (ν : EndpointIndex d) (ζ : ℂ) (T u : ℝ) (huT : u < T)
    (J : ℝ≥0 → Fin d → Lp ℂ 2 (reducedLaw Q)) (g : Lp ℂ 2 (reducedLaw Q)) :
    c3BackwardFluxFunctional hd Q ν ζ T J g u =
      fieldPairing Q
        ((1 / 2 : ℂ) • ∑ j : Fin d,
            homogeneousDerivativeAverage Q ⟨0, by omega⟩ (T - u) (sub_pos.mpr huT)
              ((endpointDriftSign ν : ℂ) * ζ) 1 (fun _ => j)
              (centeredComplexLp Q (J u.toNNReal j)) +
          c4EndpointSourceCoefficient ν ζ •
            homogeneousAverage Q ⟨0, by omega⟩ (T - u) (sub_pos.mpr huT)
              ((endpointDriftSign ν : ℂ) * ζ)
              (centeredComplexLp Q (J u.toNNReal ⟨0, by omega⟩))) g := by
  have := reducedLaw_probability Q
  set e : Fin d := ⟨0, by omega⟩ with he
  set w : ℂ := (endpointDriftSign ν : ℂ) * ζ with hw
  have hs : 0 < T - u := sub_pos.mpr huT
  set W : Fin d → Lp ℂ 2 (reducedLaw Q) := fun j =>
    homogeneousGaussianHorizontalGradient Q e (T - u) hs (-w) g j with hWdef
  have hD : ∀ j : Fin d,
      homogeneousDerivativeAverage Q e (T - u) hs (-w) 1 (fun _ => j) g = W j := by
    intro j
    simp only [homogeneousDerivativeAverage, iteratedFDeriv_one_apply,
      fderiv_homogenizedGaussianKernel_neg_force_neg, neg_smul, integral_neg]
    rfl
  have hder : ∀ j : Fin d,
      fieldPairing Q (homogeneousDerivativeAverage Q e (T - u) hs w 1 (fun _ => j)
          (centeredComplexLp Q (J u.toNNReal j))) g =
        -fieldPairing Q (J u.toNNReal j) (W j) := by
    intro j
    have hcen : fieldPairing Q (J u.toNNReal j) (W j) =
        fieldPairing Q (centeredComplexLp Q (J u.toNNReal j)) (W j) := by
      rw [← duhamel_pairing_eq, ← duhamel_pairing_eq]
      exact c3EndpointPairing_centered_gradient Q _ W
        (homogeneousAverage_hasComplexHorizontalGradient_allData Q e (T - u) hs (-w) g) _ j
    rw [hcen, ← hD j, fieldPairing_apply, fieldPairing_apply]
    exact integral_homogeneousDerivativeAverage_one_bilinear_transpose Q e (T - u) hs w j _ g
  have havg : fieldPairing Q (homogeneousAverage Q e (T - u) hs w
        (centeredComplexLp Q (J u.toNNReal e))) g =
      ∫ ω, (J u.toNNReal e ω - ∫ ω', J u.toNNReal e ω' ∂reducedLaw Q) *
        homogeneousAverage Q e (T - u) hs (-w) g ω ∂reducedLaw Q := by
    rw [fieldPairing_apply, integral_homogeneousAverage_bilinear_transpose]
    refine integral_congr_ae ?_
    have hc : centeredComplexLp Q (J u.toNNReal e) = J u.toNNReal e -
        Lp.const 2 (reducedLaw Q) (∫ ω, J u.toNNReal e ω ∂reducedLaw Q) := rfl
    rw [hc]
    filter_upwards [Lp.coeFn_sub (J u.toNNReal e)
        (Lp.const 2 (reducedLaw Q) (∫ ω, J u.toNNReal e ω ∂reducedLaw Q)),
      Lp.coeFn_const (p := 2) (μ := reducedLaw Q)
        (∫ ω, J u.toNNReal e ω ∂reducedLaw Q)] with ω h1 h2
    rw [h1, Pi.sub_apply, h2, Function.const_apply]
  have hsum : (∫ ω, ∑ j, J u.toNNReal j ω * W j ω ∂reducedLaw Q) =
      ∑ j, fieldPairing Q (J u.toNNReal j) (W j) := by
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => (fieldPairing_apply Q _ _).symm
    · intro j _
      exact (Lp.memLp (J u.toNNReal j)).integrable_mul (Lp.memLp (W j))
  rw [c3BackwardFluxFunctional, dite_eq_left huT]
  rw [map_add, map_smul, map_smul, map_sum, add_apply, smul_apply, smul_apply, sum_apply,
    Finset.sum_congr rfl fun j _ => hder j, havg, Finset.sum_neg_distrib, ← hsum]
  simp only [smul_eq_mul, mul_neg, neg_mul]
  rfl

/-- The identity half of the weak variation-of-constants formula. -/
theorem weak_duhamel_identity {d : ℕ} (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)) (hobs : IsObservationTriple Q hQ β a μ)
    (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (hPair : IsEvolutionPair hd Q P Pdag) (ν : EndpointIndex d) (ζ : ℂ)
    (G J : ℝ≥0 → Fin d → Lp ℂ 2 (reducedLaw Q))
    (hflux : ∀ t : ℝ≥0, 0 < (t : ℝ) → IsEndpointWeakFlux hd Q ν ζ a
      (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) (G t) (J t))
    (T : ℝ) (hT : 0 < T)
    (S : ℝ → Lp ℂ 2 (reducedLaw Q))
    (hS : ∀ r : ℝ, 0 < r → ∀ hr : r < T, S r =
      (1 / 2 : ℂ) • ∑ j : Fin d,
          homogeneousDerivativeAverage Q ⟨0, by omega⟩ (T - r) (sub_pos.mpr hr)
            ((endpointDriftSign ν : ℂ) * ζ) 1 (fun _ => j)
            (centeredComplexLp Q (J r.toNNReal j)) +
        c4EndpointSourceCoefficient ν ζ •
          homogeneousAverage Q ⟨0, by omega⟩ (T - r) (sub_pos.mpr hr)
            ((endpointDriftSign ν : ℂ) * ζ)
            (centeredComplexLp Q (J r.toNNReal ⟨0, by omega⟩)))
    (hint : IntegrableOn S (Ioo 0 T)) :
    indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ T.toNNReal -
        homogeneousGaussianEvolution Q ⟨0, by omega⟩ ((endpointDriftSign ν : ℂ) * ζ)
          T.toNNReal (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ 0) =
      ∫ r in Ioo (0 : ℝ) T, S r := by
  set e : Fin d := ⟨0, by omega⟩ with he
  set w : ℂ := (endpointDriftSign ν : ℂ) * ζ with hw
  set U : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) :=
    fun t => indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t with hUdef
  have hP : IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ (P ζ) := hPair.forward ζ
  have hPdag : IsComplexTransposeSemigroup Q (P ζ) (Pdag ζ) := hPair.transpose ζ
  have hUc : Continuous U := by
    rw [hUdef]
    rcases ν with i | b
    · simpa only [indexedEndpoint, velocityEndpoint, Function.comp_def,
        centeredComplexLpCLM_apply] using!
        (centeredComplexLpCLM Q).continuous.comp (hP.2.2.1 (β i + ζ • a ⟨0, by omega⟩ i))
    · cases b
      · simpa only [indexedEndpoint, clockEndpoint, Pi.smul_apply, Function.comp_def,
          centeredComplexLpCLM_apply] using!
          ((centeredComplexLpCLM Q).continuous.comp (hP.2.2.1 μ)).const_smul ζ
      · exact hPdag.continuous_apply hP _
  have hpair : ∀ g : Lp ℂ 2 (reducedLaw Q),
      fieldPairing Q (U T.toNNReal -
        homogeneousGaussianEvolution Q e w T.toNNReal (U 0) -
        ∫ r in Ioo (0 : ℝ) T, S r) g = 0 := by
    intro g
    set F : ℝ → ℂ := fun u => c4EndpointPairing Q (U u.toNNReal)
      (homogeneousGaussianEvolution Q e (-w) (T - u).toNNReal g) with hF
    set L : Lp ℂ 2 (reducedLaw Q) →L[ℂ] ℂ := (fieldPairing Q).flip g with hL
    have hLapply : ∀ f, L f = fieldPairing Q f g := fun f => rfl
    have hFc : Continuous F := by
      have hu : Continuous (fun u : ℝ => U u.toNNReal) :=
        hUc.comp continuous_real_toNNReal
      have hv : Continuous (fun u : ℝ =>
          homogeneousGaussianEvolution Q e (-w) (T - u).toNNReal g) :=
        (continuous_homogeneousGaussianEvolution Q e (-w) g).comp
          (continuous_real_toNNReal.comp (continuous_const.sub continuous_id))
      exact ((c4EndpointPairing Q).continuous.comp hu).clm_apply hv
    have hFd : ∀ u ∈ Ioo (0 : ℝ) T, HasDerivAt F (L (S u)) u := by
      intro u hu
      have h := c3CenteredEndpoint_backward_flux_hasDerivAt
        cls3_cl_node_e_u3A_centered_u2D_equations hd D Q hQ β a μ hobs.drift
        hobs.coefficient hobs.clock ζ (P ζ) (Pdag ζ) hP hPdag ν G J hflux g T u hu.1 hu.2
      rw [duhamel_flux_pairing hd Q ν ζ T u hu.2 J g] at h
      rw [hLapply, hS u hu.1 hu.2]
      exact h
    have hLint : IntervalIntegrable (fun u => L (S u)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 (L.integrable_comp hint)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      hFc.continuousOn hFd hLint
    have hswap : (∫ u in (0 : ℝ)..T, L (S u)) = L (∫ r in Ioo (0 : ℝ) T, S r) := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      exact L.integral_comp_comm hint
    have hFT : F T = L (U T.toNNReal) := by
      simp only [hF, sub_self, Real.toNNReal_zero, homogeneousGaussianEvolution_zero,
        ContinuousLinearMap.id_apply, duhamel_pairing_eq, hLapply]
    have hF0 : F 0 = L (homogeneousGaussianEvolution Q e w T.toNNReal (U 0)) := by
      have ht : 0 < ((T.toNNReal : ℝ≥0) : ℝ) := by
        rw [Real.coe_toNNReal T hT.le]; exact hT
      have hev : ∀ (z : ℂ) (f : Lp ℂ 2 (reducedLaw Q)),
          homogeneousGaussianEvolution Q e z T.toNNReal f =
            homogeneousAverage Q e ((T.toNNReal : ℝ≥0) : ℝ) ht z f := by
        intro z f
        rw [homogeneousGaussianEvolution, dite_eq_left ht]
        rfl
      simp only [hF, sub_zero, Real.toNNReal_zero, duhamel_pairing_eq, hLapply]
      rw [hev, hev, fieldPairing_apply, fieldPairing_apply,
        integral_homogeneousAverage_bilinear_transpose]
    rw [hswap, hFT, hF0] at hFTC
    rw [← hLapply, map_sub, map_sub, ← hFTC, sub_self]
  have hzero : U T.toNNReal - homogeneousGaussianEvolution Q e w T.toNNReal (U 0) -
      (∫ r in Ioo (0 : ℝ) T, S r) = 0 := by
    rw [← norm_le_zero_iff]
    refine c3Norm_le_of_endpointPairing_bound Q _ le_rfl fun g => ?_
    rw [duhamel_pairing_eq, hpair g, norm_zero, zero_mul]
  exact sub_eq_zero.mp hzero

/-- The weak variation-of-constants formula: the source is integrable in time and its
integral is the difference between the endpoint field and the Gaussian evolution of its
initial value. -/
theorem weak_duhamel {d : ℕ} (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)) (hobs : IsObservationTriple Q hQ β a μ)
    (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (hPair : IsEvolutionPair hd Q P Pdag) (ν : EndpointIndex d) (ζ : ℂ)
    (G J : ℝ≥0 → Fin d → Lp ℂ 2 (reducedLaw Q))
    (hflux : ∀ t : ℝ≥0, 0 < (t : ℝ) → IsEndpointWeakFlux hd Q ν ζ a
      (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) (G t) (J t))
    (T : ℝ) (hT : 0 < T)
    (B : ℝ) (hB : ∀ t : ℝ≥0, 0 < (t : ℝ) → (t : ℝ) ≤ T → ∀ (j : Fin d) (s : ℝ≥0),
      ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J t j))‖ ≤ B)
    (S : ℝ → Lp ℂ 2 (reducedLaw Q))
    (hS : ∀ r : ℝ, 0 < r → ∀ hr : r < T, S r =
      (1 / 2 : ℂ) • ∑ j : Fin d,
          homogeneousDerivativeAverage Q ⟨0, by omega⟩ (T - r) (sub_pos.mpr hr)
            ((endpointDriftSign ν : ℂ) * ζ) 1 (fun _ => j)
            (centeredComplexLp Q (J r.toNNReal j)) +
        c4EndpointSourceCoefficient ν ζ •
          homogeneousAverage Q ⟨0, by omega⟩ (T - r) (sub_pos.mpr hr)
            ((endpointDriftSign ν : ℂ) * ζ)
            (centeredComplexLp Q (J r.toNNReal ⟨0, by omega⟩))) :
    IntegrableOn S (Ioo 0 T) ∧
      indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ T.toNNReal -
          homogeneousGaussianEvolution Q ⟨0, by omega⟩ ((endpointDriftSign ν : ℂ) * ζ)
            T.toNNReal (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ 0) =
        ∫ r in Ioo (0 : ℝ) T, S r := by
  have hint : IntegrableOn S (Ioo 0 T) :=
    weak_duhamel_integrableOn hd D Q hQ β a μ hobs P Pdag hPair ν ζ G J hflux T hT B hB S hS
  exact ⟨hint, weak_duhamel_identity hd D Q hQ β a μ hobs P Pdag hPair ν ζ G J hflux T hT S hS
    hint⟩

end EinsteinFull.Dec19
