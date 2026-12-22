import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.LocalizedField
import EinsteinFull.Calculus.C1ClockAnalyticitySupport
import EinsteinFull.Calculus.C4CoefficientRowWeakProduct
import EinsteinFull.Calculus.C3SmoothedDuhamelClosureSupport
import EinsteinFull.Calculus.CLTransposeLocality
import EinsteinFull.Blueprint.G3.Proofs.W1SplitTailClosure

/-!
# Testing the weak flux against Gaussian averages

The Gaussian average of the centered flux of a field `U`, tested against a field, is a bounded
linear expression in `U` alone, affine in the force. No gradient of `U` remains in it.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull.Blueprint

section Pairing

variable {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)

/-- The bilinear pairing `∫ f g`, without complex conjugation. -/
noncomputable def fieldPairing :
    Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q) →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing (reducedLaw Q) 2 2

theorem fieldPairing_apply (f g : Lp ℂ 2 (reducedLaw Q)) :
    fieldPairing Q f g = ∫ ω, f ω * g ω ∂reducedLaw Q :=
  ContinuousLinearMap.lpPairing_eq_integral _ _ _

theorem fieldPairing_comm (f g : Lp ℂ 2 (reducedLaw Q)) :
    fieldPairing Q f g = fieldPairing Q g f := by
  simp only [fieldPairing_apply, mul_comm]

theorem fieldPairing_coefficientMul (j k : Fin d) (f g : Lp ℂ 2 (reducedLaw Q)) :
    fieldPairing Q (complexCoefficientMul Q j k f) g =
      fieldPairing Q f (complexCoefficientMul Q j k g) := by
  simp only [fieldPairing_apply]
  refine integral_congr_ae ?_
  filter_upwards [complexCoefficientMul_coe Q j k f, complexCoefficientMul_coe Q j k g]
    with ω hf hg
  rw [hf, hg]
  ring

/-- Removing the mean is symmetric for the pairing. -/
theorem fieldPairing_centered (f g : Lp ℂ 2 (reducedLaw Q)) :
    fieldPairing Q (centeredComplexLp Q f) g = fieldPairing Q f (centeredComplexLp Q g) := by
  have := reducedLaw_probability Q
  have hc : ∀ h : Lp ℂ 2 (reducedLaw Q), centeredComplexLp Q h =
      h - Lp.const 2 (reducedLaw Q) (∫ ω, h ω ∂reducedLaw Q) := fun h => rfl
  have hl : ∀ (c : ℂ) (h : Lp ℂ 2 (reducedLaw Q)),
      fieldPairing Q (Lp.const 2 (reducedLaw Q) c) h = c * ∫ ω, h ω ∂reducedLaw Q := by
    intro c h
    rw [fieldPairing_apply, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const (p := 2) (μ := reducedLaw Q) c] with ω hω
    rw [hω, Function.const_apply]
  rw [hc f, hc g, map_sub, sub_apply, map_sub, hl,
    fieldPairing_comm Q f (Lp.const 2 (reducedLaw Q) _), hl]
  ring

theorem fieldPairing_gaussianAverage (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s)
    (f g : Lp ℂ 2 (reducedLaw Q)) :
    fieldPairing Q (gaussianAverage hd Q s hs f) g =
      fieldPairing Q f (gaussianAverage hd Q s hs g) := by
  have h := integral_homogeneousAverage_bilinear_transpose Q (⟨0, by omega⟩ : Fin d) s hs 0 f g
  rw [neg_zero] at h
  simp only [fieldPairing_apply]
  exact h

/-- A Gaussian average commutes with the removal of the mean. -/
theorem gaussianAverage_centeredComplexLp (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s)
    (f : Lp ℂ 2 (reducedLaw Q)) :
    gaussianAverage hd Q s hs (centeredComplexLp Q f) =
      centeredComplexLp Q (gaussianAverage hd Q s hs f) := by
  have := reducedLaw_probability Q
  let G := homogeneousAverageCLM Q (⟨0, by omega⟩ : Fin d) s hs 0
  have hG : ∀ H, G H = gaussianAverage hd Q s hs H := fun H => rfl
  have hmass : (∫ x : Vec d,
      homogenizedGaussianKernel Q (⟨0, by omega⟩ : Fin d) s hs 0 x) = 1 := by
    simp_rw [homogenizedGaussianKernel_zero_eq_ofReal]
    rw [integral_complex_ofReal, integral_anisotropicGaussian _
      (posDef_homogenizedCoefficient Q) s hs, Complex.ofReal_one]
  have hconst : ∀ c : ℂ, gaussianAverage hd Q s hs (Lp.const 2 (reducedLaw Q) c) =
      Lp.const 2 (reducedLaw Q) c := by
    intro c
    unfold gaussianAverage
    simp_rw [complexTranslation_const]
    rw [integral_smul_const, hmass, one_smul]
  have hmean : ∀ h : Lp ℂ 2 (reducedLaw Q),
      (∫ ω, gaussianAverage hd Q s hs h ω ∂reducedLaw Q) = ∫ ω, h ω ∂reducedLaw Q := by
    intro h
    have hone : ∀ k : Lp ℂ 2 (reducedLaw Q),
        fieldPairing Q k (Lp.const 2 (reducedLaw Q) 1) = ∫ ω, k ω ∂reducedLaw Q := by
      intro k
      rw [fieldPairing_apply]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const (p := 2) (μ := reducedLaw Q) (1 : ℂ)] with ω hω
      rw [hω, Function.const_apply, mul_one]
    rw [← hone, ← hone, fieldPairing_gaussianAverage, hconst]
  have hc : ∀ h : Lp ℂ 2 (reducedLaw Q), centeredComplexLp Q h =
      h - Lp.const 2 (reducedLaw Q) (∫ ω, h ω ∂reducedLaw Q) := fun h => rfl
  rw [hc f, hc (gaussianAverage hd Q s hs f), hmean, ← hG, ← hG, map_sub, hG, hG, hconst]

end Pairing

section Flux

variable {d : ℕ}

/-- Multiplication by a reduced drift entry is bounded on `L²`. -/
theorem exists_mul_reducedDrift (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (hβ : IsReducedDriftObservation Q hQ β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : Fin d) (h : Lp ℂ 2 (reducedLaw Q)),
      ∃ R : Lp ℂ 2 (reducedLaw Q),
        ((R : FieldPair d → ℂ) =ᵐ[reducedLaw Q] fun ω => β j ω * h ω) ∧ ‖R‖ ≤ B * ‖h‖ := by
  obtain ⟨_, _, M, _, _, hae⟩ := reducedLaw_ae_bounds d D
  refine ⟨|(d : ℝ) * M 1|, abs_nonneg _, fun j h => ?_⟩
  have hb : ∀ᵐ ω ∂reducedLaw Q, ‖β j ω‖ ≤ |(d : ℝ) * M 1| := by
    filter_upwards [hae Q hQ, hβ j] with ω hω hb
    rw [hb, Complex.norm_real, Real.norm_eq_abs]
    exact (clr_drift_bound_of_smooth hω.2.1 j 0).trans (le_abs_self _)
  have hbound : ∀ᵐ ω ∂reducedLaw Q, ‖β j ω * h ω‖ ≤ |(d : ℝ) * M 1| * ‖h ω‖ := by
    filter_upwards [hb] with ω hω
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  have hmem : MemLp (fun ω => β j ω * h ω) 2 (reducedLaw Q) :=
    MemLp.of_le_mul (Lp.memLp h)
      ((Lp.aestronglyMeasurable (β j)).mul (Lp.aestronglyMeasurable h)) hbound
  refine ⟨hmem.toLp _, hmem.coeFn_toLp, ?_⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hmem.coeFn_toLp, hbound] with ω h1 h2
  rw [h1]
  exact h2

variable {Λ₀ r₀ : ℝ}

/-- The part of the test field in the flux pairing that does not depend on the force. -/
noncomputable def fluxTestBase (Q : EnvironmentLaw d Λ₀ r₀) (j : Fin d)
    (V : Fin d → Lp ℂ 2 (reducedLaw Q)) (R : Lp ℂ 2 (reducedLaw Q)) :
    Lp ℂ 2 (reducedLaw Q) :=
  -(∑ k, complexCoefficientMul Q j k (V k)) - (2 : ℂ) • R +
    ∑ k, (homogenizedCoefficient Q j k : ℂ) • V k

/-- The coefficient of the force in the test field of the flux pairing. -/
noncomputable def fluxTestForce (hd : 2 ≤ d) (Q : EnvironmentLaw d Λ₀ r₀)
    (ν : EndpointIndex d) (j : Fin d) (h : Lp ℂ 2 (reducedLaw Q)) : Lp ℂ 2 (reducedLaw Q) :=
  if ν = .inr true then
    -(2 : ℂ) • (complexCoefficientMul Q j (firstDir hd) h -
      (homogenizedCoefficient Q j (firstDir hd) : ℂ) • h)
  else 0

/-- The weak flux as the forward flux of its gradient minus the transpose correction. -/
theorem endpointWeakFlux_eq (hd : 2 ≤ d) (Q : EnvironmentLaw d Λ₀ r₀) (ν : EndpointIndex d)
    (ζ : ℂ) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (ha : IsReducedCoefficientObservation Q a) (U : Lp ℂ 2 (reducedLaw Q))
    (G J : Fin d → Lp ℂ 2 (reducedLaw Q)) (hw : IsEndpointWeakFlux hd Q ν ζ a U G J)
    (j : Fin d) :
    J j = ClockAnalyticity.flux Q G j -
      (if ν = .inr true then (2 * ζ) • (complexCoefficientMul Q j (firstDir hd) U -
        (homogenizedCoefficient Q j (firstDir hd) : ℂ) • U) else 0) := by
  refine Lp.ext ?_
  have hsum : ∀ (c : Fin d → ℂ) (x : ℂ),
      ∑ k, c k * (2 * ζ * (unitVector (firstDir hd) k : ℂ) * x) =
        2 * ζ * (c (firstDir hd) * x) := by
    intro c x
    rw [Finset.sum_eq_single (firstDir hd)]
    · simp only [unitVector, Pi.single_eq_same, Complex.ofReal_one]
      ring
    · intro k _ hk
      simp [unitVector, Pi.single_eq_of_ne hk]
    · simp
  have hflux := ClockAnalyticity.fluxCoe a ha G j
  by_cases hν : ν = .inr true
  · rw [if_pos hν]
    subst ν
    have hJ0 : (J j : FieldPair d → ℂ) =ᵐ[reducedLaw Q] fun ω =>
        ∑ k : Fin d, (a j k ω - (homogenizedCoefficient Q j k : ℂ)) *
          (G k ω - 2 * ζ * (unitVector (firstDir hd) k : ℂ) * U ω) := hw.2 j
    filter_upwards [hJ0, hflux, ha j (firstDir hd),
      complexCoefficientMul_coe Q j (firstDir hd) U,
      Lp.coeFn_sub (ClockAnalyticity.flux Q G j)
        ((2 * ζ) • (complexCoefficientMul Q j (firstDir hd) U -
          (homogenizedCoefficient Q j (firstDir hd) : ℂ) • U)),
      Lp.coeFn_smul (2 * ζ) (complexCoefficientMul Q j (firstDir hd) U -
        (homogenizedCoefficient Q j (firstDir hd) : ℂ) • U),
      Lp.coeFn_sub (complexCoefficientMul Q j (firstDir hd) U)
        ((homogenizedCoefficient Q j (firstDir hd) : ℂ) • U),
      Lp.coeFn_smul (homogenizedCoefficient Q j (firstDir hd) : ℂ) U]
      with ω hJ hF haω hM h1 h2 h3 h4
    rw [hJ, h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, Pi.smul_apply, hF, hM]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsum, haω]
    simp only [smul_eq_mul, mul_sub]
    ring
  · rw [if_neg hν, sub_zero]
    have hJ0 : (J j : FieldPair d → ℂ) =ᵐ[reducedLaw Q] fun ω =>
        ∑ k : Fin d, (a j k ω - (homogenizedCoefficient Q j k : ℂ)) * (G k ω - 0) := by
      rcases ν with i | b
      · exact hw.2 j
      · cases b
        · exact hw.2 j
        · exact absurd rfl hν
    filter_upwards [hJ0, hflux] with ω hJ hF
    rw [hJ, hF]
    simp only [sub_zero]

/-- The weak flux paired with a field that has a horizontal gradient is linear in `U`. -/
theorem weakFlux_pairing (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (hβ : IsReducedDriftObservation Q hQ β) (ha : IsReducedCoefficientObservation Q a)
    (ν : EndpointIndex d) (ζ : ℂ) (U : Lp ℂ 2 (reducedLaw Q))
    (G J : Fin d → Lp ℂ 2 (reducedLaw Q)) (hw : IsEndpointWeakFlux hd Q ν ζ a U G J)
    (h : Lp ℂ 2 (reducedLaw Q)) (V : Fin d → Lp ℂ 2 (reducedLaw Q))
    (hV : HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) h V)
    (j : Fin d) (R : Lp ℂ 2 (reducedLaw Q))
    (hR : (R : FieldPair d → ℂ) =ᵐ[reducedLaw Q] fun ω => β j ω * h ω) :
    fieldPairing Q (J j) h =
      fieldPairing Q U (fluxTestBase Q j V R) +
        ζ * fieldPairing Q U (fluxTestForce hd Q ν j h) := by
  have hGV : ∀ k, fieldPairing Q (G k) h = -fieldPairing Q U (V k) := by
    intro k
    rw [fieldPairing_apply, fieldPairing_apply]
    exact (complexHorizontalDerivatives_integration_by_parts (hw.1 k) (hV k)).2.2
  have hrow : (∑ k, fieldPairing Q (complexCoefficientMul Q j k (G k)) h) =
      -(∑ k, fieldPairing Q U (complexCoefficientMul Q j k (V k))) -
        2 * fieldPairing Q U R := by
    have hsum : ∀ W : Fin d → Lp ℂ 2 (reducedLaw Q),
        ((∑ k, complexCoefficientMul Q j k (W k) : Lp ℂ 2 (reducedLaw Q)) : FieldPair d → ℂ)
          =ᵐ[reducedLaw Q] fun ω => ∑ k : Fin d, (ω.1 0 j k : ℂ) * W k ω := by
      intro W
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
          (fun k => complexCoefficientMul Q j k (W k)),
        ae_all_iff.mpr (fun k => complexCoefficientMul_coe Q j k (W k))] with ω h1 h2
      rw [h1]
      exact Finset.sum_congr rfl fun k _ => h2 k
    have hL : (∑ k, fieldPairing Q (complexCoefficientMul Q j k (G k)) h) =
        ∫ ω, (∑ k : Fin d, (ω.1 0 j k : ℂ) * G k ω) * h ω ∂reducedLaw Q := by
      rw [← sum_apply, ← map_sum, fieldPairing_apply]
      refine integral_congr_ae ?_
      filter_upwards [hsum G] with ω hω
      rw [hω]
    have hM : (∑ k, fieldPairing Q U (complexCoefficientMul Q j k (V k))) =
        ∫ ω, U ω * (∑ k : Fin d, (ω.1 0 j k : ℂ) * V k ω) ∂reducedLaw Q := by
      rw [← map_sum, fieldPairing_apply]
      refine integral_congr_ae ?_
      filter_upwards [hsum V] with ω hω
      rw [hω]
    have hRR : fieldPairing Q U R = ∫ ω, β j ω * U ω * h ω ∂reducedLaw Q := by
      rw [fieldPairing_apply]
      refine integral_congr_ae ?_
      filter_upwards [hR] with ω hω
      rw [hω]
      ring
    rw [hL, hM, hRR]
    exact coefficient_row_weak_product D Q hQ β hβ U h G V hw.1 hV j
  have hflux : fieldPairing Q (ClockAnalyticity.flux Q G j) h =
      -(∑ k, fieldPairing Q U (complexCoefficientMul Q j k (V k))) -
        2 * fieldPairing Q U R +
        ∑ k, (homogenizedCoefficient Q j k : ℂ) * fieldPairing Q U (V k) := by
    unfold ClockAnalyticity.flux
    rw [map_sum, sum_apply]
    simp only [map_sub, map_smul, sub_apply,
      smul_apply, smul_eq_mul, hGV, mul_neg, sub_neg_eq_add]
    rw [Finset.sum_add_distrib, hrow]
  have hbase : fieldPairing Q U (fluxTestBase Q j V R) =
      fieldPairing Q (ClockAnalyticity.flux Q G j) h := by
    rw [hflux]
    unfold fluxTestBase
    simp only [map_add, map_sub, map_neg, map_smul, map_sum, smul_eq_mul]
  rw [endpointWeakFlux_eq hd Q ν ζ a ha U G J hw j, map_sub, sub_apply,
    hbase, sub_eq_add_neg]
  congr 1
  unfold fluxTestForce
  by_cases hν : ν = .inr true
  · rw [if_pos hν, if_pos hν]
    simp only [map_smul, map_sub, smul_apply,
      sub_apply, smul_eq_mul, fieldPairing_coefficientMul]
    ring
  · rw [if_neg hν, if_neg hν]
    simp

/-- The Gaussian average of the centered flux, tested against `g`, is a bounded linear
expression in `U`, affine in the force, with test fields that depend neither on `U` nor on
the force. -/
theorem exists_smoothedFlux_pairing (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (hβ : IsReducedDriftObservation Q hQ β) (ha : IsReducedCoefficientObservation Q a)
    (ν : EndpointIndex d) (s : ℝ) (hs : 0 < s) (j : Fin d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ g : Lp ℂ 2 (reducedLaw Q), ∃ A₁ A₂ : Lp ℂ 2 (reducedLaw Q),
      ‖A₁‖ ≤ K * ‖g‖ ∧ ‖A₂‖ ≤ K * ‖g‖ ∧
      ∀ (ζ : ℂ) (U : Lp ℂ 2 (reducedLaw Q)) (G J : Fin d → Lp ℂ 2 (reducedLaw Q)),
        IsEndpointWeakFlux hd Q ν ζ a U G J →
        fieldPairing Q (gaussianAverage hd Q s hs (centeredComplexLp Q (J j))) g =
          fieldPairing Q U A₁ + ζ * fieldPairing Q U A₂ := by
  obtain ⟨B, hB, hdrift⟩ := exists_mul_reducedDrift D Q hQ β hβ
  obtain ⟨C, hC, hder⟩ := SplitTail.exists_gaussianDerivativeAverage_bound d hd D.ellipticity
    Q.ellipticity_parameter 1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ‖centeredComplexLpCLM Q‖ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = C * s ^ (-((1 : ℕ) : ℝ) / 2) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ norm_nonneg _
  have hm0 : 0 ≤ m := hm ▸ mul_nonneg hC.le (Real.rpow_nonneg hs.le _)
  obtain ⟨K₁, hK₁⟩ : ∃ K : ℝ, K = (∑ k, ‖complexCoefficientMul Q j k‖ * (m * c)) +
      2 * (B * c) + ∑ k, ‖(homogenizedCoefficient Q j k : ℂ)‖ * (m * c) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K : ℝ, K = 2 * (‖complexCoefficientMul Q j (firstDir hd)‖ * c +
      ‖(homogenizedCoefficient Q j (firstDir hd) : ℂ)‖ * c) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    exact add_nonneg (add_nonneg
      (Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (mul_nonneg hm0 hc0))
      (mul_nonneg zero_le_two (mul_nonneg hB hc0)))
      (Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (mul_nonneg hm0 hc0))
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]
    exact mul_nonneg zero_le_two (add_nonneg (mul_nonneg (norm_nonneg _) hc0)
      (mul_nonneg (norm_nonneg _) hc0))
  refine ⟨K₁ + K₂, add_nonneg hK₁0 hK₂0, fun g => ?_⟩
  set h := gaussianAverage hd Q s hs (centeredComplexLp Q g) with hh
  set V : Fin d → Lp ℂ 2 (reducedLaw Q) := fun k =>
    gaussianDerivativeAverage hd Q s hs 1 (fun _ => k) (centeredComplexLp Q g) with hVdef
  have hV : HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) h V := by
    intro k
    have := SplitTail.gaussianDerivativeAverage_hasHorizontalDerivative hd Q s hs 0
      (fun _ : Fin 1 => k) (centeredComplexLp Q g)
    rwa [c3GaussianDerivativeAverage_zero] at this
  obtain ⟨R, hR, hRn⟩ := hdrift j h
  have hcg : ‖centeredComplexLp Q g‖ ≤ c * ‖g‖ := by
    rw [← centeredComplexLpCLM_apply, hc]
    exact (centeredComplexLpCLM Q).le_opNorm g
  have hhn : ‖h‖ ≤ c * ‖g‖ := (SplitTail.norm_gaussianAverage_le hd Q s hs _).trans hcg
  have hVn : ∀ k, ‖V k‖ ≤ m * c * ‖g‖ := by
    intro k
    rw [mul_assoc]
    refine (hder _ Q s hs _ _).trans ?_
    rw [← hm]
    exact mul_le_mul_of_nonneg_left hcg hm0
  refine ⟨fluxTestBase Q j V R, fluxTestForce hd Q ν j h, ?_, ?_, ?_⟩
  · have h1 : ‖∑ k, complexCoefficientMul Q j k (V k)‖ ≤
        (∑ k, ‖complexCoefficientMul Q j k‖ * (m * c)) * ‖g‖ := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [mul_assoc]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (hVn k) (norm_nonneg _))
    have h2 : ‖(2 : ℂ) • R‖ ≤ 2 * (B * c) * ‖g‖ := by
      rw [norm_smul, Complex.norm_two, mul_assoc 2, mul_assoc B]
      exact mul_le_mul_of_nonneg_left
        (hRn.trans (mul_le_mul_of_nonneg_left hhn hB)) zero_le_two
    have h3 : ‖∑ k, (homogenizedCoefficient Q j k : ℂ) • V k‖ ≤
        (∑ k, ‖(homogenizedCoefficient Q j k : ℂ)‖ * (m * c)) * ‖g‖ := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hVn k) (norm_nonneg _)
    have htot : ‖fluxTestBase Q j V R‖ ≤ K₁ * ‖g‖ := by
      rw [hK₁, add_mul, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) h3)
      rw [norm_neg]
      exact add_le_add h1 h2
    exact htot.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK₂0) (norm_nonneg _))
  · have htot : ‖fluxTestForce hd Q ν j h‖ ≤ K₂ * ‖g‖ := by
      unfold fluxTestForce
      split_ifs
      · rw [norm_smul, norm_neg, Complex.norm_two, hK₂, mul_assoc 2, add_mul]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) zero_le_two
        · rw [mul_assoc]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left hhn (norm_nonneg _))
        · rw [norm_smul, mul_assoc]
          exact mul_le_mul_of_nonneg_left hhn (norm_nonneg _)
      · rw [norm_zero]
        exact mul_nonneg hK₂0 (norm_nonneg _)
    exact htot.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₁0) (norm_nonneg _))
  · intro ζ U G J hw
    have hpair : fieldPairing Q (gaussianAverage hd Q s hs (centeredComplexLp Q (J j))) g =
        fieldPairing Q (J j) h := by
      rw [fieldPairing_gaussianAverage, fieldPairing_centered, hh,
        gaussianAverage_centeredComplexLp]
    rw [hpair]
    exact weakFlux_pairing hd D Q hQ β a hβ ha ν ζ U G J hw h V hV j R hR

end Flux

end EinsteinFull.Dec19
