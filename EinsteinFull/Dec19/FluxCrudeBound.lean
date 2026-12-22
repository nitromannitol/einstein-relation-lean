import EinsteinFull.Dec19.EvolvedFieldLocality
import EinsteinFull.Dec19.GaussianSemigroupContinuity
import EinsteinFull.Dec19.HalfTimeFormula
import EinsteinFull.Calculus.C3SmoothedDuhamelClosureSupport
import EinsteinFull.Calculus.C4GaussianCoefficientRowWeakProduct
import EinsteinFull.Calculus.C5ClockTailSmoothing
import EinsteinFull.Work.W4.ActualLateForceHomogeneousPropagationProof

/-!
# The averaged flux of an evolved field at an arbitrary time

Integration by parts inside the Gaussian average moves the gradient of the evolved field onto
the kernel. What remains are Gaussian averages of products of the evolved field with bounded
local fields, so that for `‖ζ‖ ≤ 2`, every time `t` and every `s ≥ 1` the centered averaged
flux is bounded by `C (1 + t) ^ M exp (C ‖ζ‖² t) s ^ (-d / 4)`.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull EinsteinFull.Blueprint

variable {d : ℕ}

/-- The unforced Gaussian average fixes constants. -/
lemma gaussianAverage_const (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (s : ℝ) (hs : 0 < s) (c : ℂ) :
    letI := reducedLaw_probability Q
    gaussianAverage hd Q s hs (Lp.const 2 (reducedLaw Q) c) = Lp.const 2 (reducedLaw Q) c := by
  have := reducedLaw_probability Q
  have h1 : ∫ x : Vec d, homogenizedGaussianKernel Q ⟨0, by omega⟩ s hs 0 x = 1 := by
    simp_rw [homogenizedGaussianKernel_zero_eq_ofReal]
    rw [integral_complex_ofReal,
      integral_anisotropicGaussian _ (posDef_homogenizedCoefficient Q) s hs, Complex.ofReal_one]
  unfold gaussianAverage
  simp_rw [complexTranslation_const]
  rw [integral_smul_const, h1, one_smul]

/-- The unforced Gaussian average preserves the mean. -/
lemma integral_gaussianAverage (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (s : ℝ) (hs : 0 < s) (f : Lp ℂ 2 (reducedLaw Q)) :
    (∫ ω, gaussianAverage hd Q s hs f ω ∂reducedLaw Q) = ∫ ω, f ω ∂reducedLaw Q := by
  have := reducedLaw_probability Q
  have hin (g : Lp ℂ 2 (reducedLaw Q)) :
      inner ℂ (Lp.const 2 (reducedLaw Q) (1 : ℂ)) g = ∫ ω, g ω ∂reducedLaw Q := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 (reducedLaw Q) (1 : ℂ)] with ω h
    rw [h]
    simp [RCLike.inner_apply]
  have h1 : ∫ x : Vec d, homogenizedGaussianKernel Q ⟨0, by omega⟩ s hs 0 x = 1 := by
    simp_rw [homogenizedGaussianKernel_zero_eq_ofReal]
    rw [integral_complex_ofReal,
      integral_anisotropicGaussian _ (posDef_homogenizedCoefficient Q) s hs, Complex.ofReal_one]
  rw [← hin, gaussianAverage,
    ← integral_inner (integrable_homogeneousAverage_integrand Q ⟨0, by omega⟩ s hs 0 f)]
  simp_rw [inner_smul_right, hin, integral_complexTranslation]
  rw [integral_mul_const, h1, one_mul]

/-- The unforced Gaussian average commutes with centering. -/
lemma gaussianAverage_centered (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (s : ℝ) (hs : 0 < s) (f : Lp ℂ 2 (reducedLaw Q)) :
    gaussianAverage hd Q s hs (centeredComplexLp Q f) =
      centeredComplexLp Q (gaussianAverage hd Q s hs f) := by
  have := reducedLaw_probability Q
  have hsub : gaussianAverage hd Q s hs (centeredComplexLp Q f) =
      gaussianAverage hd Q s hs f -
        gaussianAverage hd Q s hs (Lp.const 2 (reducedLaw Q) (∫ ω, f ω ∂reducedLaw Q)) :=
    map_sub (homogeneousAverageCLM Q ⟨0, by omega⟩ s hs 0) _ _
  rw [hsub, gaussianAverage_const]
  unfold centeredComplexLp
  rw [integral_gaussianAverage]

lemma norm_centeredComplexLp_le_two {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (f : Lp ℂ 2 (reducedLaw Q)) : ‖centeredComplexLp Q f‖ ≤ 2 * ‖f‖ := by
  rw [← centeredComplexLpCLM_apply]
  exact (centeredComplexLpCLM Q).le_of_opNorm_le (norm_centeredComplexLpCLM_le_two Q) f

/-- The average of a horizontal gradient is a derivative of the Gaussian average. -/
lemma gaussianAverage_gradient (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (s : ℝ) (hs : 0 < s) {V : Lp ℂ 2 (reducedLaw Q)} {G : Fin d → Lp ℂ 2 (reducedLaw Q)}
    (hG : HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) V G)
    (k : Fin d) :
    gaussianAverage hd Q s hs (G k) =
      gaussianDerivativeAverage hd Q s hs 1 (fun _ => k) V := by
  obtain ⟨σ, rfl⟩ : ∃ σ : ℝ≥0, s = σ := ⟨s.toNNReal, (Real.coe_toNNReal s hs.le).symm⟩
  have h (F : Lp ℂ 2 (reducedLaw Q)) : gaussianAverage hd Q σ hs F =
      homogeneousGaussianEvolution Q ⟨0, by omega⟩ 0 σ F := by
    rw [homogeneousGaussianEvolution_pos Q _ 0 σ hs]
    rfl
  have h1 := hG.homogeneousGaussianEvolution ⟨0, by omega⟩ 0 σ
  have h2 := homogeneousGaussianEvolution_hasComplexHorizontalGradient_allData Q
    ⟨0, by omega⟩ 0 σ hs V
  rw [h, c3GaussianDerivativeAverage_one_eq_gradient]
  exact congrFun (h1.unique h2) k

/-- One derivative of the Gaussian average gains nothing worse than the average at half the
time of the centered datum. -/
lemma norm_gaussianDerivativeAverage_le_half (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (s : ℝ) (hs : 1 ≤ s) (hs0 : 0 < s) (k : Fin d)
    (f : Lp ℂ 2 (reducedLaw Q)) {B : ℝ}
    (hB : ‖gaussianAverage hd Q (s / 2) (half_pos hs0) (centeredComplexLp Q f)‖ ≤ B) :
    ‖gaussianDerivativeAverage hd Q s hs0 1 (fun _ => k) f‖ ≤
      2 * (sourceReducedBound Λ₀ + 1) * B := by
  have hS : 0 ≤ sourceReducedBound Λ₀ + 1 := by
    have : 0 ≤ sourceReducedBound Λ₀ := by
      unfold sourceReducedBound
      exact mul_nonneg (Real.exp_pos _).le (by nlinarith [sq_nonneg (Λ₀ + 1 / 6)])
    linarith
  have hp : (s / 2) ^ (-(1 : ℝ) / 2) ≤ 2 := by
    calc (s / 2) ^ (-(1 : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
      _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by rw [Real.rpow_neg_one]; norm_num
  rw [← UnitInitialization.gaussianDerivativeAverage_one_centered hd Q s hs0 f k,
    clock_gaussian_derivative_half_comp]
  refine (clock_gaussian_derivative_norm_le hd Q (s / 2) (half_pos hs0) k _).trans ?_
  have h2 : 0 ≤ (s / 2) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  calc (sourceReducedBound Λ₀ + 1) * (s / 2) ^ (-(1 : ℝ) / 2) *
        ‖gaussianAverage hd Q (s / 2) (half_pos hs0) (centeredComplexLp Q f)‖
      ≤ (sourceReducedBound Λ₀ + 1) * 2 * B := by gcongr
    _ = 2 * (sourceReducedBound Λ₀ + 1) * B := by ring

/-- The averaged flux is controlled by the averages of the products of the field with the
coefficient entries, the drift components and one. -/
lemma norm_gaussianAverage_flux_le (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (hβ : IsReducedDriftObservation Q hQ β)
    {K A γ B : ℝ} (hβK : ∀ j, ∀ᵐ ω ∂reducedLaw Q, ‖β j ω‖ ≤ K)
    (hA : ∀ j k : Fin d, |homogenizedCoefficient Q j k| ≤ A) (hA0 : 0 ≤ A)
    (V : Lp ℂ 2 (reducedLaw Q)) (G J : Fin d → Lp ℂ 2 (reducedLaw Q))
    (hG : HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) V G)
    (c : Fin d → ℂ) (hc : ∀ k, ‖c k‖ ≤ γ) (j : Fin d)
    (hJ : (J j : FieldPair d → ℂ) =ᵐ[reducedLaw Q] fun ω =>
      ∑ k : Fin d, ((ω.1 0 j k : ℂ) - (homogenizedCoefficient Q j k : ℂ)) *
        (G k ω - c k * V ω))
    (s : ℝ) (hs : 1 ≤ s) (hs0 : 0 < s) (hB0 : 0 ≤ B)
    (hE : ∀ F : Lp ℂ 2 (reducedLaw Q),
      (F = V ∨ (∃ k, F = complexCoefficientMul Q j k V) ∨
        (F : FieldPair d → ℂ) =ᵐ[reducedLaw Q] (fun ω => β j ω * V ω)) →
      ‖gaussianAverage hd Q s hs0 (centeredComplexLp Q F)‖ ≤ B ∧
      ‖gaussianAverage hd Q (s / 2) (half_pos hs0) (centeredComplexLp Q F)‖ ≤ B) :
    ‖gaussianAverage hd Q s hs0 (centeredComplexLp Q (J j))‖ ≤
      (d * (4 * (sourceReducedBound D.ellipticity + 1) * (1 + A)) + 2 + d * γ * (1 + A)) *
        B := by
  have := reducedLaw_probability Q
  set S : ℝ := sourceReducedBound D.ellipticity + 1 with hSdef
  have hS : 0 ≤ S := by
    have : 0 ≤ sourceReducedBound D.ellipticity := by
      unfold sourceReducedBound
      exact mul_nonneg (Real.exp_pos _).le
        (by nlinarith [sq_nonneg (D.ellipticity + 1 / 6)])
    linarith
  set H : Lp ℂ 2 (reducedLaw Q) := ∑ k, complexCoefficientMul Q j k (G k) with hH
  have hRm : MemLp (fun ω => β j ω * V ω) 2 (reducedLaw Q) := by
    refine MemLp.of_le_mul (c := K) (Lp.memLp V)
      ((Lp.aestronglyMeasurable (β j)).mul (Lp.aestronglyMeasurable V)) ?_
    filter_upwards [hβK j] with ω h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  set R : Lp ℂ 2 (reducedLaw Q) := hRm.toLp _ with hR
  have hRae : (R : FieldPair d → ℂ) =ᵐ[reducedLaw Q] fun ω => β j ω * V ω := hRm.coeFn_toLp
  -- the flux as a combination of the four kinds of fields
  have hJj : J j = H - ∑ k, (homogenizedCoefficient Q j k : ℂ) • G k -
      ∑ k, c k • complexCoefficientMul Q j k V +
      (∑ k, c k * (homogenizedCoefficient Q j k : ℂ)) • V := by
    apply Lp.ext
    have h1 : ∀ᵐ ω ∂reducedLaw Q, ∀ k,
        complexCoefficientMul Q j k (G k) ω = (ω.1 0 j k : ℂ) * G k ω :=
      ae_all_iff.mpr fun k => complexCoefficientMul_coe Q j k (G k)
    have h2 : ∀ᵐ ω ∂reducedLaw Q, ∀ k,
        ((homogenizedCoefficient Q j k : ℂ) • G k) ω =
          (homogenizedCoefficient Q j k : ℂ) * G k ω :=
      ae_all_iff.mpr fun k => Lp.coeFn_smul _ (G k)
    have h3 : ∀ᵐ ω ∂reducedLaw Q, ∀ k,
        (c k • complexCoefficientMul Q j k V) ω = c k * ((ω.1 0 j k : ℂ) * V ω) := by
      refine ae_all_iff.mpr fun k => ?_
      filter_upwards [Lp.coeFn_smul (c k) (complexCoefficientMul Q j k V),
        complexCoefficientMul_coe Q j k V] with ω a1 a2
      rw [a1, Pi.smul_apply, a2, smul_eq_mul]
    filter_upwards [hJ, h1, h2, h3,
      Lp.coeFn_add (H - ∑ k, (homogenizedCoefficient Q j k : ℂ) • G k -
        ∑ k, c k • complexCoefficientMul Q j k V)
        ((∑ k, c k * (homogenizedCoefficient Q j k : ℂ)) • V),
      Lp.coeFn_sub (H - ∑ k, (homogenizedCoefficient Q j k : ℂ) • G k)
        (∑ k, c k • complexCoefficientMul Q j k V),
      Lp.coeFn_sub H (∑ k, (homogenizedCoefficient Q j k : ℂ) • G k),
      Lp.coeFn_finsetSum Finset.univ (fun k => complexCoefficientMul Q j k (G k)),
      Lp.coeFn_finsetSum Finset.univ
        (fun k => (homogenizedCoefficient Q j k : ℂ) • G k),
      Lp.coeFn_finsetSum Finset.univ (fun k => c k • complexCoefficientMul Q j k V),
      Lp.coeFn_smul (∑ k, c k * (homogenizedCoefficient Q j k : ℂ)) V]
      with ω e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    rw [e0, e4, Pi.add_apply, e5, Pi.sub_apply, e6, Pi.sub_apply, hH, e7, e8, e9, e10,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e1 k, e2 k, e3 k]
    ring
  set T := homogeneousAverageCLM Q ⟨0, by omega⟩ s hs0 0 with hT
  set Ct := centeredComplexLpCLM Q with hCt
  have hTa (F : Lp ℂ 2 (reducedLaw Q)) : gaussianAverage hd Q s hs0 F = T F := rfl
  have hCa (F : Lp ℂ 2 (reducedLaw Q)) : centeredComplexLp Q F = Ct F :=
    (centeredComplexLpCLM_apply Q F).symm
  have hcomm (F : Lp ℂ 2 (reducedLaw Q)) : Ct (T F) = T (Ct F) := by
    rw [← hCa, ← hCa, ← hTa, ← hTa, gaussianAverage_centered]
  have hC2 (F : Lp ℂ 2 (reducedLaw Q)) : ‖Ct F‖ ≤ 2 * ‖F‖ := by
    rw [← hCa]
    exact norm_centeredComplexLp_le_two Q F
  -- the three kinds of averages
  have hV := hE V (Or.inl rfl)
  have hM (k : Fin d) := hE (complexCoefficientMul Q j k V) (Or.inr (Or.inl ⟨k, rfl⟩))
  have hRB := hE R (Or.inr (Or.inr hRae))
  have hDV (k : Fin d) : ‖gaussianDerivativeAverage hd Q s hs0 1 (fun _ => k) V‖ ≤
      2 * S * B :=
    norm_gaussianDerivativeAverage_le_half hd Q s hs hs0 k V hV.2
  have hDM (k : Fin d) : ‖gaussianDerivativeAverage hd Q s hs0 1 (fun _ => k)
      (complexCoefficientMul Q j k V)‖ ≤ 2 * S * B :=
    norm_gaussianDerivativeAverage_le_half hd Q s hs hs0 k _ (hM k).2
  -- the product rule inside the average
  have hweak : T H = (∑ k, gaussianDerivativeAverage hd Q s hs0 1 (fun _ => k)
      (complexCoefficientMul Q j k V)) - (2 : ℂ) • T R := by
    rw [← hTa, ← hTa]
    refine gaussian_coefficient_row_weak_product hd D Q hQ β hβ V G hG j H R ?_ hRae s hs0
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k => complexCoefficientMul Q j k (G k)),
      (ae_all_iff.mpr fun k => complexCoefficientMul_coe Q j k (G k))] with ω a1 a2
    rw [hH, a1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => a2 k
  have h1 : ‖Ct (T H)‖ ≤ d * (4 * S * B) + 2 * B := by
    rw [hweak, map_sub, map_sum, map_smul, hcomm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => 4 * S * B) fun k _ => ?_).trans_eq (by simp)
      exact (hC2 _).trans (by linarith [hDM k])
    · rw [norm_smul, Complex.norm_two, ← hCa, ← hTa]
      exact mul_le_mul_of_nonneg_left hRB.1 (by norm_num)
  have hAn (k : Fin d) : ‖(homogenizedCoefficient Q j k : ℂ)‖ ≤ A := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hA j k
  have h2 : ‖∑ k, (homogenizedCoefficient Q j k : ℂ) • Ct (T (G k))‖ ≤
      d * (A * (4 * S * B)) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => A * (4 * S * B)) fun k _ => ?_).trans_eq (by simp)
    rw [norm_smul]
    refine mul_le_mul (hAn k) ?_ (norm_nonneg _) hA0
    rw [← hTa, gaussianAverage_gradient hd Q s hs0 hG k]
    exact (hC2 _).trans (by linarith [hDV k])
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans (hc j)
  have h3 : ‖∑ k, c k • Ct (T (complexCoefficientMul Q j k V))‖ ≤ d * (γ * B) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => γ * B) fun k _ => ?_).trans_eq (by simp)
    rw [norm_smul, hcomm, ← hCa, ← hTa]
    exact mul_le_mul (hc k) (hM k).1 (norm_nonneg _) hγ0
  have h4 : ‖(∑ k, c k * (homogenizedCoefficient Q j k : ℂ)) • Ct (T V)‖ ≤
      d * (γ * A) * B := by
    rw [norm_smul, hcomm, ← hCa, ← hTa]
    refine mul_le_mul ?_ hV.1 (norm_nonneg _) (by positivity)
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => γ * A) fun k _ => ?_).trans_eq (by simp)
    rw [norm_mul]
    exact mul_le_mul (hc k) (hAn k) (norm_nonneg _) hγ0
  have hsplit : Ct (T (J j)) = Ct (T H) -
      (∑ k, (homogenizedCoefficient Q j k : ℂ) • Ct (T (G k))) -
      (∑ k, c k • Ct (T (complexCoefficientMul Q j k V))) +
      (∑ k, c k * (homogenizedCoefficient Q j k : ℂ)) • Ct (T V) := by
    rw [hJj]
    simp only [map_add, map_sub, map_sum, map_smul]
  rw [hCa, hTa, ← hcomm, hsplit]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)) h4).trans_eq ?_
  ring

/-- At every time the centered averaged flux of an evolved field decays like `s ^ (-d / 4)`,
with a polynomial factor in the time. -/
theorem exists_crude_smoothedFlux_bound (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ (C : ℝ) (M : ℕ), 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
    ∀ P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsEvolutionPair hd Q P Pdag →
    ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 2 → ∀ t : ℝ≥0,
    ∀ G J : Fin d → Lp ℂ 2 (reducedLaw Q),
      IsEndpointWeakFlux hd Q ν ζ a
        (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) G J →
    ∀ s : ℝ, 1 ≤ s → ∀ hs : 0 < s, ∀ j : Fin d,
      ‖gaussianAverage hd Q s hs (centeredComplexLp Q (J j))‖ ≤
        C * (1 + (t : ℝ)) ^ M * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * s ^ (-(d : ℝ) / 4) := by
  obtain ⟨K, hK, hobsb⟩ := EndpointFiniteP.observation_bounds d D
  obtain ⟨C₁, M, hC₁, hprod⟩ :=
    exists_evolved_product_average_decay d hd D (max K 1) (le_max_of_le_right zero_le_one)
  obtain ⟨_, A, _, hA0, hAQ⟩ := exists_homogenizedCoefficient_bounds D
  set S : ℝ := sourceReducedBound D.ellipticity + 1 with hSdef
  have hS : 0 ≤ S := by
    have : 0 ≤ sourceReducedBound D.ellipticity := by
      unfold sourceReducedBound
      exact mul_nonneg (Real.exp_pos _).le
        (by nlinarith [sq_nonneg (D.ellipticity + 1 / 6)])
    linarith
  set N : ℝ := d * (4 * S * (1 + A)) + 2 + d * 4 * (1 + A) with hN
  have hN0 : 0 ≤ N := by positivity
  set h2 : ℝ := (2 : ℝ) ^ ((d : ℝ) / 4) with hh2
  have hh21 : 1 ≤ h2 := Real.one_le_rpow (by norm_num) (by positivity)
  set C : ℝ := max C₁ (N * C₁ * h2) with hC
  have hCpos : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C, M, hCpos, ?_⟩
  intro Q hQ β a μ ho P Pdag hP ν ζ hζ t G J hflux s hs hs0 j
  have := reducedLaw_probability Q
  obtain ⟨hβK, haK, _⟩ := hobsb Q hQ β a μ ho.drift ho.coefficient ho.clock
  set V := uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t with hV
  -- the evolved field and its centered form differ by a constant
  have hUV : ∃ m : ℂ, indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t =
      V - Lp.const 2 (reducedLaw Q) m := by
    rw [hV]
    rcases ν with i | b
    · exact ⟨_, rfl⟩
    · cases b
      · refine ⟨ζ * ∫ ω, P ζ t μ ω ∂reducedLaw Q, ?_⟩
        change ζ • (P ζ t μ - Lp.const 2 (reducedLaw Q) _) = ζ • P ζ t μ - _
        rw [smul_sub]
        rfl
      · refine ⟨0, ?_⟩
        rw [map_zero, sub_zero]
        rfl
  obtain ⟨m, hm⟩ := hUV
  have hG : HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) V G := by
    intro i
    have he (h : ℝ) : complexTranslation (reducedLaw Q) (reducedLaw_stationary Q)
          (h • unitVector i) V - V =
        complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) (h • unitVector i)
          (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) -
          indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t := by
      rw [hm, map_sub, complexTranslation_const]
      abel
    have h := hflux.1 i
    unfold HasComplexHorizontalDerivative at h ⊢
    simpa only [he] using h
  -- the transpose force
  set c : Fin d → ℂ := fun k => match ν with
    | .inr true => 2 * ζ * (unitVector (⟨0, by omega⟩ : Fin d) k : ℂ)
    | _ => 0 with hc
  have hcn (k : Fin d) : ‖c k‖ ≤ 4 := by
    have h1 : ‖(unitVector (⟨0, by omega⟩ : Fin d) k : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real]
      unfold unitVector
      rw [Pi.single_apply]
      split <;> simp
    have h4 : ‖2 * ζ * (unitVector (⟨0, by omega⟩ : Fin d) k : ℂ)‖ ≤ 4 := by
      rw [norm_mul, norm_mul, Complex.norm_two]
      nlinarith [norm_nonneg ζ, norm_nonneg (unitVector (⟨0, by omega⟩ : Fin d) k : ℂ)]
    rcases ν with i | b
    · simp [hc]
    · cases b
      · simp [hc]
      · exact h4
  have hJ : (J j : FieldPair d → ℂ) =ᵐ[reducedLaw Q] fun ω =>
      ∑ k : Fin d, ((ω.1 0 j k : ℂ) - (homogenizedCoefficient Q j k : ℂ)) *
        (G k ω - c k * V ω) := by
    have hcU : ∀ᵐ ω ∂reducedLaw Q, ∀ k : Fin d,
        (match ν with
          | .inr true => 2 * ζ * (unitVector (⟨0, by omega⟩ : Fin d) k : ℂ) *
              indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t ω
          | _ => 0) = c k * V ω := by
      refine Filter.Eventually.of_forall fun ω k => ?_
      rcases ν with i | b
      · simp [hc]
      · cases b
        · simp [hc]
        · rfl
    filter_upwards [hflux.2 j, hcU, ae_all_iff.mpr fun k => ho.coefficient j k] with ω h1 h2 h3
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h3 k, ← h2 k]
    rcases ν with i | b
    · rfl
    · cases b <;> rfl
  -- the averages of the products
  set E : ℝ := C₁ * (1 + (t : ℝ)) ^ M * Real.exp (C₁ * ‖ζ‖ ^ 2 * (t : ℝ)) with hEdef
  have hE0 : 0 ≤ E := by positivity
  set B : ℝ := E * h2 * s ^ (-(d : ℝ) / 4) with hB
  have hB0 : 0 ≤ B := by positivity
  have hhalf : (s / 2) ^ (-(d : ℝ) / 4) = h2 * s ^ (-(d : ℝ) / 4) := by
    rw [hh2, Real.div_rpow hs0.le (by norm_num), neg_div,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  have hE : ∀ F : Lp ℂ 2 (reducedLaw Q),
      (F = V ∨ (∃ k, F = complexCoefficientMul Q j k V) ∨
        (F : FieldPair d → ℂ) =ᵐ[reducedLaw Q] (fun ω => β j ω * V ω)) →
      ‖gaussianAverage hd Q s hs0 (centeredComplexLp Q F)‖ ≤ B ∧
      ‖gaussianAverage hd Q (s / 2) (half_pos hs0) (centeredComplexLp Q F)‖ ≤ B := by
    intro F hF
    have key : ∃ f : Lp ℂ 2 (reducedLaw Q), IsComplexLocalObservation Q 1 f ∧
        (∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ max K 1) ∧
        (F : FieldPair d → ℂ) =ᵐ[reducedLaw Q] fun ω => f ω * V ω := by
      rcases hF with rfl | ⟨k, rfl⟩ | hF
      · refine ⟨Lp.const 2 (reducedLaw Q) 1,
          ⟨fun _ => 1, measurable_const, (Lp.coeFn_const 2 (reducedLaw Q) (1 : ℂ)).symm⟩, ?_, ?_⟩
        · filter_upwards [Lp.coeFn_const 2 (reducedLaw Q) (1 : ℂ)] with ω h
          rw [h]
          simp
        · filter_upwards [Lp.coeFn_const 2 (reducedLaw Q) (1 : ℂ)] with ω h
          rw [h]
          simp
      · refine ⟨a j k, isComplexLocalObservation_coefficient ho.coefficient j k, ?_, ?_⟩
        · filter_upwards [haK j k] with ω h using h.trans (le_max_left _ _)
        · filter_upwards [complexCoefficientMul_coe Q j k V, ho.coefficient j k] with ω h1 h3
          rw [h1, h3]
      · exact ⟨β j, c6_short_time_initial_drift_local ho.drift j le_rfl,
          (by filter_upwards [hβK j] with ω h using h.trans (le_max_left _ _)), hF⟩
    obtain ⟨f, hf, hfK, hFf⟩ := key
    have h := hprod Q hQ β a μ ho P Pdag hP ν ζ hζ t f hf hfK F hFf
    have hs1 : 0 ≤ s ^ (-(d : ℝ) / 4) := Real.rpow_nonneg hs0.le _
    constructor
    · refine (h s hs0).trans ?_
      rw [hB, mul_assoc E]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs1 hh21) hE0
    · refine (h (s / 2) (half_pos hs0)).trans_eq ?_
      rw [hB, hhalf, mul_assoc E]
  have hmain := norm_gaussianAverage_flux_le hd D Q hQ β ho.drift hβK
    (fun j k => (hAQ Q).1 j k) hA0.le V G J hG c hcn j hJ s hs hs0 hB0 hE
  refine hmain.trans ?_
  have hexp : Real.exp (C₁ * ‖ζ‖ ^ 2 * (t : ℝ)) ≤ Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) := by
    apply Real.exp_le_exp.mpr
    gcongr
    exact le_max_left _ _
  have hs1 : 0 ≤ s ^ (-(d : ℝ) / 4) := Real.rpow_nonneg hs0.le _
  calc N * B
      = (N * C₁ * h2) * (1 + (t : ℝ)) ^ M * Real.exp (C₁ * ‖ζ‖ ^ 2 * (t : ℝ)) *
          s ^ (-(d : ℝ) / 4) := by rw [hB, hEdef]; ring
    _ ≤ C * (1 + (t : ℝ)) ^ M * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * s ^ (-(d : ℝ) / 4) := by
        gcongr
        exact le_max_right _ _

end EinsteinFull.Dec19
