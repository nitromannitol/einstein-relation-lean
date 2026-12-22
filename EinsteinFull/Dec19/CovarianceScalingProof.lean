import EinsteinFull.Dec19.CovarianceScalingFields
import EinsteinFull.Dec19.CovarianceScalingKernel
import EinsteinFull.Dec19.SchwartzGaussianRepresentation
import EinsteinFull.Dec19.TranslationAveragePairing

/-!
# Scaling limit of the covariance of the joint observation

The covariance statement follows from the decay of the smoothed fluxes.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology SchwartzMap

noncomputable section

namespace EinsteinFull

open EinsteinRelation EinsteinFull.Dec19

/-- The covariance of two rescaled joint pairings as a double integral. -/
theorem integral_scaledJointPairing_mul {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (Y : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q)) (R : ℝ) (hR : 0 < R)
    (F G : 𝓢(Vec d, EuclideanSpace ℂ (JointObservationIndex d))) :
    ∫ w, scaledJointPairing Q R hR Y F w * scaledJointPairing Q R hR Y G w ∂reducedLaw Q =
      ∑ a, ∑ b, (R : ℂ) ^ d * ∫ x : Vec d, ∫ y : Vec d, F x a *
        (∫ w, Y a w * complexTranslation (reducedLaw Q) (reducedLaw_stationary Q)
          (R • (y - x)) (Y b) w ∂reducedLaw Q) * G y b := by
  have := reducedLaw_probability Q
  set r : ℂ := ((R ^ (-(d : ℝ) / 2) : ℝ) : ℂ) with hr
  set f : JointObservationIndex d → Vec d → ℂ :=
    fun a x => schwartzComponent F a (R⁻¹ • x) with hf
  set g : JointObservationIndex d → Vec d → ℂ :=
    fun a x => schwartzComponent G a (R⁻¹ • x) with hg
  set U : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q) := fun a => ∫ x : Vec d,
    f a x • complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) x (Y a) with hU
  set V : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q) := fun b => ∫ y : Vec d,
    g b y • complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) y (Y b) with hV
  have hfi : ∀ a, Integrable (f a) := fun a =>
    (schwartzComponent F a).integrable.comp_smul (inv_ne_zero hR.ne')
  have hgi : ∀ b, Integrable (g b) := fun b =>
    (schwartzComponent G b).integrable.comp_smul (inv_ne_zero hR.ne')
  have hFU : scaledJointPairing Q R hR Y F = ∑ a, r • U a :=
    scaledJointPairing_eq_sum Q hR Y F
  have hGV : scaledJointPairing Q R hR Y G = ∑ b, r • V b :=
    scaledJointPairing_eq_sum Q hR Y G
  have hsum : ∀ W : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q),
      ∀ᵐ w ∂reducedLaw Q, (∑ a, r • W a : Lp ℂ 2 (reducedLaw Q)) w = ∑ a, r * (W a) w := by
    intro W
    have h1 : ∀ᵐ w ∂reducedLaw Q, ∀ a, (r • W a : Lp ℂ 2 (reducedLaw Q)) w = r * (W a) w :=
      ae_all_iff.2 fun a => by
        filter_upwards [Lp.coeFn_smul r (W a)] with w hw
        rw [hw, Pi.smul_apply, smul_eq_mul]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun a => r • W a), h1] with w h2 h3
    rw [h2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => h3 a
  have hexpand : (∫ w, scaledJointPairing Q R hR Y F w * scaledJointPairing Q R hR Y G w
        ∂reducedLaw Q) = ∑ a, ∑ b, r * r * ∫ w, (U a) w * (V b) w ∂reducedLaw Q := by
    have h1 : ∀ᵐ w ∂reducedLaw Q,
        scaledJointPairing Q R hR Y F w * scaledJointPairing Q R hR Y G w =
          ∑ a, ∑ b, r * r * ((U a) w * (V b) w) := by
      filter_upwards [hsum U, hsum V] with w h2 h3
      rw [hFU, hGV, h2, h3, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hint : ∀ a b, Integrable (fun w => r * r * ((U a) w * (V b) w)) (reducedLaw Q) :=
      fun a b => ((Lp.memLp (U a)).integrable_mul (Lp.memLp (V b))).const_mul _
    rw [integral_congr_ae h1,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hint a b]
    exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _
  rw [hexpand]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  set C : Vec d → ℂ := fun z => ∫ w, Y a w * complexTranslation (reducedLaw Q)
    (reducedLaw_stationary Q) z (Y b) w ∂reducedLaw Q with hC
  have hUV : (∫ w, (U a) w * (V b) w ∂reducedLaw Q) =
      ∫ x : Vec d, ∫ y : Vec d, f a x * g b y * C (y - x) :=
    integral_translation_average_mul Q (Y a) (Y b) (hfi a) (hgi b)
  -- change of variables
  have hscale : ∀ h : Vec d → ℂ, (∫ x : Vec d, h x) = (R : ℂ) ^ d * ∫ x : Vec d, h (R • x) := by
    intro h
    rw [Measure.integral_comp_smul volume h R, Module.finrank_fin_fun,
      abs_of_pos (inv_pos.2 (pow_pos hR d)), Complex.real_smul]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hR.ne')), one_mul]
  have hdouble : (∫ x : Vec d, ∫ y : Vec d, f a x * g b y * C (y - x)) =
      (R : ℂ) ^ d * ((R : ℂ) ^ d *
        ∫ x : Vec d, ∫ y : Vec d, F x a * C (R • (y - x)) * G y b) := by
    rw [hscale (fun x => ∫ y : Vec d, f a x * g b y * C (y - x)), ← integral_const_mul
      ((R : ℂ) ^ d) (fun x => ∫ y : Vec d, F x a * C (R • (y - x)) * G y b)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (∫ y : Vec d, f a (R • x) * g b y * C (y - R • x)) =
      (R : ℂ) ^ d * ∫ y : Vec d, F x a * C (R • (y - x)) * G y b
    rw [hscale (fun y => f a (R • x) * g b y * C (y - R • x))]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h1 : f a (R • x) = F x a := by
      simp only [hf, inv_smul_smul₀ hR.ne']
      rfl
    have h2 : g b (R • y) = G y b := by
      simp only [hg, inv_smul_smul₀ hR.ne']
      rfl
    change f a (R • x) * g b (R • y) * C (R • y - R • x) = F x a * C (R • (y - x)) * G y b
    rw [h1, h2, ← smul_sub]
    ring
  have hrr : r * r * ((R : ℂ) ^ d * (R : ℂ) ^ d) = (R : ℂ) ^ d := by
    have h : (R ^ (-(d : ℝ) / 2)) * (R ^ (-(d : ℝ) / 2)) * (R ^ d * R ^ d) = R ^ d := by
      rw [← Real.rpow_add hR, ← Real.rpow_natCast R d, ← Real.rpow_add hR, ← Real.rpow_add hR]
      congr 1
      ring
    rw [hr]
    exact_mod_cast h
  rw [hUV, hdouble]
  calc r * r * ((R : ℂ) ^ d * ((R : ℂ) ^ d *
        ∫ x : Vec d, ∫ y : Vec d, F x a * C (R • (y - x)) * G y b))
      = (r * r * ((R : ℂ) ^ d * (R : ℂ) ^ d)) *
          ∫ x : Vec d, ∫ y : Vec d, F x a * C (R • (y - x)) * G y b := by ring
    _ = _ := by rw [hrr]

/-- The scaling limit of the covariance of the joint observation follows from the decay of the
smoothed fluxes. -/
theorem covarianceScaling_of_smoothedFluxDecay (hflux : SmoothedFluxDecayStatement) :
    CovarianceScalingStatement := by
  refine covarianceScaling_of_fields
    (fun d A hA F n hn x => schwartz_eq_integral_gaussian_iterate hA F hn x)
    (fun d Λ₀ r₀ Q Y R hR F G => integral_scaledJointPairing_mul Q Y R hR F G) ?_
  intro d hd D
  obtain ⟨δ, C₁, hδ, hC₁, hdec⟩ := exists_truncatedObservation_decay hflux d hd D
  obtain ⟨m, C₂, hm, hC₂, hker⟩ := exists_truncatedObservation_kernel d hd D C₁ hC₁.le
  refine ⟨δ, m, C₁ + C₂, hδ, hm, add_pos hC₁ hC₂, fun Q hQ Z hZ τ hτ => ?_⟩
  obtain ⟨β, _, _, _, hβ, _, _, _⟩ := exists_reducedObservations D Q hQ
  obtain ⟨P, _, hP⟩ := exists_isEvolutionPair hd hQ
  set t : ℝ≥0 := τ.toNNReal with ht
  have htτ : (t : ℝ) = τ := Real.coe_toNNReal τ (zero_le_one.trans hτ)
  have ht1 : 1 ≤ (t : ℝ) := by rwa [htτ]
  obtain ⟨Y, hY, hnorm, hZdec, hdiff⟩ := hdec Q hQ β hβ (P 0) (hP.forward 0) Z hZ t ht1
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ
  refine ⟨Y, fun a s hs => ?_, fun a s hs => ?_, fun a b => ?_⟩
  · exact (hZdec a s hs).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg s.coe_nonneg _))
  · have h := hdiff a s hs
    rw [htτ] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg hτ0 _)) (Real.rpow_nonneg s.coe_nonneg _))
  · obtain ⟨hi, hi', hv⟩ := hker Q hQ β hβ (P 0) (hP.forward 0) Z hZ t ht1 Y hY hnorm a b
    rw [htτ] at hv
    exact ⟨hi, hi', hv.trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg hτ0 _))⟩

end EinsteinFull
