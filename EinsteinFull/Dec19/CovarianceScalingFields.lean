import EinsteinFull.Dec19.CovarianceScalingAssembly

/-!
# Covariance of the rescaled fields: reduction to truncated fields

The statement follows if each joint observation has, for every `τ ≥ 1`, an approximation whose
difference has Gaussian averages that are small in `τ`, and whose covariance kernel has a first
moment that grows at most like a power of `τ`.
-/

open MeasureTheory Set
open scoped NNReal ENNReal Topology SchwartzMap

noncomputable section

namespace EinsteinFull

open EinsteinRelation EinsteinFull.Dec19

/-! ## The limit of a rescaled double integral -/

/-- A kernel with an integrable first moment, rescaled by `R`, acts on a Lipschitz function as its
integral, with an error of order `1 / R`. -/
theorem norm_rescaled_double_integral_sub_le {d : ℕ} {c : Vec d → ℂ} (hc : Integrable c)
    (hc1 : Integrable (fun z => ‖z‖ * ‖c z‖)) {F G : Vec d → ℂ} (hF : Integrable F)
    (hGc : Continuous G) {B K : ℝ} (hGb : ∀ x, ‖G x‖ ≤ B)
    (hG : ∀ x y, ‖G x - G y‖ ≤ K * ‖x - y‖) {R : ℝ} (hR : 0 < R) :
    ‖(R : ℂ) ^ d * (∫ x : Vec d, ∫ y : Vec d, F x * c (R • (y - x)) * G y) -
        (∫ z, c z) * ∫ x, F x * G x‖ ≤
      K / R * (∫ z, ‖z‖ * ‖c z‖) * ∫ x, ‖F x‖ := by
  set H : Vec d → ℂ := fun x => ∫ z, c z * G (x + R⁻¹ • z) with hH
  have hint : ∀ x : Vec d, Integrable (fun z => c z * G (x + R⁻¹ • z)) := fun x =>
    hc.mul_bdd (hGc.comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hGb _)
  have hHc : Continuous H := by
    refine continuous_of_dominated (bound := fun z => ‖c z‖ * B)
      (fun x => (hint x).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall fun z => ?_) (hc.norm.mul_const B)
      (Filter.Eventually.of_forall fun z => ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hGb _) (norm_nonneg _)
    · exact continuous_const.mul (hGc.comp (by fun_prop))
  have hHb : ∀ x, ‖H x‖ ≤ (∫ z, ‖c z‖) * B := by
    intro x
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (hc.norm.mul_const B)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hGb _) (norm_nonneg _)
  have hinner : ∀ x : Vec d,
      (R : ℂ) ^ d * (∫ y : Vec d, F x * c (R • (y - x)) * G y) = F x * H x := by
    intro x
    have h1 : (∫ y : Vec d, F x * c (R • (y - x)) * G y) =
        F x * ∫ y : Vec d, c (R • y) * G (x + y) := by
      rw [← integral_const_mul]
      conv_lhs => rw [← integral_add_left_eq_self _ x]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change F x * c (R • (x + y - x)) * G (x + y) = F x * (c (R • y) * G (x + y))
      rw [add_sub_cancel_left, mul_assoc]
    have h2 : (∫ y : Vec d, c (R • y) * G (x + y)) = ((R : ℂ) ^ d)⁻¹ * H x := by
      have h := Measure.integral_comp_smul (volume : Measure (Vec d))
        (fun z => c z * G (x + R⁻¹ • z)) R
      simp only [inv_smul_smul₀ hR.ne', Module.finrank_fin_fun] at h
      rw [h, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hR.le d)), Complex.real_smul]
      push_cast
      rfl
    rw [h1, h2]
    have : (R : ℂ) ^ d ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hR.ne')
    field_simp
  have hFH : Integrable (fun x => F x * H x) :=
    hF.mul_bdd hHc.aestronglyMeasurable (Filter.Eventually.of_forall hHb)
  have hFG : Integrable (fun x => F x * G x) :=
    hF.mul_bdd hGc.aestronglyMeasurable (Filter.Eventually.of_forall hGb)
  rw [← integral_const_mul]
  simp_rw [hinner]
  rw [← integral_const_mul (∫ z, c z), ← integral_sub hFH (hFG.const_mul _),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hF.norm.const_mul _)
    (Filter.Eventually.of_forall fun x => ?_)
  have hdiff : F x * H x - (∫ z, c z) * (F x * G x) =
      F x * ∫ z, c z * (G (x + R⁻¹ • z) - G x) := by
    simp_rw [mul_sub]
    rw [integral_sub (hint x) (hc.mul_const _), integral_mul_const, mul_sub]
    ring
  rw [hdiff, norm_mul, mul_comm (K / R * _) ‖F x‖]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hc1.const_mul _)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (hG _ _) (norm_nonneg _)).trans (le_of_eq ?_)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  ring

/-! ## Pairings of vector valued test functions -/

/-- The product of two elements of `L²`, integrated, is at most the product of their norms. -/
theorem norm_integral_mul_Lp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f g : Lp ℂ 2 μ) : ‖∫ w, f w * g w ∂μ‖ ≤ ‖f‖ * ‖g‖ := by
  set f' : Lp ℂ 2 μ := Complex.conjCLE.toContinuousLinearMap.compLp f with hf'
  have hco : (f' : Ω → ℂ) =ᵐ[μ] fun w => (starRingEnd ℂ) (f w) :=
    Complex.conjCLE.toContinuousLinearMap.coeFn_compLp f
  have heq : ∫ w, f w * g w ∂μ = inner ℂ f' g := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hco] with w hw
    rw [hw, RCLike.inner_apply, Complex.conj_conj, mul_comm]
  have hnorm : ‖f'‖ ≤ ‖f‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hco] with w hw
    rw [hw, RCLike.norm_conj]
  rw [heq]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

private theorem integrable_component_translation {d : ℕ} {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (F : 𝓢(Vec d, ℂ)) (Θ : Lp ℂ 2 (reducedLaw Q))
    {R : ℝ} (hR : 0 < R) :
    Integrable (fun x : Vec d => F (R⁻¹ • x) •
      complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) x Θ) := by
  haveI := reducedLaw_probability Q
  have hF : Integrable (fun x : Vec d => F (R⁻¹ • x)) :=
    F.integrable.comp_smul (inv_ne_zero hR.ne')
  have hT : Continuous (fun x : Vec d =>
      complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) x Θ) :=
    (continuous_complexTranslation (reducedLaw Q) (reducedLaw_stationary Q)).comp
      (continuous_id.prodMk continuous_const)
  refine (hF.norm.mul_const ‖Θ‖).mono'
    (hF.aestronglyMeasurable.smul hT.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul, norm_complexTranslation]

/-- The pairing of the fields with a vector valued test function is the sum of the pairings of the
components. -/
theorem scaledJointPairing_eq_sum {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀) {R : ℝ}
    (hR : 0 < R) (Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q))
    (F : 𝓢(Vec d, EuclideanSpace ℂ (JointObservationIndex d))) :
    scaledJointPairing Q R hR Z F =
      ∑ a, ((R ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • ∫ x : Vec d, schwartzComponent F a (R⁻¹ • x) •
        complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) x (Z a) := by
  rw [scaledJointPairing, ← Finset.smul_sum]
  congr 1
  exact integral_finsetSum _ fun a _ =>
    integrable_component_translation Q (schwartzComponent F a) (Z a) hR

theorem scaledJointPairing_sub {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀) {R : ℝ}
    (hR : 0 < R) (Z Y : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q))
    (F : 𝓢(Vec d, EuclideanSpace ℂ (JointObservationIndex d))) :
    scaledJointPairing Q R hR (fun a => Z a - Y a) F =
      scaledJointPairing Q R hR Z F - scaledJointPairing Q R hR Y F := by
  simp only [scaledJointPairing_eq_sum, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_sub
    (integrable_component_translation Q (schwartzComponent F a) (Z a) hR)
    (integrable_component_translation Q (schwartzComponent F a) (Y a) hR)]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp only [map_sub, smul_sub])

/-! ## From truncated fields to the statement -/

/-- The covariance statement, from three inputs: the representation of a Schwartz function by
Gaussian averages; the covariance of two pairings as a double integral of the covariance kernel;
and fields that approximate the joint observations, with decay of their Gaussian averages and a
bound for the first moment of their covariance kernel. -/
theorem covarianceScaling_of_fields
    (hrep : ∀ (d : ℕ) (A : Mat d), A.PosDef → ∀ (F : 𝓢(Vec d, ℂ)) (n : ℕ), 1 ≤ n →
      ∀ x : Vec d,
      F x = ((n - 1).factorial : ℝ)⁻¹ • ∫ v in Ioi (0 : ℝ), (v ^ (n - 1) * Real.exp (-v)) •
        ∫ y, (anisotropicGaussian A v y : ℂ) *
          ((fun G : 𝓢(Vec d, ℂ) => G - (1 / 2 : ℂ) • ∑ i, ∑ j, (A i j : ℂ) •
            LineDeriv.lineDerivOp (unitVector i) (LineDeriv.lineDerivOp (unitVector j) G))^[n] F)
            (x - y))
    (hcov : ∀ (d : ℕ) (Λ₀ r₀ : ℝ) (Q : EnvironmentLaw d Λ₀ r₀)
      (Y : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q)) (R : ℝ) (hR : 0 < R)
      (F G : 𝓢(Vec d, EuclideanSpace ℂ (JointObservationIndex d))),
      ∫ w, scaledJointPairing Q R hR Y F w * scaledJointPairing Q R hR Y G w ∂reducedLaw Q =
        ∑ a, ∑ b, (R : ℂ) ^ d * ∫ x : Vec d, ∫ y : Vec d, F x a *
          (∫ w, Y a w * complexTranslation (reducedLaw Q) (reducedLaw_stationary Q)
            (R • (y - x)) (Y b) w ∂reducedLaw Q) * G y b)
    (hfields : ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
      ∃ (δ m C : ℝ), 0 < δ ∧ 0 ≤ m ∧ 0 < C ∧
      ∀ Q : EnvironmentLaw d D.ellipticity D.dependenceRange, HasSmoothBounds D Q →
      ∀ Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q), IsJointObservation Q Z →
      ∀ τ : ℝ, 1 ≤ τ →
      ∃ Y : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q),
        (∀ a, ∀ s : ℝ≥0, 0 < s →
          ‖gaussianSemigroup hd Q s (Z a)‖ ≤ C * (s : ℝ) ^ (-((d : ℝ) / 4))) ∧
        (∀ a, ∀ s : ℝ≥0, 0 < s →
          ‖gaussianSemigroup hd Q s (Z a - Y a)‖ ≤
            C * τ ^ (-δ) * (s : ℝ) ^ (-((d : ℝ) / 4))) ∧
        ∀ a b,
          let c : Vec d → ℂ := fun z => ∫ w, Y a w *
            complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) z (Y b) w ∂reducedLaw Q
          Integrable c ∧ Integrable (fun z => ‖z‖ * ‖c z‖) ∧
            (∫ z, ‖z‖ * ‖c z‖) ≤ C * τ ^ m) :
    CovarianceScalingStatement := by
  refine covarianceScaling_of_approximation fun d hd D => ?_
  obtain ⟨δ, m, C, hδ, hm, hC, H⟩ := hfields d hd D
  obtain ⟨Cp, hCp, Hp⟩ := norm_rescaled_pairing_le_of_representation hrep d hd
    D.ellipticity D.dependenceRange
  set n : ℝ := (Fintype.card (JointObservationIndex d) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set K : ℝ := n * Cp * C with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hn0 hCp.le) hC.le
  set L : ℝ := n * n * d * C with hL
  have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg (mul_nonneg hn0 hn0) (Nat.cast_nonneg d)) hC.le
  refine ⟨δ, m, 3 * (K * K) + L + 1, hδ, hm, by positivity, fun Q hQ Z hZ τ hτ => ?_⟩
  obtain ⟨Y, hZdec, hdiff, hker⟩ := H Q hQ Z hZ τ hτ
  set c : JointObservationIndex d → JointObservationIndex d → Vec d → ℂ := fun a b z =>
    ∫ w, Y a w * complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) z (Y b) w
      ∂reducedLaw Q with hc
  refine ⟨fun a b => ∫ z, c a b z, fun R hR F G => ?_⟩
  have hR0 : 0 < R := by linarith
  have hτ0 : 0 < τ := by linarith
  set ε : ℝ := τ ^ (-δ) with hε
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hτ0.le _
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hτ (by linarith)
  set N : 𝓢(Vec d, EuclideanSpace ℂ (JointObservationIndex d)) → ℝ :=
    fun F => derivativeL1Norm (d + 1) F with hN
  have hN0 : ∀ F, 0 ≤ N F := fun F => derivativeL1Norm_nonneg' _ _
  -- the bound for the pairing of a field whose Gaussian averages decay
  have hpair : ∀ (W : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q)) (A : ℝ), 0 ≤ A →
      (∀ a, ∀ s : ℝ≥0, 0 < s →
        ‖gaussianSemigroup hd Q s (W a)‖ ≤ A * (s : ℝ) ^ (-((d : ℝ) / 4))) →
      ∀ F, ‖scaledJointPairing Q R hR0 W F‖ ≤ n * (Cp * A * N F) := by
    intro W A hA hW F
    rw [scaledJointPairing_eq_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : JointObservationIndex d => Cp * A * N F)
      fun a _ => ?_).trans (le_of_eq ?_)
    · exact (Hp Q (W a) A (hW a) R hR0 (schwartzComponent F a)).trans
        (mul_le_mul_of_nonneg_left (derivativeL1Norm_component_le (d + 1) F a)
          (mul_nonneg hCp.le hA))
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hUZ : ∀ F, ‖scaledJointPairing Q R hR0 Z F‖ ≤ K * N F := fun F =>
    (hpair Z C hC.le hZdec F).trans (le_of_eq (by rw [hK]; ring))
  have hUd : ∀ F, ‖scaledJointPairing Q R hR0 Z F - scaledJointPairing Q R hR0 Y F‖ ≤
      K * ε * N F := by
    intro F
    rw [← scaledJointPairing_sub]
    exact (hpair _ (C * ε) (mul_nonneg hC.le hε0) hdiff F).trans (le_of_eq (by rw [hK]; ring))
  have hUY : ∀ F, ‖scaledJointPairing Q R hR0 Y F‖ ≤ 2 * K * N F := by
    intro F
    refine (norm_le_norm_add_norm_sub (scaledJointPairing Q R hR0 Z F) _).trans ?_
    have h1 := hUZ F
    have h2 : K * ε * N F ≤ K * N F :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK0 hε1) (hN0 F)
    linarith [hUd F]
  -- the covariance of the fields is close to that of their approximations
  have hA : ‖(∫ w, scaledJointPairing Q R hR0 Z F w * scaledJointPairing Q R hR0 Z G w
        ∂reducedLaw Q) -
      ∫ w, scaledJointPairing Q R hR0 Y F w * scaledJointPairing Q R hR0 Y G w
        ∂reducedLaw Q‖ ≤ 3 * (K * K) * ε * N F * N G := by
    set U := scaledJointPairing Q R hR0 Z F with hU
    set V := scaledJointPairing Q R hR0 Z G with hV
    set U' := scaledJointPairing Q R hR0 Y F with hU'
    set V' := scaledJointPairing Q R hR0 Y G with hV'
    have hint : ∀ f g : Lp ℂ 2 (reducedLaw Q), Integrable (fun w => f w * g w) (reducedLaw Q) :=
      fun f g => (Lp.memLp f).integrable_mul (Lp.memLp g)
    have hsplit : (∫ w, U w * V w ∂reducedLaw Q) - ∫ w, U' w * V' w ∂reducedLaw Q =
        (∫ w, (U - U') w * V w ∂reducedLaw Q) + ∫ w, U' w * (V - V') w ∂reducedLaw Q := by
      rw [← integral_sub (hint U V) (hint U' V'), ← integral_add (hint _ _) (hint _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub U U', Lp.coeFn_sub V V'] with w h1 h2
      rw [h1, h2, Pi.sub_apply, Pi.sub_apply]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖∫ w, (U - U') w * V w ∂reducedLaw Q‖ ≤ (K * ε * N F) * (K * N G) :=
      (norm_integral_mul_Lp_le _ _).trans (mul_le_mul (hUd F) (hUZ G) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hK0 hε0) (hN0 F)))
    have h2 : ‖∫ w, U' w * (V - V') w ∂reducedLaw Q‖ ≤ (2 * K * N F) * (K * ε * N G) :=
      (norm_integral_mul_Lp_le _ _).trans (mul_le_mul (hUY F) (hUd G) (norm_nonneg _)
        (mul_nonneg (mul_nonneg zero_le_two hK0) (hN0 F)))
    exact (add_le_add h1 h2).trans (le_of_eq (by ring))
  -- the covariance of the approximations is close to the form of the integrals of the kernels
  have hB : ‖(∫ w, scaledJointPairing Q R hR0 Y F w * scaledJointPairing Q R hR0 Y G w
        ∂reducedLaw Q) - matrixForm (fun a b => ∫ z, c a b z) F G‖ ≤
      L * (τ ^ m / R) * N F * N G := by
    rw [hcov d D.ellipticity D.dependenceRange Q Y R hR0 F G, matrixForm_eq_sum]
    simp only [← Finset.sum_sub_distrib]
    have hterm : ∀ a b, ‖((R : ℂ) ^ d * ∫ x : Vec d, ∫ y : Vec d, F x a *
          c a b (R • (y - x)) * G y b) - (∫ z, c a b z) * ∫ x, F x a * G x b‖ ≤
        (d * N G) / R * (C * τ ^ m) * N F := by
      intro a b
      obtain ⟨hci, hc1, hcm⟩ := hker a b
      refine (norm_rescaled_double_integral_sub_le (c := c a b) (F := schwartzComponent F a)
        (G := schwartzComponent G b) hci hc1 (schwartzComponent F a).integrable
        (schwartzComponent G b).continuous (B := N G) (K := d * N G)
        (fun x => norm_component_le G b x) (fun x y => norm_component_sub_le G b x y) hR0).trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left hcm
        (div_nonneg (mul_nonneg (Nat.cast_nonneg d) (hN0 G)) hR0.le))
        (integral_norm_component_le (d + 1) F a) (integral_nonneg fun _ => norm_nonneg _)
        (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg d) (hN0 G)) hR0.le)
          (mul_nonneg hC.le (Real.rpow_nonneg hτ0.le _)))
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun b _ => hterm a b)).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hL, hn]
    ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ w, scaledJointPairing Q R hR0 Y F w *
    scaledJointPairing Q R hR0 Y G w ∂reducedLaw Q) _).trans ?_
  refine (add_le_add hA hB).trans ?_
  have hq : 0 ≤ τ ^ m / R := div_nonneg (Real.rpow_nonneg hτ0.le _) hR0.le
  have hKK : 0 ≤ K * K := mul_nonneg hK0 hK0
  have hfac : 3 * (K * K) * ε + L * (τ ^ m / R) ≤
      (3 * (K * K) + L + 1) * (ε + τ ^ m / R) := by
    nlinarith [mul_nonneg hL0 hε0, mul_nonneg hKK hq]
  calc 3 * (K * K) * ε * N F * N G + L * (τ ^ m / R) * N F * N G
      = (3 * (K * K) * ε + L * (τ ^ m / R)) * N F * N G := by ring
    _ ≤ (3 * (K * K) + L + 1) * (ε + τ ^ m / R) * N F * N G :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (hN0 F)) (hN0 G)

end EinsteinFull
