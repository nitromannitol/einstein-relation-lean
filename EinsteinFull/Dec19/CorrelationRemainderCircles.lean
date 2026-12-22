import EinsteinFull.Frozen.CorrelationProfile
import EinsteinFull.Frozen.ForcedScalarDecay
import EinsteinFull.Closures.RootClosuresS3
import EinsteinFull.Blueprint.G3.Proofs.W2Queue0430
import EinsteinFull.Calculus.ComplexEndpointAnalyticSupport
import EinsteinFull.Calculus.ComplexTransposeSupport
import EinsteinFull.Calculus.KernelDerivativeSupport

/-!
# Two circle bounds for the correlation remainder

For the rescaled correlations minus their entire Gaussian profiles, this module proves a small bound
on the circle of radius `2` and a slowly growing bound on the circle of radius `ε √(log t)`. These
are the hypotheses of the bound for entire functions between two circles.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace EinsteinFull

open EinsteinRelation

/-- The rescaled velocity correlation minus its Gaussian profile. -/
def velocityRemainder {d : ℕ} {Λ₀ r₀ : ℝ} (hd : 2 ≤ d) (Q : EnvironmentLaw d Λ₀ r₀)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (covariance : Matrix (JointObservationIndex d) (JointObservationIndex d) ℝ)
    (P : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (t : ℝ≥0) (j : Fin d) (z : ℂ) : ℂ :=
  (((t : ℝ) ^ (1 + (d : ℝ) / 2) : ℝ) : ℂ) *
      velocityCorrelation Q ⟨0, by omega⟩ j (z / (Real.sqrt (t : ℝ) : ℂ))
        (P (z / (Real.sqrt (t : ℝ) : ℂ))) β a t -
    velocityGaussianProfile hd Q covariance j z

/-- The rescaled clock correlation minus its Gaussian profile. -/
def clockRemainder {d : ℕ} {Λ₀ r₀ : ℝ} (hd : 2 ≤ d) (Q : EnvironmentLaw d Λ₀ r₀)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (μ : Lp ℂ 2 (reducedLaw Q))
    (covariance : Matrix (JointObservationIndex d) (JointObservationIndex d) ℝ)
    (P : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (t : ℝ≥0) (z : ℂ) : ℂ :=
  (((t : ℝ) ^ (1 + (d : ℝ) / 2) : ℝ) : ℂ) *
      clockCorrelation Q ⟨0, by omega⟩ (z / (Real.sqrt (t : ℝ) : ℂ))
        (P (z / (Real.sqrt (t : ℝ) : ℂ))) β μ t -
    clockGaussianProfile hd Q covariance z

/-- The norm of a complex Gaussian profile on a disc. -/
theorem norm_complexGaussianProfile_le {u₀ u₂ γ B : ℝ} (hγ : 0 ≤ γ) (hB : |u₀| + |u₂| ≤ B)
    (z : ℂ) :
    ‖complexGaussianProfile u₀ u₂ γ z‖ ≤ B * (1 + ‖z‖) ^ 2 * Real.exp (γ * ‖z‖ ^ 2) := by
  unfold complexGaussianProfile
  rw [norm_mul]
  have hz := norm_nonneg z
  have h₀ := abs_nonneg u₀
  have h₂ := abs_nonneg u₂
  have hB0 : 0 ≤ B := le_trans (add_nonneg h₀ h₂) hB
  have hpoly : ‖(u₀ : ℂ) + (u₂ : ℂ) * z ^ 2‖ ≤ B * (1 + ‖z‖) ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by nlinarith
    have h2 : ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := by nlinarith
    calc |u₀| + |u₂| * ‖z‖ ^ 2 ≤ |u₀| * (1 + ‖z‖) ^ 2 + |u₂| * (1 + ‖z‖) ^ 2 :=
          add_le_add (le_mul_of_one_le_right h₀ h1) (mul_le_mul_of_nonneg_left h2 h₂)
      _ = (|u₀| + |u₂|) * (1 + ‖z‖) ^ 2 := by ring
      _ ≤ B * (1 + ‖z‖) ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg _)
  have hexp : ‖Complex.exp (-(γ : ℂ) * z ^ 2)‖ ≤ Real.exp (γ * ‖z‖ ^ 2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hγ]
  exact mul_le_mul hpoly hexp (norm_nonneg _) (by positivity)

/-- The profiles have the common form `(u₀ + u₂ z²) exp (-γ z²)` with uniform bounds. -/
theorem exists_gaussianProfile_form (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (_hQ : HasSmoothBounds D Q)
      (Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q))
      (covariance : Matrix (JointObservationIndex d) (JointObservationIndex d) ℝ),
      IsJointObservation Q Z → IsJointCovariance Q Z covariance →
      ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ B ∧
        (∀ j : Fin d, ∃ u₀ u₂ : ℝ, |u₀| + |u₂| ≤ B ∧
          velocityGaussianProfile hd Q covariance j = complexGaussianProfile u₀ u₂ γ) ∧
        (∃ u₀ u₂ : ℝ, |u₀| + |u₂| ≤ B ∧
          clockGaussianProfile hd Q covariance = complexGaussianProfile u₀ u₂ γ) := by
  obtain ⟨c, B, hc, hB, h⟩ :=
    Blueprint.cls3_cl_node_p_u3A_integration_u23_uniform_u2D_profile_u2D_bounds d hd D
  refine ⟨B, hB, fun Q hQ Z covariance hZ hcov => ?_⟩
  obtain ⟨hcγ, hγB, hκ⟩ := h Q hQ Z covariance hZ hcov
  refine ⟨_, hc.le.trans hcγ, hγB, fun j => ?_, ?_⟩
  · exact ⟨_, _, (hκ (some j)).1, funext (hκ (some j)).2⟩
  · exact ⟨_, _, (hκ none).1, funext (hκ none).2⟩

/-- Both remainders are entire in the rescaled force. -/
theorem differentiable_correlationRemainder (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q))
    (Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q))
    (covariance : Matrix (JointObservationIndex d) (JointObservationIndex d) ℝ)
    (hZ : IsJointObservation Q Z) (hcov : IsJointCovariance Q Z covariance)
    (P : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (hP : ∀ ζ : ℂ, IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ (P ζ)) (t : ℝ≥0) :
    (∀ j, Differentiable ℂ (velocityRemainder hd Q β a covariance P t j)) ∧
      Differentiable ℂ (clockRemainder hd Q β μ covariance P t) := by
  obtain ⟨B, _, h⟩ := exists_gaussianProfile_form d hd D
  obtain ⟨γ, _, _, hv, hc⟩ := h Q hQ Z covariance hZ hcov
  have hdiv : Differentiable ℂ (fun z : ℂ => z / (Real.sqrt (t : ℝ) : ℂ)) :=
    differentiable_id.div_const _
  constructor
  · intro j
    obtain ⟨u₀, u₂, _, hu⟩ := hv j
    have h1 : Differentiable ℂ (fun w => velocityCorrelation Q ⟨0, by omega⟩ j w (P w) β a t) :=
      fun w => (analyticAt_velocityCorrelation hP j β a t w).differentiableAt
    unfold velocityRemainder
    rw [hu]
    exact ((h1.comp hdiv).const_mul _).sub (differentiable_complexGaussianProfile _ _ _)
  · obtain ⟨u₀, u₂, _, hu⟩ := hc
    have h1 : Differentiable ℂ (fun w => clockCorrelation Q ⟨0, by omega⟩ w (P w) β μ t) :=
      fun w => (analyticAt_clockCorrelation hP β μ t w).differentiableAt
    unfold clockRemainder
    rw [hu]
    exact ((h1.comp hdiv).const_mul _).sub (differentiable_complexGaussianProfile _ _ _)

/-- On the discs of radius `2` both remainders are of order `t ^ (-α)`. -/
theorem correlationRemainder_le_of_norm_le_two (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q))
      (Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q))
      (covariance : Matrix (JointObservationIndex d) (JointObservationIndex d) ℝ),
      IsReducedDriftObservation Q hQ β → IsReducedCoefficientObservation Q a →
      IsReducedClockObservation Q μ → IsJointObservation Q Z →
      IsJointCovariance Q Z covariance →
      ∀ P : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      (∀ ζ : ℂ, IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ (P ζ)) →
      ∀ t : ℝ≥0, 4 ≤ (t : ℝ) → ∀ z : ℂ, ‖z‖ ≤ 2 →
        (∀ j, ‖velocityRemainder hd Q β a covariance P t j z‖ ≤ C * (t : ℝ) ^ (-α)) ∧
        ‖clockRemainder hd Q β μ covariance P t z‖ ≤ C * (t : ℝ) ^ (-α) := by
  obtain ⟨α, C, hα, hC, h, _⟩ := Frozen.correlation_profile d hd D
  refine ⟨α, C * Real.exp (C * 9), hα, mul_pos hC (Real.exp_pos _), ?_⟩
  intro Q hQ β a μ Z covariance hβ ha hμ hZ hcov P hP t ht z hz
  have ht0 : (0 : ℝ) < t := by linarith
  have hs : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.2 ht0
  set ζ : ℂ := z / (Real.sqrt (t : ℝ) : ℂ) with hζ
  have hζs : ‖ζ‖ * Real.sqrt t = ‖z‖ := by
    rw [hζ, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_mul_cancel₀ _ hs.ne']
  have hzs : ζ * (Real.sqrt (t : ℝ) : ℂ) = z := by
    rw [hζ, div_mul_cancel₀]
    exact_mod_cast hs.ne'
  have key := fun j => ((h Q hQ β a μ Z covariance hβ ha hμ hZ hcov).2.2 t ht ζ
    (by rw [hζs]; exact hz) (P ζ) (hP ζ) j)
  -- Multiply the old estimate by `t ^ (1 + d / 2)`.
  have hscale : ∀ (K H : ℂ),
      ‖K - (((t : ℝ) ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) * H‖ ≤
        C * (t : ℝ) ^ (-1 - (d : ℝ) / 2 - α) * Real.exp (C * (1 + ‖ζ‖ * Real.sqrt t) ^ 2) →
      ‖(((t : ℝ) ^ (1 + (d : ℝ) / 2) : ℝ) : ℂ) * K - H‖ ≤
        C * Real.exp (C * 9) * (t : ℝ) ^ (-α) := by
    intro K H hKH
    have h1 : (t : ℝ) ^ (1 + (d : ℝ) / 2) * (t : ℝ) ^ (-1 - (d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add ht0]
      ring_nf
      exact Real.rpow_zero _
    have h2 : (t : ℝ) ^ (1 + (d : ℝ) / 2) * (t : ℝ) ^ (-1 - (d : ℝ) / 2 - α)
        = (t : ℝ) ^ (-α) := by
      rw [← Real.rpow_add ht0]
      ring_nf
    have hpos : (0 : ℝ) < (t : ℝ) ^ (1 + (d : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
    have h1' : (((t : ℝ) ^ (1 + (d : ℝ) / 2) : ℝ) : ℂ) *
        (((t : ℝ) ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) = 1 := by
      exact_mod_cast h1
    have h3 : (((t : ℝ) ^ (1 + (d : ℝ) / 2) : ℝ) : ℂ) * K - H =
        (((t : ℝ) ^ (1 + (d : ℝ) / 2) : ℝ) : ℂ) *
          (K - (((t : ℝ) ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) * H) := by
      rw [mul_sub, ← mul_assoc, h1', one_mul]
    have hexp : Real.exp (C * (1 + ‖ζ‖ * Real.sqrt t) ^ 2) ≤ Real.exp (C * 9) := by
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [hζs]
      nlinarith [norm_nonneg z]
    rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    calc (t : ℝ) ^ (1 + (d : ℝ) / 2) * ‖K - (((t : ℝ) ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) * H‖
        ≤ (t : ℝ) ^ (1 + (d : ℝ) / 2) *
            (C * (t : ℝ) ^ (-1 - (d : ℝ) / 2 - α) * Real.exp (C * 9)) :=
          mul_le_mul_of_nonneg_left (hKH.trans (mul_le_mul_of_nonneg_left hexp
            (mul_nonneg hC.le (Real.rpow_nonneg ht0.le _)))) hpos.le
      _ = C * Real.exp (C * 9) *
            ((t : ℝ) ^ (1 + (d : ℝ) / 2) * (t : ℝ) ^ (-1 - (d : ℝ) / 2 - α)) := by ring
      _ = C * Real.exp (C * 9) * (t : ℝ) ^ (-α) := by rw [h2]
  constructor
  · intro j
    have hk := key j
    rw [hzs] at hk
    exact hscale _ _ ((le_add_of_nonneg_right (norm_nonneg _)).trans hk)
  · have hk := key ⟨0, by omega⟩
    rw [hzs] at hk
    exact hscale _ _ ((le_add_of_nonneg_left (norm_nonneg _)).trans hk)

/-- On the circle of radius `ε √(log t)` the rescaled correlations grow at most like a small power
of `t`. -/
theorem rescaled_correlation_le_on_large_circle (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 4 ≤ T ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)),
      IsReducedDriftObservation Q hQ β → IsReducedCoefficientObservation Q a →
      IsReducedClockObservation Q μ →
      ∀ P : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      (∀ ζ : ℂ, IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ (P ζ)) →
      ∀ t : ℝ≥0, T ≤ (t : ℝ) → ∀ z : ℂ, ‖z‖ = ε * √(Real.log t) →
        (∀ j, ‖(((t : ℝ) ^ (1 + (d : ℝ) / 2) : ℝ) : ℂ) *
            velocityCorrelation Q ⟨0, by omega⟩ j (z / (Real.sqrt (t : ℝ) : ℂ))
              (P (z / (Real.sqrt (t : ℝ) : ℂ))) β a t‖ ≤
            C * (1 + ‖z‖) ^ 2 * (t : ℝ) ^ (C * ε ^ 2)) ∧
        ‖(((t : ℝ) ^ (1 + (d : ℝ) / 2) : ℝ) : ℂ) *
            clockCorrelation Q ⟨0, by omega⟩ (z / (Real.sqrt (t : ℝ) : ℂ))
              (P (z / (Real.sqrt (t : ℝ) : ℂ))) β μ t‖ ≤
          C * (1 + ‖z‖) ^ 2 * (t : ℝ) ^ (C * ε ^ 2) := by
  obtain ⟨a₀, η₀, _, _, hη, h⟩ := Frozen.forced_scalar_decay d hd D
  obtain ⟨C, Dp, t₀, _, hC, hDp, ht₀, _, h⟩ := h 2 le_rfl
  set hh : ℝ := 1 / 2 + (d : ℝ) / 4 with hhh
  set K : ℝ := C * (2 : ℝ) ^ hh with hK
  have hKpos : 0 < K := mul_pos hC (Real.rpow_pos_of_pos two_pos _)
  refine ⟨max (K ^ 2) Dp, lt_max_of_lt_right hDp, fun ε hε => ?_⟩
  -- The radius is eventually small compared with `√t` and with `t ^ η₀`.
  have hlog : ∀ᶠ t : ℝ in atTop, ε * √(Real.log t) ≤ √t := by
    have := (isLittleO_log_rpow_atTop one_pos).bound (inv_pos.2 (pow_pos hε 2))
    filter_upwards [this, eventually_ge_atTop 1] with t ht h1
    rw [Real.rpow_one, Real.norm_of_nonneg (Real.log_nonneg h1),
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t)] at ht
    have h2 : ε ^ 2 * Real.log t ≤ t := by
      rwa [inv_mul_eq_div, le_div_iff₀' (pow_pos hε 2)] at ht
    calc ε * √(Real.log t) = √(ε ^ 2 * Real.log t) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε.le]
      _ ≤ √t := Real.sqrt_le_sqrt h2
  have hpow : ∀ᶠ t : ℝ in atTop, ε * √(Real.log t) ≤ (t / 2) ^ η₀ := by
    have hc : (0 : ℝ) < (ε ^ 2)⁻¹ * ((2 : ℝ) ^ (2 * η₀))⁻¹ :=
      mul_pos (inv_pos.2 (pow_pos hε 2)) (inv_pos.2 (Real.rpow_pos_of_pos two_pos _))
    have := (isLittleO_log_rpow_atTop (show 0 < 2 * η₀ by positivity)).bound hc
    filter_upwards [this, eventually_ge_atTop 1] with t ht h1
    have h0 : (0 : ℝ) ≤ t := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg h1),
      Real.norm_of_nonneg (Real.rpow_nonneg h0 _)] at ht
    have h2 : ε ^ 2 * Real.log t ≤ (t / 2) ^ (2 * η₀) := by
      rw [Real.div_rpow h0 two_pos.le]
      calc ε ^ 2 * Real.log t
          ≤ ε ^ 2 * ((ε ^ 2)⁻¹ * ((2 : ℝ) ^ (2 * η₀))⁻¹ * t ^ (2 * η₀)) :=
            mul_le_mul_of_nonneg_left ht (sq_nonneg _)
        _ = t ^ (2 * η₀) / 2 ^ (2 * η₀) := by
            have : ε ^ 2 ≠ 0 := (pow_pos hε 2).ne'
            field_simp
    calc ε * √(Real.log t) = √(ε ^ 2 * Real.log t) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε.le]
      _ ≤ √((t / 2) ^ (2 * η₀)) := Real.sqrt_le_sqrt h2
      _ = (t / 2) ^ η₀ := by
          rw [mul_comm 2 η₀, Real.rpow_mul (by positivity : (0 : ℝ) ≤ t / 2), Real.rpow_two,
            Real.sqrt_sq (Real.rpow_nonneg (by positivity) _)]
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlog.and (hpow.and
    ((eventually_ge_atTop (4 : ℝ)).and (eventually_ge_atTop (2 * t₀)))))
  refine ⟨max T 4, le_max_right _ _, ?_⟩
  intro Q hQ β a μ hβ ha hμ P hP t ht z hz
  obtain ⟨hR1, hR2, h4, h2t₀⟩ := hT t ((le_max_left _ _).trans ht)
  have ht0 : (0 : ℝ) < t := by linarith
  have hs : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.2 ht0
  set R : ℝ := ε * √(Real.log t) with hR
  have hR0 : 0 ≤ R := mul_nonneg hε.le (Real.sqrt_nonneg _)
  set ζ : ℂ := z / (Real.sqrt (t : ℝ) : ℂ) with hζ
  have hζn : ‖ζ‖ = R / √t := by
    rw [hζ, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, hz]
  set Pdag : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q) :=
    fun s => complexL2Transpose (reducedLaw Q) (P ζ s) with hPdagdef
  have hPdag : IsComplexTransposeSemigroup Q (P ζ) Pdag :=
    fun s f g => integral_complexL2Transpose (reducedLaw Q) (P ζ s) f g
  set τ : ℝ≥0 := t / 2 with hτ
  have hτr : (τ : ℝ) = (t : ℝ) / 2 := by simp [hτ]
  have h2τ : 2 * τ = t := by
    rw [hτ, mul_div_cancel₀]
    exact two_ne_zero
  have hτ0 : (0 : ℝ) < τ := by rw [hτr]; linarith
  have hζ1 : ‖ζ‖ ≤ 1 := by
    rw [hζn, div_le_one hs]
    exact hR1
  have hζτ : ‖ζ‖ * Real.sqrt (τ : ℝ) ≤ (τ : ℝ) ^ η₀ := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (show (τ : ℝ) ≤ t by rw [hτr]; linarith)) (norm_nonneg _)) ?_
    rw [hζn, div_mul_cancel₀ _ hs.ne', hτr]
    exact hR2
  have hdec := ((h Q hQ β a μ hβ ha hμ ζ (P ζ) Pdag (hP ζ) hPdag).2 τ
    (by rw [hτr]; linarith) hζ1 hζτ)
  -- The common bound for the `L²` norms of the endpoints at half time.
  set M : ℝ := K * (1 + R) * (t : ℝ) ^ (-hh) * (t : ℝ) ^ (Dp * ε ^ 2 / 2) with hM
  have hM0 : 0 ≤ M := by
    have := hKpos.le
    have := Real.rpow_nonneg ht0.le (-hh)
    have := Real.rpow_nonneg ht0.le (Dp * ε ^ 2 / 2)
    positivity
  have hUM : ∀ U ∈ endpointCollection Q ⟨0, by omega⟩ ζ (P ζ) Pdag β a μ τ, ‖U‖ ≤ M := by
    intro U hU
    have hb := ((hdec U hU).1).2
    rw [show ENNReal.ofReal 2 = 2 by norm_num, ← Lp.norm_def] at hb
    refine hb.trans ?_
    have hexp : Real.exp (Dp * ‖ζ‖ ^ 2 * (τ : ℝ)) = (t : ℝ) ^ (Dp * ε ^ 2 / 2) := by
      have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
      rw [Real.rpow_def_of_pos ht0, hζn, hτr, div_pow, Real.sq_sqrt ht0.le, hR, mul_pow,
        Real.sq_sqrt hlog0]
      congr 1
      have : (t : ℝ) ≠ 0 := ht0.ne'
      field_simp
    have htime : (τ : ℝ) ^ (-hh) = (2 : ℝ) ^ hh * (t : ℝ) ^ (-hh) := by
      rw [hτr, Real.div_rpow ht0.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul,
        mul_comm]
    have hforce : ‖ζ‖ * (τ : ℝ) ^ (-(d : ℝ) / 4) ≤ (2 : ℝ) ^ hh * (R * (t : ℝ) ^ (-hh)) := by
      have h1 : (τ : ℝ) ^ (-(d : ℝ) / 4) = (2 : ℝ) ^ ((d : ℝ) / 4) * (t : ℝ) ^ (-(d : ℝ) / 4) := by
        rw [hτr, Real.div_rpow ht0.le two_pos.le, neg_div, Real.rpow_neg two_pos.le,
          div_inv_eq_mul, mul_comm]
      have h2 : ‖ζ‖ * (t : ℝ) ^ (-(d : ℝ) / 4) = R * (t : ℝ) ^ (-hh) := by
        rw [hζn, Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg ht0.le, mul_assoc,
          ← Real.rpow_add ht0]
        congr 2
        rw [hhh]
        ring
      have h3 : (2 : ℝ) ^ ((d : ℝ) / 4) ≤ (2 : ℝ) ^ hh :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [hhh]; linarith)
      calc ‖ζ‖ * (τ : ℝ) ^ (-(d : ℝ) / 4)
          = (2 : ℝ) ^ ((d : ℝ) / 4) * (‖ζ‖ * (t : ℝ) ^ (-(d : ℝ) / 4)) := by rw [h1]; ring
        _ ≤ (2 : ℝ) ^ hh * (‖ζ‖ * (t : ℝ) ^ (-(d : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right h3
              (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht0.le _))
        _ = _ := by rw [h2]
    rw [hexp, htime, hM, hK]
    calc C * (t : ℝ) ^ (Dp * ε ^ 2 / 2) *
          ((2 : ℝ) ^ hh * (t : ℝ) ^ (-hh) + ‖ζ‖ * (τ : ℝ) ^ (-(d : ℝ) / 4))
        ≤ C * (t : ℝ) ^ (Dp * ε ^ 2 / 2) *
          ((2 : ℝ) ^ hh * (t : ℝ) ^ (-hh) + (2 : ℝ) ^ hh * (R * (t : ℝ) ^ (-hh))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hforce)
            (mul_nonneg hC.le (Real.rpow_nonneg ht0.le _))
      _ = _ := by ring
  -- Cauchy–Schwarz for the split correlations.
  have hsplit := Blueprint.w2Pairing_correlations a μ hβ ⟨0, by omega⟩ ζ (hP ζ) hPdag τ
  rw [h2τ] at hsplit
  have htr : ‖transposeEndpoint Q ⟨0, by omega⟩ Pdag β τ‖ ≤ M :=
    hUM _ (Or.inl (Or.inl rfl))
  have hprod : ∀ V : Lp ℂ 2 (reducedLaw Q), ‖V‖ ≤ M →
      ‖(((t : ℝ) ^ (1 + (d : ℝ) / 2) : ℝ) : ℂ) *
        ∫ ω, transposeEndpoint Q ⟨0, by omega⟩ Pdag β τ ω * V ω ∂reducedLaw Q‖ ≤
      max (K ^ 2) Dp * (1 + ‖z‖) ^ 2 * (t : ℝ) ^ (max (K ^ 2) Dp * ε ^ 2) := by
    intro V hV
    have hpos : (0 : ℝ) < (t : ℝ) ^ (1 + (d : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, hz]
    have hcs := (Blueprint.w2Pairing_cauchy_schwarz Q
      (transposeEndpoint Q ⟨0, by omega⟩ Pdag β τ) V).trans
      (mul_le_mul htr hV (norm_nonneg _) hM0)
    refine (mul_le_mul_of_nonneg_left hcs hpos.le).trans ?_
    have hcancel : (t : ℝ) ^ (1 + (d : ℝ) / 2) * ((t : ℝ) ^ (-hh) * (t : ℝ) ^ (-hh)) = 1 := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0,
        show 1 + (d : ℝ) / 2 + (-hh + -hh) = 0 by rw [hhh]; ring, Real.rpow_zero]
    have hsq : (t : ℝ) ^ (Dp * ε ^ 2 / 2) * (t : ℝ) ^ (Dp * ε ^ 2 / 2) =
        (t : ℝ) ^ (Dp * ε ^ 2) := by
      rw [← Real.rpow_add ht0, add_halves]
    have heq : (t : ℝ) ^ (1 + (d : ℝ) / 2) * (M * M) =
        K ^ 2 * (1 + R) ^ 2 * (t : ℝ) ^ (Dp * ε ^ 2) := by
      calc (t : ℝ) ^ (1 + (d : ℝ) / 2) * (M * M)
          = K ^ 2 * (1 + R) ^ 2 *
              ((t : ℝ) ^ (1 + (d : ℝ) / 2) * ((t : ℝ) ^ (-hh) * (t : ℝ) ^ (-hh))) *
              ((t : ℝ) ^ (Dp * ε ^ 2 / 2) * (t : ℝ) ^ (Dp * ε ^ 2 / 2)) := by
            rw [hM]; ring
        _ = _ := by rw [hcancel, hsq, mul_one]
    rw [heq]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    · exact Real.rpow_le_rpow_of_exponent_le (by linarith)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    · exact Real.rpow_nonneg ht0.le _
    · exact mul_nonneg (le_trans (sq_nonneg _) (le_max_left _ _)) (sq_nonneg _)
  constructor
  · intro j
    rw [hsplit.2.1 j]
    exact hprod _ (hUM _ (Or.inl (Or.inr ⟨j, rfl⟩)))
  · rw [hsplit.2.2]
    exact hprod _ (hUM _ (Or.inr rfl))

/-- The hypotheses of the bound between two circles, for the correlation remainders: there are
`α` and `C`, depending only on the structural data, such that for every `ε > 0` and all large times
both remainders are entire, at most `C t ^ (-α)` on the circle of radius `2`, and at most
`C (1 + ε √(log t))² t ^ (C ε²)` on the circle of radius `ε √(log t)`. -/
theorem correlationRemainder_circle_bounds (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 4 ≤ T ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q))
      (Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q))
      (covariance : Matrix (JointObservationIndex d) (JointObservationIndex d) ℝ),
      IsReducedDriftObservation Q hQ β → IsReducedCoefficientObservation Q a →
      IsReducedClockObservation Q μ → IsJointObservation Q Z →
      IsJointCovariance Q Z covariance →
      ∀ P : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      (∀ ζ : ℂ, IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ (P ζ)) →
      ∀ t : ℝ≥0, T ≤ (t : ℝ) →
        (∀ j, Differentiable ℂ (velocityRemainder hd Q β a covariance P t j) ∧
          (∀ z : ℂ, ‖z‖ = 2 →
            ‖velocityRemainder hd Q β a covariance P t j z‖ ≤ C * (t : ℝ) ^ (-α)) ∧
          (∀ z : ℂ, ‖z‖ = ε * √(Real.log t) →
            ‖velocityRemainder hd Q β a covariance P t j z‖ ≤
              C * (1 + ε * √(Real.log t)) ^ 2 * (t : ℝ) ^ (C * ε ^ 2))) ∧
        (Differentiable ℂ (clockRemainder hd Q β μ covariance P t) ∧
          (∀ z : ℂ, ‖z‖ = 2 →
            ‖clockRemainder hd Q β μ covariance P t z‖ ≤ C * (t : ℝ) ^ (-α)) ∧
          (∀ z : ℂ, ‖z‖ = ε * √(Real.log t) →
            ‖clockRemainder hd Q β μ covariance P t z‖ ≤
              C * (1 + ε * √(Real.log t)) ^ 2 * (t : ℝ) ^ (C * ε ^ 2))) := by
  obtain ⟨α, C₁, hα, hC₁, h₁⟩ := correlationRemainder_le_of_norm_le_two d hd D
  obtain ⟨C₂, hC₂, h₂⟩ := rescaled_correlation_le_on_large_circle d hd D
  obtain ⟨B, hB, h₃⟩ := exists_gaussianProfile_form d hd D
  set C : ℝ := max C₁ (max (C₂ + B) (max C₂ B)) with hCdef
  have hC1 : C₁ ≤ C := le_max_left _ _
  have hCsum : C₂ + B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : C₂ ≤ C := by linarith
  have hCB : B ≤ C := by linarith
  have hC0 : 0 < C := lt_of_lt_of_le hC₁ hC1
  refine ⟨α, C, hα, hC0, fun ε hε => ?_⟩
  obtain ⟨T, hT, h₂⟩ := h₂ ε hε
  refine ⟨T, hT, ?_⟩
  intro Q hQ β a μ Z covariance hβ ha hμ hZ hcov P hP t ht
  have ht4 : (4 : ℝ) ≤ t := hT.trans ht
  have ht0 : (0 : ℝ) < t := by linarith
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hdiff := differentiable_correlationRemainder d hd D Q hQ β a μ Z covariance hZ hcov P hP t
  have hsmall := h₁ Q hQ β a μ Z covariance hβ ha hμ hZ hcov P hP t ht4
  have hsmallC : C₁ * (t : ℝ) ^ (-α) ≤ C * (t : ℝ) ^ (-α) :=
    mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg ht0.le _)
  obtain ⟨γ, hγ0, hγB, hv, hc⟩ := h₃ Q hQ Z covariance hZ hcov
  -- The bound for a remainder on the large circle from the bounds for its two terms.
  have hlarge : ∀ (X : ℂ) (u₀ u₂ : ℝ), |u₀| + |u₂| ≤ B → ∀ z : ℂ,
      ‖z‖ = ε * √(Real.log t) →
      ‖X‖ ≤ C₂ * (1 + ‖z‖) ^ 2 * (t : ℝ) ^ (C₂ * ε ^ 2) →
      ‖X - complexGaussianProfile u₀ u₂ γ z‖ ≤
        C * (1 + ε * √(Real.log t)) ^ 2 * (t : ℝ) ^ (C * ε ^ 2) := by
    intro X u₀ u₂ hu z hz hX
    have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hH := norm_complexGaussianProfile_le hγ0 hu z
    have hexp : Real.exp (γ * ‖z‖ ^ 2) ≤ (t : ℝ) ^ (C * ε ^ 2) := by
      rw [Real.rpow_def_of_pos ht0, hz, mul_pow, Real.sq_sqrt hlog0]
      apply Real.exp_le_exp.2
      have : γ * (ε ^ 2 * Real.log t) ≤ C * (ε ^ 2 * Real.log t) :=
        mul_le_mul_of_nonneg_right (hγB.trans hCB) (mul_nonneg (sq_nonneg _) hlog0)
      linarith
    have hX' : ‖X‖ ≤ C₂ * (1 + ‖z‖) ^ 2 * (t : ℝ) ^ (C * ε ^ 2) :=
      hX.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht1 (mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)))
        (mul_nonneg hC₂.le (sq_nonneg _)))
    have hH' : ‖complexGaussianProfile u₀ u₂ γ z‖ ≤
        B * (1 + ‖z‖) ^ 2 * (t : ℝ) ^ (C * ε ^ 2) :=
      hH.trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg hB.le (sq_nonneg _)))
    refine (norm_sub_le _ _).trans ((add_le_add hX' hH').trans ?_)
    rw [← hz, show C₂ * (1 + ‖z‖) ^ 2 * (t : ℝ) ^ (C * ε ^ 2) +
      B * (1 + ‖z‖) ^ 2 * (t : ℝ) ^ (C * ε ^ 2) =
      (C₂ + B) * (1 + ‖z‖) ^ 2 * (t : ℝ) ^ (C * ε ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCsum (sq_nonneg _))
      (Real.rpow_nonneg ht0.le _)
  constructor
  · intro j
    refine ⟨hdiff.1 j, fun z hz => ((hsmall z hz.le).1 j).trans hsmallC, fun z hz => ?_⟩
    obtain ⟨u₀, u₂, hu, hH⟩ := hv j
    unfold velocityRemainder
    rw [hH]
    exact hlarge _ u₀ u₂ hu z hz ((h₂ Q hQ β a μ hβ ha hμ P hP t ht z hz).1 j)
  · refine ⟨hdiff.2, fun z hz => (hsmall z hz.le).2.trans hsmallC, fun z hz => ?_⟩
    obtain ⟨u₀, u₂, hu, hH⟩ := hc
    unfold clockRemainder
    rw [hH]
    exact hlarge _ u₀ u₂ hu z hz (h₂ Q hQ β a μ hβ ha hμ P hP t ht z hz).2

end EinsteinFull
