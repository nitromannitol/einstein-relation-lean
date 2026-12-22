import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.HalfTimeFormula
import EinsteinFull.Dec19.ThreeCircles
import EinsteinFull.Dec19.CorrelationRemainderCircles
import EinsteinFull.Blueprint.G4.Proofs.W2Queue0145_2
import EinsteinFull.Proofs.CovarianceScaling

/-!
# The Gaussian profile of the correlations up to times slightly beyond `|ζ|⁻²`

For large times the rescaled correlations minus their entire Gaussian profiles are small on the
circle of radius `2` and grow at most like a small power of time on the circle of radius
`ε √(log t)`; the bound for entire functions between two circles gives a negative power of time on
the discs of radius `M log(2 + t)^(1/4)`. For bounded times a crude bound suffices.
-/

open MeasureTheory
open scoped NNReal

noncomputable section

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- The joint observation of a smooth environment law has a limiting covariance. -/
private theorem exists_jointCovariance {d : ℕ} (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q)) (hZ : IsJointObservation Q Z) :
    ∃ covariance, IsJointCovariance Q Z covariance := by
  obtain ⟨ε, C, hε, _, h⟩ :=
    EinsteinFull.Proofs.covariance_scaling d hd D (2 * d + 11) (by omega)
  obtain ⟨covariance, _, _, hrate⟩ := h Q hQ
  refine ⟨covariance, Blueprint.w2_jointCovariance_of_rate Q Z covariance
    (2 * d + 11) ε C hε ?_⟩
  intro R hR F G
  rw [jointTestCovariance_eq_integral]
  exact hrate Z hZ R hR F G

/-- The norm of a vector is at most the number of components times a common bound for them. -/
private theorem norm_le_card_mul_bound {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i, ‖x i‖ ≤ B) : ‖x‖ ≤ (Fintype.card ι : ℝ) * B := by
  have hsq : ‖x‖ ^ 2 ≤ ((Fintype.card ι : ℝ) * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : ι, B ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
      _ = (Fintype.card ι : ℝ) * B ^ 2 := by simp
      _ ≤ (Fintype.card ι : ℝ) ^ 2 * B ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast Nat.le_self_pow two_ne_zero (Fintype.card ι)
      _ = ((Fintype.card ι : ℝ) * B) ^ 2 := by ring
  have h0 : 0 ≤ (Fintype.card ι : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB
  nlinarith [norm_nonneg x]

/-- Up to times slightly larger than the inverse square of the force, the correlation kernels are
close to Gaussian profiles. -/
theorem correlationProfile : CorrelationProfileStatement := by
  intro d hd D
  obtain ⟨α, C₁, hα, hC₁, hcirc⟩ := correlationRemainder_circle_bounds d hd D
  obtain ⟨ε, hε, h3c⟩ := entire_bound_between_circles (E := ℂ) C₁ α hC₁ hα
  obtain ⟨Tc, hTc, hcirc⟩ := hcirc ε hε
  choose T₃ _ h3c using h3c
  obtain ⟨c, B, hc, hB, hprof⟩ :=
    Blueprint.cls3_cl_node_p_u3A_integration_u23_uniform_u2D_profile_u2D_bounds d hd D
  obtain ⟨C₀, hC₀, hcrude⟩ := exists_correlation_crude_bound hd D
  -- The time from which the circle bounds are used, and the size of the force before it.
  let T : ℝ → ℝ := fun M => if h : 0 < M then max Tc (T₃ M h) else Tc
  have hTc' : ∀ M, Tc ≤ T M := by
    intro M
    simp only [T]
    split
    · exact le_max_left _ _
    · exact le_rfl
  have hT4 : ∀ M, (4 : ℝ) ≤ T M := fun M => hTc.trans (hTc' M)
  let Zb : ℝ → ℝ := fun M => |M| * Real.log (2 + T M) ^ (1 / 4 : ℝ)
  have hZb : ∀ M, 0 ≤ Zb M := fun M =>
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg
      (Real.log_nonneg (by linarith [hT4 M])) _)
  let q : ℝ := 1 + (d : ℝ) / 2 + α / 4
  have hq : 0 ≤ q := by positivity
  let K : ℝ → ℝ := fun M => (C₀ * (1 + Zb M) + B * (1 + Zb M) ^ 2) * T M ^ q
  have hK : ∀ M, 0 ≤ K M := by
    intro M
    have := hZb M
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ T M by linarith [hT4 M]) q
    have := hC₀.le
    have := hB.le
    positivity
  let CM : ℝ → ℝ := fun M => ((d : ℝ) + 1) * (1 + K M) + C₀ + B
  have hCM : ∀ M, 0 < CM M := by
    intro M
    have := hK M
    simp only [CM]
    positivity
  refine ⟨α / 4, B, CM, by positivity, hB, hCM, fun Q hQ => ?_⟩
  -- The coefficients of the profiles come from the limiting covariance.
  obtain ⟨Z, hZ⟩ := exists_isJointObservation hQ
  obtain ⟨cov, hcov⟩ := exists_jointCovariance hd D Q hQ Z hZ
  set A := homogenizedCoefficient Q with hA
  set first : Fin d := firstDir hd with hfirst
  set p₀ : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) / Real.sqrt A.det with hp₀
  set γ : ℝ := A first first / 2 with hγ
  let u : Fin d → ℝ := fun i => p₀ / 4 * ∑ j, ∑ k,
    (A⁻¹) j k * cov (.inl (j, first)) (.inl (k, i))
  let v : Fin d → ℝ := fun i => p₀ / 4 * cov (.inl (first, first)) (.inl (first, i))
  let w : ℝ := p₀ / 2 * cov (.inl (first, first)) (.inr ())
  have hp := hprof Q hQ Z cov hZ hcov
  have hγc : c ≤ γ := hp.1
  have hγB : γ ≤ B := hp.2.1
  have hγ0 : 0 ≤ γ := hc.le.trans hγc
  have hsum : ∀ κ : Option (Fin d), |κ.elim 0 u| + |κ.elim w v| ≤ B := by
    rintro (_ | i)
    · exact (hp.2.2 none).1
    · exact (hp.2.2 (some i)).1
  have hHv : ∀ (i : Fin d) (z : ℂ),
      velocityGaussianProfile hd Q cov i z = complexGaussianProfile (u i) (v i) γ z :=
    fun i => (hp.2.2 (some i)).2
  have hHc : ∀ z : ℂ, clockGaussianProfile hd Q cov z = complexGaussianProfile 0 w γ z :=
    (hp.2.2 none).2
  refine ⟨u, v, w, fun i => ?_, ?_, fun β a μ hobs P hP M hM t ht ζ hζ => ?_⟩
  · have h := hsum (some i)
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h,
      (le_add_of_nonneg_left (abs_nonneg _)).trans h⟩
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hsum none)
  have hM0 : 0 < M := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  set s : ℝ≥0 := t.toNNReal with hs
  have hsr : (s : ℝ) = t := Real.coe_toNNReal _ ht0.le
  set z : ℂ := ζ * (Real.sqrt t : ℂ) with hz
  have hzn : ‖z‖ = ‖ζ‖ * Real.sqrt t := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hst.le]
  have hzζ : z / (Real.sqrt (s : ℝ) : ℂ) = ζ := by
    rw [hsr, hz, mul_div_cancel_right₀]
    exact_mod_cast hst.ne'
  set E : ℝ := Real.exp (CM M * ‖ζ‖ ^ 2 * t) with hE
  have hE1 : 1 ≤ E := by
    rw [hE]
    have := (hCM M).le
    exact Real.one_le_exp (by positivity)
  have htq : 0 ≤ t ^ (-q) := Real.rpow_nonneg ht0.le _
  have hexpq : -1 - (d : ℝ) / 2 - α / 4 = -q := by simp only [q]; ring
  have hcomp : ∀ κ : Option (Fin d),
      ‖correlationKernel hd Q P β a μ κ t ζ -
          ((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) *
            complexGaussianProfile (κ.elim 0 u) (κ.elim w v) γ z‖ ≤
        (1 + K M) * E * t ^ (-q) := by
    intro κ
    by_cases hlarge : T M ≤ t
    · -- Large times: the two circle bounds and the bound between the circles.
      have hTs : Tc ≤ (s : ℝ) := by rw [hsr]; exact (hTc' M).trans hlarge
      have hT3s : T₃ M hM0 ≤ (s : ℝ) := by
        rw [hsr]
        refine le_trans ?_ hlarge
        simp only [T]
        split
        · exact le_max_right _ _
        · contradiction
      have hzs : ‖z‖ ≤ M * Real.log (2 + (s : ℝ)) ^ (1 / 4 : ℝ) := by
        rw [hzn, hsr]; exact hζ
      have hcb := hcirc Q hQ β a μ Z cov hobs.drift hobs.coefficient hobs.clock hZ hcov P hP s hTs
      -- A small remainder gives the bound.
      have hfin : ∀ (X H : ℂ),
          ‖(((s : ℝ) ^ (1 + (d : ℝ) / 2) : ℝ) : ℂ) * X - H‖ ≤ (s : ℝ) ^ (-(α / 4)) →
          ‖X - ((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) * H‖ ≤ (1 + K M) * E * t ^ (-q) := by
        intro X H hXH
        rw [hsr] at hXH
        have h1 : t ^ (-1 - (d : ℝ) / 2) * t ^ (1 + (d : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add ht0,
            show -1 - (d : ℝ) / 2 + (1 + (d : ℝ) / 2) = 0 by ring, Real.rpow_zero]
        have h2 : t ^ (-1 - (d : ℝ) / 2) * t ^ (-(α / 4)) = t ^ (-q) := by
          rw [← Real.rpow_add ht0]
          congr 1
        have h1' : ((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) *
            ((t ^ (1 + (d : ℝ) / 2) : ℝ) : ℂ) = 1 := by exact_mod_cast h1
        have h3 : X - ((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) * H =
            ((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) *
              (((t ^ (1 + (d : ℝ) / 2) : ℝ) : ℂ) * X - H) := by
          rw [mul_sub, ← mul_assoc, h1', one_mul]
        have hpos : 0 ≤ t ^ (-1 - (d : ℝ) / 2) := Real.rpow_nonneg ht0.le _
        rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
        refine (mul_le_mul_of_nonneg_left hXH hpos).trans ?_
        rw [h2]
        exact le_mul_of_one_le_left htq
          (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (hK M)) hE1)
      rcases κ with _ | j
      · obtain ⟨_, hdiff, hsmall, hbig⟩ := hcb
        have h := h3c M hM0 (s : ℝ) hT3s _ hdiff hsmall hbig z hzs
        unfold clockRemainder at h
        rw [hzζ, hHc] at h
        exact hfin _ _ h
      · obtain ⟨hdiff, hsmall, hbig⟩ := hcb.1 j
        have h := h3c M hM0 (s : ℝ) hT3s _ hdiff hsmall hbig z hzs
        unfold velocityRemainder at h
        rw [hzζ, hHv] at h
        exact hfin _ _ h
    · -- Bounded times: the crude bound.
      have htT : t ≤ T M := (not_le.1 hlarge).le
      have hζz : ‖ζ‖ ≤ ‖z‖ := by
        rw [hzn]
        exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_sqrt.2 ht)
      have hzZ : ‖z‖ ≤ Zb M := by
        rw [hzn]
        refine hζ.trans (mul_le_mul (le_abs_self _) ?_
          (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (abs_nonneg _))
        exact Real.rpow_le_rpow (Real.log_nonneg (by linarith))
          (Real.log_le_log (by linarith) (by linarith)) (by norm_num)
      have hζZ : ‖ζ‖ ≤ Zb M := hζz.trans hzZ
      have hC₀CM : C₀ ≤ CM M := by
        have := hK M
        have : 0 ≤ ((d : ℝ) + 1) * (1 + K M) := by positivity
        simp only [CM]
        linarith [hB.le]
      have hBCM : B ≤ CM M := by
        have := hK M
        have : 0 ≤ ((d : ℝ) + 1) * (1 + K M) := by positivity
        simp only [CM]
        linarith [hC₀.le]
      have hexp : ∀ x : ℝ, x ≤ CM M → Real.exp (x * ‖ζ‖ ^ 2 * t) ≤ E := by
        intro x hx
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hx (sq_nonneg _)) ht0.le)
      have hker : ‖correlationKernel hd Q P β a μ κ t ζ‖ ≤ C₀ * (1 + Zb M) * E := by
        have h := hcrude Q hQ β a μ hobs.drift hobs.coefficient hobs.clock ζ (P ζ) (hP ζ) s
        rw [hsr] at h
        have h1 : C₀ * (1 + ‖ζ‖) ≤ C₀ * (1 + Zb M) :=
          mul_le_mul_of_nonneg_left (by linarith) hC₀.le
        rcases κ with _ | j
        · refine h.2.trans (mul_le_mul ?_ (hexp _ hC₀CM) (Real.exp_pos _).le
            (mul_nonneg hC₀.le (by linarith [hZb M])))
          exact mul_le_mul_of_nonneg_left (by linarith) hC₀.le
        · exact (h.1 j).trans (mul_le_mul h1 (hexp _ hC₀CM) (Real.exp_pos _).le
            (mul_nonneg hC₀.le (by linarith [hZb M])))
      have hH : ‖complexGaussianProfile (κ.elim 0 u) (κ.elim w v) γ z‖ ≤
          B * (1 + Zb M) ^ 2 * E := by
        refine (norm_complexGaussianProfile_le hγ0 (hsum κ) z).trans ?_
        have h1 : Real.exp (γ * ‖z‖ ^ 2) ≤ E := by
          rw [hzn, mul_pow, Real.sq_sqrt ht0.le, ← mul_assoc]
          exact hexp _ (hγB.trans hBCM)
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hB.le) h1 (Real.exp_pos _).le
          (mul_nonneg hB.le (sq_nonneg _))
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hdecay : t ^ (-1 - (d : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ht
          (by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _; linarith)
      have hpos : 0 ≤ t ^ (-1 - (d : ℝ) / 2) := Real.rpow_nonneg ht0.le _
      have hone : 1 ≤ T M ^ q * t ^ (-q) := by
        rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos ht0 _)]
        exact Real.rpow_le_rpow ht0.le htT hq
      set N : ℝ := C₀ * (1 + Zb M) + B * (1 + Zb M) ^ 2 with hN
      have hN0 : 0 ≤ N := by
        have := hZb M
        have := hC₀.le
        have := hB.le
        positivity
      have hsumN : ‖correlationKernel hd Q P β a μ κ t ζ -
          ((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) *
            complexGaussianProfile (κ.elim 0 u) (κ.elim w v) γ z‖ ≤ N * E := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, hN, add_mul]
        exact add_le_add hker
          ((mul_le_of_le_one_left (norm_nonneg _) hdecay).trans hH)
      have hKN : K M = N * T M ^ q := rfl
      have hE0 : 0 ≤ E := zero_le_one.trans hE1
      calc _ ≤ N * E := hsumN
        _ ≤ N * E * (T M ^ q * t ^ (-q)) :=
          le_mul_of_one_le_right (mul_nonneg hN0 hE0) hone
        _ = K M * E * t ^ (-q) := by rw [hKN]; ring
        _ ≤ (1 + K M) * E * t ^ (-q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hE0) htq
  -- Assemble the components.
  have hbound0 : 0 ≤ (1 + K M) * E * t ^ (-q) := by
    have := hK M
    have := zero_le_one.trans hE1
    positivity
  have hvec := norm_le_card_mul_bound
    (correlationVector hd Q P β a μ t ζ -
      ((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) • profileVector u v w γ z) hbound0 (fun κ => hcomp κ)
  refine hvec.trans ?_
  rw [hexpq, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  rw [show ((d : ℝ) + 1) * ((1 + K M) * E * t ^ (-q)) =
    ((d : ℝ) + 1) * (1 + K M) * E * t ^ (-q) by ring]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hE1)) htq
  simp only [CM]
  linarith [hC₀.le, hB.le]

end EinsteinFull.Dec19
