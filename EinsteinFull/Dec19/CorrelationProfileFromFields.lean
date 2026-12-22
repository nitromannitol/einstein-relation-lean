import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.HalfTimeFormula

/-!
# The Gaussian profile of the correlations, from the bounds for the evolved fields

The correlation at time `t` is the pairing of two fields at time `t / 2`. Each field is close to its
approximation, the approximation is the pairing of a test function with the rescaled field of the
coefficients, and the covariance of the rescaled field converges. This gives the profile for times
that are large compared with a power of the constant `M` of the force window. For the remaining
times a crude bound for the correlations suffices.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- Change of a bilinear pairing in `L²` when both factors change. -/
private lemma norm_pairing_sub_le {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (f f' g g' : Lp ℂ 2 (reducedLaw Q)) :
    ‖(∫ ω, f ω * g ω ∂reducedLaw Q) - ∫ ω, f' ω * g' ω ∂reducedLaw Q‖ ≤
      ‖f‖ * ‖g - g'‖ + ‖f - f'‖ * ‖g'‖ := by
  have hi : ∀ a b : Lp ℂ 2 (reducedLaw Q), Integrable (fun ω => a ω * b ω) (reducedLaw Q) :=
    fun a b => (Lp.memLp a).integrable_mul (Lp.memLp b)
  have h1 : (∫ ω, f ω * (g - g') ω ∂reducedLaw Q) =
      (∫ ω, f ω * g ω ∂reducedLaw Q) - ∫ ω, f ω * g' ω ∂reducedLaw Q := by
    rw [← integral_sub (hi f g) (hi f g')]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub g g'] with ω hω
    rw [hω, Pi.sub_apply, mul_sub]
  have h2 : (∫ ω, (f - f') ω * g' ω ∂reducedLaw Q) =
      (∫ ω, f ω * g' ω ∂reducedLaw Q) - ∫ ω, f' ω * g' ω ∂reducedLaw Q := by
    rw [← integral_sub (hi f g') (hi f' g')]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f f'] with ω hω
    rw [hω, Pi.sub_apply, sub_mul]
  have h3 : (∫ ω, f ω * g ω ∂reducedLaw Q) - ∫ ω, f' ω * g' ω ∂reducedLaw Q =
      (∫ ω, f ω * (g - g') ω ∂reducedLaw Q) + ∫ ω, (f - f') ω * g' ω ∂reducedLaw Q := by
    rw [h1, h2]; ring
  rw [h3]
  exact (norm_add_le _ _).trans (add_le_add
    (Blueprint.w2Pairing_cauchy_schwarz Q f (g - g'))
    (Blueprint.w2Pairing_cauchy_schwarz Q (f - f') g'))

/-- A force in the window has absolute value at most two once the time is at least `M ^ 4`. -/
private lemma norm_le_two_of_window {M t : ℝ} {ζ : ℂ} (hM : 0 ≤ M) (ht : 1 ≤ t)
    (hMt : M ^ 4 ≤ t) (h : ‖ζ‖ * Real.sqrt t ≤ M * Real.log (2 + t) ^ (1 / 4 : ℝ)) :
    ‖ζ‖ ≤ 2 := by
  have ht0 : 0 < t := by linarith
  have hlog0 : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2 + t) ≤ 2 * t :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hq : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one 2)
  have h1 : Real.log (2 + t) ^ (1 / 4 : ℝ) ≤ 2 * t ^ (1 / 4 : ℝ) := by
    refine (Real.rpow_le_rpow hlog0 hlog (by norm_num)).trans ?_
    rw [Real.mul_rpow zero_le_two ht0.le]
    exact mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg ht0.le _)
  have h2 : M ≤ t ^ (1 / 4 : ℝ) := by
    have he : (M ^ 4) ^ (1 / 4 : ℝ) = M := by
      rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast hM (by norm_num)
    calc M = (M ^ 4) ^ (1 / 4 : ℝ) := he.symm
      _ ≤ t ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hMt (by norm_num)
  have h3 : t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) = Real.sqrt t := by
    rw [← Real.rpow_add ht0, Real.sqrt_eq_rpow]; norm_num
  have h4 : ‖ζ‖ * Real.sqrt t ≤ 2 * Real.sqrt t := by
    calc ‖ζ‖ * Real.sqrt t ≤ M * Real.log (2 + t) ^ (1 / 4 : ℝ) := h
      _ ≤ t ^ (1 / 4 : ℝ) * (2 * t ^ (1 / 4 : ℝ)) :=
        mul_le_mul h2 h1 (Real.rpow_nonneg hlog0 _) (Real.rpow_nonneg ht0.le _)
      _ = 2 * Real.sqrt t := by rw [← h3]; ring
  exact le_of_mul_le_mul_right h4 (Real.sqrt_pos.mpr ht0)

/-- A bound for the complex Gaussian profile with bounded coefficients. -/
private lemma norm_profile_le {u v γ U G : ℝ} (hu : |u| ≤ U) (hv : |v| ≤ U) (hγ : |γ| ≤ G)
    (z : ℂ) : ‖complexGaussianProfile u v γ z‖ ≤ U * Real.exp ((G + 1) * ‖z‖ ^ 2) := by
  have hU : 0 ≤ U := (abs_nonneg u).trans hu
  have h1 : ‖(u : ℂ) + (v : ℂ) * z ^ 2‖ ≤ U * Real.exp (‖z‖ ^ 2) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    calc |u| + |v| * ‖z‖ ^ 2 ≤ U + U * ‖z‖ ^ 2 :=
          add_le_add hu (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
      _ = U * (‖z‖ ^ 2 + 1) := by ring
      _ ≤ U * Real.exp (‖z‖ ^ 2) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hU
  have h2 : ‖Complex.exp (-(γ : ℂ) * z ^ 2)‖ ≤ Real.exp (G * ‖z‖ ^ 2) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hγ (sq_nonneg _)
  unfold complexGaussianProfile
  rw [norm_mul]
  calc ‖(u : ℂ) + (v : ℂ) * z ^ 2‖ * ‖Complex.exp (-(γ : ℂ) * z ^ 2)‖
      ≤ (U * Real.exp (‖z‖ ^ 2)) * Real.exp (G * ‖z‖ ^ 2) :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hU (Real.exp_pos _).le)
    _ = U * Real.exp ((G + 1) * ‖z‖ ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma norm_le_card_mul {ι : Type*} [Fintype ι] [Nonempty ι] (x : EuclideanSpace ℂ ι)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, ‖x i‖ ≤ B) : ‖x‖ ≤ (Fintype.card ι : ℝ) * B := by
  have hc : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith) hB, ?_⟩
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : ι, B ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ = (Fintype.card ι : ℝ) * B ^ 2 := by simp
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ = ((Fintype.card ι : ℝ) * B) ^ 2 := by ring

private lemma derivativeL1Norm_nonneg' {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (F : Vec d → E) : 0 ≤ derivativeL1Norm N F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

/-- The Gaussian profile of the correlation kernels. The hypotheses are the bounds for the evolved
fields and for the averaged fluxes, the comparison statement, the limit of the covariance at large
scales and the three computations for the leading fields. -/
theorem correlationProfile_of_fields
    (hdecay : SmoothedFieldDecayStatement) (hflux : SmoothedFluxDecayStatement)
    (hcompare : FieldComparisonStatement) (hcov : CovarianceScalingStatement)
    (hbound : LeadingTestFunctionBoundStatement) (hrescale : LeadingFieldRescalingStatement)
    (hform : LeadingProfileFormStatement) : CorrelationProfileStatement := by
  intro d hd D
  obtain ⟨δ, C₃, hδ, hδhalf, hC₃, hflux'⟩ := hflux d hd D
  obtain ⟨C₄, hC₄, hcomp⟩ := hcompare d hd D δ C₃ hδ hδhalf hC₃
  obtain ⟨δ₂, C₅, hδ₂, hC₅, hcov'⟩ := hcov d hd D
  obtain ⟨C₆, hC₆, hbd⟩ := hbound d hd D
  obtain ⟨C₇, hC₇, hdec⟩ := hdecay d hd D 2 le_rfl
  obtain ⟨c₀, C₀, hc₀, hC₀, hA⟩ := exists_homogenizedCoefficient_bounds D
  obtain ⟨C₈, hC₈, hcrude⟩ := exists_correlation_crude_bound hd D
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  -- the rate
  set κ : ℝ := min (δ / d) (δ₂ / 2) with hκdef
  have hκ : 0 < κ := lt_min (div_pos hδ hd0) (by linarith)
  have hκ1 : κ ≤ δ / d := min_le_left _ _
  have hκ2 : κ ≤ δ₂ / 2 := min_le_right _ _
  -- the bound of the coefficients of the profiles
  set kmax : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) / Real.sqrt c₀ with hkmaxdef
  have hkmax : 0 < kmax :=
    div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr hc₀)
  set C : ℝ := kmax * C₅ * ((d : ℝ) ^ 2 * C₀ + 1) with hCdef
  have hC : 0 < C := mul_pos (mul_pos hkmax hC₅) (by positivity)
  -- the constants for large times
  set p : ℝ := 1 / 2 + (d : ℝ) / 4 with hpdef
  have hp : 0 < p := by positivity
  set KU : ℝ := C₇ * 2 ^ p with hKUdef
  have hKU : 0 < KU := mul_pos hC₇ (Real.rpow_pos_of_pos two_pos _)
  set K₁ : ℝ := KU * C₄ + C₄ * (KU + C₄) + C₅ * C₆ ^ 2 with hK₁def
  have hK₁ : 0 < K₁ := by positivity
  -- the exponential rate
  set E : ℝ := 2 * (C₇ + C₄) + 2 * C₆ + C₈ + (C₀ / 2 + 1) with hEdef
  have hE : 0 < E := by positivity
  set T : ℝ → ℝ := fun M => max 4 (M ^ 4) with hTdef
  set Zb : ℝ → ℝ := fun M => |M| * Real.log (2 + T M) ^ (1 / 4 : ℝ) with hZbdef
  set Ks : ℝ → ℝ := fun M =>
    (C₈ * (1 + Zb M) + C) * T M ^ (1 + (d : ℝ) / 2 + κ) with hKsdef
  have hT4 : ∀ M, (4 : ℝ) ≤ T M := fun M => le_max_left _ _
  have hZb : ∀ M, 0 ≤ Zb M := fun M =>
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg
      (Real.log_nonneg (by linarith [hT4 M])) _)
  have hKs : ∀ M, 0 < Ks M := fun M => by
    have h1 : 0 < C₈ * (1 + Zb M) + C := by
      have := mul_nonneg hC₈.le (show 0 ≤ 1 + Zb M by linarith [hZb M])
      linarith
    exact mul_pos h1 (Real.rpow_pos_of_pos (by linarith [hT4 M]) _)
  set CM : ℝ → ℝ := fun M => ((d : ℝ) + 1) * (K₁ + Ks M) + E with hCMdef
  have hCM : ∀ M, 0 < CM M := fun M => by
    have := mul_pos (show (0 : ℝ) < (d : ℝ) + 1 by positivity) (add_pos hK₁ (hKs M))
    exact add_pos this hE
  refine ⟨κ, C, CM, hκ, hC, hCM, fun Q hQ => ?_⟩
  obtain ⟨covariance, _, hcovop, hcovlim⟩ := hcov' Q hQ
  obtain ⟨hAent, hAinv, hAdet, _⟩ := hA Q
  set A := homogenizedCoefficient Q with hAdef
  set k : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) / Real.sqrt A.det with hkdef
  have hk0 : 0 ≤ k :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)
  have hkle : k ≤ kmax :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _) (Real.sqrt_pos.mpr hc₀)
      (Real.sqrt_le_sqrt hAdet)
  have hcoventry : ∀ a b : JointObservationIndex d, |covariance a b| ≤ C₅ := by
    intro a b
    have h := hcovop (EuclideanSpace.single b 1)
    rw [PiLp.norm_single, norm_one, mul_one] at h
    refine le_trans ?_ h
    have h' := PiLp.norm_apply_le
      (WithLp.toLp 2 (covariance.mulVec (WithLp.ofLp (EuclideanSpace.single b (1 : ℝ))))) a
    have he : covariance.mulVec (WithLp.ofLp (EuclideanSpace.single b (1 : ℝ))) a =
        covariance a b := by
      rw [PiLp.ofLp_single, Matrix.mulVec_single_one]
      rfl
    rw [PiLp.toLp_apply, he, Real.norm_eq_abs] at h'
    exact h'
  set e : Fin d := firstDir hd with hedef
  set S : Fin d → ℝ := fun i => ∑ j : Fin d, ∑ l : Fin d,
    A⁻¹ j l * covariance (.inl (j, e)) (.inl (l, i)) with hSdef
  have hS : ∀ i, |S i| ≤ (d : ℝ) ^ 2 * C₀ * C₅ := by
    intro i
    calc |S i| ≤ ∑ j : Fin d, ∑ l : Fin d,
          |A⁻¹ j l * covariance (.inl (j, e)) (.inl (l, i))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _j : Fin d, ∑ _l : Fin d, C₀ * C₅ := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hAinv j l) (hcoventry _ _) (abs_nonneg _) hC₀.le
      _ = (d : ℝ) ^ 2 * C₀ * C₅ := by
        simp [Finset.sum_const, Finset.card_univ]; ring
  set u : Fin d → ℝ := fun i => 1 / 4 * k * S i with hudef
  set v : Fin d → ℝ := fun i => 1 / 4 * k * covariance (.inl (e, e)) (.inl (e, i)) with hvdef
  set w : ℝ := 1 / 2 * k * covariance (.inl (e, e)) (.inr ()) with hwdef
  have hprod : ∀ (c x y : ℝ), 0 ≤ c → c ≤ 1 → |x| ≤ y → |c * k * x| ≤ kmax * y := by
    intro c x y hc hc1 hx
    rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hk0]
    have h1 : c * k ≤ kmax := by
      calc c * k ≤ 1 * k := mul_le_mul_of_nonneg_right hc1 hk0
        _ = k := one_mul _
        _ ≤ kmax := hkle
    exact mul_le_mul h1 hx (abs_nonneg _) hkmax.le
  have hC5 : kmax * C₅ ≤ C := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * C₀ + 1 := by
      have : 0 ≤ (d : ℝ) ^ 2 * C₀ := by positivity
      linarith
    exact le_mul_of_one_le_right (mul_pos hkmax hC₅).le h1
  have hu : ∀ i, |u i| ≤ C := by
    intro i
    refine (hprod (1 / 4) (S i) _ (by norm_num) (by norm_num) (hS i)).trans ?_
    have h1 : kmax * ((d : ℝ) ^ 2 * C₀ * C₅) = kmax * C₅ * ((d : ℝ) ^ 2 * C₀) := by ring
    rw [h1, hCdef]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_pos hkmax hC₅).le
  have hv : ∀ i, |v i| ≤ C := fun i =>
    (hprod (1 / 4) _ _ (by norm_num) (by norm_num) (hcoventry _ _)).trans hC5
  have hw : |w| ≤ C :=
    (hprod (1 / 2) _ _ (by norm_num) (by norm_num) (hcoventry _ _)).trans hC5
  refine ⟨u, v, w, fun i => ⟨hu i, hv i⟩, hw, ?_⟩
  intro β a μ hobs P hP M hM t ht ζ hwin
  have ht0 : 0 < t := by linarith
  have hτ : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0.le
  set τ : ℝ≥0 := t.toNNReal with hτdef
  set x : ℝ := ‖ζ‖ ^ 2 * t with hxdef
  have hx0 : 0 ≤ x := mul_nonneg (sq_nonneg _) ht0.le
  set z : ℂ := ζ * (Real.sqrt t : ℂ) with hzdef
  have hz : ‖z‖ ^ 2 = x := by
    rw [hzdef, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le]
  set γ : ℝ := A e e / 2 with hγdef
  -- it is enough to bound every component
  suffices hcomp' : ∀ q : Option (Fin d),
      ‖correlationKernel hd Q P β a μ q t ζ -
          ((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) *
            complexGaussianProfile (q.elim 0 u) (q.elim w v) γ z‖ ≤
        (K₁ + Ks M) * Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - κ) by
    have hB : 0 ≤ (K₁ + Ks M) * Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - κ) :=
      mul_nonneg (mul_nonneg (add_pos hK₁ (hKs M)).le (Real.exp_pos _).le)
        (Real.rpow_nonneg ht0.le _)
    refine (norm_le_card_mul _ hB fun q => ?_).trans ?_
    · exact hcomp' q
    have hcard : (Fintype.card (Option (Fin d)) : ℝ) = (d : ℝ) + 1 := by simp
    have h1 : ((d : ℝ) + 1) * (K₁ + Ks M) ≤ CM M := le_add_of_nonneg_right hE.le
    have h2 : E * x ≤ CM M * ‖ζ‖ ^ 2 * t := by
      rw [mul_assoc, ← hxdef]
      refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ?_) hx0
      exact mul_nonneg (by positivity) (add_pos hK₁ (hKs M)).le
    rw [hcard]
    calc ((d : ℝ) + 1) * ((K₁ + Ks M) * Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - κ))
        = (((d : ℝ) + 1) * (K₁ + Ks M)) * Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - κ) := by
          ring
      _ ≤ CM M * Real.exp (CM M * ‖ζ‖ ^ 2 * t) * t ^ (-1 - (d : ℝ) / 2 - κ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (hCM M).le)
            (Real.rpow_nonneg ht0.le _)
  intro q
  rcases le_or_gt (T M) t with hlarge | hsmall
  · -- large times
    have ht4 : 4 ≤ t := (hT4 M).trans hlarge
    have hζ : ‖ζ‖ ≤ 2 :=
      norm_le_two_of_window (by linarith) ht ((le_max_right _ _).trans hlarge) hwin
    choose Pdag hPdag using fun ζ' : ℂ => exists_complexTransposeSemigroup Q (P ζ')
    have hpair : IsEvolutionPair hd Q P Pdag := ⟨hP, hPdag⟩
    obtain ⟨Z, hZ⟩ := exists_isJointObservation hQ
    have hfl := hflux' Q hQ β a μ hobs P Pdag hpair
    set ν : EndpointIndex d := q.elim (.inr false) Sum.inl with hνdef
    set U : EndpointIndex d → Lp ℂ 2 (reducedLaw Q) := fun ν' =>
      indexedEndpoint hd Q ν' ζ (P ζ) (Pdag ζ) β a μ (τ / 2) with hUdef
    have hhalf : 0 < t / 2 := by linarith
    set Md : EndpointIndex d → Lp ℂ 2 (reducedLaw Q) := fun ν' =>
      modelEndpoint hd Q Z ν' (t / 2) hhalf ζ with hMddef
    -- the fields, their approximations and the errors
    have hU : ∀ ν', ‖U ν'‖ ≤ KU * Real.exp (C₇ * x) * t ^ (-p) := by
      intro ν'
      have h := hdec Q hQ β a μ hobs P Pdag hpair ν' ζ hζ (τ / 2) 0
      have h0 : gaussianSemigroup hd Q 0
          (indexedEndpoint hd Q ν' ζ (P ζ) (Pdag ζ) β a μ (τ / 2)) = U ν' := by
        unfold gaussianSemigroup
        exact dite_eq_right (by simp)
      have hτ2 : (((τ / 2 : ℝ≥0)) : ℝ) = t / 2 := by
        rw [NNReal.coe_div, hτ]; norm_num
      rw [h0, hτ2] at h
      simp only [NNReal.coe_zero, Real.sqrt_zero, mul_zero, add_zero, mul_one] at h
      have hb0 : 0 ≤ C₇ * Real.exp (C₇ * ‖ζ‖ ^ 2 * (t / 2)) *
          (1 + t / 2) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) :=
        mul_nonneg (mul_nonneg hC₇.le (Real.exp_pos _).le) (Real.rpow_nonneg (by linarith) _)
      have h1 : ‖U ν'‖ ≤ C₇ * Real.exp (C₇ * ‖ζ‖ ^ 2 * (t / 2)) *
          (1 + t / 2) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) := by
        rw [Lp.norm_def]
        refine ENNReal.toReal_le_of_le_ofReal hb0 ?_
        have h2 : ENNReal.ofReal 2 = 2 := by norm_num
        exact le_of_eq_of_le (by rw [h2]) h
      refine h1.trans ?_
      have he : Real.exp (C₇ * ‖ζ‖ ^ 2 * (t / 2)) ≤ Real.exp (C₇ * x) := by
        apply Real.exp_le_exp.2
        rw [hxdef, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₇.le (sq_nonneg _))
      have hpw : (1 + t / 2) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) ≤ 2 ^ p * t ^ (-p) := by
        have hexp : (-(1 / 2 : ℝ) - (d : ℝ) / 4) = -p := by rw [hpdef]; ring
        rw [hexp]
        refine (Real.rpow_le_rpow_of_nonpos hhalf (by linarith) (by linarith)).trans_eq ?_
        rw [Real.div_rpow ht0.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul]
        ring
      calc C₇ * Real.exp (C₇ * ‖ζ‖ ^ 2 * (t / 2)) * (1 + t / 2) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)
          ≤ C₇ * Real.exp (C₇ * x) * (2 ^ p * t ^ (-p)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left he hC₇.le) hpw
              (Real.rpow_nonneg (by linarith) _) (mul_nonneg hC₇.le (Real.exp_pos _).le)
        _ = KU * Real.exp (C₇ * x) * t ^ (-p) := by rw [hKUdef]; ring
    have herr : ∀ ν', ‖U ν' - Md ν'‖ ≤ C₄ * Real.exp (C₄ * x) * t ^ (-p - δ / d) := by
      intro ν'
      have hτ4 : 4 ≤ (τ : ℝ) := by rw [hτ]; exact ht4
      have h := hcomp Q hQ β a μ hobs P Pdag hpair hfl Z hZ ν' ζ hζ τ hτ4
      have hexp : (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) = -p - δ / d := by
        rw [hpdef]; ring
      have hM' : modelEndpoint hd Q Z ν' ((τ : ℝ) / 2) (by linarith) ζ = Md ν' := by
        simp only [hMddef, hτ]
      rw [hM', hexp, hτ] at h
      rw [show C₄ * x = C₄ * ‖ζ‖ ^ 2 * t by rw [hxdef]; ring]
      exact h
    have herr' : ∀ ν', ‖U ν' - Md ν'‖ ≤ C₄ * Real.exp (C₄ * x) * t ^ (-p) := fun ν' =>
      (herr ν').trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht (by linarith [div_pos hδ hd0]))
        (mul_nonneg hC₄.le (Real.exp_pos _).le))
    have hMd : ‖Md ν‖ ≤ (KU + C₄) * Real.exp ((C₇ + C₄) * x) * t ^ (-p) := by
      have h1 : ‖Md ν‖ ≤ ‖U ν‖ + ‖U ν - Md ν‖ := by
        have := norm_sub_le (U ν) (U ν - Md ν)
        rwa [sub_sub_cancel] at this
      have e1 : Real.exp (C₇ * x) ≤ Real.exp ((C₇ + C₄) * x) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hx0)
      have e2 : Real.exp (C₄ * x) ≤ Real.exp ((C₇ + C₄) * x) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hx0)
      have htp : 0 ≤ t ^ (-p) := Real.rpow_nonneg ht0.le _
      calc ‖Md ν‖ ≤ ‖U ν‖ + ‖U ν - Md ν‖ := h1
        _ ≤ KU * Real.exp (C₇ * x) * t ^ (-p) + C₄ * Real.exp (C₄ * x) * t ^ (-p) :=
            add_le_add (hU ν) (herr' ν)
        _ ≤ KU * Real.exp ((C₇ + C₄) * x) * t ^ (-p) +
              C₄ * Real.exp ((C₇ + C₄) * x) * t ^ (-p) :=
            add_le_add
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hKU.le) htp)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hC₄.le) htp)
        _ = (KU + C₄) * Real.exp ((C₇ + C₄) * x) * t ^ (-p) := by ring
    -- the correlation is the pairing of the two fields at half time
    have hcorr : correlationKernel hd Q P β a μ q t ζ =
        ∫ ω, U (.inr true) ω * U ν ω ∂reducedLaw Q := by
      have h := correlation_half_time hd hobs.drift a μ ζ (hP ζ) (hPdag ζ) τ
      cases q with
      | none => exact h.2.1
      | some i => exact h.1 i
    -- the leading term
    obtain ⟨F, hF, hFn⟩ := hbd Q hQ (.inr true) z
    obtain ⟨G, hG, hGn⟩ := hbd Q hQ ν z
    have hR2 : 2 ≤ Real.sqrt t := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_le_sqrt ht4
    have hR0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    set SF : Lp ℂ 2 (reducedLaw Q) := scaledJointPairing Q (Real.sqrt t) hR0 Z F with hSFdef
    set SG : Lp ℂ 2 (reducedLaw Q) := scaledJointPairing Q (Real.sqrt t) hR0 Z G with hSGdef
    set c : ℝ := Real.sqrt t ^ (-1 - (d : ℝ) / 2) with hcdef
    have hMF : Md (.inr true) = (c : ℂ) • SF :=
      hrescale d hd D Q hQ Z hZ (.inr true) ζ t ht0 F hF
    have hMG : Md ν = (c : ℂ) • SG :=
      hrescale d hd D Q hQ Z hZ ν ζ t ht0 G hG
    have hcc : c * c = t ^ (-1 - (d : ℝ) / 2) := by
      rw [hcdef, ← Real.rpow_add hR0, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
      congr 1; ring
    have hMM : (∫ ω, Md (.inr true) ω * Md ν ω ∂reducedLaw Q) =
        ((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) * ∫ ω, SF ω * SG ω ∂reducedLaw Q := by
      rw [hMF, hMG, ← hcc, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (c : ℂ) SF, Lp.coeFn_smul (c : ℂ) SG] with ω h1 h2
      rw [h1, h2]
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    -- the limit of the covariance
    have hlim : ‖(∫ ω, SF ω * SG ω ∂reducedLaw Q) - leadingProfile hd Q covariance ν z‖ ≤
        C₅ * C₆ ^ 2 * Real.exp (2 * C₆ * x) * t ^ (-(δ₂ / 2)) := by
      have h := hcovlim Z hZ (Real.sqrt t) hR2 F G
      have hΦ : (∫ y : Vec d, ∑ m : JointObservationIndex d, ∑ n : JointObservationIndex d,
          F y m * (covariance m n : ℂ) * G y n) = leadingProfile hd Q covariance ν z := by
        unfold leadingProfile
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [hF y, hG y]
      rw [hΦ] at h
      refine h.trans ?_
      have hRpow : Real.sqrt t ^ (-δ₂) = t ^ (-(δ₂ / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; congr 1; ring
      rw [hRpow]
      rw [hz] at hFn hGn
      have hFG : derivativeL1Norm (d + 1) F * derivativeL1Norm (d + 1) G ≤
          (C₆ * Real.exp (C₆ * x)) * (C₆ * Real.exp (C₆ * x)) :=
        mul_le_mul hFn hGn (derivativeL1Norm_nonneg' _ _)
          (mul_nonneg hC₆.le (Real.exp_pos _).le)
      have hexp : Real.exp (2 * C₆ * x) = Real.exp (C₆ * x) * Real.exp (C₆ * x) := by
        rw [← Real.exp_add]; congr 1; ring
      calc C₅ * t ^ (-(δ₂ / 2)) * derivativeL1Norm (d + 1) F * derivativeL1Norm (d + 1) G
          = C₅ * t ^ (-(δ₂ / 2)) *
              (derivativeL1Norm (d + 1) F * derivativeL1Norm (d + 1) G) := by ring
        _ ≤ C₅ * t ^ (-(δ₂ / 2)) * ((C₆ * Real.exp (C₆ * x)) * (C₆ * Real.exp (C₆ * x))) :=
            mul_le_mul_of_nonneg_left hFG (mul_nonneg hC₅.le (Real.rpow_nonneg ht0.le _))
        _ = C₅ * C₆ ^ 2 * Real.exp (2 * C₆ * x) * t ^ (-(δ₂ / 2)) := by rw [hexp]; ring
    -- the explicit form of the profile
    have hprofile : leadingProfile hd Q covariance ν z =
        complexGaussianProfile (q.elim 0 u) (q.elim w v) γ z := by
      have hK : homogenizedGaussianKernel Q (firstDir hd) 1 one_pos 0 0 = (k : ℂ) := by
        rw [homogenizedGaussianKernel_one_apply_zero, hkdef, hAdef]
        simp
      have h := hform d hd D Q hQ covariance z
      have hexp : Complex.exp (-(A e e : ℂ) * z ^ 2 / 2) =
          Complex.exp (-(γ : ℂ) * z ^ 2) := by
        rw [hγdef]; push_cast; congr 1; ring
      cases q with
      | none =>
        have h2 := h.2
        rw [hK, ← hAdef, ← hedef, hexp] at h2
        refine h2.trans ?_
        simp only [complexGaussianProfile, Option.elim_none, hwdef]
        push_cast
        ring
      | some i =>
        have h1 := h.1 i
        rw [hK, ← hAdef, ← hedef, hexp] at h1
        refine h1.trans ?_
        simp only [complexGaussianProfile, Option.elim_some, hudef, hvdef, hSdef]
        push_cast
        ring
    -- assembly
    have hpp : t ^ (-p) * t ^ (-p - δ / d) = t ^ (-1 - (d : ℝ) / 2 - δ / d) := by
      rw [← Real.rpow_add ht0]; congr 1; rw [hpdef]; ring
    have hrate1 : t ^ (-1 - (d : ℝ) / 2 - δ / d) ≤ t ^ (-1 - (d : ℝ) / 2 - κ) :=
      Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    have hrate2 : t ^ (-1 - (d : ℝ) / 2) * t ^ (-(δ₂ / 2)) ≤ t ^ (-1 - (d : ℝ) / 2 - κ) := by
      rw [← Real.rpow_add ht0]
      exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    have hfirst : ‖(∫ ω, U (.inr true) ω * U ν ω ∂reducedLaw Q) -
          ∫ ω, Md (.inr true) ω * Md ν ω ∂reducedLaw Q‖ ≤
        (KU * C₄ + C₄ * (KU + C₄)) * Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - κ) := by
      refine (norm_pairing_sub_le Q _ _ _ _).trans ?_
      have htp : 0 ≤ t ^ (-p) := Real.rpow_nonneg ht0.le _
      have htq : 0 ≤ t ^ (-p - δ / d) := Real.rpow_nonneg ht0.le _
      have a1 : ‖U (.inr true)‖ * ‖U ν - Md ν‖ ≤
          (KU * Real.exp (C₇ * x) * t ^ (-p)) *
            (C₄ * Real.exp (C₄ * x) * t ^ (-p - δ / d)) :=
        mul_le_mul (hU _) (herr _) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hKU.le (Real.exp_pos _).le) htp)
      have a2 : ‖U (.inr true) - Md (.inr true)‖ * ‖Md ν‖ ≤
          (C₄ * Real.exp (C₄ * x) * t ^ (-p - δ / d)) *
            ((KU + C₄) * Real.exp ((C₇ + C₄) * x) * t ^ (-p)) :=
        mul_le_mul (herr _) hMd (norm_nonneg _)
          (mul_nonneg (mul_nonneg hC₄.le (Real.exp_pos _).le) htq)
      have b1 : Real.exp (C₇ * x) * Real.exp (C₄ * x) ≤ Real.exp (E * x) := by
        rw [← Real.exp_add, ← add_mul]
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hx0)
        rw [hEdef]; linarith
      have b2 : Real.exp (C₄ * x) * Real.exp ((C₇ + C₄) * x) ≤ Real.exp (E * x) := by
        rw [← Real.exp_add, ← add_mul]
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hx0)
        rw [hEdef]; linarith
      have htt : 0 ≤ t ^ (-1 - (d : ℝ) / 2 - δ / d) := Real.rpow_nonneg ht0.le _
      calc ‖U (.inr true)‖ * ‖U ν - Md ν‖ + ‖U (.inr true) - Md (.inr true)‖ * ‖Md ν‖
          ≤ (KU * Real.exp (C₇ * x) * t ^ (-p)) *
                (C₄ * Real.exp (C₄ * x) * t ^ (-p - δ / d)) +
              (C₄ * Real.exp (C₄ * x) * t ^ (-p - δ / d)) *
                ((KU + C₄) * Real.exp ((C₇ + C₄) * x) * t ^ (-p)) := add_le_add a1 a2
        _ = (KU * C₄) * (Real.exp (C₇ * x) * Real.exp (C₄ * x)) *
                t ^ (-1 - (d : ℝ) / 2 - δ / d) +
              (C₄ * (KU + C₄)) * (Real.exp (C₄ * x) * Real.exp ((C₇ + C₄) * x)) *
                t ^ (-1 - (d : ℝ) / 2 - δ / d) := by rw [← hpp]; ring
        _ ≤ (KU * C₄) * Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - δ / d) +
              (C₄ * (KU + C₄)) * Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - δ / d) :=
            add_le_add
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left b1 (mul_nonneg hKU.le hC₄.le)) htt)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left b2 (mul_nonneg hC₄.le (add_pos hKU hC₄).le)) htt)
        _ = (KU * C₄ + C₄ * (KU + C₄)) * Real.exp (E * x) *
              t ^ (-1 - (d : ℝ) / 2 - δ / d) := by ring
        _ ≤ (KU * C₄ + C₄ * (KU + C₄)) * Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - κ) :=
            mul_le_mul_of_nonneg_left hrate1
              (mul_nonneg (add_nonneg (mul_nonneg hKU.le hC₄.le)
                (mul_nonneg hC₄.le (add_pos hKU hC₄).le)) (Real.exp_pos _).le)
    have hsecond : ‖((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) *
          ((∫ ω, SF ω * SG ω ∂reducedLaw Q) - leadingProfile hd Q covariance ν z)‖ ≤
        C₅ * C₆ ^ 2 * Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - κ) := by
      have htn : 0 ≤ t ^ (-1 - (d : ℝ) / 2) := Real.rpow_nonneg ht0.le _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htn]
      refine (mul_le_mul_of_nonneg_left hlim htn).trans ?_
      have e1 : Real.exp (2 * C₆ * x) ≤ Real.exp (E * x) := by
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hx0)
        rw [hEdef]; linarith
      have hc56 : 0 ≤ C₅ * C₆ ^ 2 := mul_nonneg hC₅.le (sq_nonneg _)
      calc t ^ (-1 - (d : ℝ) / 2) *
              (C₅ * C₆ ^ 2 * Real.exp (2 * C₆ * x) * t ^ (-(δ₂ / 2)))
          = (C₅ * C₆ ^ 2) * Real.exp (2 * C₆ * x) *
              (t ^ (-1 - (d : ℝ) / 2) * t ^ (-(δ₂ / 2))) := by ring
        _ ≤ (C₅ * C₆ ^ 2) * Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - κ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left e1 hc56) hrate2
              (mul_nonneg htn (Real.rpow_nonneg ht0.le _))
              (mul_nonneg hc56 (Real.exp_pos _).le)
    have hsplit : correlationKernel hd Q P β a μ q t ζ -
          ((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) *
            complexGaussianProfile (q.elim 0 u) (q.elim w v) γ z =
        ((∫ ω, U (.inr true) ω * U ν ω ∂reducedLaw Q) -
            ∫ ω, Md (.inr true) ω * Md ν ω ∂reducedLaw Q) +
          ((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) *
            ((∫ ω, SF ω * SG ω ∂reducedLaw Q) - leadingProfile hd Q covariance ν z) := by
      rw [hcorr, ← hprofile, hMM]; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans ?_)
    have hrest : 0 ≤ Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - κ) :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
    have hle : K₁ ≤ K₁ + Ks M := le_add_of_nonneg_right (hKs M).le
    calc (KU * C₄ + C₄ * (KU + C₄)) * Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - κ) +
          C₅ * C₆ ^ 2 * Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - κ)
        = K₁ * (Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - κ)) := by rw [hK₁def]; ring
      _ ≤ (K₁ + Ks M) * (Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - κ)) :=
          mul_le_mul_of_nonneg_right hle hrest
      _ = (K₁ + Ks M) * Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - κ) := by ring
  · -- bounded times
    have hM0 : 0 ≤ M := by linarith
    have hZM : ‖ζ‖ ≤ Zb M := by
      have h1 : 1 ≤ Real.sqrt t := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht
      have h2 : Real.log (2 + t) ^ (1 / 4 : ℝ) ≤ Real.log (2 + T M) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg (by linarith))
          (Real.log_le_log (by linarith) (by linarith)) (by norm_num)
      calc ‖ζ‖ ≤ ‖ζ‖ * Real.sqrt t := le_mul_of_one_le_right (norm_nonneg _) h1
        _ ≤ M * Real.log (2 + t) ^ (1 / 4 : ℝ) := hwin
        _ ≤ M * Real.log (2 + T M) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h2 hM0
        _ = Zb M := by simp only [hZbdef, abs_of_nonneg hM0]
    have hcorr : ‖correlationKernel hd Q P β a μ q t ζ‖ ≤
        C₈ * (1 + Zb M) * Real.exp (E * x) := by
      have h := hcrude Q hQ β a μ hobs.drift hobs.coefficient hobs.clock ζ (P ζ) (hP ζ) τ
      have he : Real.exp (C₈ * ‖ζ‖ ^ 2 * (τ : ℝ)) ≤ Real.exp (E * x) := by
        rw [hτ, mul_assoc, ← hxdef]
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hx0)
        rw [hEdef]; linarith
      cases q with
      | none =>
        refine h.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC₈.le) he (Real.exp_pos _).le
          (mul_nonneg hC₈.le (by linarith [hZb M])))
        linarith
      | some i =>
        exact (h.1 i).trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC₈.le) he
          (Real.exp_pos _).le (mul_nonneg hC₈.le (by linarith [hZb M])))
    have hprof : ‖complexGaussianProfile (q.elim 0 u) (q.elim w v) γ z‖ ≤
        C * Real.exp (E * x) := by
      have hγ : |γ| ≤ C₀ / 2 := by
        rw [hγdef, abs_div, abs_two]
        exact div_le_div_of_nonneg_right (hAent e e) zero_le_two
      have h1 : |q.elim 0 u| ≤ C := by
        cases q with
        | none => simpa using hC.le
        | some i => exact hu i
      have h2 : |q.elim w v| ≤ C := by
        cases q with
        | none => exact hw
        | some i => exact hv i
      refine (norm_profile_le h1 h2 hγ z).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le)
      rw [hz]
      refine mul_le_mul_of_nonneg_right ?_ hx0
      rw [hEdef]; linarith
    have htn : 0 ≤ t ^ (-1 - (d : ℝ) / 2) := Real.rpow_nonneg ht0.le _
    have htn1 : t ^ (-1 - (d : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht (by
        have : 0 ≤ (d : ℝ) / 2 := by positivity
        linarith)
    have hone : 1 ≤ T M ^ (1 + (d : ℝ) / 2 + κ) * t ^ (-1 - (d : ℝ) / 2 - κ) := by
      have hr : 0 ≤ 1 + (d : ℝ) / 2 + κ := by
        have : 0 ≤ (d : ℝ) / 2 := by positivity
        linarith
      have h1 : t ^ (1 + (d : ℝ) / 2 + κ) ≤ T M ^ (1 + (d : ℝ) / 2 + κ) :=
        Real.rpow_le_rpow ht0.le hsmall.le hr
      have h2 : t ^ (1 + (d : ℝ) / 2 + κ) * t ^ (-1 - (d : ℝ) / 2 - κ) = 1 := by
        rw [← Real.rpow_add ht0]
        have : (1 + (d : ℝ) / 2 + κ) + (-1 - (d : ℝ) / 2 - κ) = 0 := by ring
        rw [this, Real.rpow_zero]
      exact h2.symm.le.trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _))
    have hbase : 0 ≤ (C₈ * (1 + Zb M) + C) * Real.exp (E * x) := by
      have := mul_nonneg hC₈.le (show 0 ≤ 1 + Zb M by linarith [hZb M])
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    calc ‖correlationKernel hd Q P β a μ q t ζ -
            ((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) *
              complexGaussianProfile (q.elim 0 u) (q.elim w v) γ z‖
        ≤ ‖correlationKernel hd Q P β a μ q t ζ‖ +
            ‖((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) *
              complexGaussianProfile (q.elim 0 u) (q.elim w v) γ z‖ := norm_sub_le _ _
      _ ≤ C₈ * (1 + Zb M) * Real.exp (E * x) + C * Real.exp (E * x) := by
          refine add_le_add hcorr ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htn]
          calc t ^ (-1 - (d : ℝ) / 2) * ‖complexGaussianProfile (q.elim 0 u) (q.elim w v) γ z‖
              ≤ 1 * (C * Real.exp (E * x)) :=
                mul_le_mul htn1 hprof (norm_nonneg _) zero_le_one
            _ = C * Real.exp (E * x) := one_mul _
      _ = (C₈ * (1 + Zb M) + C) * Real.exp (E * x) * 1 := by ring
      _ ≤ (C₈ * (1 + Zb M) + C) * Real.exp (E * x) *
            (T M ^ (1 + (d : ℝ) / 2 + κ) * t ^ (-1 - (d : ℝ) / 2 - κ)) :=
          mul_le_mul_of_nonneg_left hone hbase
      _ = Ks M * Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - κ) := by
          simp only [hKsdef]; ring
      _ ≤ (K₁ + Ks M) * Real.exp (E * x) * t ^ (-1 - (d : ℝ) / 2 - κ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₁.le) (Real.exp_pos _).le)
            (Real.rpow_nonneg ht0.le _)

end EinsteinFull.Dec19
