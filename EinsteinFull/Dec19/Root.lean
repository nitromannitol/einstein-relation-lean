import EinsteinFull.Dec19.Statements
import EinsteinFull.Closures.RootClosuresS3
import EinsteinFull.Blueprint.Roots.Proofs.CLTExpansionRoot
import EinsteinFull.Calculus.C12ElementaryExpansionRate
import EinsteinFull.Calculus.S4DivisionNine
import EinsteinFull.Calculus.S4DivisionKernel2
import EinsteinFull.Calculus.S4SharpFamilySupport
import EinsteinFull.Work.W1.RegenerationReuseSupport
import EinsteinFull.Work.W2.CorrectorReuseSupport

/-!
# Implications between the statements

Each theorem in this file proves one statement from others, which appear as hypotheses. A
hypothesis is a proposition from `Statements` and is not proved here.
-/

open MeasureTheory Filter
open scoped Topology NNReal ENNReal BigOperators

namespace EinsteinFull.Dec19

open EinsteinRelation

/-! ## The first-order rate from the expansion -/

/-- The expansion of the velocity gives the first-order rate. -/
theorem mobilityRate_of_velocityExpansion (h : VelocityExpansionStatement) :
    MobilityRateStatement := by
  intro d hd D
  obtain ⟨C, ls, hC, hls, hlse, h⟩ := h d hd D
  refine ⟨4 * C, ls, by positivity, hls, hlse, ?_⟩
  intro Q hQ P hP cov hcov velocity hvelocity lam hlam hsmall
  obtain ⟨b, c, hbc, h⟩ := h Q hQ
  obtain ⟨hb0, h⟩ := h P hP cov hcov
  rw [← hb0]
  exact Blueprint.elementaryRate_of_vector_expansion hd b c (velocity lam) hC.le hlam
    (hsmall.trans hlse) hbc (h velocity hvelocity lam hlam hsmall)

/-! ## Integration of the kernels in time -/

private lemma profile_error_weaken (d : ℕ) {α α₀ A C t y : ℝ} (hα : α ≤ α₀) (hA : 0 ≤ A)
    (hAC : A ≤ C) (ht : 1 ≤ t) (hy : 0 ≤ y) :
    A * Real.exp (A * y ^ 2) * t ^ (-1 - (d : ℝ) / 2 - α₀) ≤
      C * t ^ (-1 - (d : ℝ) / 2 - α) * Real.exp (C * (1 + y) ^ 2) := by
  have h1 : t ^ (-1 - (d : ℝ) / 2 - α₀) ≤ t ^ (-1 - (d : ℝ) / 2 - α) :=
    Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have hC : 0 ≤ C := hA.trans hAC
  have h2 : Real.exp (A * y ^ 2) ≤ Real.exp (C * (1 + y) ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul hAC (by nlinarith) (sq_nonneg _) hC)
  have h3 : 0 ≤ t ^ (-1 - (d : ℝ) / 2 - α₀) := Real.rpow_nonneg (zero_le_one.trans ht) _
  calc A * Real.exp (A * y ^ 2) * t ^ (-1 - (d : ℝ) / 2 - α₀)
      = A * t ^ (-1 - (d : ℝ) / 2 - α₀) * Real.exp (A * y ^ 2) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul hAC h1 h3 hC) h2 (Real.exp_pos _).le
      (mul_nonneg hC (h3.trans h1))

private lemma component_norm_le {d : ℕ} (x y : EuclideanSpace ℂ (Option (Fin d))) (c : ℂ)
    (κ : Option (Fin d)) : ‖x κ - c * y κ‖ ≤ ‖x - c • y‖ := by
  simpa using PiLp.norm_apply_le (x - c • y) κ

private lemma integrableOn_of_bound {f : ℝ → ℂ} (hf : Measurable f) {A B p : ℝ} (hp : p < -1)
    (h1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖f t‖ ≤ A) (h2 : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ B * t ^ p) :
    IntegrableOn f (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := A) (by simp) hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact h1 t ht.1.le ht.2
  · refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hp one_pos).const_mul B)
      hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact h2 t (le_of_lt ht)

/-- The profile and the tail of the correlation kernels give the expansion of their time
integrals. -/
theorem correlationIntegralExpansion_of_profile_tail (hprofile : CorrelationProfileStatement)
    (htail : CorrelationTailStatement) : CorrelationIntegralExpansionStatement := by
  classical
  intro d hd D
  obtain ⟨κ₀, Cp, CM, hκ₀, hCp, hCM, hprofile⟩ := hprofile d hd D
  obtain ⟨Ct, ct, hCt, hct, htail⟩ := htail d hd D
  obtain ⟨Ca, hCa, hanalytic⟩ :=
    Blueprint.cls3_cl_node_finite_u2D_time_u2D_analyticity d hd D 1 2 zero_le_one zero_le_two
  set S : ℝ := sourceReducedBound D.ellipticity with hS
  have hSpos : 0 < S := sourceReducedBound_pos_of_one_le D.one_le_ellipticity
  set α : ℝ := min κ₀ (1 / 4) with hαdef
  have hα : 0 < α := lt_min hκ₀ (by norm_num)
  set C : ℝ := 1 + 2 * Cp + S + Ca + CM 2 + Ct with hCdef
  have hCM2 := hCM 2
  have hC : 0 < C := by positivity
  set c : ℝ := min ct (S⁻¹ / 2) with hcdef
  have hc : 0 < c := lt_min hct (by positivity)
  obtain ⟨Co, ls, hCo, hls, hlse, hintegrate⟩ :=
    Proofs.kernel_integration d hd α C c Ct hα (min_le_right _ _) hC hc hCt
      (fun C₀ => CM (max 2 C₀)) (fun _ => 1) (fun _ _ => hCM _) (fun _ _ => le_rfl)
  refine ⟨Co, ls, hCo, hls, hlse, ?_⟩
  intro Q hQ β a μ hobs P hP κ
  obtain ⟨u, v, w, huv, hw, hprofile⟩ := hprofile Q hQ
  have hprofile := hprofile β a μ hobs P hP
  have htail := htail Q hQ β a μ hobs P hP
  obtain ⟨hentv, hentj, hinit⟩ := hanalytic Q hQ β a μ hobs.drift hobs.coefficient hobs.clock P hP
  obtain ⟨hmv, hmj, hrv, hrj⟩ :=
    Blueprint.cls3_cl_node_p_u3A_integration_u23_kernel_u2D_measurability_u2D_reality
      d hd D Q hQ β a μ hobs.drift hobs.coefficient hobs.clock P hP
  set first : Fin d := firstDir hd with hfirst
  set γ : ℝ := homogenizedCoefficient Q first first / 2 with hγdef
  have hA : S⁻¹ ≤ homogenizedCoefficient Q first first ∧
      homogenizedCoefficient Q first first ≤ S := by
    have hl := homogenizedMatrix_quadratic_lower Q (unitVector first)
    have hu := homogenizedMatrix_quadratic_upper Q (unitVector first)
    simpa [homogenizedCoefficient, unitVector, dot, euclideanSq, Matrix.mulVec,
      dotProduct, Pi.single_apply, mul_ite, ite_mul] using! And.intro hl hu
  have hγc : c ≤ γ := (min_le_right _ _).trans (by rw [hγdef]; linarith [hA.1])
  have hγC : γ ≤ C := by rw [hγdef, hCdef]; linarith [hA.2]
  have hγ : 0 < γ := hc.trans_le hγc
  set K : ℝ → ℂ → ℂ := correlationKernel hd Q P β a μ κ with hKdef
  set u₀ : ℝ := κ.elim 0 u with hu₀
  set u₂ : ℝ := κ.elim w v with hu₂
  have hamp : |u₀| + |u₂| ≤ C := by
    have h : |u₀| + |u₂| ≤ 2 * Cp := by
      cases κ with
      | none => simpa [hu₀, hu₂] using hw.trans (by linarith)
      | some i => exact (add_le_add (huv i).1 (huv i).2).trans (by linarith)
    rw [hCdef]; linarith
  have hK : ∀ t : ℝ, 0 ≤ t → Differentiable ℂ (K t) := by
    intro t _ht
    cases κ with
    | none => exact hentj t.toNNReal
    | some i => exact hentv t.toNNReal i
  have hm : ∀ z : ℂ, Measurable (fun t : ℝ => K t z) := by
    intro z
    cases κ with
    | none => exact hmj z
    | some i => exact hmv z i
  have hR : ∀ t : ℝ, 0 ≤ t → ∀ lam : ℝ, (K t (lam : ℂ)).im = 0 := by
    intro t _ht lam
    cases κ with
    | none => exact hrj lam t.toNNReal
    | some i => exact hrv lam t.toNNReal i
  have hinitK : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ 2 → ‖K t z‖ ≤ Ca := by
    intro t ht ht1 z hz
    have h := hinit t.toNNReal z (by rwa [Real.coe_toNNReal t ht]) hz
    cases κ with
    | none => exact (le_add_of_nonneg_left (norm_nonneg _)).trans (h first)
    | some i => exact (le_add_of_nonneg_right (norm_nonneg _)).trans (h i)
  have hcomp : ∀ M : ℝ, 2 ≤ M → ∀ t : ℝ, 1 ≤ t → ∀ z : ℂ,
      ‖z‖ * √t ≤ M * Real.log (2 + t) ^ (1 / 4 : ℝ) →
      ‖kernelProfileRemainder d u₀ u₂ γ K t z‖ ≤
        CM M * Real.exp (CM M * (‖z‖ * √t) ^ 2) * t ^ (-1 - (d : ℝ) / 2 - κ₀) := by
    intro M hM t ht z hz
    have h := (component_norm_le (correlationVector hd Q P β a μ t z)
      (profileVector u v w γ (z * (√t : ℂ))) ((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) κ).trans
        (hprofile M hM t ht z hz)
    have he : CM M * ‖z‖ ^ 2 * t = CM M * (‖z‖ * √t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (zero_le_one.trans ht)]; ring
    rw [he] at h
    unfold kernelProfileRemainder
    rw [ite_eq_left ht]
    exact h
  have hlog : ∀ t : ℝ, 1 ≤ t → 1 ≤ Real.log (2 + t) ^ (1 / 4 : ℝ) := by
    intro t ht
    refine Real.one_le_rpow ?_ (by norm_num)
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hfixed : ∀ t : ℝ, 1 ≤ t → ∀ z : ℂ, ‖z‖ * √t ≤ 2 →
      ‖kernelProfileRemainder d u₀ u₂ γ K t z‖ ≤
        C * t ^ (-1 - (d : ℝ) / 2 - α) * Real.exp (C * (1 + ‖z‖ * √t) ^ 2) := by
    intro t ht z hz
    refine (hcomp 2 le_rfl t ht z (hz.trans ?_)).trans
      (profile_error_weaken d (min_le_left _ _) hCM2.le (by rw [hCdef]; linarith) ht
        (by positivity))
    linarith [hlog t ht]
  have hwindow : ∀ C₀ : ℝ, 0 < C₀ → ∀ t : ℝ, 1 ≤ t → ∀ lam : ℝ,
      |lam| * √t ≤ C₀ * Real.log (√t) ^ (1 / 4 : ℝ) →
      ‖kernelProfileRemainder d u₀ u₂ γ K t (lam : ℂ)‖ ≤
        CM (max 2 C₀) * t ^ (-1 - (d : ℝ) / 2 - α) *
          Real.exp (CM (max 2 C₀) * (1 + |lam| * √t) ^ 2) := by
    intro C₀ hC₀ t ht lam hlam
    have hn : ‖(lam : ℂ)‖ = |lam| := by simp
    have hs1 : 1 ≤ √t := Real.one_le_sqrt.mpr ht
    have hst : √t ≤ 2 + t := by
      have := Real.sq_sqrt (zero_le_one.trans ht)
      nlinarith
    have hl : Real.log (√t) ^ (1 / 4 : ℝ) ≤ Real.log (2 + t) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Real.log_nonneg hs1) (Real.log_le_log (by linarith) hst) (by norm_num)
    have h := hcomp (max 2 C₀) (le_max_left _ _) t ht (lam : ℂ) (by
      rw [hn]
      exact hlam.trans (mul_le_mul (le_max_right _ _) hl
        (Real.rpow_nonneg (Real.log_nonneg hs1) _) (by positivity)))
    rw [hn] at h
    exact h.trans (profile_error_weaken d (min_le_left _ _) (hCM _).le le_rfl ht (by positivity))
  have htailK : ∀ lam : ℝ, 0 < |lam| → |lam| ≤ Real.exp (-1) → ∀ t : ℝ, Ct / |lam| ^ 2 ≤ t →
      ‖K t (lam : ℂ)‖ ≤ C * |lam| ^ (d + 2) *
        Real.exp (C * √(Real.log (1 / |lam|)) - c * lam ^ 2 * t) := by
    intro lam h₀ h₁ t ht
    have ht0 : 0 ≤ t := le_trans (by positivity) ht
    have h := (PiLp.norm_apply_le (correlationVector hd Q P β a μ t (lam : ℂ)) κ).trans
      (htail lam h₀ h₁ t ht)
    have hCtC : Ct ≤ C := by rw [hCdef]; linarith
    refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hCtC (by positivity)) ?_
      (Real.exp_pos _).le (by positivity))
    have h1 : Ct * √(Real.log (1 / |lam|)) ≤ C * √(Real.log (1 / |lam|)) :=
      mul_le_mul_of_nonneg_right hCtC (Real.sqrt_nonneg _)
    have h2 : c * lam ^ 2 * t ≤ ct * lam ^ 2 * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) ht0
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨hI, hcoeff, hcrit, herror⟩ := hintegrate u₀ u₂ γ hγ K hamp hγc hγC hK hm hR
    (fun t ht ht1 z hz => (hinitK t ht ht1 z hz).trans (by rw [hCdef]; linarith)) hfixed hwindow
    htailK
  -- integrability at zero force
  have hzero : IntegrableOn (fun t => K t 0) (Set.Ioi 0) := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    refine integrableOn_of_bound (hm 0) (p := -1 - (d : ℝ) / 2) (by linarith)
      (A := Ca) (B := C + CM 2)
      (fun t ht ht1 => hinitK t ht ht1 0 (by simp)) (fun t ht => ?_)
    have h := hcomp 2 le_rfl t ht 0 (by
      rw [norm_zero, zero_mul]
      exact mul_nonneg zero_le_two (zero_le_one.trans (hlog t ht)))
    have hle : t ^ (-1 - (d : ℝ) / 2 - κ₀) ≤ t ^ (-1 - (d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    have hp : 0 ≤ t ^ (-1 - (d : ℝ) / 2) := Real.rpow_nonneg (zero_le_one.trans ht) _
    have hu : |u₀| ≤ C := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hamp
    unfold kernelProfileRemainder at h
    rw [ite_eq_left ht] at h
    simp only [complexGaussianProfile, norm_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, Real.exp_zero, mul_one, Complex.exp_zero, add_zero]
      at h
    have hpu : ‖((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) * (u₀ : ℂ)‖ ≤ C * t ^ (-1 - (d : ℝ) / 2) := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hp, mul_comm]
      exact mul_le_mul_of_nonneg_right hu hp
    calc ‖K t 0‖ = ‖(K t 0 - ((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) * (u₀ : ℂ)) +
          ((t ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) * (u₀ : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ CM 2 * t ^ (-1 - (d : ℝ) / 2 - κ₀) + C * t ^ (-1 - (d : ℝ) / 2) :=
        (norm_add_le _ _).trans (add_le_add h hpu)
      _ ≤ (C + CM 2) * t ^ (-1 - (d : ℝ) / 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hle hCM2.le]
  -- for real force the kernels are real
  have hreal : ∀ lam : ℝ, ∀ t ∈ Set.Ioi (0 : ℝ), K t (lam : ℂ) = ((K t (lam : ℂ)).re : ℂ) :=
    fun lam t ht => Complex.ext (by simp) (by simpa using hR t (le_of_lt ht) lam)
  have hintegral : ∀ lam : ℝ, (∫ t in Set.Ioi (0 : ℝ), K t (lam : ℂ)) =
      ((∫ t in Set.Ici (0 : ℝ), (K t (lam : ℂ)).re : ℝ) : ℂ) := by
    intro lam
    rw [setIntegral_congr_fun measurableSet_Ioi (hreal lam), integral_complex_ofReal,
      integral_Ici_eq_integral_Ioi]
  have hzero' := hintegral 0
  rw [Complex.ofReal_zero] at hzero'
  refine ⟨hzero, fun j => integratedKernelCoefficient d u₀ u₂ γ hγ K hK hR hI j.succ,
    integratedKernelCriticalCoefficient d u₀ u₂ γ hγ, fun j => hcoeff _, hcrit, ?_⟩
  intro lam hlam hsmall
  obtain ⟨hintre, herr⟩ := herror lam hlam hsmall (hsmall.trans hlse)
  refine ⟨?_, ?_⟩
  · have h : IntegrableOn (fun t => ((K t (lam : ℂ)).re : ℂ)) (Set.Ioi 0) :=
      (hintre.mono_set Set.Ioi_subset_Ici_self).ofReal
    exact h.congr_fun (fun t ht => (hreal lam t ht).symm) measurableSet_Ioi
  · have h0 : integratedKernelCoefficient d u₀ u₂ γ hγ K hK hR hI 0 =
        ∫ t in Set.Ici (0 : ℝ), (K t 0).re := by
      have hre : IntegrableOn (fun t => (K t 0).re) (Set.Ici 0) :=
        (integrableOn_Ici_iff_integrableOn_Ioi).mpr hzero.re
      have h := integrated_kernel_zero (d := d) (by omega) u₀ u₂ γ K hre
      rw [← h]
      simp only [integratedKernelCoefficient, integratedRemainderCoefficient, Fin.val_zero]
      exact congrArg (HAdd.hAdd _) (ite_eq_left (show 0 < d by omega))
    rw [hintegral lam, hzero', ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    rw [Fin.sum_univ_succ, h0] at herr
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at herr
    refine le_of_eq_of_le ?_ herr
    congr 1
    ring

/-! ## The expansion of the velocity -/

private lemma abel_limit {f : ℝ → ℂ} (hf : IntegrableOn f (Set.Ioi 0)) :
    Tendsto (fun s : ℝ => ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-s * t) : ℂ) * f t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), f t)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
  · exact Eventually.of_forall fun s =>
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hs)) (le_of_lt ht)))
  · exact hf.norm
  · exact ae_of_all _ fun t => by
      have he' : Continuous (fun s : ℝ => (Real.exp (-s * t) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))
      have he : Tendsto (fun s : ℝ => (Real.exp (-s * t) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
        simpa only [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one] using
          (he'.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa only [one_mul] using he.mul_const (f t)

private lemma euclidean_bound {d : ℕ} {v : Vec d} {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i, |v i| ≤ B) : euclideanNorm v ≤ ((d : ℝ) + 1) * B := by
  apply (euclideanNorm_le_dimension_mul_norm v).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pi_norm_le_iff_of_nonneg hB).mpr fun i => by
    simpa only [Real.norm_eq_abs] using hv i

/-- At zero force, the homogenized matrix in the direction of the force is the mean of the
coefficient field minus twice the time integral of the correlation of the drift. -/
theorem homogenizedCoefficient_eq_integral_velocityCorrelation :
    Blueprint.node_e_u3A_linear_u2D_velocityStmt := by
  intro d hd D Q hQ β a hβ ha
  dsimp only
  intro P hP i
  obtain ⟨hint, hs⟩ := Blueprint.cls3_cl_node_e_u3A_linear_u2D_velocity_u23_spectral_u2D_integral
    d hd D Q hQ β a hβ ha P hP i
  refine ⟨⟨hint, hs⟩, ?_⟩
  rw [hs, Blueprint.cls3_cl_node_e_u3A_linear_u2D_velocity_u23_energy d hd D.ellipticity
    D.dependenceRange Q i]
  ring

/-- The representation of the velocity by the correlation kernels and the expansion of the time
integrals of the kernels give the expansion of the velocity. -/
theorem velocityExpansion_of_representation_integral
    (hrepresentation : CorrelationRepresentationStatement)
    (hexpansion : CorrelationIntegralExpansionStatement) : VelocityExpansionStatement := by
  classical
  intro d hd D
  obtain ⟨B, ls, hB, hls, hlse, hexpansion⟩ := hexpansion d hd D
  obtain ⟨Λ₀, hΛ₀, hclock⟩ := Blueprint.tExpansion_forcedClock D.ellipticity D.one_le_ellipticity
  set S : ℝ := sourceReducedBound D.ellipticity with hS
  have hSpos : 0 < S := sourceReducedBound_pos_of_one_le D.one_le_ellipticity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set C₁ : ℝ := ((d : ℝ) + 2) * (2 * B) + S with hC₁def
  have hC₁ : 0 < C₁ := by positivity
  have hdB : 0 ≤ (d : ℝ) * B := mul_nonneg hd0 hB.le
  have h2B : 2 * B ≤ C₁ := by rw [hC₁def]; nlinarith
  have hcoef : ((d : ℝ) + 1) * (2 * B) ≤ C₁ := by rw [hC₁def]; nlinarith
  have hcrit : ((d : ℝ) + 1) * B + B ≤ C₁ := by rw [hC₁def]; nlinarith
  have hSC₁ : S ≤ C₁ := by rw [hC₁def]; nlinarith
  set Λ : ℝ := max Λ₀ (Real.exp (2 * D.ellipticity)) with hΛdef
  have hΛ1 : 1 ≤ Λ := hΛ₀.trans (le_max_left _ _)
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛpos : 0 < Λ := by linarith
  obtain ⟨K₀, hK₀, hscal⟩ := division_scalar_claim d hd C₁ Λ hC₁.le hΛ0
  obtain ⟨K₁, hK₁, hvec⟩ :=
    division_vector_claim (E := EuclideanSpace ℝ (Fin d)) d hd C₁ Λ hC₁.le hΛ0
  set Csum : ℝ := ((d : ℝ) + 1) * recipBound Λ C₁ d +
    ((d : ℝ) + 1) * (((d : ℝ) + 1) * (recipBound Λ C₁ d * C₁)) +
    (2 * Λ * C₁ + 2 * C₁ * Λ ^ 2 * C₁) with hCsum
  set C : ℝ := max (max Λ 16) (max (max K₀ K₁) Csum) with hCdef
  have hΛC : Λ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h16 : 16 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hK₀C : K₀ ≤ C := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hK₁C : K₁ ≤ C := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hCsC : Csum ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, ls, by linarith, hls, hlse, ?_⟩
  intro Q hQ
  have := reducedLaw_probability Q
  have : IsProbabilityMeasure Q.measure := Q.probability
  obtain ⟨β, a, μ, _Z, hβ, ha, hμ, _hZ⟩ := Blueprint.tExpansion_observations D Q hQ
  have hobs : IsObservationTriple Q hQ β a μ := ⟨hβ, ha, hμ⟩
  set first : Fin d := firstDir hd with hfirst
  let P := forcedComplexEvolution Q first
  have hP : IsForcedSemigroupFamily hd Q P :=
    fun ζ => isComplexEnvironmentSemigroup_forcedComplexEvolution Q _ ζ
  let F := correlationKernel hd Q P β a μ
  have hexpansion := hexpansion Q hQ β a μ hobs P hP
  choose hF0 k χ hk hχ herr using hexpansion
  let A := homogenizedCoefficient Q
  let Ae : Vec d := A.mulVec (unitVector first)
  let I₀ : Option (Fin d) → ℝ := fun κ => (∫ t in Set.Ioi (0 : ℝ), F κ t 0).re
  let b : Fin d → ℝ := fun i => ∫ ω, ω.1 0 first i ∂reducedLaw Q
  let m : ℝ := ∫ ω, ω.2 0 ∂reducedLaw Q
  let ac : Fin (d + 1) → Vec d := Fin.cons Ae (fun j i => -2 * k (some i) j)
  let ec : Fin d → ℝ := fun j => -2 * k none j
  have hI₀none : I₀ none = 0 := by
    have h : ∀ t : ℝ, F none t 0 = 0 := by
      intro t
      simp [F, correlationKernel, clockCorrelation]
    simp [I₀, h]
  have hAe : ∀ i, Ae i = b i - 2 * I₀ (some i) := by
    intro i
    obtain ⟨⟨hint, _⟩, hAi⟩ :=
      homogenizedCoefficient_eq_integral_velocityCorrelation d hd D Q hQ β a hβ ha (P 0) (hP 0) i
    have hre : I₀ (some i) = ∫ t in Set.Ici (0 : ℝ),
        (velocityCorrelation Q first i 0 (P 0) β a t.toNNReal).re := by
      rw [integral_Ici_eq_integral_Ioi]
      exact (integral_re (hF0 (some i))).symm
    have hmul : Ae i = A i first := by
      simp [Ae, unitVector]
    rw [hmul, hre, show A i first = A first i from homogenizedMatrix_apply_comm Q i first]
    exact hAi.symm
  have hAeS : euclideanNorm Ae ≤ C₁ := (homogenizedCoefficient_column_bound Q first).trans hSC₁
  have hac : ∀ n, euclideanNorm (ac n) ≤ C₁ := by
    intro n
    refine Fin.cases hAeS (fun j => ?_) n
    refine (euclidean_bound (by positivity : 0 ≤ 2 * B) fun i => ?_).trans hcoef
    change |(-2) * k (some i) j| ≤ 2 * B
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hk (some i) j) (by norm_num)
  have hec : ∀ j, |ec j| ≤ C₁ := by
    intro j
    refine le_trans ?_ h2B
    change |(-2) * k none j| ≤ 2 * B
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hk none j) (by norm_num)
  have hχ' : euclideanNorm (fun i => χ (some i)) + |χ none| ≤ C₁ :=
    (add_le_add (euclidean_bound hB.le fun i => hχ (some i)) (hχ none)).trans hcrit
  have hm_low : Λ⁻¹ ≤ m := by
    have h1 : m = ∫ ω, clockDensity ω (0 : Vec d) ∂Q.measure := Blueprint.reducedLaw_integral_clock Q
    calc Λ⁻¹ ≤ (Real.exp (2 * D.ellipticity))⁻¹ := inv_anti₀ (Real.exp_pos _) (le_max_right _ _)
      _ = Real.exp (-2 * D.ellipticity) := by rw [← Real.exp_neg]; ring_nf
      _ ≤ m := by rw [h1]; exact clock_mean_lower Q
  have hmpos : 0 < m := (inv_pos.2 hΛpos).trans_le hm_low
  have hmΛ : |m⁻¹| ≤ Λ := by
    rw [abs_of_pos (inv_pos.2 hmpos)]
    exact (inv_le_comm₀ hmpos hΛpos).2 hm_low
  have hac0 : ac ⟨0, Nat.zero_lt_succ d⟩ = Ae := rfl
  have hsmooth : ∀ᵐ ω ∂Q.measure, IsSmoothFieldPair ω := hQ.mono fun _ h => h.1
  refine ⟨divB d m ec ac, divC m χ Ae, ?_, fun X hX cov hcov => ⟨?_, ?_⟩⟩
  · have h := div_total_bound hΛ0 hC₁.le hmΛ hec hχ' hAeS hac
    have hr : 0 ≤ ∑ n, |divRecip d m ec n| := Finset.sum_nonneg fun n _ => abs_nonneg _
    linarith
  · obtain ⟨_, _, hall⟩ :=
      Blueprint.cls3_cl_node_eq_u2E_time_u2D_change_u2D_identities D.ellipticity D.one_le_ellipticity
    obtain ⟨Y, hYsol, hYrel⟩ := exists_reducedFamily_of_signedPhysical first Q hsmooth X hX
    obtain ⟨-, -, hdiff⟩ := hall d hd D.dependenceRange D.derivativeBound Q
      D.one_le_dependenceRange D.derivativeBound_pos hQ X Y hX hYsol hYrel
    have hcc : cov = m⁻¹ • homogenizedCoefficient Q := hcov.unique hdiff
    exact (divB_zero m ec ac hac0).trans (by rw [hcc, Matrix.smul_mulVec])
  · intro velocity hvelocity lam hlam hsmall
    have hlam0 : lam ≠ 0 := abs_pos.mp hlam
    obtain ⟨Y, hYMP, hrel⟩ := exists_reducedFamily_of_signedPhysical first Q hsmooth X hX
    obtain ⟨η, vX, ell, hη1, hη2, hη, hvX, hell, _, _, _, hvXY⟩ :=
      hclock d hd D.dependenceRange D.derivativeBound Q D.one_le_dependenceRange
        D.derivativeBound_pos hQ lam hlam0 (X lam) (Y lam) (hX lam) (hYMP lam) (hrel lam)
    have hprob : ∀ᵐ ω ∂Q.measure, IsProbabilityMeasure (originLaw (X lam) ω) :=
      (hX lam).mono fun _ h => h.1
    have hv : velocity lam = vX := HasQuenchedVelocity.unique hprob (hvelocity lam hlam0) hvX
    obtain ⟨_, _, hformula⟩ :=
      hrepresentation d hd D Q hQ β a μ hobs P hP lam hlam0 (Y lam) (hYMP lam)
    obtain ⟨kv, jv, hkv, hjv, hellf, hηf⟩ := hformula ell hell η hη
    let I : Option (Fin d) → ℝ := fun κ => (∫ t in Set.Ioi (0 : ℝ), F κ t (lam : ℂ)).re
    let T := criticalKernelTerm d lam (abs_pos.mp hlam)
    let E := |lam| ^ d * expansionModulus |lam| hlam (hsmall.trans hlse)
    have hE : 0 ≤ E := mul_nonneg (pow_nonneg (abs_nonneg lam) _) (Real.exp_nonneg _)
    have hkv' : ∀ i, kv i = I (some i) := fun i =>
      congrArg Complex.re (tendsto_nhds_unique (hkv i) (abel_limit (herr (some i) lam hlam hsmall).1))
    have hjv' : jv = I none :=
      congrArg Complex.re (tendsto_nhds_unique hjv (abel_limit (herr none lam hlam hsmall).1))
    have he : ∀ κ, |I κ - I₀ κ - ∑ j : Fin d, k κ j * lam ^ (j.val + 1) - χ κ * T| ≤ B * E := by
      intro κ
      have h := (Complex.abs_re_le_norm _).trans (herr κ lam hlam hsmall).2
      rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re, mul_assoc] at h
      refine le_of_eq_of_le ?_ h
      congr 1
      change I κ - I₀ κ - _ - χ κ * T = I κ - I₀ κ - (_ + χ κ * T)
      ring
    have hellb : ∀ i, ell i = lam * b i - 2 * lam * I (some i) := by
      intro i
      rw [hellf i, hkv' i]
      congr 2
      apply integral_congr_ae
      filter_upwards [ha first i] with ω hω
      rw [hω, Complex.ofReal_re]
    have hηm : η = m - 2 * I none := by
      rw [hηf, hjv']
      congr 1
      apply integral_congr_ae
      filter_upwards [hμ] with ω hω
      rw [hω, Complex.ofReal_re]
    have H2 : euclideanNorm (ell - ∑ n : Fin (d + 1), lam ^ (n.val + 1) • ac n +
        (2 * lam * T) • fun i => χ (some i)) ≤
        C₁ * |lam| ^ (d + 1) * expansionModulus |lam| hlam (hsmall.trans hlse) := by
      have hc : ∀ i, |(ell - ∑ n : Fin (d + 1), lam ^ (n.val + 1) • ac n +
          (2 * lam * T) • fun i => χ (some i)) i| ≤ 2 * |lam| * (B * E) := by
        intro i
        have hs : (∑ n : Fin (d + 1), lam ^ (n.val + 1) • ac n) i =
            lam * Ae i - 2 * lam * ∑ j : Fin d, k (some i) j * lam ^ (j.val + 1) := by
          rw [Finset.sum_apply, Fin.sum_univ_succ, Finset.mul_sum, sub_eq_add_neg,
            ← Finset.sum_neg_distrib]
          congr 1
          · change lam ^ (0 + 1) * Ae i = lam * Ae i
            ring
          · refine Finset.sum_congr rfl fun j _ => ?_
            change lam ^ (j.succ.val + 1) * (-2 * k (some i) j) = _
            rw [Fin.val_succ, pow_succ]
            ring
        change |ell i - (∑ n : Fin (d + 1), lam ^ (n.val + 1) • ac n) i +
          (2 * lam * T) * χ (some i)| ≤ _
        rw [hs, hellb i, hAe i]
        have halg : lam * b i - 2 * lam * I (some i) - (lam * (b i - 2 * I₀ (some i)) -
            2 * lam * ∑ j : Fin d, k (some i) j * lam ^ (j.val + 1)) + 2 * lam * T * χ (some i) =
            (-2 * lam) * (I (some i) - I₀ (some i) -
              ∑ j : Fin d, k (some i) j * lam ^ (j.val + 1) - χ (some i) * T) := by ring
        rw [halg, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (he (some i)) (by positivity)
      refine (euclidean_bound (by positivity) hc).trans ?_
      calc ((d : ℝ) + 1) * (2 * |lam| * (B * E)) =
            (((d : ℝ) + 1) * (2 * B)) * (|lam| * E) := by ring
        _ ≤ C₁ * (|lam| * E) := mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = _ := by simp only [E, pow_succ]; ring
    have H1 : |η - m - ∑ j : Fin d, ec j * lam ^ (j.val + 1) + 2 * χ none * T| ≤
        C₁ * |lam| ^ d * expansionModulus |lam| hlam (hsmall.trans hlse) := by
      have hs : ∑ j : Fin d, ec j * lam ^ (j.val + 1) =
          -2 * ∑ j : Fin d, k none j * lam ^ (j.val + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      have halg : η - m - ∑ j : Fin d, ec j * lam ^ (j.val + 1) + 2 * χ none * T =
          (-2) * (I none - I₀ none - ∑ j : Fin d, k none j * lam ^ (j.val + 1) - χ none * T) := by
        rw [hs, hηm, hI₀none]; ring
      rw [halg, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |I none - I₀ none - ∑ j : Fin d, k none j * lam ^ (j.val + 1) - χ none * T| ≤
            2 * (B * E) := mul_le_mul_of_nonneg_left (he none) (by norm_num)
        _ = (2 * B) * E := by ring
        _ ≤ C₁ * E := mul_le_mul_of_nonneg_right h2B hE
        _ = _ := by simp only [E]; ring
    have hη1' : Λ⁻¹ ≤ η := (inv_anti₀ (by linarith) (le_max_left _ _)).trans hη1
    have h := (division_nine hC₁ hΛ1 hK₀C hK₁C h16 hΛC hscal hvec hm_low hac hec hχ' hac0 hlam
      (hsmall.trans hlse) hη1' (hη2.trans (le_max_left _ _)) H2 H1).2.2.2.2.1
    rw [hv, hvXY]
    exact h

/-! ## Moments of the regeneration times -/

private lemma expTime_zero (c : ℝ) : expTime c 0 = 1 := by simp [expTime]

private lemma expTime_add (c : ℝ) (s t : ℝ≥0∞) :
    expTime c (s + t) = expTime c s * expTime c t := by
  have hne : ∀ x : ℝ≥0∞, expTime c x ≠ 0 := by
    intro x
    unfold expTime
    split_ifs
    · exact ENNReal.top_ne_zero
    · exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  by_cases hs : s = ⊤
  · have h : expTime c ⊤ = ⊤ := ite_eq_left rfl
    rw [hs, top_add, h, ENNReal.top_mul (hne t)]
  by_cases ht : t = ⊤
  · have h : expTime c ⊤ = ⊤ := ite_eq_left rfl
    rw [ht, add_top, h, ENNReal.mul_top (hne s)]
  · unfold expTime
    rw [ite_eq_right (ENNReal.add_ne_top.mpr ⟨hs, ht⟩), ite_eq_right hs, ite_eq_right ht,
      ENNReal.toReal_add hs ht, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

private lemma expTime_sum (c : ℝ) {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    expTime c (∑ i ∈ s, f i) = ∏ i ∈ s, expTime c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expTime_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, expTime_add, ih]

private lemma measurable_expTime (c : ℝ) : Measurable (expTime c) := by
  unfold expTime
  exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)

/-- The structure of the regeneration times gives exponential moments of all of them. -/
theorem renewalMoment_of_regenerationStructure (h : RegenerationStructureStatement) :
    RenewalMomentStatement := by
  intro d hd D
  obtain ⟨rs, hrs, hrange, h⟩ := h d hd D
  refine ⟨rs, hrs, hrange, fun r₁ hr₁ => ⟨(h r₁ hr₁).1, fun δ₀ hδ₀ hδ₁ => ?_⟩⟩
  obtain ⟨C, c, hC, hc, h⟩ := (h r₁ hr₁).2 δ₀ hδ₀ hδ₁
  refine ⟨C * (1 + C), c, by positivity, hc, ?_⟩
  intro Q hQ lam h₀ h₁ Y K hK j hj
  obtain ⟨hgrid, ⟨hindep, hident⟩, hS, hmoment⟩ := h Q hQ lam h₀ h₁ Y K hK
  set Δ : ℝ≥0∞ := (Regeneration.Renewal.regenDelta lam : ℝ≥0∞) with hΔ
  set μ := annealedLaw Q K with hμ
  set S := regenerationNoReturn hd (d := d) (r₁ / lam) with hSdef
  have hΔ0 : 0 < Δ := by
    rw [hΔ, ENNReal.coe_pos]
    exact Real.toNNReal_pos.mpr (by positivity)
  let X : ℕ → FieldPair d × Regeneration.CoupledSample d → ℝ≥0∞ :=
    fun k ωz => expTime c (regenerationIncrement hd lam r₁ k ωz.2 / Δ)
  have hXm : ∀ k, Measurable (X k) := fun k =>
    (measurable_expTime c).comp ((((measurable_regenerationTime hd lam r₁ (k + 1)).sub
      (measurable_regenerationTime hd lam r₁ k)).comp measurable_snd).div_const Δ)
  let g : Path d × Vec d × ℝ≥0∞ → ℝ≥0∞ := fun x => expTime c (x.2.2 / Δ)
  have hg : Measurable g :=
    (measurable_expTime c).comp ((measurable_snd.comp measurable_snd).div_const Δ)
  have hXindep : ProbabilityTheory.iIndepFun X μ := hindep.comp (fun _ => g) (fun _ => hg)
  have hX0 : ∀ ωz, X 0 ωz = expTime c (regenerationTime hd lam r₁ 1 ωz.2 / Δ) := by
    intro ωz
    have h0 : regenerationTime hd lam r₁ 0 ωz.2 = 0 := rfl
    simp only [X, regenerationIncrement, h0, zero_add, tsub_zero]
  have hfirst : (∫⁻ ωz, X 0 ωz ∂μ) ≤ ENNReal.ofReal C := by
    refine le_trans ?_ hmoment
    simp only [hX0]
    exact le_self_add
  have hlater : ∀ k, 1 ≤ k → (∫⁻ ωz, X k ωz ∂μ) ≤ ENNReal.ofReal C := by
    intro k hk
    have he : (∫⁻ ωz, X k ωz ∂μ) = ∫⁻ ωz, X 0 ωz ∂noReturnLaw hd Q lam r₁ K :=
      ((hident k hk).comp hg).lintegral_eq
    rw [he]
    refine le_trans ?_ hmoment
    simp only [hX0]
    exact le_add_self
  have hall : ∀ k, (∫⁻ ωz, X k ωz ∂μ) ≤ ENNReal.ofReal C := fun k =>
    (Nat.eq_zero_or_pos k).elim (fun hk => hk ▸ hfirst) (hlater k)
  have hsum : ∀ᵐ ωz ∂μ, expTime c (regenerationTime hd lam r₁ j ωz.2 / Δ) =
      ∏ k ∈ Finset.range j, X k ωz := by
    filter_upwards [hgrid] with ωz hz
    have hs : ∀ n : ℕ, regenerationTime hd lam r₁ n ωz.2 =
        ∑ k ∈ Finset.range n, regenerationIncrement hd lam r₁ k ωz.2 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hpos : 0 < regenerationIncrement hd lam r₁ n ωz.2 :=
          (ENNReal.mul_pos two_ne_zero hΔ0.ne').trans_le (hz n).2.2
        have hle : regenerationTime hd lam r₁ n ωz.2 ≤ regenerationTime hd lam r₁ (n + 1) ωz.2 :=
          (tsub_pos_iff_lt.mp hpos).le
        exact (add_tsub_cancel_of_le hle).symm
    rw [hs j, div_eq_mul_inv, Finset.sum_mul, expTime_sum]
    simp only [X, div_eq_mul_inv]
  have hannealed : (∫⁻ ωz, expTime c (regenerationTime hd lam r₁ j ωz.2 / Δ) ∂μ) ≤
      ENNReal.ofReal (C ^ j) := by
    rw [lintegral_congr_ae hsum,
      ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun _ X hXindep hXm]
    calc ∏ k ∈ Finset.range j, ∫⁻ ωz, X k ωz ∂μ ≤ ∏ _k ∈ Finset.range j, ENNReal.ofReal C :=
          Finset.prod_le_prod fun k _ => hall k
      _ = ENNReal.ofReal (C ^ j) := by
        rw [Finset.prod_const, Finset.card_range, ENNReal.ofReal_pow hC.le]
  have hcond : (∫⁻ ωz, expTime c (regenerationTime hd lam r₁ j ωz.2 / Δ)
      ∂noReturnLaw hd Q lam r₁ K) ≤ ENNReal.ofReal (C * C ^ j) := by
    have hinv : (μ S)⁻¹ ≤ ENNReal.ofReal C := by
      rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.ofReal_inv_of_pos hC]
      exact hS
    rw [noReturnLaw, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul,
      ENNReal.ofReal_mul hC.le]
    exact mul_le_mul' hinv ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hannealed)
  refine (add_le_add hannealed hcond).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 + C ≤ (1 + C) ^ j := le_self_pow₀ (by linarith) (by omega)
  calc C ^ j + C * C ^ j = C ^ j * (1 + C) := by ring
    _ ≤ C ^ j * (1 + C) ^ j := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (C * (1 + C)) ^ j := (mul_pow _ _ _).symm

end EinsteinFull.Dec19
