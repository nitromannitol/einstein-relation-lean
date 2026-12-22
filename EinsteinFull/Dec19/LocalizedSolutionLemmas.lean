import EinsteinFull.Dec19.LocalizedGradient
import EinsteinFull.Calculus.ComplexTranslationSupport
import EinsteinFull.Work.W6.HorizontalPhysicalRealizationProof

/-!
General lemmas for comparing a stationary evolution with the evolution for localized
coefficients: the averages of a stationary observable over small balls converge to its value,
and bounds for approximating solutions pass to the limit.
-/

noncomputable section

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull.Blueprint MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

variable {d : ℕ}

/-- For a square integrable observable of a stationary law, the averages over balls with a fixed
center, along a sequence of radii, converge almost surely to the value at the center. -/
theorem ae_tendsto_average_orbit (Q : Measure (FieldPair d)) [IsProbabilityMeasure Q]
    (hQ : IsStationary Q) (f : Lp ℂ 2 Q) (x : Vec d) :
    ∃ r : ℕ → ℝ, (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᵐ ω ∂Q, Tendsto (fun k => ⨍ y in openBall x (r k), f (translate y ω)) atTop
        (𝓝 (f (translate x ω))) := by
  have hcont : Continuous (fun y : Vec d => complexTranslation Q hQ y f) :=
    (continuous_complexTranslation Q hQ).comp (continuous_id.prodMk continuous_const)
  have hsmall : ∀ k : ℕ, ∃ s : ℝ, 0 < s ∧ s ≤ 1 / ((k : ℝ) + 1) ∧
      ∀ y ∈ openBall x s,
        ‖complexTranslation Q hQ y f - complexTranslation Q hQ x f‖ < (1 / 2 : ℝ) ^ k := by
    intro k
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hcont x ((1 / 2 : ℝ) ^ k) (by positivity)
    refine ⟨min δ (1 / ((k : ℝ) + 1)), lt_min hδ (by positivity), min_le_right _ _,
      fun y hy => ?_⟩
    rw [← dist_eq_norm]
    refine h y ?_
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (norm_le_euclideanNorm_vec _) (lt_of_lt_of_le hy (min_le_left _ _))
  choose r hr0 hr1 hr using hsmall
  refine ⟨r, hr0, squeeze_zero (fun k => (hr0 k).le) hr1
    tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  have hf : StronglyMeasurable (f : FieldPair d → ℂ) := Lp.stronglyMeasurable f
  set g : Vec d × FieldPair d → ℝ≥0∞ :=
    fun p => ‖f (translate p.1 p.2) - f (translate x p.2)‖ₑ with hg
  have hT : Measurable (fun p : Vec d × FieldPair d => translate p.1 p.2) :=
    Probability.continuous_translate.measurable
  have hTx : Measurable (fun ω : FieldPair d => translate x ω) :=
    hT.comp (measurable_const.prodMk measurable_id)
  have hgm : Measurable g :=
    ((hf.comp_measurable hT).sub
      (hf.comp_measurable (hTx.comp measurable_snd))).enorm
  have hgm' : Measurable (fun q : FieldPair d × Vec d => g (q.2, q.1)) :=
    hgm.comp (measurable_snd.prodMk measurable_fst)
  set F : ℕ → FieldPair d → ℝ≥0∞ :=
    fun k ω => (volume (openBall x (r k)))⁻¹ * ∫⁻ y in openBall x (r k), g (y, ω) with hF
  have hFm : ∀ k, Measurable (F k) := fun k =>
    (hgm'.lintegral_prod_right' (ν := volume.restrict (openBall x (r k)))).const_mul _
  have hpt : ∀ y : Vec d, ∫⁻ ω, g (y, ω) ∂Q ≤
      ‖complexTranslation Q hQ y f - complexTranslation Q hQ x f‖ₑ := by
    intro y
    have he : (fun ω => f (translate y ω) - f (translate x ω)) =ᵐ[Q]
        ((complexTranslation Q hQ y f - complexTranslation Q hQ x f : Lp ℂ 2 Q) :
          FieldPair d → ℂ) := by
      filter_upwards [coeFn_complexTranslation Q hQ y f, coeFn_complexTranslation Q hQ x f,
        Lp.coeFn_sub (complexTranslation Q hQ y f) (complexTranslation Q hQ x f)] with ω h1 h2 h3
      rw [h3, Pi.sub_apply, h1, h2]
    calc ∫⁻ ω, g (y, ω) ∂Q
        = eLpNorm ((complexTranslation Q hQ y f - complexTranslation Q hQ x f : Lp ℂ 2 Q) :
            FieldPair d → ℂ) 1 Q := by
          rw [← eLpNorm_congr_ae he,
            eLpNorm_one_eq_lintegral_enorm ((Lp.aestronglyMeasurable _).congr he.symm)]
      _ ≤ eLpNorm ((complexTranslation Q hQ y f - complexTranslation Q hQ x f : Lp ℂ 2 Q) :
            FieldPair d → ℂ) 2 Q :=
          eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      _ = ‖complexTranslation Q hQ y f - complexTranslation Q hQ x f‖ₑ := (Lp.enorm_def _).symm
  have hint : ∀ k, ∫⁻ ω, F k ω ∂Q ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k
    have hV0 : volume (openBall x (r k)) ≠ 0 := (volume_openBall_pos x (hr0 k)).ne'
    have hVt : volume (openBall x (r k)) ≠ ⊤ := (volume_openBall_lt_top x (r k)).ne
    simp only [hF]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hV0),
      lintegral_lintegral_swap (f := fun ω y => g (y, ω)) hgm'.aemeasurable]
    have hle : ∫⁻ y in openBall x (r k), ∫⁻ ω, g (y, ω) ∂Q ≤
        ∫⁻ _ in openBall x (r k), ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      refine setLIntegral_mono measurable_const fun y hy => (hpt y).trans ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hr k y hy).le
    rw [setLIntegral_const] at hle
    refine (mul_le_mul' le_rfl hle).trans_eq ?_
    rw [mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul]
  have hsum : ∫⁻ ω, ∑' k, F k ω ∂Q ≠ ⊤ := by
    rw [lintegral_tsum fun k => (hFm k).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hint)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hFm) hsum,
    ae_complex_orbit_memLp_on_all_compacts Q hQ f] with ω hω hL
  have h0 : Tendsto (fun k => F k ω) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ k, ‖(⨍ y in openBall x (r k), f (translate y ω)) - f (translate x ω)‖ ≤
      (F k ω).toReal := by
    intro k
    have hV0 : volume (openBall x (r k)) ≠ 0 := (volume_openBall_pos x (hr0 k)).ne'
    have hVt : volume (openBall x (r k)) ≠ ⊤ := (volume_openBall_lt_top x (r k)).ne
    have hfin : IsFiniteMeasure (volume.restrict (openBall x (r k))) :=
      isFiniteMeasure_restrict.2 hVt
    have hi : IntegrableOn (fun y => f (translate y ω)) (openBall x (r k)) := by
      have h2 := (hL _ (isCompact_closedBall x (r k))).mono_measure
        (Measure.restrict_mono (openBall_subset_closedBall x (r k)) le_rfl)
      exact h2.integrable (by norm_num)
    have hVr : volume.real (openBall x (r k)) ≠ 0 :=
      (ENNReal.toReal_pos hV0 hVt).ne'
    have hdiff : (⨍ y in openBall x (r k), f (translate y ω)) - f (translate x ω) =
        (volume.real (openBall x (r k)))⁻¹ •
          ∫ y in openBall x (r k), (f (translate y ω) - f (translate x ω)) := by
      rw [setAverage_eq, integral_sub hi (integrable_const _), setIntegral_const, smul_sub,
        smul_smul, inv_mul_cancel₀ hVr, one_smul]
    have hle : ‖∫ y in openBall x (r k), (f (translate y ω) - f (translate x ω))‖ₑ ≤
        ∫⁻ y in openBall x (r k), g (y, ω) :=
      enorm_integral_le_lintegral_enorm _
    have hgfin : ∫⁻ y in openBall x (r k), g (y, ω) ≠ ⊤ := by
      have h := (hi.sub (integrable_const (f (translate x ω)))).hasFiniteIntegral
      unfold HasFiniteIntegral at h
      exact h.ne
    have hle' := ENNReal.toReal_mono hgfin hle
    rw [toReal_enorm] at hle'
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
    simp only [hF, ENNReal.toReal_mul, ENNReal.toReal_inv]
    exact mul_le_mul_of_nonneg_left hle' (inv_nonneg.2 ENNReal.toReal_nonneg)
  refine squeeze_zero (fun k => norm_nonneg _) hb ?_
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  simpa only [Function.comp_def, ENNReal.toReal_zero] using h1

/-- The square of the norm of a class in complex `L²` is the integral of the squared norm. -/
theorem lp_two_norm_sq_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F : Lp ℂ 2 μ) : ‖F‖ ^ 2 = ∫ y, ‖F y‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  exact integral_congr_ae (ae_of_all _ fun y => inner_self_eq_norm_sq (𝕜 := ℂ) (F y))

/-- The sum of the squared norms of the differences, integrated, through the classes in `L²`. -/
theorem integral_sum_sq_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F H : Fin d → X → ℂ) (hF : ∀ j, MemLp (F j) 2 μ) (hH : ∀ j, MemLp (H j) 2 μ) :
    ∫ y, ∑ j, ‖F j y - H j y‖ ^ 2 ∂μ = ∑ j, ‖(hF j).toLp _ - (hH j).toLp _‖ ^ 2 := by
  have hi : ∀ j, Integrable (fun y => ‖F j y - H j y‖ ^ 2) μ := fun j =>
    ((hF j).sub (hH j)).norm.integrable_sq
  rw [integral_finsetSum _ fun j _ => hi j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lp_two_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub ((hF j).toLp _) ((hH j).toLp _), (hF j).coeFn_toLp,
    (hH j).coeFn_toLp] with y h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

/-- The complex form of the weak derivative identity of a physical `H¹` graph. -/
theorem h1Graph_integral_complex {u : Lp ℂ 2 (volume : Measure (Vec d))}
    {G : Fin d → Lp ℂ 2 (volume : Measure (Vec d))}
    (h : IsPhysicalH1Graph volume (Or.inl rfl) u G) (j : Fin d) {φ : Vec d → ℝ}
    (hφ : IsSpatialTest univ φ) :
    (∫ y, u y * (coordinateDerivative j φ y : ℂ)) = -∫ y, G j y * (φ y : ℂ) := by
  have hcd : Continuous (coordinateDerivative j φ) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcds : HasCompactSupport (coordinateDerivative j φ) :=
    hφ.2.1.fderiv_apply ℝ (unitVector j)
  have hψ : MemLp (fun y => (coordinateDerivative j φ y : ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp hcd).memLp_of_hasCompactSupport
      (hcds.comp_left Complex.ofReal_zero)
  have hψ' : MemLp (fun y => (φ y : ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp hφ.1.continuous).memLp_of_hasCompactSupport
      (hφ.2.1.comp_left Complex.ofReal_zero)
  have hi1 : Integrable (fun y => u y * (coordinateDerivative j φ y : ℂ)) :=
    (Lp.memLp u).integrable_mul hψ
  have hi2 : Integrable (fun y => G j y * (φ y : ℂ)) := (Lp.memLp (G j)).integrable_mul hψ'
  have hre := (h.1 j).2.2 φ hφ
  have him := (h.2 j).2.2 φ hφ
  simp only [Measure.restrict_univ] at hre him
  apply Complex.ext
  · have e1 : (∫ y, u y * (coordinateDerivative j φ y : ℂ)).re =
        ∫ y, (u y).re * coordinateDerivative j φ y := by
      rw [← RCLike.re_eq_complex_re, ← integral_re hi1]
      exact integral_congr_ae (ae_of_all _ fun y => Complex.re_mul_ofReal _ _)
    have e2 : (∫ y, G j y * (φ y : ℂ)).re = ∫ y, (G j y).re * φ y := by
      rw [← RCLike.re_eq_complex_re, ← integral_re hi2]
      exact integral_congr_ae (ae_of_all _ fun y => Complex.re_mul_ofReal _ _)
    rw [Complex.neg_re, e1, e2]
    exact hre
  · have e1 : (∫ y, u y * (coordinateDerivative j φ y : ℂ)).im =
        ∫ y, (u y).im * coordinateDerivative j φ y := by
      rw [← RCLike.im_eq_complex_im, ← integral_im hi1]
      exact integral_congr_ae (ae_of_all _ fun y => Complex.im_mul_ofReal _ _)
    have e2 : (∫ y, G j y * (φ y : ℂ)).im = ∫ y, (G j y).im * φ y := by
      rw [← RCLike.im_eq_complex_im, ← integral_im hi2]
      exact integral_congr_ae (ae_of_all _ fun y => Complex.im_mul_ofReal _ _)
    rw [Complex.neg_im, e1, e2]
    exact him

/-- Bounds for approximating solutions pass to the limit: the value bound holds almost everywhere
in a ball and the gradient bound holds in the unit ball. -/
theorem comparison_limit (x : Vec d) (ρ E1 E2 : ℝ)
    (U : Vec d → ℂ) (Gs : Fin d → Vec d → ℂ)
    (hU : ∀ K : Set (Vec d), IsCompact K → MemLp U 2 (volume.restrict K))
    (hGs : ∀ K : Set (Vec d), IsCompact K → ∀ j, MemLp (Gs j) 2 (volume.restrict K))
    (hweak : ∀ (j : Fin d) (φ : Vec d → ℝ), IsSpatialTest univ φ →
      (∫ y, U y * (coordinateDerivative j φ y : ℂ)) = -∫ y, Gs j y * (φ y : ℂ))
    (v z : ℕ → Lp ℂ 2 (volume : Measure (Vec d)))
    (Z : ℕ → Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (w : Lp ℂ 2 (volume : Measure (Vec d))) (Gw : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hZ : ∀ n, IsPhysicalH1Graph volume (Or.inl rfl) (z n) (Z n))
    (hv : ∀ K : Set (Vec d), IsCompact K →
      Tendsto (fun n => eLpNorm (fun y => v n y - U y) 2 (volume.restrict K)) atTop (𝓝 0))
    (hzv : ∀ r ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ y,
      euclideanNorm (y - x) < r → ‖z n y - v n y‖ ≤ ε)
    (hval : ∀ᶠ n in atTop, ∀ᵐ y, euclideanNorm (y - x) < ρ / 8 → ‖z n y - w y‖ ≤ E1)
    (hgrad : ∀ᶠ n in atTop,
      Real.sqrt (∫ y in openBall x 1, ∑ j, ‖Z n j y - Gw j y‖ ^ 2) ≤ E2)
    (hcau : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      Real.sqrt (∫ y in openBall x 1, ∑ j, ‖Z n j y - Z m j y‖ ^ 2) ≤ ε) :
    (∀ᵐ y, euclideanNorm (y - x) < ρ / 8 → ‖U y - w y‖ ≤ E1) ∧
      Real.sqrt (∫ y in openBall x 1, ∑ j, ‖Gs j y - Gw j y‖ ^ 2) ≤ E2 := by
  -- the approximations converge in `L²` on every ball
  have hzU : ∀ r : ℝ,
      Tendsto (fun n => eLpNorm (fun y => z n y - U y) 2 (volume.restrict (openBall x r)))
        atTop (𝓝 0) := by
    intro r
    set ν := volume.restrict (openBall x r) with hν
    have hfin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (volume_openBall_lt_top x r).ne
    have hsub : ν ≤ volume.restrict (Metric.closedBall x r) :=
      Measure.restrict_mono (openBall_subset_closedBall x r) le_rfl
    have hUm : AEStronglyMeasurable U ν :=
      ((hU _ (isCompact_closedBall x r)).mono_measure hsub).aestronglyMeasurable
    have hvU : Tendsto (fun n => eLpNorm (fun y => v n y - U y) 2 ν) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hv _ (isCompact_closedBall x r)) (fun _ => zero_le) fun _ => eLpNorm_mono_measure _ hsub
    have hzv' : Tendsto (fun n => eLpNorm (fun y => z n y - v n y) 2 ν) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      have hC : ν univ ^ (2 : ℝ≥0∞).toReal⁻¹ ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
      have ht : Tendsto (fun δ : ℝ => ν univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal δ)
          (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
          simpa using (ENNReal.tendsto_ofReal (tendsto_id (α := ℝ) (x := 𝓝 0))).mono_left
            nhdsWithin_le_nhds
        simpa using ENNReal.Tendsto.const_mul h0 (Or.inr hC)
      obtain ⟨δ, hδε, hδ⟩ := ((ht.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
      filter_upwards [hzv r δ hδ] with n hn
      refine (eLpNorm_le_of_ae_bound
        ((Lp.aestronglyMeasurable (z n)).restrict.sub
          (Lp.aestronglyMeasurable (v n)).restrict) (C := δ) ?_).trans hδε.le
      rw [ae_restrict_iff' (isOpen_openBall x r).measurableSet]
      filter_upwards [hn] with y hy hmem
      exact hy hmem
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hzv'.add hvU) (fun _ => zero_le) fun n => ?_
    have he : (fun y => z n y - U y) =
        (fun y => z n y - v n y) + fun y => v n y - U y := by
      funext y
      simp only [Pi.add_apply]
      ring
    rw [he]
    exact eLpNorm_add_le (by norm_num)
  constructor
  · -- the value bound
    set ν := volume.restrict (openBall x (ρ / 8)) with hν
    have hsub : ν ≤ volume.restrict (Metric.closedBall x (ρ / 8)) :=
      Measure.restrict_mono (openBall_subset_closedBall x _) le_rfl
    have hUm : AEStronglyMeasurable U ν :=
      ((hU _ (isCompact_closedBall x _)).mono_measure hsub).aestronglyMeasurable
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (hzU _)).exists_seq_tendsto_ae
    obtain ⟨N, hN⟩ := eventually_atTop.1 hval
    have hb : ∀ᵐ y ∂ν, ∀ k, N ≤ k → ‖z (ns k) y - w y‖ ≤ E1 := by
      rw [ae_all_iff]
      intro k
      by_cases hk : N ≤ k
      · rw [hν, ae_restrict_iff' (isOpen_openBall x _).measurableSet]
        filter_upwards [hN (ns k) (hk.trans (hns.id_le k))] with y hy hmem _
        exact hy hmem
      · exact ae_of_all _ fun _ h => absurd h hk
    have hres : ∀ᵐ y ∂ν, ‖U y - w y‖ ≤ E1 := by
      filter_upwards [hae, hb] with y hy hyb
      refine le_of_tendsto (hy.sub_const (w y)).norm ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      exact hyb k hk
    rw [hν, ae_restrict_iff' (isOpen_openBall x _).measurableSet] at hres
    exact hres
  · -- the gradient bound
    set ν := volume.restrict (openBall x 1) with hν
    have hfin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (volume_openBall_lt_top x 1).ne
    have hsub : ν ≤ volume.restrict (Metric.closedBall x 1) :=
      Measure.restrict_mono (openBall_subset_closedBall x 1) le_rfl
    have hZm : ∀ n j, MemLp (Z n j) 2 ν := fun n j => (Lp.memLp (Z n j)).restrict _
    have hGwm : ∀ j, MemLp (Gw j) 2 ν := fun j => (Lp.memLp (Gw j)).restrict _
    have hGsm : ∀ j, MemLp (Gs j) 2 ν := fun j =>
      (hGs _ (isCompact_closedBall x 1) j).mono_measure hsub
    have hUm : MemLp U 2 ν := (hU _ (isCompact_closedBall x 1)).mono_measure hsub
    set h : ℕ → Fin d → Lp ℂ 2 ν := fun n j => (hZm n j).toLp _ with hh
    have hcauchy : ∀ j, CauchySeq (fun n => h n j) := by
      intro j
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hcau (ε / 2) (by positivity)
      refine ⟨N, fun n hn m hm => ?_⟩
      have h1 := hN n hn m hm
      rw [integral_sum_sq_eq (fun j y => Z n j y) (fun j y => Z m j y) (hZm n) (hZm m),
        Real.sqrt_le_left (by positivity)] at h1
      have h2 : ‖h n j - h m j‖ ^ 2 ≤ (ε / 2) ^ 2 :=
        (Finset.single_le_sum (f := fun j => ‖h n j - h m j‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)).trans h1
      have h3 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2
      rw [dist_eq_norm]
      linarith
    choose H hH using fun j => cauchySeq_tendsto_of_complete (hcauchy j)
    have hHG : ∀ j, (H j : Vec d → ℂ) =ᵐ[ν] Gs j := by
      intro j
      have hint : LocallyIntegrableOn (fun y => H j y - Gs j y) (openBall x 1) volume := by
        have : IntegrableOn (fun y => H j y - Gs j y) (openBall x 1) volume :=
          (((Lp.memLp (H j)).sub (hGsm j)).integrable (by norm_num))
        exact this.locallyIntegrableOn
      have hzero : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ openBall x 1 → ∫ y, φ y • (H j y - Gs j y) = 0 := by
        intro φ hφs hφc hφt
        have hφ : IsSpatialTest univ φ := ⟨hφs, hφc, subset_univ _⟩
        have hcd : Continuous (coordinateDerivative j φ) :=
          (hφs.continuous_fderiv (by simp)).clm_apply continuous_const
        have hcds : HasCompactSupport (coordinateDerivative j φ) :=
          hφc.fderiv_apply ℝ (unitVector j)
        have hout : ∀ y ∉ openBall x 1, φ y = 0 := fun y hy =>
          image_eq_zero_of_notMem_tsupport fun h' => hy (hφt h')
        have hout' : ∀ y ∉ openBall x 1, coordinateDerivative j φ y = 0 := by
          intro y hy
          have : y ∉ tsupport φ := fun h' => hy (hφt h')
          unfold coordinateDerivative
          rw [fderiv_of_notMem_tsupport ℝ this]
          rfl
        have hres : ∀ (F : Vec d → ℂ) (ψ : Vec d → ℝ), (∀ y ∉ openBall x 1, ψ y = 0) →
            ∫ y, F y * (ψ y : ℂ) = ∫ y, F y * (ψ y : ℂ) ∂ν := by
          intro F ψ hψ
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
          rw [hψ y hy]
          simp
        have hφ2 : MemLp (fun y => (φ y : ℂ)) 2 ν :=
          ((Complex.continuous_ofReal.comp hφs.continuous).memLp_of_hasCompactSupport
            (hφc.comp_left Complex.ofReal_zero)).restrict _
        have hψ2 : MemLp (fun y => (coordinateDerivative j φ y : ℂ)) 2 ν :=
          ((Complex.continuous_ofReal.comp hcd).memLp_of_hasCompactSupport
            (hcds.comp_left Complex.ofReal_zero)).restrict _
        -- pairing with a fixed square integrable function is continuous in `L²`
        have hpair : ∀ (ψ : Vec d → ℂ) (hψ : MemLp ψ 2 ν) (F : ℕ → Lp ℂ 2 ν) (F' : Lp ℂ 2 ν),
            Tendsto F atTop (𝓝 F') →
            Tendsto (fun n => ∫ y, F n y * ψ y ∂ν) atTop (𝓝 (∫ y, F' y * ψ y ∂ν)) := by
          intro ψ hψ F F' hF
          have hconj : MemLp (fun y => starRingEnd ℂ (ψ y)) 2 ν := hψ.star
          have he : ∀ E : Lp ℂ 2 ν,
              (∫ y, E y * ψ y ∂ν) = inner ℂ (hconj.toLp _) E := by
            intro E
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hconj.coeFn_toLp] with y hy
            rw [hy, RCLike.inner_apply, Complex.conj_conj]
          simp only [he]
          exact tendsto_const_nhds.inner hF
        have h1 := hpair _ hφ2 (fun n => h n j) (H j) (hH j)
        have hzL : Tendsto (fun n => ((Lp.memLp (z n)).restrict (openBall x 1)).toLp _) atTop
            (𝓝 (hUm.toLp _)) := by
          refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n y => z n y)
            (fun n => (Lp.memLp (z n)).restrict (openBall x 1)) U hUm).2 ?_
          exact hzU 1
        have h2 := hpair _ hψ2 _ _ hzL
        have e1 : ∀ n, ∫ y, h n j y * (φ y : ℂ) ∂ν = ∫ y, Z n j y * (φ y : ℂ) := by
          intro n
          rw [hres _ φ hout]
          refine integral_congr_ae ?_
          filter_upwards [(hZm n j).coeFn_toLp] with y hy
          simp only [hh, hy]
        have e2 : ∀ n, ∫ y, ((Lp.memLp (z n)).restrict (openBall x 1)).toLp _ y *
              (coordinateDerivative j φ y : ℂ) ∂ν =
            ∫ y, z n y * (coordinateDerivative j φ y : ℂ) := by
          intro n
          rw [hres _ _ hout']
          refine integral_congr_ae ?_
          filter_upwards [((Lp.memLp (z n)).restrict (openBall x 1)).coeFn_toLp] with y hy
          rw [hy]
        have e3 : ∫ y, hUm.toLp _ y * (coordinateDerivative j φ y : ℂ) ∂ν =
            ∫ y, U y * (coordinateDerivative j φ y : ℂ) := by
          rw [hres _ _ hout']
          refine integral_congr_ae ?_
          filter_upwards [hUm.coeFn_toLp] with y hy
          rw [hy]
        simp only [e1] at h1
        simp only [e2, e3] at h2
        have h3 : Tendsto (fun n => ∫ y, Z n j y * (φ y : ℂ)) atTop
            (𝓝 (-∫ y, U y * (coordinateDerivative j φ y : ℂ))) := by
          refine h2.neg.congr fun n => ?_
          rw [h1Graph_integral_complex (hZ n) j hφ, neg_neg]
        have h4 := tendsto_nhds_unique h1 h3
        rw [hweak j φ hφ, neg_neg, hres _ φ hout] at h4
        have hi1 : Integrable (fun y => H j y * (φ y : ℂ)) ν := (Lp.memLp (H j)).integrable_mul hφ2
        have hi2 : Integrable (fun y => Gs j y * (φ y : ℂ)) ν := (hGsm j).integrable_mul hφ2
        have h5 : ∫ y, (H j y - Gs j y) * (φ y : ℂ) ∂ν = 0 := by
          simp only [sub_mul]
          rw [integral_sub hi1 hi2, h4, sub_self]
        rw [← hres _ φ hout] at h5
        rw [← h5]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [Complex.real_smul, mul_comm]
      have hae := (isOpen_openBall x 1).ae_eq_zero_of_integral_contDiff_smul_eq_zero hint hzero
      exact (ae_restrict_iff' (isOpen_openBall x 1).measurableSet).2
        (hae.mono fun y hy hmem => sub_eq_zero.1 (hy hmem))
    have hlim : Tendsto (fun n => Real.sqrt (∑ j, ‖h n j - (hGwm j).toLp _‖ ^ 2)) atTop
        (𝓝 (Real.sqrt (∑ j, ‖H j - (hGwm j).toLp _‖ ^ 2))) :=
      (tendsto_finsetSum _ fun j _ => ((hH j).sub_const _).norm.pow 2).sqrt
    have hfinal : Real.sqrt (∑ j, ‖H j - (hGwm j).toLp _‖ ^ 2) ≤ E2 := by
      refine le_of_tendsto hlim ?_
      filter_upwards [hgrad] with n hn
      rwa [integral_sum_sq_eq (fun j y => Z n j y) (fun j y => Gw j y) (hZm n) hGwm] at hn
    have hHm : ∀ j, (hGsm j).toLp _ = H j := fun j =>
      Lp.ext ((hGsm j).coeFn_toLp.trans (hHG j).symm)
    rw [integral_sum_sq_eq Gs (fun j y => Gw j y) hGsm hGwm]
    simp only [hHm]
    exact hfinal

end EinsteinFull.Dec19
