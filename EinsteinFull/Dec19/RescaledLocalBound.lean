import EinsteinFull.Dec19.WeightedEnergyOnBall
import EinsteinFull.Dec19.LocalMaximumInBall
import EinsteinFull.Work.W6.SamplewiseTemporalFubiniProof

/-!
# Local maximum principle on a small ball

A solution of the forward equation, or of its transpose, in a ball of radius `r`
and on a time window of length `4Λr²` is rescaled to the unit cylinder. The local
maximum principle there bounds it pointwise at the final time by its `L²` norms
on the window.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace EinsteinFull

open EinsteinRelation

variable {d : ℕ}

theorem euclideanNorm_eq_norm_toLp (z : Vec d) : euclideanNorm z = ‖WithLp.toLp 2 z‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold euclideanNorm euclideanSq dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

theorem euclideanNorm_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) (z : Vec d) :
    euclideanNorm (r • z) = r * euclideanNorm z := by
  rw [euclideanNorm_eq_norm_toLp, euclideanNorm_eq_norm_toLp, WithLp.toLp_smul, norm_smul,
    Real.norm_of_nonneg hr]

theorem mem_euclideanBall_iff_euclideanNorm_lt (x c : Vec d) {R : ℝ} (hR : 0 < R) :
    x ∈ PDE.euclideanBall c R ↔ euclideanNorm (x - c) < R := by
  have h : PDE.euclideanSqDist x c = euclideanSq (x - c) := by
    simp only [PDE.euclideanSqDist, PDE.vecNormSq, PDE.vecDot, euclideanSq, dot]
  change PDE.euclideanSqDist x c < R ^ 2 ↔ _
  rw [h]
  unfold euclideanNorm
  rw [Real.sqrt_lt' hR]

theorem affine_mem_euclideanBall_iff (y₀ x : Vec d) {r : ℝ} (hr : 0 < r) :
    y₀ + r • x ∈ PDE.euclideanBall y₀ r ↔ x ∈ PDE.euclideanBall (0 : Vec d) 1 := by
  rw [mem_euclideanBall_iff_euclideanNorm_lt _ _ hr,
    mem_euclideanBall_iff_euclideanNorm_lt _ _ one_pos, add_sub_cancel_left, sub_zero,
    euclideanNorm_smul_of_nonneg hr.le]
  exact ⟨fun h => lt_of_mul_lt_mul_left (by rwa [mul_one]) hr.le,
    fun h => by simpa only [mul_one] using mul_lt_mul_of_pos_left h hr⟩

theorem integral_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y₀ : Vec d) {r : ℝ} (hr : 0 < r) (f : Vec d → E) :
    (∫ x, f (y₀ + r • x)) = (r ^ d)⁻¹ • ∫ y, f y := by
  rw [Measure.integral_comp_smul volume (fun z => f (y₀ + z)) r,
    integral_add_left_eq_self f y₀, Module.finrank_fin_fun,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le d))]

theorem indicator_comp_affine {E : Type*} [Zero E]
    (y₀ : Vec d) {r : ℝ} (hr : 0 < r) (f : Vec d → E) :
    (PDE.euclideanBall (0 : Vec d) 1).indicator (fun x => f (y₀ + r • x)) =
      fun x => (PDE.euclideanBall y₀ r).indicator f (y₀ + r • x) := by
  classical
  funext x
  simp only [Set.indicator_apply, affine_mem_euclideanBall_iff y₀ x hr]

theorem setIntegral_ball_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y₀ : Vec d) {r : ℝ} (hr : 0 < r) (f : Vec d → E) :
    (∫ x in PDE.euclideanBall (0 : Vec d) 1, f (y₀ + r • x)) =
      (r ^ d)⁻¹ • ∫ y in PDE.euclideanBall y₀ r, f y := by
  rw [← integral_indicator (PDE.isOpen_euclideanBall _ _).measurableSet,
    ← integral_indicator (PDE.isOpen_euclideanBall _ _).measurableSet,
    indicator_comp_affine y₀ hr f]
  exact integral_comp_affine y₀ hr _

theorem integrableOn_ball_comp_affine {E : Type*} [NormedAddCommGroup E]
    (y₀ : Vec d) {r : ℝ} (hr : 0 < r) {f : Vec d → E}
    (hf : IntegrableOn f (PDE.euclideanBall y₀ r)) :
    IntegrableOn (fun x => f (y₀ + r • x)) (PDE.euclideanBall (0 : Vec d) 1) := by
  rw [← integrable_indicator_iff (PDE.isOpen_euclideanBall _ _).measurableSet,
    indicator_comp_affine y₀ hr f]
  have h := (hf.integrable_indicator (PDE.isOpen_euclideanBall _ _).measurableSet).comp_add_left y₀
  exact h.comp_smul hr.ne'

theorem quasiMeasurePreserving_affine (b : Vec d) {c : ℝ} (hc : c ≠ 0) :
    Measure.QuasiMeasurePreserving (fun x : Vec d => b + c • x) volume volume := by
  have h1 : Measure.QuasiMeasurePreserving (fun x : Vec d => c • x) volume volume := by
    refine ⟨measurable_const_smul c, ?_⟩
    rw [Measure.map_addHaar_smul volume hc]
    exact Measure.smul_absolutelyContinuous
  exact (measurePreserving_add_left volume b).quasiMeasurePreserving.comp h1

theorem memLp_two_ball_comp_affine (y₀ : Vec d) {r : ℝ} (hr : 0 < r) {f : Vec d → ℂ}
    (hf : MemLp f 2 (volume.restrict (PDE.euclideanBall y₀ r))) :
    MemLp (fun x => f (y₀ + r • x)) 2
      (volume.restrict (PDE.euclideanBall (0 : Vec d) 1)) := by
  have hq := quasiMeasurePreserving_affine y₀ hr.ne'
  have hm : AEStronglyMeasurable (fun x => f (y₀ + r • x))
      (volume.restrict (PDE.euclideanBall (0 : Vec d) 1)) := by
    refine hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      ⟨hq.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
    rw [Measure.map_apply hq.measurable hs,
      Measure.restrict_apply (hq.measurable hs)]
    rw [Measure.restrict_apply hs] at h0
    have he : (fun x : Vec d => y₀ + r • x) ⁻¹' s ∩ PDE.euclideanBall (0 : Vec d) 1 =
        (fun x : Vec d => y₀ + r • x) ⁻¹' (s ∩ PDE.euclideanBall y₀ r) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, affine_mem_euclideanBall_iff y₀ x hr]
    rw [he]
    exact hq.preimage_null h0
  rw [memLp_two_iff_integrable_sq_norm hm]
  exact integrableOn_ball_comp_affine y₀ hr (f := fun y => ‖f y‖ ^ 2)
    (hf.integrable_norm_pow two_ne_zero)

/-- The square of the `L²` norm is the integral of the square. -/
theorem sq_norm_Lp_two {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h : inner ℂ f f = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_self_eq_norm_sq_to_K]
    norm_num
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  rw [← h2]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm

theorem setIntegral_sq_norm_le (f : Lp ℂ 2 (volume : Measure (Vec d))) (S : Set (Vec d)) :
    (∫ x in S, ‖f x‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  rw [sq_norm_Lp_two f]
  exact setIntegral_le_integral ((Lp.memLp f).integrable_norm_pow two_ne_zero)
    (Eventually.of_forall fun _ => by positivity)

/-- A jointly measurable function with uniformly square integrable time slices
is square integrable on the cylinder. -/
theorem memLp_two_cylinder_of_slices (U : Set (Vec d)) (F : Vec d × ℝ → ℂ)
    (hF : Measurable F) (M : ℝ)
    (h : ∀ τ ∈ Ioc (-1 : ℝ) 0, MemLp (fun x => F (x, τ)) 2 (volume.restrict U) ∧
      (∫ x in U, ‖F (x, τ)‖ ^ 2) ≤ M) :
    MemLp F 2 (volume.restrict (U ×ˢ Ioc (-1 : ℝ) 0)) ∧
      (∫ z in U ×ˢ Ioc (-1 : ℝ) 0, ‖F z‖ ^ 2) ≤ M := by
  have hsplit : (volume.restrict (U ×ˢ Ioc (-1 : ℝ) 0) : Measure (Vec d × ℝ)) =
      (volume.restrict U).prod (volume.restrict (Ioc (-1 : ℝ) 0)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  haveI : IsFiniteMeasure (volume.restrict (Ioc (-1 : ℝ) 0)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  rw [hsplit]
  have hsq : AEStronglyMeasurable (fun z => ‖F z‖ ^ 2)
      ((volume.restrict U).prod (volume.restrict (Ioc (-1 : ℝ) 0))) :=
    (hF.norm.pow_const 2).aestronglyMeasurable
  have hmem : ∀ᵐ τ ∂volume.restrict (Ioc (-1 : ℝ) 0),
      Integrable (fun x => ‖F (x, τ)‖ ^ 2) (volume.restrict U) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ =>
      (h τ hτ).1.integrable_norm_pow two_ne_zero
  have hout : Integrable (fun τ => ∫ x in U, ‖‖F (x, τ)‖ ^ 2‖)
      (volume.restrict (Ioc (-1 : ℝ) 0)) := by
    refine Integrable.mono' (integrable_const M)
      (hsq.norm.prod_swap.integral_prod_right') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have he : (∫ x in U, ‖‖F (x, τ)‖ ^ 2‖) = ∫ x in U, ‖F (x, τ)‖ ^ 2 := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact Real.norm_of_nonneg (by positivity)
    rw [he, Real.norm_of_nonneg (integral_nonneg fun x => by positivity)]
    exact (h τ hτ).2
  have hint : Integrable (fun z => ‖F z‖ ^ 2)
      ((volume.restrict U).prod (volume.restrict (Ioc (-1 : ℝ) 0))) :=
    (integrable_prod_iff' hsq).mpr ⟨hmem, hout⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr hint, ?_⟩
  rw [integral_prod_symm _ hint]
  calc (∫ τ in Ioc (-1 : ℝ) 0, ∫ x in U, ‖F (x, τ)‖ ^ 2)
      ≤ ∫ _ in Ioc (-1 : ℝ) 0, M := by
        refine integral_mono_ae hint.integral_prod_right (integrable_const M) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        exact (h τ hτ).2
    _ = M := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num)]
        norm_num

/-- A compactly supported `C¹` function and its classical derivatives form a
physical weak graph. -/
theorem physicalH1Graph_of_contDiff (f : Vec d → ℝ) (hf : ContDiff ℝ 1 f)
    (v : Lp ℂ 2 (volume : Measure (Vec d)))
    (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hv : (fun x => v x) =ᵐ[volume] fun x => (f x : ℂ))
    (hJ : ∀ j, (fun x => J j x) =ᵐ[volume] fun x => (coordinateDerivative j f x : ℂ)) :
    IsPhysicalH1Graph volume (Or.inl rfl) v J := by
  rw [isPhysicalH1Graph_iff_representatives volume (Or.inl rfl) v J _ _ hv hJ]
  constructor
  · intro j
    simpa only [Complex.ofReal_re] using hasWeakPartialDerivative_of_contDiff j f hf
  · intro j
    have h := hasWeakPartialDerivative_of_contDiff j (fun _ : Vec d => (0 : ℝ))
      contDiff_const
    have h0 : coordinateDerivative j (fun _ : Vec d => (0 : ℝ)) = fun _ => (0 : ℝ) := by
      funext x
      simp [coordinateDerivative]
    rw [h0] at h
    simpa only [Complex.ofReal_im] using h

/-- Norm bound for a square integrable function bounded on a set and vanishing
outside it. -/
theorem Lp_two_norm_le_of_ae_bound_on (f : Lp ℂ 2 (volume : Measure (Vec d)))
    {K : Set (Vec d)} (hK : MeasurableSet K) (hKf : volume K ≠ ⊤) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ y ∂volume, ‖f y‖ ≤ K.indicator (fun _ => c) y) :
    ‖f‖ ≤ c * Real.sqrt (volume.real K) := by
  set g : Lp ℂ 2 (volume : Measure (Vec d)) := indicatorConstLp 2 hK hKf (c : ℂ) with hg
  have hle : ‖f‖ ≤ ‖g‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    have hgc : (fun x => g x) =ᵐ[volume] K.indicator (fun _ => (c : ℂ)) :=
      indicatorConstLp_coeFn
    filter_upwards [h, hgc] with y hy hgy
    rw [hgy]
    refine hy.trans (le_of_eq ?_)
    by_cases hyK : y ∈ K
    · rw [indicator_of_mem hyK, indicator_of_mem hyK, Complex.norm_real,
        Real.norm_of_nonneg hc]
    · rw [indicator_of_notMem hyK, indicator_of_notMem hyK, norm_zero]
  refine hle.trans (le_of_eq ?_)
  rw [hg, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, Complex.norm_real,
    Real.norm_of_nonneg hc, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]

/-- The time slice of a compactly supported continuous function, in `L²`. -/
theorem memLp_two_time_slice (g : Vec d × ℝ → ℝ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (τ : ℝ) :
    MemLp (fun y => (g (y, τ) : ℂ)) 2 (volume : Measure (Vec d)) := by
  have hc : Continuous fun y : Vec d => (g (y, τ) : ℂ) :=
    Complex.continuous_ofReal.comp (hg.comp (continuous_id.prodMk continuous_const))
  refine hc.memLp_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (hgc.isCompact.image continuous_fst) ?_
  intro y hy
  refine ⟨(y, τ), subset_tsupport _ ?_, rfl⟩
  intro h0
  exact hy (by simp only [h0, Complex.ofReal_zero])

/-- The time slices of a compactly supported `C¹` function form a differentiable
path in `L²`, with continuous derivative. -/
theorem hasDerivAt_Lp_time_slice (Φ : Vec d × ℝ → ℝ) (hΦ : ContDiff ℝ 1 Φ)
    (hcs : HasCompactSupport Φ) (V V' : ℝ → Lp ℂ 2 (volume : Measure (Vec d)))
    (hV : ∀ τ, (fun y => V τ y) =ᵐ[volume] fun y => (Φ (y, τ) : ℂ))
    (hV' : ∀ τ, (fun y => V' τ y) =ᵐ[volume] fun y => (fderiv ℝ Φ (y, τ) (0, 1) : ℂ)) :
    (∀ τ, HasDerivAt V (V' τ) τ) ∧ Continuous V' := by
  set D : Vec d × ℝ → ℝ := fun p => fderiv ℝ Φ p (0, 1) with hD
  have hDc : Continuous D :=
    (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDcs : HasCompactSupport D := hcs.fderiv_apply (𝕜 := ℝ) (0, 1)
  have hDu : UniformContinuous D := hDcs.uniformContinuous_of_continuous hDc
  set K : Set (Vec d) := Prod.fst '' tsupport Φ with hK
  have hKc : IsCompact K := hcs.isCompact.image continuous_fst
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hKf : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have hΦ0 : ∀ y ∉ K, ∀ τ, Φ (y, τ) = 0 := by
    intro y hy τ
    by_contra h
    exact hy ⟨(y, τ), subset_tsupport _ h, rfl⟩
  have hD0 : ∀ y ∉ K, ∀ τ, D (y, τ) = 0 := by
    intro y hy τ
    have hn : (y, τ) ∉ tsupport Φ := fun h => hy ⟨(y, τ), h, rfl⟩
    simp only [hD, fderiv_of_notMem_tsupport (𝕜 := ℝ) hn, zero_apply]
  set S : ℝ := Real.sqrt (volume.real K) + 1 with hS
  have hS0 : 0 < S := by positivity
  have hsmall : ∀ ε > 0, ∃ δ > 0, ∀ τ τ' : ℝ, |τ' - τ| < δ → ∀ y,
      |D (y, τ') - D (y, τ)| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hDu ε hε
    refine ⟨δ, hδ, fun τ τ' hτ y => ?_⟩
    have hdist : dist ((y, τ') : Vec d × ℝ) (y, τ) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hδ hτ
    have := h hdist
    rw [Real.dist_eq] at this
    exact this.le
  have hcont : Continuous V' := by
    rw [Metric.continuous_iff]
    intro τ ε hε
    obtain ⟨δ, hδ, h⟩ := hsmall (ε / (2 * S)) (by positivity)
    refine ⟨δ, hδ, fun τ' hτ' => ?_⟩
    rw [Real.dist_eq] at hτ'
    rw [dist_eq_norm]
    have hb : ‖V' τ' - V' τ‖ ≤ ε / (2 * S) * Real.sqrt (volume.real K) := by
      refine Lp_two_norm_le_of_ae_bound_on _ hKm hKf (by positivity) ?_
      filter_upwards [hV' τ', hV' τ, Lp.coeFn_sub (V' τ') (V' τ)] with y h1 h2 h3
      rw [h3, Pi.sub_apply, h1, h2]
      by_cases hy : y ∈ K
      · rw [indicator_of_mem hy, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact h τ τ' hτ' y
      · rw [indicator_of_notMem hy]
        have a1 : fderiv ℝ Φ (y, τ') (0, 1) = 0 := hD0 y hy τ'
        have a2 : fderiv ℝ Φ (y, τ) (0, 1) = 0 := hD0 y hy τ
        rw [a1, a2, sub_self, norm_zero]
    refine lt_of_le_of_lt hb ?_
    have hle : Real.sqrt (volume.real K) ≤ S := by rw [hS]; linarith
    calc ε / (2 * S) * Real.sqrt (volume.real K) ≤ ε / (2 * S) * S :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  refine ⟨fun τ => ?_, hcont⟩
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, h⟩ := hsmall (c / S) (by positivity)
  filter_upwards [Metric.ball_mem_nhds τ hδ] with τ' hτ'
  rw [Metric.mem_ball, Real.dist_eq] at hτ'
  have hpt : ∀ y, |Φ (y, τ') - Φ (y, τ) - (τ' - τ) * D (y, τ)| ≤
      c / S * |τ' - τ| := by
    intro y
    have hder : ∀ θ : ℝ, HasDerivAt (fun θ => Φ (y, θ) - θ * D (y, τ))
        (D (y, θ) - D (y, τ)) θ := by
      intro θ
      have h1 : HasDerivAt (fun θ => Φ (y, θ)) (D (y, θ)) θ :=
        ((hΦ.differentiable one_ne_zero) (y, θ)).hasFDerivAt.comp_hasDerivAt θ
          ((hasDerivAt_const θ y).prodMk (hasDerivAt_id θ))
      have h2 : HasDerivAt (fun θ => θ * D (y, τ)) (D (y, τ)) θ := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id θ).mul_const (D (y, τ))
      exact h1.sub h2
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun θ => Φ (y, θ) - θ * D (y, τ)) (f' := fun θ => D (y, θ) - D (y, τ))
      (s := uIcc τ τ') (x := τ) (y := τ') (C := c / S)
      (fun θ _ => (hder θ).hasDerivWithinAt)
      (fun θ hθ => by
        rw [Real.norm_eq_abs]
        refine h τ θ (lt_of_le_of_lt ?_ hτ') y
        exact abs_sub_left_of_mem_uIcc hθ)
      (convex_uIcc τ τ') left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs] at hm
    refine le_trans (le_of_eq ?_) hm
    congr 1
    ring
  have hb : ‖V τ' - V τ - (τ' - τ) • V' τ‖ ≤
      c / S * |τ' - τ| * Real.sqrt (volume.real K) := by
    refine Lp_two_norm_le_of_ae_bound_on _ hKm hKf (by positivity) ?_
    filter_upwards [hV τ', hV τ, hV' τ, Lp.coeFn_sub (V τ') (V τ),
      Lp.coeFn_sub (V τ' - V τ) ((τ' - τ) • V' τ),
      Lp.coeFn_smul (τ' - τ) (V' τ)] with y h1 h2 h3 h4 h5 h6
    rw [h5, Pi.sub_apply, h4, h6, Pi.sub_apply, Pi.smul_apply, h1, h2, h3,
      Complex.real_smul]
    have he : ((Φ (y, τ') : ℂ) - (Φ (y, τ) : ℂ) -
        ((τ' - τ : ℝ) : ℂ) * (fderiv ℝ Φ (y, τ) (0, 1) : ℂ)) =
        ((Φ (y, τ') - Φ (y, τ) - (τ' - τ) * D (y, τ) : ℝ) : ℂ) := by
      simp only [hD]
      push_cast
      ring
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact hpt y
    · rw [indicator_of_notMem hy, hΦ0 y hy, hΦ0 y hy, hD0 y hy]
      simp
  refine le_trans hb ?_
  rw [Real.norm_eq_abs]
  have hle : Real.sqrt (volume.real K) ≤ S := by rw [hS]; linarith
  calc c / S * |τ' - τ| * Real.sqrt (volume.real K) ≤ c / S * |τ' - τ| * S :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = c * |τ' - τ| := by field_simp

/-- The test function on the unit cylinder, moved to the cylinder of radius `r`
about `y₀` in the space variable. -/
def movedTest (y₀ : Vec d) (r : ℝ) (ψ : Vec d × ℝ → ℝ) : Vec d × ℝ → ℝ :=
  fun p => ψ (r⁻¹ • (p.1 - y₀), p.2)

theorem movedTest_affine (y₀ : Vec d) {r : ℝ} (hr : r ≠ 0) (ψ : Vec d × ℝ → ℝ)
    (x : Vec d) (τ : ℝ) : movedTest y₀ r ψ (y₀ + r • x, τ) = ψ (x, τ) := by
  simp only [movedTest, add_sub_cancel_left, inv_smul_smul₀ hr]

theorem hasFDerivAt_movedTest (y₀ : Vec d) (r : ℝ) {ψ : Vec d × ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (p : Vec d × ℝ) :
    HasFDerivAt (movedTest y₀ r ψ)
      ((fderiv ℝ ψ (r⁻¹ • (p.1 - y₀), p.2)).comp
        ((r⁻¹ • ContinuousLinearMap.fst ℝ (Vec d) ℝ).prod
          (ContinuousLinearMap.snd ℝ (Vec d) ℝ))) p := by
  have hM : HasFDerivAt (fun q : Vec d × ℝ => (r⁻¹ • (q.1 - y₀), q.2))
      ((r⁻¹ • ContinuousLinearMap.fst ℝ (Vec d) ℝ).prod
        (ContinuousLinearMap.snd ℝ (Vec d) ℝ)) p :=
    ((hasFDerivAt_fst.sub_const y₀).const_smul r⁻¹).prodMk hasFDerivAt_snd
  exact ((hψ.differentiable one_ne_zero) _).hasFDerivAt.comp p hM

theorem contDiff_movedTest (y₀ : Vec d) (r : ℝ) {ψ : Vec d × ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) : ContDiff ℝ 1 (movedTest y₀ r ψ) :=
  hψ.comp (((contDiff_fst.sub contDiff_const).const_smul r⁻¹).prodMk contDiff_snd)

theorem hasCompactSupport_movedTest (y₀ : Vec d) {r : ℝ} (hr : r ≠ 0)
    {ψ : Vec d × ℝ → ℝ} (hψ : HasCompactSupport ψ) :
    HasCompactSupport (movedTest y₀ r ψ) := by
  have e : movedTest y₀ r ψ = ψ ∘ ((((Homeomorph.addRight (-y₀)).trans
      (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr))).prodCongr (Homeomorph.refl ℝ)) :
        Vec d × ℝ ≃ₜ Vec d × ℝ) := by
    funext p
    change ψ (r⁻¹ • (p.1 - y₀), p.2) = ψ (r⁻¹ • (p.1 + -y₀), p.2)
    rw [← sub_eq_add_neg]
  rw [e]
  exact hψ.comp_homeomorph _

theorem fderiv_movedTest_time (y₀ : Vec d) {r : ℝ} (hr : r ≠ 0) {ψ : Vec d × ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (x : Vec d) (τ : ℝ) :
    fderiv ℝ (movedTest y₀ r ψ) (y₀ + r • x, τ) (0, 1) = fderiv ℝ ψ (x, τ) (0, 1) := by
  rw [(hasFDerivAt_movedTest y₀ r hψ _).fderiv]
  simp [inv_smul_smul₀ hr]

theorem coordinateDerivative_movedTest (y₀ : Vec d) {r : ℝ} (hr : r ≠ 0)
    {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (j : Fin d) (x : Vec d) (τ : ℝ) :
    coordinateDerivative j (fun y => movedTest y₀ r ψ (y, τ)) (y₀ + r • x) =
      r⁻¹ * PDE.parSpaceGrad ψ (x, τ) j := by
  have h := (hasFDerivAt_movedTest y₀ r hψ (y₀ + r • x, τ)).comp (y₀ + r • x)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (y₀ + r • x) τ)
  change fderiv ℝ (movedTest y₀ r ψ ∘ fun y => (y, τ)) (y₀ + r • x) (unitVector j) = _
  rw [h.fderiv]
  have he : ((r⁻¹ • ContinuousLinearMap.fst ℝ (Vec d) ℝ).prod
      (ContinuousLinearMap.snd ℝ (Vec d) ℝ))
        ((ContinuousLinearMap.inl ℝ (Vec d) ℝ) (unitVector j)) =
      r⁻¹ • ((PDE.basisVec j, 0) : Vec d × ℝ) := by
    refine Prod.ext ?_ ?_
    · rfl
    · simp
  simp only [ContinuousLinearMap.comp_apply]
  rw [he, map_smul, add_sub_cancel_left, inv_smul_smul₀ hr]
  rfl

/-- A test function of the unit cylinder vanishes outside the unit ball and
outside the open time interval. -/
theorem parTest_eq_zero_of_notMem
    (ψ : PDE.ParTestFunction (PDE.euclideanBall (0 : Vec d) 1) (interior (Ioc (-1 : ℝ) 0)))
    (x : Vec d) (τ : ℝ)
    (h : x ∉ PDE.euclideanBall (0 : Vec d) 1 ∨ τ ∉ Ioo (-1 : ℝ) 0) :
    ψ.toFun (x, τ) = 0 ∧ fderiv ℝ ψ.toFun (x, τ) = 0 := by
  have hn : (x, τ) ∉ tsupport ψ.toFun := by
    intro hc
    have := ψ.tsupport_subset hc
    rw [interior_Ioc] at this
    exact h.elim (fun hx => hx this.1) (fun hτ => hτ this.2)
  exact ⟨image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport (𝕜 := ℝ) hn⟩

/-- Integration by parts in time for a path differentiable in `L²`, tested
against a test function of the rescaled cylinder. -/
theorem rescaled_time_identity (y₀ : Vec d) {r h t : ℝ} (hr : 0 < r) (hh : 0 < h)
    (ht : h < t) (w w' : ℝ → Lp ℂ 2 (volume : Measure (Vec d)))
    (hw : ContinuousOn w (Icc 0 t)) (hder : ∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s)
    (hw' : ContinuousOn w' (Ioc 0 t))
    (ψ : PDE.ParTestFunction (PDE.euclideanBall (0 : Vec d) 1) (interior (Ioc (-1 : ℝ) 0))) :
    (∫ τ in Ioc (-1 : ℝ) 0,
      ((∫ x, (PDE.parTimeDeriv ψ.toFun (x, τ) : ℂ) * w (t + h * τ) (y₀ + r • x)) +
        (h : ℂ) * ∫ x, (ψ.toFun (x, τ) : ℂ) * w' (t + h * τ) (y₀ + r • x))) = 0 := by
  set Φ := movedTest y₀ r ψ.toFun with hΦ
  have hΦd : ContDiff ℝ 1 Φ := contDiff_movedTest y₀ r ψ.contDiff
  have hΦc : HasCompactSupport Φ := hasCompactSupport_movedTest y₀ hr.ne' ψ.hasCompactSupport
  have hDc : Continuous fun p => fderiv ℝ Φ p (0, 1) :=
    (hΦd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDcs : HasCompactSupport fun p => fderiv ℝ Φ p (0, 1) :=
    hΦc.fderiv_apply (𝕜 := ℝ) (0, 1)
  set V : ℝ → Lp ℂ 2 (volume : Measure (Vec d)) := fun τ =>
    (memLp_two_time_slice Φ hΦd.continuous hΦc τ).toLp _ with hVdef
  set V' : ℝ → Lp ℂ 2 (volume : Measure (Vec d)) := fun τ =>
    (memLp_two_time_slice (fun p => fderiv ℝ Φ p (0, 1)) hDc hDcs τ).toLp _ with hV'def
  have hV : ∀ τ, (fun y => V τ y) =ᵐ[volume] fun y => (Φ (y, τ) : ℂ) := fun τ =>
    MemLp.coeFn_toLp _
  have hV' : ∀ τ, (fun y => V' τ y) =ᵐ[volume]
      fun y => (fderiv ℝ Φ (y, τ) (0, 1) : ℂ) := fun τ => MemLp.coeFn_toLp _
  obtain ⟨hVd, hV'c⟩ := hasDerivAt_Lp_time_slice Φ hΦd hΦc V V' hV hV'
  have hVc : Continuous V :=
    continuous_iff_continuousAt.mpr fun τ => (hVd τ).continuousAt
  have hmap : ∀ τ ∈ Icc (-1 : ℝ) 0, t + h * τ ∈ Icc (t - h) t := by
    intro τ hτ
    have h1 : h * (-1) ≤ h * τ := mul_le_mul_of_nonneg_left hτ.1 hh.le
    have h2 : h * τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le hτ.2
    constructor <;> linarith
  have hlin : Continuous fun τ : ℝ => t + h * τ := by fun_prop
  have hwc : ContinuousOn (fun τ => w (t + h * τ)) (Icc (-1 : ℝ) 0) :=
    hw.comp hlin.continuousOn fun τ hτ =>
      ⟨by linarith [(hmap τ hτ).1], (hmap τ hτ).2⟩
  have hw'c : ContinuousOn (fun τ => w' (t + h * τ)) (Icc (-1 : ℝ) 0) :=
    hw'.comp hlin.continuousOn fun τ hτ =>
      ⟨by linarith [(hmap τ hτ).1], (hmap τ hτ).2⟩
  set P : ℝ → ℂ := fun τ => inner ℂ (V' τ) (w (t + h * τ)) with hP
  set Q : ℝ → ℂ := fun τ => inner ℂ (V τ) (w' (t + h * τ)) with hQ
  have hPc : ContinuousOn P (Icc (-1 : ℝ) 0) := hV'c.continuousOn.inner hwc
  have hQc : ContinuousOn Q (Icc (-1 : ℝ) 0) := hVc.continuousOn.inner hw'c
  have hF : ∀ τ ∈ Ioo (-1 : ℝ) 0,
      HasDerivAt (fun σ => inner ℂ (V σ) (w (t + h * σ))) ((h : ℂ) * Q τ + P τ) τ := by
    intro τ hτ
    have hs : t + h * τ ∈ Ioo 0 t := by
      have h1 : h * (-1) < h * τ := mul_lt_mul_of_pos_left hτ.1 hh
      have h2 : h * τ < 0 := mul_neg_of_pos_of_neg hh hτ.2
      constructor <;> linarith
    have hl : HasDerivAt (fun σ : ℝ => t + h * σ) h τ := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id τ).const_mul h).const_add t
    have hwd : HasDerivAt (fun σ => w (t + h * σ)) (h • w' (t + h * τ)) τ :=
      (hder _ hs).scomp τ hl
    refine ((hVd τ).inner ℂ hwd).congr_deriv ?_
    have e : h • w' (t + h * τ) = (h : ℂ) • w' (t + h * τ) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_smul h (w' (t + h * τ)),
        Lp.coeFn_smul (h : ℂ) (w' (t + h * τ))] with x h1 h2
      rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]
    rw [e, inner_smul_right]
  have hFc : ContinuousOn (fun σ => inner ℂ (V σ) (w (t + h * σ))) (Icc (-1 : ℝ) 0) :=
    hVc.continuousOn.inner hwc
  have hint : IntervalIntegrable (fun τ => (h : ℂ) * Q τ + P τ) volume (-1) 0 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact (continuousOn_const.mul hQc).add hPc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1 : ℝ) ≤ 0) hFc hF hint
  have hV0 : ∀ τ : ℝ, τ ∉ Ioo (-1 : ℝ) 0 → V τ = 0 := by
    intro τ hτ
    refine Lp.ext ?_
    filter_upwards [hV τ, Lp.coeFn_zero ℂ 2 (volume : Measure (Vec d))] with y h1 h2
    rw [h1, h2, Pi.zero_apply, hΦ]
    simp only [movedTest]
    rw [(parTest_eq_zero_of_notMem ψ _ τ (Or.inr hτ)).1, Complex.ofReal_zero]
  rw [hV0 0 (by simp), hV0 (-1) (by simp)] at hftc
  simp only [inner_zero_left, sub_zero] at hftc
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hftc
  have hconv : ∀ (g : Vec d × ℝ → ℝ) (A : Lp ℂ 2 (volume : Measure (Vec d))) (τ : ℝ)
      (B : Lp ℂ 2 (volume : Measure (Vec d))),
      (fun y => A y) =ᵐ[volume] (fun y => (g (y, τ) : ℂ)) →
      inner ℂ A B = ∫ y, (g (y, τ) : ℂ) * B y := by
    intro g A τ B hA
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hA] with y hy
    rw [hy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  have hP' : ∀ τ, (∫ x, (PDE.parTimeDeriv ψ.toFun (x, τ) : ℂ) * w (t + h * τ) (y₀ + r • x)) =
      (r ^ d)⁻¹ • P τ := by
    intro τ
    have e := integral_comp_affine y₀ hr
      (fun y => (fderiv ℝ Φ (y, τ) (0, 1) : ℂ) * w (t + h * τ) y)
    rw [hP]
    simp only
    rw [hconv (fun p => fderiv ℝ Φ p (0, 1)) (V' τ) τ _ (hV' τ), ← e]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hΦ, fderiv_movedTest_time y₀ hr.ne' ψ.contDiff]
    rfl
  have hQ' : ∀ τ, (∫ x, (ψ.toFun (x, τ) : ℂ) * w' (t + h * τ) (y₀ + r • x)) =
      (r ^ d)⁻¹ • Q τ := by
    intro τ
    have e := integral_comp_affine y₀ hr (fun y => (Φ (y, τ) : ℂ) * w' (t + h * τ) y)
    rw [hQ]
    simp only
    rw [hconv Φ (V τ) τ _ (hV τ), ← e]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hΦ, movedTest_affine y₀ hr.ne']
  calc _ = ∫ τ in Ioc (-1 : ℝ) 0, (r ^ d)⁻¹ • ((h : ℂ) * Q τ + P τ) := by
        refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        simp only [hP', hQ', Complex.real_smul]
        ring
    _ = 0 := by rw [integral_smul, hftc, smul_zero]

/-- The rescaled solution on the unit cylinder, with all properties which the
local maximum principle asks for, apart from the weak equation. -/
theorem exists_rescaled_solution (y₀ : Vec d) {r h t N : ℝ} (hr : 0 < r) (_hh : 0 < h)
    (ht : h < t) (s : ℝ → ℝ) (hs : Continuous s)
    (hsr : ∀ τ, s τ ∈ Icc (t - h) t)
    (w : ℝ → Lp ℂ 2 (volume : Measure (Vec d)))
    (G : ℝ → Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hw : ContinuousOn w (Icc 0 t)) (hGc : ∀ j, ContinuousOn (fun s => G s j) (Ioc 0 t))
    (hG : ∀ σ ∈ Ioo 0 t, IsPhysicalH1Graph volume (Or.inl rfl) (w σ) (G σ))
    (hsI : ∀ τ ∈ Ioo (-1 : ℝ) 0, s τ ∈ Ioo 0 t)
    (hN : ∀ σ ∈ Icc (t - h) t, (∫ y in PDE.euclideanBall y₀ r, ‖w σ y‖ ^ 2) ≤ N) :
    ∃ (u : Vec d × ℝ → ℂ) (D : Fin d → Vec d × ℝ → ℂ), Measurable u ∧
      MemLp u 2 (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) ∧
      (∀ j, MemLp (D j) 2
        (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))) ∧
      (∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, ‖u z‖ ^ 2) ≤
        (r ^ d)⁻¹ * N ∧
      (∀ᵐ τ ∂volume.restrict (Ioc (-1 : ℝ) 0),
        PDE.HasWeakGradientOn (PDE.euclideanBall (0 : Vec d) 1) (fun x => (u (x, τ)).re)
          (fun x j => (D j (x, τ)).re) ∧
        PDE.HasWeakGradientOn (PDE.euclideanBall (0 : Vec d) 1) (fun x => (u (x, τ)).im)
          (fun x j => (D j (x, τ)).im)) ∧
      (∀ τ, MemLp (fun x => u (x, τ)) 2
        (volume.restrict (PDE.euclideanBall (0 : Vec d) 1))) ∧
      (∀ τ ∈ Ioc (-1 : ℝ) 0,
        Tendsto (fun σ => ∫ x in PDE.euclideanBall (0 : Vec d) 1, ‖u (x, σ) - u (x, τ)‖ ^ 2)
          (𝓝[Ioc (-1 : ℝ) 0] τ) (𝓝 0)) ∧
      (∀ τ, ∀ᵐ x ∂volume.restrict (PDE.euclideanBall (0 : Vec d) 1),
        u (x, τ) = w (s τ) (y₀ + r • x) ∧
          ∀ j, D j (x, τ) = (r : ℂ) * G (s τ) j (y₀ + r • x)) := by
  set U := PDE.euclideanBall (0 : Vec d) 1 with hU
  set B := PDE.euclideanBall y₀ r with hB
  have hUm : MeasurableSet U := (PDE.isOpen_euclideanBall _ _).measurableSet
  have hBm : MeasurableSet B := (PDE.isOpen_euclideanBall _ _).measurableSet
  haveI : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr (PDE.volume_euclideanBall_ne_top _ hr.le)
  have hq := quasiMeasurePreserving_affine y₀ hr.ne'
  have hsIcc : ∀ τ, s τ ∈ Icc 0 t := fun τ =>
    ⟨by linarith [(hsr τ).1], (hsr τ).2⟩
  have hsIoc : ∀ τ, s τ ∈ Ioc 0 t := fun τ =>
    ⟨by linarith [(hsr τ).1], (hsr τ).2⟩
  have hwc : Continuous fun τ => w (s τ) := hw.comp_continuous hs hsIcc
  have hGcc : ∀ j, Continuous fun τ => G (s τ) j := fun j => (hGc j).comp_continuous hs hsIoc
  -- jointly measurable representatives
  have hrep : ∀ p : ℝ → Lp ℂ 2 (volume : Measure (Vec d)), Continuous p →
      ∃ W : ℝ × Vec d → ℂ, Measurable W ∧ ∀ τ,
        ∀ᵐ x ∂volume.restrict U, W (τ, y₀ + r • x) = p τ (y₀ + r • x) := by
    intro p hp
    have hsm : StronglyMeasurable fun τ =>
        LpToLpRestrictCLM (Vec d) ℂ ℂ volume 2 B (p τ) :=
      ((LpToLpRestrictCLM (Vec d) ℂ ℂ volume 2 B).continuous.comp hp).stronglyMeasurable
    obtain ⟨W, hW, hWeq⟩ := StronglyMeasurable.exists_joint_l2_representative hsm
    refine ⟨W, hW, fun τ => ?_⟩
    have h1 : ∀ᵐ y ∂volume.restrict B, W (τ, y) = p τ y :=
      (hWeq τ).trans (LpToLpRestrictCLM_coeFn ℂ B (p τ))
    rw [ae_restrict_iff' hBm] at h1
    rw [ae_restrict_iff' hUm]
    filter_upwards [hq.ae h1] with x hx hxU
    exact hx ((affine_mem_euclideanBall_iff y₀ x hr).mpr hxU)
  obtain ⟨W, hW, hWeq⟩ := hrep _ hwc
  choose V hV hVeq using fun j => hrep _ (hGcc j)
  set u : Vec d × ℝ → ℂ := fun z => W (z.2, y₀ + r • z.1) with hu
  set D : Fin d → Vec d × ℝ → ℂ := fun j z => (r : ℂ) * V j (z.2, y₀ + r • z.1) with hD
  have haff : Measurable fun z : Vec d × ℝ => (z.2, y₀ + r • z.1) :=
    measurable_snd.prodMk (hq.measurable.comp measurable_fst)
  have hum : Measurable u := hW.comp haff
  have hDm : ∀ j, Measurable (D j) := fun j => measurable_const.mul ((hV j).comp haff)
  have hae : ∀ τ, ∀ᵐ x ∂volume.restrict U,
      u (x, τ) = w (s τ) (y₀ + r • x) ∧
        ∀ j, D j (x, τ) = (r : ℂ) * G (s τ) j (y₀ + r • x) := by
    intro τ
    filter_upwards [hWeq τ, ae_all_iff.mpr fun j => hVeq j τ] with x h1 h2
    exact ⟨h1, fun j => by rw [hD]; simp only; rw [h2 j]⟩
  -- slices
  have hmem : ∀ p : Lp ℂ 2 (volume : Measure (Vec d)),
      MemLp (fun x => p (y₀ + r • x)) 2 (volume.restrict U) := fun p =>
    memLp_two_ball_comp_affine y₀ hr ((Lp.memLp p).restrict B)
  have hnorm : ∀ p : Lp ℂ 2 (volume : Measure (Vec d)),
      (∫ x in U, ‖p (y₀ + r • x)‖ ^ 2) = (r ^ d)⁻¹ * ∫ y in B, ‖p y‖ ^ 2 := fun p =>
    setIntegral_ball_comp_affine y₀ hr (fun y => ‖p y‖ ^ 2)
  have huslice : ∀ τ, MemLp (fun x => u (x, τ)) 2 (volume.restrict U) := by
    intro τ
    refine (hmem (w (s τ))).ae_eq ?_
    filter_upwards [hae τ] with x hx
    exact hx.1.symm
  have hu2 : ∀ τ ∈ Ioc (-1 : ℝ) 0, MemLp (fun x => u (x, τ)) 2 (volume.restrict U) ∧
      (∫ x in U, ‖u (x, τ)‖ ^ 2) ≤ (r ^ d)⁻¹ * N := by
    intro τ _
    refine ⟨huslice τ, ?_⟩
    have he : (∫ x in U, ‖u (x, τ)‖ ^ 2) = ∫ x in U, ‖w (s τ) (y₀ + r • x)‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hae τ] with x hx
      rw [hx.1]
    rw [he, hnorm]
    exact mul_le_mul_of_nonneg_left (hN _ (hsr τ)) (inv_nonneg.mpr (pow_nonneg hr.le d))
  obtain ⟨huL, huN⟩ := memLp_two_cylinder_of_slices U u hum _ hu2
  have hDL : ∀ j, MemLp (D j) 2 (volume.restrict (U ×ˢ Ioc (-1 : ℝ) 0)) := by
    intro j
    have hcI : ContinuousOn (fun σ => ‖G σ j‖) (Icc (t - h) t) :=
      ((hGc j).mono fun σ hσ => ⟨by linarith [hσ.1], hσ.2⟩).norm
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcI
    refine (memLp_two_cylinder_of_slices U (D j) (hDm j)
      (r ^ 2 * ((r ^ d)⁻¹ * M ^ 2)) fun τ _ => ?_).1
    have hDe : (fun x => (r : ℂ) * G (s τ) j (y₀ + r • x)) =ᵐ[volume.restrict U]
        fun x => D j (x, τ) := by
      filter_upwards [hae τ] with x hx
      exact (hx.2 j).symm
    refine ⟨((hmem (G (s τ) j)).const_mul (r : ℂ)).ae_eq hDe, ?_⟩
    have he : (∫ x in U, ‖D j (x, τ)‖ ^ 2) =
        r ^ 2 * ∫ x in U, ‖G (s τ) j (y₀ + r • x)‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hae τ] with x hx
      rw [hx.2 j, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_pow]
    rw [he, hnorm]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (inv_nonneg.mpr (pow_nonneg hr.le d))) (sq_nonneg r)
    refine le_trans (setIntegral_sq_norm_le _ B) (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    have := hM (s τ) (hsr τ)
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at this
  -- weak gradients of the slices
  have hgrad : ∀ᵐ τ ∂volume.restrict (Ioc (-1 : ℝ) 0),
      PDE.HasWeakGradientOn U (fun x => (u (x, τ)).re) (fun x j => (D j (x, τ)).re) ∧
      PDE.HasWeakGradientOn U (fun x => (u (x, τ)).im) (fun x j => (D j (x, τ)).im) := by
    have hIoo : ∀ᵐ τ ∂volume.restrict (Ioc (-1 : ℝ) 0), τ ∈ Ioo (-1 : ℝ) 0 := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hIoo] with τ hτ
    have hgr := hG (s τ) (hsI τ hτ)
    have key : ∀ (L : ℂ →L[ℝ] ℝ),
        (∀ j, HasWeakPartialDerivative Set.univ j (fun y => L (w (s τ) y))
          (fun y => L (G (s τ) j y))) →
        PDE.HasWeakGradientOn U (fun x => L (u (x, τ))) (fun x j => L (D j (x, τ))) := by
      intro L hL j φ hφ hφc hφU
      have hφ0 : ∀ x ∉ U, φ x = 0 ∧ fderiv ℝ φ x = 0 := by
        intro x hx
        have hn : x ∉ tsupport φ := fun hc => hx (hφU hc)
        exact ⟨image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport (𝕜 := ℝ) hn⟩
      set φ' : Vec d → ℝ := fun y => φ (r⁻¹ • (y - y₀)) with hφ'
      have hφ'd : ContDiff ℝ (⊤ : ℕ∞) φ' :=
        hφ.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
      have hφ'c : HasCompactSupport φ' := by
        have e : φ' = φ ∘ ((Homeomorph.addRight (-y₀)).trans
            (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))) := by
          funext y
          simp [hφ', sub_eq_add_neg]
        rw [e]
        exact hφc.comp_homeomorph _
      have he := (hL j).2.2 φ' ⟨hφ'd, hφ'c, Set.subset_univ _⟩
      simp only [Measure.restrict_univ] at he
      have hback : ∀ x : Vec d, r⁻¹ • (y₀ + r • x - y₀) = x := fun x => by
        rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
      have hd' : ∀ x, coordinateDerivative j φ' (y₀ + r • x) =
          r⁻¹ * fderiv ℝ φ x (PDE.basisVec j) := by
        intro x
        have h1 : HasFDerivAt (fun y : Vec d => r⁻¹ • (y - y₀))
            (r⁻¹ • ContinuousLinearMap.id ℝ (Vec d)) (y₀ + r • x) :=
          ((hasFDerivAt_id _).sub_const y₀).const_smul r⁻¹
        have h2 := ((hφ.differentiable (by simp)) (r⁻¹ • (y₀ + r • x - y₀))).hasFDerivAt.comp
          (y₀ + r • x) h1
        change fderiv ℝ (φ ∘ fun y => r⁻¹ • (y - y₀)) (y₀ + r • x) (unitVector j) = _
        rw [h2.fderiv, hback]
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
        rfl
      have e1 : (∫ x in U, L (u (x, τ)) * fderiv ℝ φ x (PDE.basisVec j)) =
          ∫ x, L (w (s τ) (y₀ + r • x)) * fderiv ℝ φ x (PDE.basisVec j) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
          (f := fun x => L (w (s τ) (y₀ + r • x)) * fderiv ℝ φ x (PDE.basisVec j))
          (fun x hx => by rw [(hφ0 x hx).2]; simp)]
        refine integral_congr_ae ?_
        filter_upwards [hae τ] with x hx
        rw [hx.1]
      have e2 : (∫ x in U, L (D j (x, τ)) * φ x) =
          r * ∫ x, L (G (s τ) j (y₀ + r • x)) * φ x := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
          (f := fun x => L (G (s τ) j (y₀ + r • x)) * φ x)
          (fun x hx => by rw [(hφ0 x hx).1, mul_zero]), ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hae τ] with x hx
        rw [hx.2 j, ← Complex.real_smul, map_smul, smul_eq_mul, mul_assoc]
      have c1 := integral_comp_affine y₀ hr
        (fun y => L (w (s τ) y) * coordinateDerivative j φ' y)
      have c2 := integral_comp_affine y₀ hr (fun y => L (G (s τ) j y) * φ' y)
      have c1' : (∫ x, L (w (s τ) (y₀ + r • x)) * coordinateDerivative j φ' (y₀ + r • x)) =
          r⁻¹ * ∫ x, L (w (s τ) (y₀ + r • x)) * fderiv ℝ φ x (PDE.basisVec j) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hd']
        ring
      have c2' : (∫ x, L (G (s τ) j (y₀ + r • x)) * φ' (y₀ + r • x)) =
          ∫ x, L (G (s τ) j (y₀ + r • x)) * φ x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hφ', hback]
      rw [c1', he, smul_neg, ← c2, c2'] at c1
      rw [e1, e2]
      have hri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
      linear_combination r * c1 -
        (∫ x, L (w (s τ) (y₀ + r • x)) * fderiv ℝ φ x (PDE.basisVec j)) * hri
    exact ⟨key Complex.reCLM hgr.1, key Complex.imCLM hgr.2⟩
  -- continuity of the slices in the mean
  have hcont : ∀ τ ∈ Ioc (-1 : ℝ) 0,
      Tendsto (fun σ => ∫ x in U, ‖u (x, σ) - u (x, τ)‖ ^ 2)
        (𝓝[Ioc (-1 : ℝ) 0] τ) (𝓝 0) := by
    intro τ _
    have hlim : Tendsto (fun σ => (r ^ d)⁻¹ * ‖w (s σ) - w (s τ)‖ ^ 2)
        (𝓝[Ioc (-1 : ℝ) 0] τ) (𝓝 0) := by
      have hc : Continuous fun σ => (r ^ d)⁻¹ * ‖w (s σ) - w (s τ)‖ ^ 2 :=
        continuous_const.mul ((hwc.sub continuous_const).norm.pow 2)
      have h0 := hc.tendsto τ
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero (fun σ => integral_nonneg fun x => by positivity) (fun σ => ?_) hlim
    have he : (∫ x in U, ‖u (x, σ) - u (x, τ)‖ ^ 2) =
        ∫ x in U, ‖(w (s σ) - w (s τ) : Lp ℂ 2 (volume : Measure (Vec d)))
          (y₀ + r • x)‖ ^ 2 := by
      refine integral_congr_ae ?_
      have hsub := Lp.coeFn_sub (w (s σ)) (w (s τ))
      filter_upwards [hae σ, hae τ, ae_restrict_of_ae (hq.ae hsub)] with x h1 h2 h3
      rw [h1.1, h2.1, h3, Pi.sub_apply]
    rw [he, hnorm]
    exact mul_le_mul_of_nonneg_left (setIntegral_sq_norm_le _ B)
      (inv_nonneg.mpr (pow_nonneg hr.le d))
  exact ⟨u, D, hum, huL, hDL, huN, hgrad, huslice, hcont, hae⟩

end EinsteinFull
