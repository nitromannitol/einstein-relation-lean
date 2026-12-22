import EinsteinFull.Dec19.AdjointLocalSup
import EinsteinFull.Calculus.C4PhysicalOrbitGradientContinuity
import EinsteinRelation.Correctors.SpatialWeakProduct
import EinsteinRelation.Correctors.PairedCorrectorEquation

/-! Local sup estimate for the physical forward evolution of one fixed
continuous elliptic field. The factor `exp (2 ζ x_i)` turns the forward
equation into the transpose equation on a ball. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace EinsteinFull
open EinsteinRelation Blueprint

variable {d : ℕ}

/-- The bilinear pairing of two `L²` functions is bounded by their norms. -/
theorem adj_norm_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℂ 2 μ) : ‖∫ x, f x * g x ∂μ‖ ≤ ‖f‖ * ‖g‖ := by
  have hs : MemLp (fun x => star (f x)) 2 μ := (Lp.memLp f).star
  have he : (∫ x, f x * g x ∂μ) = inner ℂ (hs.toLp _) g := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hs.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm]
  have hn : ‖hs.toLp _‖ = ‖f‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact congrArg _ (eLpNorm_congr_norm_ae hs.aestronglyMeasurable
      (Lp.memLp f).aestronglyMeasurable (ae_of_all _ fun x => norm_star _))
  rw [he, ← hn]
  exact norm_inner_le_norm _ _

/-- The unweighted growth of the forward evolution, by duality. -/
theorem adj_p_norm {a : Vec d → Mat d} {Λ : ℝ}
    (hell : ∀ x, S5Elliptic (fun j k => a x j k) Λ)
    (hmeas : ∀ j k, Measurable fun x => a x j k) (i : Fin d) (ζ : ℂ)
    {P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Vec d))}
    (hP : IsPhysicalComplexTransposeSemigroup a i ζ P Pdag) (t : ℝ≥0)
    (f : Lp ℂ 2 (volume : Measure (Vec d))) :
    ‖P t f‖ ≤ Real.exp (5 * Λ ^ 3 * ‖ζ‖ ^ 2 * (t : ℝ)) * ‖f‖ := by
  set M : ℝ := Real.exp (5 * Λ ^ 3 * ‖ζ‖ ^ 2 * (t : ℝ)) with hM
  set w := P t f with hw
  have hs : MemLp (fun x => star (w x)) 2 volume := (Lp.memLp w).star
  set g : Lp ℂ 2 (volume : Measure (Vec d)) := hs.toLp _ with hg
  have hgn : ‖g‖ = ‖w‖ := by
    rw [hg, Lp.norm_toLp, Lp.norm_def]
    exact congrArg _ (eLpNorm_congr_norm_ae hs.aestronglyMeasurable
      (Lp.memLp w).aestronglyMeasurable (ae_of_all _ fun x => norm_star _))
  have h1 : (∫ x, w x * g x) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [adj_norm_sq_eq_integral, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hs.coeFn_toLp] with x hx
    rw [show g x = star (w x) from hx, ← starRingEnd_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have h2 : ‖w‖ ^ 2 ≤ ‖f‖ * (M * ‖w‖) := by
    have h := adj_norm_integral_mul_le f (Pdag t g)
    rw [← hP.2.2.2.2 t f g, ← hw, h1, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← hgn]
    exact adj_pdag_norm hell hmeas i ζ hP t g
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | h0
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_right ?_ h0
    calc ‖w‖ * ‖w‖ = ‖w‖ ^ 2 := (sq _).symm
      _ ≤ ‖f‖ * (M * ‖w‖) := h2
      _ = M * ‖f‖ * ‖w‖ := by ring

theorem adj_divergence_of_tests {d : ℕ} {F : Vec d → Fin d → ℂ}
    {q : Vec d → ℂ}
    (hF : ∀ K : Set (Vec d), IsCompact K →
      ∀ j, MemLp (fun x => F x j) 2 (volume.restrict K))
    (hq : ∀ K : Set (Vec d), IsCompact K → MemLp q 2 (volume.restrict K))
    (hw : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, q x * (φ x : ℂ)) = -(∫ x, ∑ j, F x j * (coordinateDerivative j φ x : ℂ)))
    (L : ℂ →L[ℝ] ℝ) :
    HasWeakDivergence univ (fun x j => L (F x j)) (fun x => L (q x)) := by
  have hloc {v : Vec d → ℂ}
      (hv : ∀ K : Set (Vec d), IsCompact K → MemLp v 2 (volume.restrict K)) :
      LocallyIntegrable (fun x => L (v x)) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
    exact (L.comp_memLp' (hv K hK)).integrable (by norm_num)
  refine ⟨fun j => (hloc (fun K hK => hF K hK j)).locallyIntegrableOn univ,
    (hloc hq).locallyIntegrableOn univ, ?_⟩
  intro φ hφ
  have hi := integrable_spatial_mul_test hq hφ.1.continuous hφ.2.1
  have hj (j : Fin d) : Integrable (fun x => F x j * (coordinateDerivative j φ x : ℂ)) volume := integrable_spatial_mul_test (fun K hK => hF K hK j)
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hφ.2.1.fderiv_apply ℝ (unitVector j))
  have hs := integrable_finsetSum Finset.univ (fun j _ => hj j)
  have he := congrArg L (hw φ hφ.1 hφ.2.1)
  rw [map_neg, ← L.integral_comp_comm hi, ← L.integral_comp_comm hs] at he
  have hp (z : ℂ) (c : ℝ) : L (z * (c : ℂ)) = L z * c := by
    rw [mul_comm, ← Complex.real_smul, L.map_smul, smul_eq_mul, mul_comm]
  simp only [map_sum, hp] at he
  simpa only [Measure.restrict_univ, dot, gradient] using (neg_eq_iff_eq_neg.mp he.symm)

theorem adj_compact_physical_test
    {d : ℕ} (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    ∃ (v : Lp ℂ 2 (volume : Measure (Vec d)))
      (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) v J ∧
      (v : Vec d → ℂ) =ᵐ[volume] (fun x => (φ x : ℂ)) ∧
      ∀ j, (J j : Vec d → ℂ) =ᵐ[volume]
        (fun x => (coordinateDerivative j φ x : ℂ)) := by
  have hv : MemLp (fun x => (φ x : ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp hφ.continuous).memLp_of_hasCompactSupport
      (hφc.comp_left rfl)
  have hJ (j : Fin d) : MemLp (fun x => (coordinateDerivative j φ x : ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).memLp_of_hasCompactSupport
        ((hφc.fderiv_apply ℝ (unitVector j)).comp_left rfl)
  refine ⟨hv.toLp _, fun j => (hJ j).toLp _, ?_, hv.coeFn_toLp,
    fun j => (hJ j).coeFn_toLp⟩
  apply (isPhysicalH1Graph_iff_representatives volume (Or.inl rfl) _ _ _ _
    hv.coeFn_toLp (fun j => (hJ j).coeFn_toLp)).mpr
  constructor
  · intro j
    simpa only [Complex.ofReal_re] using
      hasWeakPartialDerivative_of_contDiff j φ (hφ.of_le (by simp))
  · intro j
    simp only [Complex.ofReal_im]
    have hz : coordinateDerivative j (fun _ : Vec d => (0 : ℝ)) = fun _ => 0 := by
      funext x
      unfold coordinateDerivative
      rw [fderiv_const_apply, zero_apply]
    have hh := hasWeakPartialDerivative_of_contDiff j
      (fun _ : Vec d => (0 : ℝ)) contDiff_const
    rw [hz] at hh
    exact hh

/-- The conservative divergence form of the forward generator graph. -/
theorem adj_forward_generator_divergence (a : Vec d → Mat d) (i : Fin d) (ζ : ℂ)
    (ha : ∀ j k, MemLp (fun x => (a x j k : ℂ)) ∞ volume)
    (u g : Lp ℂ 2 (volume : Measure (Vec d)))
    (H : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hH : IsPhysicalH1Graph volume (Or.inl rfl) u H)
    (hug : IsPhysicalComplexGeneratorPair a i ζ u g) :
    ∀ L : ℂ →L[ℝ] ℝ, HasWeakDivergence univ
      (fun x j => L (∑ k, (a x j k : ℂ) * H k x))
      (fun x => L (2 * (g x - ζ * ∑ j, (a x j i : ℂ) * H j x))) := by
  obtain ⟨K, hK, hw⟩ := hug
  have hKH := physicalH1Graph_gradient_unique volume (Or.inl rfl) u K H hK hH
  subst K
  have hF (j : Fin d) : MemLp (fun x => ∑ k, (a x j k : ℂ) * H k x) 2 volume :=
    memLp_finsetSum _ (fun k _ => (ha j k).fun_mul (Lp.memLp (H k)))
  have hB : MemLp (fun x => ∑ j, (a x j i : ℂ) * H j x) 2 volume :=
    memLp_finsetSum _ (fun j _ => (ha j i).fun_mul (Lp.memLp (H j)))
  have hq : MemLp (fun x => 2 * (g x - ζ * ∑ j, (a x j i : ℂ) * H j x)) 2 volume :=
    ((Lp.memLp g).sub (hB.const_mul ζ)).const_mul 2
  refine adj_divergence_of_tests (fun K _ j => (hF j).mono_measure Measure.restrict_le_self)
    (fun K _ => hq.mono_measure Measure.restrict_le_self) ?_
  intro φ hφ hφc
  obtain ⟨v, J, hv, hvr, hJr⟩ := adj_compact_physical_test φ hφ hφc
  have he := hw v J hv
  have hg : Integrable (fun x => g x * (φ x : ℂ)) volume :=
    integrable_spatial_mul_test (fun K _ => (Lp.memLp g).mono_measure Measure.restrict_le_self)
      hφ.continuous hφc
  have hb : Integrable (fun x => (∑ j, (a x j i : ℂ) * H j x) * (φ x : ℂ)) volume :=
    integrable_spatial_mul_test (fun K _ => hB.mono_measure Measure.restrict_le_self)
      hφ.continuous hφc
  have h1 : (∫ x, g x * v x) = ∫ x, g x * (φ x : ℂ) :=
    integral_congr_ae (hvr.mono fun x hx => by dsimp only; rw [hx])
  have h2 : (∫ x, (∑ j, (a x j i : ℂ) * H j x) * v x) =
      ∫ x, (∑ j, (a x j i : ℂ) * H j x) * (φ x : ℂ) :=
    integral_congr_ae (hvr.mono fun x hx => by dsimp only; rw [hx])
  have h3 : (∫ x, ∑ j, ∑ k, (a x j k : ℂ) * H k x * J j x) =
      ∫ x, ∑ j, (∑ k, (a x j k : ℂ) * H k x) * (coordinateDerivative j φ x : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hJr] with x hx
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [hx j]
  rw [h1, h2, h3] at he
  have h4 : (∫ x, 2 * (g x - ζ * ∑ j, (a x j i : ℂ) * H j x) * (φ x : ℂ)) =
      2 * ((∫ x, g x * (φ x : ℂ)) -
        ζ * ∫ x, (∑ j, (a x j i : ℂ) * H j x) * (φ x : ℂ)) := by
    rw [← integral_const_mul ζ, ← integral_sub hg (hb.const_mul ζ), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [h4, he]
  ring

/-- An orbit of the generator graph, read at scale `R` around `(t, x₀)`: joint
measurable representatives of the solution, of its time derivative and of its
gradient, together with the weak time equation. -/
theorem adj_unit_scale
    {Q : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Vec d))}
    {Gen : Lp ℂ 2 (volume : Measure (Vec d)) → Lp ℂ 2 (volume : Measure (Vec d)) → Prop}
    (hp : S5Semigroup Q Gen) (t : ℝ≥0) (x₀ : Vec d) (R : ℝ) (hR : 0 < R)
    (hRt : R ^ 2 ≤ (t : ℝ)) (f g : Lp ℂ 2 (volume : Measure (Vec d))) (hfg : Gen f g)
    (G : ℝ → Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hGc : ∀ j, Continuous fun s => G s j)
    (H : Fin d → ℝ × Vec d → ℂ) (hHm : ∀ j, Measurable (H j))
    (hHae : ∀ j s, (fun x => H j (s, x)) =ᵐ[volume] G s j) :
    ∃ (X Y : ℝ × Vec d → ℂ) (J : ℝ → Vec d → Fin d → ℂ)
      (u' : ℝ → Lp ℂ 2 (volume : Measure (Vec d))),
      Measurable X ∧ Measurable Y ∧ Continuous u' ∧
      u' 0 = adjPull x₀ R hR (Q t f) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, (fun z => X (s, z)) =ᵐ[volume] u' s) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, (fun z => X (s, z)) =ᵐ[volume]
        fun z => Q ((t : ℝ) + R ^ 2 * s).toNNReal f (x₀ + R • z)) ∧
      (∀ s, (fun z => Y (s, z)) =ᵐ[volume]
        fun z => ((R ^ 2 : ℝ) : ℂ) * Q ((t : ℝ) + R ^ 2 * s).toNNReal g (x₀ + R • z)) ∧
      (∀ s j, (fun z => J s z j) =ᵐ[volume]
        fun z => (R : ℂ) * G ((t : ℝ) + R ^ 2 * s) j (x₀ + R • z)) ∧
      MemLp Y 2 ((volume.restrict (Icc (-1 : ℝ) 1)).prod volume) ∧
      (∀ j, MemLp (fun p : ℝ × Vec d => J p.1 p.2 j) 2
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod volume)) ∧
      (∀ K : Set (Vec d), IsCompact K →
        ∀ᵐ x ∂volume.restrict K, ∀ L : ℂ →L[ℝ] ℝ,
          ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ (-1) = 0 → ψ 1 = 0 →
            (∫ s in (-1 : ℝ)..1,
              deriv ψ s * L (X (s, x)) + ψ s * L (Y (s, x))) = 0) := by
  -- the orbit on the unit time window
  let τ : ℝ → ℝ≥0 := fun σ => ((t : ℝ) + R ^ 2 * σ).toNNReal
  have hτc : Continuous τ := continuous_real_toNNReal.comp (by fun_prop)
  have hτ0 : ∀ σ ∈ Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) + R ^ 2 * σ := fun σ hσ => by
    nlinarith [hσ.1, sq_nonneg R]
  let u : ℝ → Lp ℂ 2 (volume : Measure (Vec d)) := fun σ => Q (τ σ) f
  let v : ℝ → Lp ℂ 2 (volume : Measure (Vec d)) := fun σ => Q (τ σ) g
  have huc : Continuous u := (hp.cont f).comp hτc
  have hvc : Continuous v := (hp.cont g).comp hτc
  let T := adjPull x₀ R hR
  let u' : ℝ → Lp ℂ 2 (volume : Measure (Vec d)) := fun σ => T (u σ)
  let w' : ℝ → Lp ℂ 2 (volume : Measure (Vec d)) := fun σ => ((R ^ 2 : ℝ) : ℂ) • T (v σ)
  have hu'c : Continuous u' := T.continuous.comp huc
  have hw'c : Continuous w' := by
    change Continuous fun σ => ((R ^ 2 : ℝ) : ℂ) • T (v σ)
    exact (T.continuous.comp hvc).const_smul (((R ^ 2 : ℝ) : ℂ))
  have hderiv : ∀ σ ∈ Ioo (-1 : ℝ) 1, HasDerivWithinAt u' (w' σ) (Ioi σ) σ := by
    intro σ hσ
    have h0 := hτ0 σ (Ioo_subset_Icc_self hσ)
    have h1 := hp.hasDerivWithinAt_orbit hfg _ h0
    have h2 : HasDerivWithinAt (fun σ : ℝ => (t : ℝ) + R ^ 2 * σ) (R ^ 2) (Ioi σ) σ := by
      simpa using (((hasDerivAt_id σ).const_mul (R ^ 2)).const_add (t : ℝ)).hasDerivWithinAt
    have h3 := h1.scomp σ h2 (fun y (hy : σ < y) => by
      change (t : ℝ) + R ^ 2 * σ ≤ (t : ℝ) + R ^ 2 * y
      nlinarith [sq_nonneg R])
    have h4 := (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt σ h3
    refine h4.congr_deriv ?_
    change (T.restrictScalars ℝ) ((R ^ 2 : ℝ) • v σ) = ((R ^ 2 : ℝ) : ℂ) • T (v σ)
    rw [map_smul, Complex.coe_smul]
    rfl
  have hFTC : ∀ σ ∈ Icc (-1 : ℝ) 1, (∫ r in (-1 : ℝ)..σ, w' r) = u' σ - u' (-1) := by
    intro σ hσ
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right hu'c.continuousOn
    · intro r hr
      rw [min_eq_left hσ.1, max_eq_right hσ.1] at hr
      exact hderiv r ⟨hr.1, hr.2.trans_le hσ.2⟩
    · exact hw'c.intervalIntegrable _ _
  -- jointly measurable representatives
  obtain ⟨V, hVm, hVae⟩ := c19_joint_l2_representative (μ := volume) hvc.stronglyMeasurable
  let Φ : Vec d → Vec d := fun z => x₀ + R • z
  have hΦm : Measurable Φ := (adj_qmp x₀ hR).measurable
  have hΦc : Continuous Φ := by fun_prop
  let Y : ℝ × Vec d → ℂ := fun p => ((R ^ 2 : ℝ) : ℂ) * V (p.1, Φ p.2)
  have hYm : Measurable Y :=
    measurable_const.mul (hVm.comp (measurable_fst.prodMk (hΦm.comp measurable_snd)))
  have hVΦ : ∀ σ, (fun z => V (σ, Φ z)) =ᵐ[volume] fun z => v σ (Φ z) := fun σ =>
    (adj_qmp x₀ hR).ae_eq_comp (hVae σ)
  have hY : ∀ σ, (fun z => Y (σ, z)) =ᵐ[volume] w' σ := by
    intro σ
    filter_upwards [hVΦ σ, adjPull_coe x₀ hR (v σ),
      Lp.coeFn_smul ((R ^ 2 : ℝ) : ℂ) (T (v σ))] with z hz1 hz2 hz3
    change ((R ^ 2 : ℝ) : ℂ) * V (σ, Φ z) = (w' σ : Vec d → ℂ) z
    rw [show (w' σ : Vec d → ℂ) z = ((R ^ 2 : ℝ) : ℂ) * (T (v σ)) z from hz3, hz1]
    exact congrArg _ hz2.symm
  let X0 : Vec d → ℂ := u' (-1)
  have hX0m : Measurable X0 := (Lp.stronglyMeasurable _).measurable
  let X : ℝ × Vec d → ℂ := fun p =>
    X0 p.2 + ∫ r, (Ioc (-1 : ℝ) p.1).indicator (fun r => Y (r, p.2)) r
  have hXm : Measurable X := by
    refine (hX0m.comp measurable_snd).add ?_
    have h : Measurable fun q : (ℝ × Vec d) × ℝ =>
        if -1 < q.2 ∧ q.2 ≤ q.1.1 then Y (q.2, q.1.2) else 0 := by
      refine Measurable.ite ?_
        (hYm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
        measurable_const
      exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    have h' := h.stronglyMeasurable.integral_prod_right' (ν := volume)
    convert h'.measurable using 1
    funext p
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [Set.indicator_apply, mem_Ioc]
  have hX : ∀ σ ∈ Icc (-1 : ℝ) 1, (fun z => X (σ, z)) =ᵐ[volume] u' σ := by
    intro σ hσ
    have hint : Integrable w' (volume.restrict (Ioc (-1) σ)) :=
      (hw'c.integrableOn_Icc (a := -1) (b := σ)).mono_set Ioc_subset_Icc_self
    have hball : ∀ n : ℕ, ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : Vec d) n),
        X (σ, z) = u' σ z := by
      intro n
      have h := (short_time_coeFn_integral_joint_l2_local hint hYm hY
        (Metric.closedBall (0 : Vec d) n) (isCompact_closedBall _ _).measure_ne_top).2
      have hsum : (∫ r, w' r ∂volume.restrict (Ioc (-1) σ)) = u' σ - u' (-1) := by
        rw [← intervalIntegral.integral_of_le hσ.1, hFTC σ hσ]
      rw [hsum] at h
      filter_upwards [h, ae_restrict_of_ae (Lp.coeFn_sub (u' σ) (u' (-1)))] with z h1 h2
      change X0 z + (∫ r, (Ioc (-1) σ).indicator (fun r => Y (r, z)) r) = u' σ z
      rw [integral_indicator measurableSet_Ioc, ← h1, h2]
      simp only [Pi.sub_apply, X0]
      ring
    have h := (ae_restrict_iUnion_iff _ _).mpr hball
    rwa [Metric.iUnion_closedBall_nat, Measure.restrict_univ] at h
  let J : ℝ → Vec d → Fin d → ℂ := fun s z j => (R : ℂ) * H j ((t : ℝ) + R ^ 2 * s, Φ z)
  have hHΦ : ∀ (j : Fin d) (s : ℝ),
      (fun z => J s z j) =ᵐ[volume] fun z => (R : ℂ) * G ((t : ℝ) + R ^ 2 * s) j (Φ z) := by
    intro j s
    filter_upwards [(adj_qmp x₀ hR).ae_eq_comp (hHae j ((t : ℝ) + R ^ 2 * s))] with z hz
    change (R : ℂ) * H j ((t : ℝ) + R ^ 2 * s, Φ z) =
      (R : ℂ) * G ((t : ℝ) + R ^ 2 * s) j (Φ z)
    rw [show H j ((t : ℝ) + R ^ 2 * s, Φ z) = G ((t : ℝ) + R ^ 2 * s) j (Φ z) from hz]
  have hJ : ∀ (j : Fin d) (s : ℝ),
      (fun z => J s z j) =ᵐ[volume] ((R : ℂ) • T (G ((t : ℝ) + R ^ 2 * s) j) :
        Lp ℂ 2 (volume : Measure (Vec d))) := by
    intro j s
    filter_upwards [hHΦ j s, adjPull_coe x₀ hR (G ((t : ℝ) + R ^ 2 * s) j),
      Lp.coeFn_smul (R : ℂ) (T (G ((t : ℝ) + R ^ 2 * s) j))] with z h1 h2 h3
    rw [h1, h3, Pi.smul_apply, smul_eq_mul]
    exact congrArg _ h2.symm
  have hY2 := adj_memLp_joint (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)) hw'c hYm (fun σ _ => hY σ)
  have hJ2 : ∀ j, MemLp (fun p : ℝ × Vec d => J p.1 p.2 j) 2
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod volume) := by
    intro j
    have hc : Continuous fun s : ℝ => (R : ℂ) • T (G ((t : ℝ) + R ^ 2 * s) j) :=
      (T.continuous.comp ((hGc j).comp (continuous_const.add (continuous_id.const_mul _) :
        Continuous fun s : ℝ => (t : ℝ) + R ^ 2 * s))).const_smul (R : ℂ)
    have hJm : Measurable fun p : ℝ × Vec d => J p.1 p.2 j :=
      measurable_const.mul ((hHm j).comp
        (((measurable_const.add (measurable_fst.const_mul (R ^ 2)))).prodMk
          (hΦm.comp measurable_snd)))
    exact adj_memLp_joint isCompact_Icc hc hJm (fun s _ => hJ j s)
  have hu0 : u' 0 = T (Q t f) := by
    have : τ 0 = t := by
      simp only [τ, mul_zero, add_zero, Real.toNNReal_coe]
    simp only [u', u, this]
  refine ⟨X, Y, J, u', hXm, hYm, hu'c, hu0, hX, fun s hs => ?_, fun s => ?_,
    fun s j => hHΦ j s, hY2, hJ2, ?_⟩
  · exact (hX s hs).trans (adjPull_coe x₀ hR (u s))
  · filter_upwards [hVΦ s] with z hz
    change ((R ^ 2 : ℝ) : ℂ) * V (s, Φ z) = _
    rw [hz]
  · intro K hKc
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hKc.measure_ne_top
    have hYi : Integrable Y ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict K)) :=
      (hY2.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integrable
        (by norm_num)
    filter_upwards [hYi.prod_left_ae] with x hx L ψ hψ hψa hψb
    have hYx : IntervalIntegrable (fun s => Y (s, x)) volume (-1) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hx
    have hLY : IntervalIntegrable (fun s => L (Y (s, x))) volume (-1) 1 :=
      ⟨L.integrable_comp hYx.1, L.integrable_comp hYx.2⟩
    refine adj_time_weak hLY (L (X0 x)) (X := fun s => L (X (s, x))) ?_ ψ hψ hψa hψb
    intro s hs
    have hsub : IntervalIntegrable (fun r => Y (r, x)) volume (-1) s := hYx.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc le_rfl hs.2)
    change L (X (s, x)) = L (X0 x) + ∫ r in (-1 : ℝ)..s, L (Y (r, x))
    rw [L.intervalIntegral_comp_comm hsub, ← map_add, intervalIntegral.integral_of_le hs.1,
      ← integral_indicator measurableSet_Ioc]

end EinsteinFull
