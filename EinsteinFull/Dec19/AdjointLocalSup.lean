import EinsteinFull.Dec19.AdjointCoreSup

/-! Local sup estimate for the physical transpose evolution of one fixed
continuous elliptic field: at scale `R` with `R² ≤ t` and `R ‖ζ‖ ≤ 1` the value
at time `t` is controlled by the local `L²` norms at the times near `t`. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace EinsteinFull
open EinsteinRelation Blueprint

variable {d : ℕ}

/-- The unweighted growth of the transpose evolution. -/
theorem adj_pdag_norm {a : Vec d → Mat d} {Λ : ℝ}
    (hell : ∀ x, S5Elliptic (fun j k => a x j k) Λ)
    (hmeas : ∀ j k, Measurable fun x => a x j k) (i : Fin d) (ζ : ℂ)
    {P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Vec d))}
    (hP : IsPhysicalComplexTransposeSemigroup a i ζ P Pdag) (t : ℝ≥0)
    (f : Lp ℂ 2 (volume : Measure (Vec d))) :
    ‖Pdag t f‖ ≤ Real.exp (5 * Λ ^ 3 * ‖ζ‖ ^ 2 * (t : ℝ)) * ‖f‖ := by
  have h := (s5_weighted_transpose hell hmeas i ζ hP t 0 (ψ := fun _ => 0)
    (fun x y => by simp [euclideanNorm]) f (by simpa using Lp.memLp f)).2
  simpa [Lp.norm_def] using h

/-- The local sup estimate for data in the generator domain. -/
theorem adj_local_sup_regular (d : ℕ) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ A : C(Vec d, Mat d), (∀ x, S5Elliptic (A x) Λ) →
    ∀ (i : Fin d) (ζ : ℂ)
      (P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalComplexTransposeSemigroup (fun x => A x) i ζ P Pdag →
    ∀ (t : ℝ≥0) (x₀ : Vec d) (R : ℝ), 0 < R → R ^ 2 ≤ (t : ℝ) → R * ‖ζ‖ ≤ 1 →
    ∀ f g, IsPhysicalComplexTransposeGeneratorPair (fun x => A x) i ζ f g →
    ∀ N : ℝ, 0 ≤ N →
      (∀ s : ℝ≥0, |(s : ℝ) - (t : ℝ)| ≤ R ^ 2 →
        ∫ x in {x | euclideanNorm (x - x₀) < R}, ‖(Pdag s f) x‖ ^ 2 ≤ N ^ 2) →
      ∀ᵐ x ∂volume, euclideanNorm (x - x₀) < c * R →
        ‖(Pdag t f) x‖ ≤ C * N / √(R ^ d) := by
  obtain ⟨C, c, hC, hc, hc1, hcore⟩ := adj_core_sup d Λ hΛ
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  refine ⟨C, c, hC, hc, ?_⟩
  intro A hA i ζ P Pdag hP t x₀ R hR hRt hRζ f g hfg N hN hL2
  have ha : ∀ j k, MemLp (fun x => (A x j k : ℂ)) ∞ volume := fun j k =>
    memLp_top_of_bound
      (Complex.continuous_ofReal.comp (A.continuous.matrix_elem j k)).aestronglyMeasurable Λ
      (ae_of_all _ fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (hA x).entry_abs_le j k)
  have hA_ae : ∀ᵐ x ∂volume, S5Elliptic (A x) Λ := ae_of_all _ hA
  have hp : S5Semigroup Pdag (IsPhysicalComplexTransposeGeneratorPair (fun x => A x) i ζ) :=
    ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩
  -- the orbit on the unit time window
  let τ : ℝ → ℝ≥0 := fun σ => ((t : ℝ) + R ^ 2 * σ).toNNReal
  have hτc : Continuous τ := continuous_real_toNNReal.comp (by fun_prop)
  have hτ0 : ∀ σ ∈ Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) + R ^ 2 * σ := fun σ hσ => by
    nlinarith [hσ.1, sq_nonneg R]
  let u : ℝ → Lp ℂ 2 (volume : Measure (Vec d)) := fun σ => Pdag (τ σ) f
  let v : ℝ → Lp ℂ 2 (volume : Measure (Vec d)) := fun σ => Pdag (τ σ) g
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
  -- the gradient
  obtain ⟨G, H, hH1, hGc, hHm, hHae, -⟩ :=
    short_time_physical_transpose_joint_gradient ha hΛ0 hA_ae hP hfg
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
  set K : Set (Vec d) := Metric.closedBall 0 1 with hK
  set U : Set (Vec d) := PDE.euclideanBall (0 : PDE.Vec d) 1 with hU
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hm : (volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict K) ≤
      (volume.restrict (Icc (-1 : ℝ) 1)).prod volume :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hY2 := (adj_memLp_joint isCompact_Icc hw'c hYm (fun σ _ => hY σ)).mono_measure hm
  have hJ2 : ∀ j, MemLp (fun p : ℝ × Vec d => J p.1 p.2 j) 2
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict K)) := by
    intro j
    have hc : Continuous fun s : ℝ => (R : ℂ) • T (G ((t : ℝ) + R ^ 2 * s) j) :=
      (T.continuous.comp ((hGc j).comp (continuous_const.add (continuous_id.const_mul _) :
        Continuous fun s : ℝ => (t : ℝ) + R ^ 2 * s))).const_smul (R : ℂ)
    have hJm : Measurable fun p : ℝ × Vec d => J p.1 p.2 j :=
      measurable_const.mul ((hHm j).comp
        (((measurable_const.add (measurable_fst.const_mul (R ^ 2)))).prodMk
          (hΦm.comp measurable_snd)))
    exact (adj_memLp_joint isCompact_Icc hc hJm (fun s _ => hJ j s)).mono_measure hm
  have hXl : ∀ s ∈ Icc (-1 : ℝ) 1, MemLp (fun z => X (s, z)) 2 volume := fun s hs =>
    (Lp.memLp (u' s)).ae_eq (hX s hs).symm
  have htime : ∀ᵐ x ∂volume.restrict K, ∀ L : ℂ →L[ℝ] ℝ,
      ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ (-1) = 0 → ψ 1 = 0 →
        (∫ s in (-1 : ℝ)..1,
          deriv ψ s * L (X (s, x)) + ψ s * L (Y (s, x))) = 0 := by
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hKc.measure_ne_top
    have hYi : Integrable Y ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict K)) :=
      hY2.integrable (by norm_num)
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
  have hXu : ∀ s ∈ Icc (-1 : ℝ) 1,
      (fun z => X (s, z)) =ᵐ[volume] fun z => u s (Φ z) := fun s hs =>
    (hX s hs).trans (adjPull_coe x₀ hR (u s))
  have hJl : ∀ (j : Fin d) (s : ℝ), MemLp (fun z => J s z j) 2 volume := fun j s =>
    (Lp.memLp _).ae_eq (hJ j s).symm
  have hgrad : ∀ s ∈ Icc (-1 : ℝ) 1,
      HasWeakGradient U (fun x => (X (s, x)).re) (fun x j => (J s x j).re) ∧
      HasWeakGradient U (fun x => (X (s, x)).im) (fun x j => (J s x j).im) := by
    intro s hs
    have hG := hH1 ((t : ℝ) + R ^ 2 * s)
    constructor <;> intro j
    · refine adj_weakPartial x₀ hR j (m := 1) (hG.1 j) ?_ ?_ ?_ ?_ U
      · filter_upwards [hXu s hs] with z hz
        rw [hz, one_mul]
      · filter_upwards [hHΦ j s] with z hz
        rw [hz, one_mul, Complex.re_ofReal_mul]
      · exact (hXl s hs).re.locallyIntegrable one_le_two
      · exact (hJl j s).re.locallyIntegrable one_le_two
    · refine adj_weakPartial x₀ hR j (m := 1) (hG.2 j) ?_ ?_ ?_ ?_ U
      · filter_upwards [hXu s hs] with z hz
        rw [hz, one_mul]
      · filter_upwards [hHΦ j s] with z hz
        rw [hz, one_mul, Complex.im_ofReal_mul]
      · exact (hXl s hs).im.locallyIntegrable one_le_two
      · exact (hJl j s).im.locallyIntegrable one_le_two
  have hmul : ∀ (j k : Fin d) (w : Vec d → ℂ), MemLp w 2 volume →
      MemLp (fun z => (A (Φ z) j k : ℂ) * w z) 2 volume := fun j k w hw =>
    hw.of_le_mul (c := Λ)
      ((Complex.continuous_ofReal.comp
        ((A.continuous.comp hΦc).matrix_elem j k)).aestronglyMeasurable.mul hw.aestronglyMeasurable)
      (ae_of_all _ fun z => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hA _).entry_abs_le j k) (norm_nonneg _))
  have hspace : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ L : ℂ →L[ℝ] ℝ,
      HasWeakDivergence K
        (fun x j => L ((∑ k, (A (Φ x) j k : ℂ) * J s x k) -
          2 * ((R : ℂ) * ζ) * (A (Φ x) j i : ℂ) * X (s, x)))
        (fun x => L (2 * Y (s, x))) := by
    intro s hs L
    have hug := short_time_physical_transpose_map_generator hP hfg (τ s)
    have hd0 := short_time_physical_transpose_generator_divergence (fun x => A x) i ζ ha
      (u s) (v s) (G ((t : ℝ) + R ^ 2 * s)) (hH1 _) hug L
    refine adj_weakDiv x₀ hR (m := R) hd0 ?_ ?_ ?_ ?_ K
    · intro j
      filter_upwards [hXu s hs, ae_all_iff.mpr (fun k => hHΦ k s)] with z hz hzJ
      have he : (∑ k, (A (Φ z) j k : ℂ) * J s z k) -
            2 * ((R : ℂ) * ζ) * (A (Φ z) j i : ℂ) * X (s, z) =
          R • ((∑ k, (A (Φ z) k j : ℂ) * G ((t : ℝ) + R ^ 2 * s) k (Φ z)) -
            2 * ζ * (A (Φ z) j i : ℂ) * u s (Φ z)) := by
        rw [Complex.real_smul, mul_sub, Finset.mul_sum, hz]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [hzJ k, (hA (Φ z)).symm j k]
          ring
        · ring
      change L _ = R * L _
      rw [he, map_smul, smul_eq_mul]
    · filter_upwards [hVΦ s] with z hz
      have he : 2 * Y (s, z) = (R ^ 2 : ℝ) • (2 * v s (Φ z)) := by
        change 2 * (((R ^ 2 : ℝ) : ℂ) * V (s, Φ z)) = _
        rw [Complex.real_smul, hz]
        ring
      change L _ = R * R * L _
      rw [he, map_smul, smul_eq_mul]
      ring
    · intro j
      have h1 := (memLp_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) =>
        hmul j k _ (hJl k s)).sub ((hmul j i _ (hXl s hs)).const_mul (2 * ((R : ℂ) * ζ)))
      have h2 : MemLp (fun z => (∑ k, (A (Φ z) j k : ℂ) * J s z k) -
          2 * ((R : ℂ) * ζ) * (A (Φ z) j i : ℂ) * X (s, z)) 2 volume :=
        h1.ae_eq (ae_of_all _ fun z => by simp only [Pi.sub_apply, mul_assoc])
      exact (L.comp_memLp' h2).locallyIntegrable one_le_two
    · have h1 : MemLp (fun z => 2 * Y (s, z)) 2 volume :=
        ((Lp.memLp (w' s)).ae_eq (hY s).symm).const_mul 2
      exact (L.comp_memLp' h1).locallyIntegrable one_le_two
  -- the unit scale bound
  let A' : C(Vec d, Mat d) := A.comp ⟨Φ, hΦc⟩
  have hζ' : ‖(R : ℂ) * ζ‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact hRζ
  set E : Set (Vec d) := {x | euclideanNorm (x - x₀) < R} with hE
  have hEm : MeasurableSet E := by
    have hc : Continuous fun x : Vec d => euclideanNorm (x - x₀) := by
      unfold euclideanNorm euclideanSq dot
      fun_prop
    exact measurableSet_lt hc.measurable measurable_const
  have hN' : 0 ≤ N / √(R ^ d) := by positivity
  have hinner : ∀ s ∈ Icc (-1 : ℝ) 1,
      (∫⁻ w in U, ‖X (s, w)‖ₑ ^ 2) ≤ ENNReal.ofReal ((N / √(R ^ d)) ^ 2) := by
    intro s hs
    have hUm : MeasurableSet U := (adj_isOpen_ball 1).measurableSet
    have husm : Measurable fun x => ‖u s x‖ₑ ^ 2 :=
      ((Lp.stronglyMeasurable (u s)).measurable.enorm).pow_const 2
    have h2 : (∫⁻ w, U.indicator (fun w => ‖X (s, w)‖ₑ ^ 2) w) =
        ∫⁻ w, E.indicator (fun x => ‖u s x‖ₑ ^ 2) (x₀ + R • w) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hXu s hs] with z hz
      have hiff : z ∈ U ↔ x₀ + R • z ∈ E := by
        rw [hU, adj_mem_ball one_pos, hE, mem_setOf_eq, add_sub_cancel_left,
          adj_euclideanNorm_smul hR.le]
        constructor
        · intro h
          nlinarith
        · intro h
          exact lt_of_mul_lt_mul_left (by rwa [mul_one]) hR.le
      by_cases hzm : z ∈ U
      · rw [Set.indicator_of_mem hzm, Set.indicator_of_mem (hiff.mp hzm), hz]
      · rw [Set.indicator_of_notMem hzm, Set.indicator_of_notMem (fun h => hzm (hiff.mpr h))]
    have h3 : (∫⁻ x, E.indicator (fun x => ‖u s x‖ₑ ^ 2) x) ≤ ENNReal.ofReal (N ^ 2) := by
      rw [lintegral_indicator hEm]
      have hint : Integrable (fun x => ‖u s x‖ ^ 2) (volume.restrict E) :=
        (Lp.memLp (u s)).norm.integrable_sq.mono_measure Measure.restrict_le_self
      have he : (∫⁻ x in E, ‖u s x‖ₑ ^ 2) = ENNReal.ofReal (∫ x in E, ‖u s x‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg _)]
        refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [he]
      refine ENNReal.ofReal_le_ofReal (hL2 (τ s) ?_)
      rw [show (τ s : ℝ) = (t : ℝ) + R ^ 2 * s from Real.coe_toNNReal _ (hτ0 s hs),
        add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg R)]
      exact mul_le_of_le_one_right (sq_nonneg R) (abs_le.mpr ⟨hs.1, hs.2⟩)
    rw [← lintegral_indicator hUm, h2, adj_lintegral_affine x₀ hR (husm.indicator hEm),
      div_pow, Real.sq_sqrt (pow_pos hR d).le, div_eq_inv_mul,
      ENNReal.ofReal_mul (p := (R ^ d)⁻¹) (by positivity)]
    gcongr
  have h5 := hcore A' (fun x => hA _) i ((R : ℂ) * ζ) hζ' X Y J u' hXm hu'c hX hY2 hJ2
    htime hgrad hspace (N / √(R ^ d)) hN' hinner
  have hu0 : u' 0 = T (Pdag t f) := by
    have : τ 0 = t := by
      simp only [τ, mul_zero, add_zero, Real.toNNReal_coe]
    simp only [u', u, this]
  have h6 : ∀ᵐ z ∂volume, euclideanNorm z < c →
      ‖(Pdag t f) (x₀ + R • z)‖ ≤ C * (N / √(R ^ d)) := by
    filter_upwards [h5, adjPull_coe x₀ hR (Pdag t f)] with z hz hcz hzE
    have h := hz hzE
    rw [hu0] at h
    rwa [hcz] at h
  have h7 := (adj_qmp (-(R⁻¹ • x₀)) (inv_pos.mpr hR)).ae h6
  filter_upwards [h7] with x hx hxb
  have e' : -(R⁻¹ • x₀) + R⁻¹ • x = R⁻¹ • (x - x₀) := by
    rw [smul_sub]
    abel
  have e : x₀ + R • (R⁻¹ • (x - x₀)) = x := by
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
  have h := hx (by
    rw [e', adj_euclideanNorm_smul (inv_pos.mpr hR).le, inv_mul_lt_iff₀ hR, mul_comm R]
    exact hxb)
  rw [e', e] at h
  rwa [mul_div_assoc]

/-- The local sup estimate for every `L²` datum. -/
theorem adj_local_sup (d : ℕ) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ A : C(Vec d, Mat d), (∀ x, S5Elliptic (A x) Λ) →
    ∀ (i : Fin d) (ζ : ℂ)
      (P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalComplexTransposeSemigroup (fun x => A x) i ζ P Pdag →
    ∀ (t : ℝ≥0) (x₀ : Vec d) (R : ℝ), 0 < R → R ^ 2 ≤ (t : ℝ) → R * ‖ζ‖ ≤ 1 →
    ∀ (f : Lp ℂ 2 (volume : Measure (Vec d))) (N : ℝ), 0 ≤ N →
      (∀ s : ℝ≥0, |(s : ℝ) - (t : ℝ)| ≤ R ^ 2 →
        ∫ x in {x | euclideanNorm (x - x₀) < R}, ‖(Pdag s f) x‖ ^ 2 ≤ N ^ 2) →
      ∀ᵐ x ∂volume, euclideanNorm (x - x₀) < c * R →
        ‖(Pdag t f) x‖ ≤ C * N / √(R ^ d) := by
  obtain ⟨C, c, hC, hc, hreg⟩ := adj_local_sup_regular d Λ hΛ
  refine ⟨C, c, hC, hc, ?_⟩
  intro A hA i ζ P Pdag hP t x₀ R hR hRt hRζ f N hN hL2
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hp : S5Semigroup Pdag (IsPhysicalComplexTransposeGeneratorPair (fun x => A x) i ζ) :=
    ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩
  have hmeas : ∀ j k, Measurable fun x => A x j k := fun j k =>
    (A.continuous.matrix_elem j k).measurable
  obtain ⟨F, G, hgen, htend⟩ := hp.exists_gen_approx f
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
  have hδt : Tendsto δ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hδ0⟩
  have hF : Tendsto (fun n => F (δ n)) atTop (𝓝 f) := htend.comp hδt
  set M : ℝ := Real.exp (10 * Λ ^ 3 * ‖ζ‖ ^ 2 * (t : ℝ)) with hM
  set e : ℕ → ℝ := fun n => N + M * ‖F (δ n) - f‖ with he
  have he0 : ∀ n, 0 ≤ e n := fun n => by positivity
  set E : Set (Vec d) := {x | euclideanNorm (x - x₀) < R} with hE
  let rE := LpToLpRestrictCLM (Vec d) ℂ ℂ volume 2 E
  have hrE : ∀ w : Lp ℂ 2 (volume : Measure (Vec d)),
      (∫ x in E, ‖w x‖ ^ 2) = ‖rE w‖ ^ 2 := by
    intro w
    rw [adj_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [LpToLpRestrictCLM_coeFn ℂ E w] with x hx
    rw [hx]
  have hrEn : ∀ w : Lp ℂ 2 (volume : Measure (Vec d)), ‖rE w‖ ≤ ‖w‖ := fun w =>
    norm_Lp_toLp_restrict_le E w
  have hbound : ∀ n, ∀ᵐ x ∂volume, x ∈ {x | euclideanNorm (x - x₀) < c * R} →
      ‖(Pdag t (F (δ n))) x‖ ≤ C * e n / √(R ^ d) := by
    intro n
    refine hreg A hA i ζ P Pdag hP t x₀ R hR hRt hRζ (F (δ n)) (G (δ n))
      (hgen _ (hδ0 n)) (e n) (he0 n) ?_
    intro s hs
    rw [hrE]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have hsplit : F (δ n) = f + (F (δ n) - f) := by abel
    rw [hsplit, map_add, map_add]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖rE (Pdag s f)‖ ≤ N := by
      have h := hL2 s hs
      rw [hrE] at h
      exact (sq_le_sq₀ (norm_nonneg _) hN).mp h
    have h2 : ‖rE (Pdag s (F (δ n) - f))‖ ≤ M * ‖F (δ n) - f‖ := by
      refine (hrEn _).trans ((adj_pdag_norm hA hmeas i ζ hP s _).trans ?_)
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hs2 : (s : ℝ) ≤ 2 * (t : ℝ) := by
        have := (abs_le.mp hs).2
        linarith
      have h0 : 0 ≤ 5 * Λ ^ 3 * ‖ζ‖ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hs2 h0]
    exact add_le_add h1 h2
  have hlim : Tendsto (fun n => C * e n / √(R ^ d)) atTop (𝓝 (C * N / √(R ^ d))) := by
    have h1 : Tendsto (fun n => ‖F (δ n) - f‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hF
    have h2 : Tendsto e atTop (𝓝 (N + M * 0)) := tendsto_const_nhds.add (h1.const_mul M)
    rw [mul_zero, add_zero] at h2
    exact (h2.const_mul C).div_const _
  exact adj_ae_bound_of_tendsto (((Pdag t).continuous.tendsto f).comp hF) hlim hbound

end EinsteinFull
