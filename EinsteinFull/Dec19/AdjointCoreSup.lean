import EinsteinFull.Dec19.AdjointLocalMax
import EinsteinFull.Calculus.S5OffDiagonalSupport
import EinsteinFull.Calculus.C8EndpointTransposeProjection

/-! The local maximum principle on the unit scale, for a complex function on
`[-1,1] × B₁` that solves the conservative transpose equation with continuous
`L²` slices: an `L²` bound of the slices gives a pointwise bound of the slice at
time zero near the origin. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace EinsteinFull
open EinsteinRelation Blueprint

variable {d : ℕ}

variable {d : ℕ}

theorem adj_euclideanNorm_smul {R : ℝ} (hR : 0 ≤ R) (z : Vec d) :
    euclideanNorm (R • z) = R * euclideanNorm z := by
  unfold euclideanNorm euclideanSq dot
  have h : (∑ i, (R • z) i * (R • z) i) = R ^ 2 * ∑ i, z i * z i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR]

theorem adj_abs_apply_le (z : Vec d) (i : Fin d) : |z i| ≤ euclideanNorm z := by
  apply Real.abs_le_sqrt
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => z j * z j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem adj_mem_ball {r : ℝ} (hr : 0 < r) (z : Vec d) :
    z ∈ PDE.euclideanBall (0 : PDE.Vec d) r ↔ euclideanNorm z < r := by
  have h : PDE.euclideanSqDist z 0 = euclideanSq z := by
    simp [PDE.euclideanSqDist, PDE.vecNormSq, PDE.vecDot, euclideanSq, dot]
  change PDE.euclideanSqDist z 0 < r ^ 2 ↔ _
  rw [h, euclideanNorm, Real.sqrt_lt' hr]

theorem adj_isOpen_ball (r : ℝ) : IsOpen (PDE.euclideanBall (0 : PDE.Vec d) r) := by
  have h : Continuous fun z : PDE.Vec d => PDE.euclideanSqDist z 0 := by
    unfold PDE.euclideanSqDist PDE.vecNormSq PDE.vecDot
    fun_prop
  exact isOpen_lt h continuous_const

theorem adj_ball_subset_closedBall {r : ℝ} (hr : 0 < r) :
    PDE.euclideanBall (0 : PDE.Vec d) r ⊆ Metric.closedBall (0 : Vec d) r := by
  intro z hz
  rw [adj_mem_ball hr] at hz
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le]
  exact fun i => (adj_abs_apply_le z i).trans hz.le

/-- A bound holding a.e. on a set passes to an `L²` limit. -/
theorem adj_ae_bound_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Set α}
    {w : ℕ → Lp ℂ 2 μ} {w₀ : Lp ℂ 2 μ} (h : Tendsto w atTop (𝓝 w₀))
    {K : ℕ → ℝ} {K₀ : ℝ} (hK : Tendsto K atTop (𝓝 K₀))
    (hb : ∀ n, ∀ᵐ x ∂μ, x ∈ E → ‖w n x‖ ≤ K n) :
    ∀ᵐ x ∂μ, x ∈ E → ‖w₀ x‖ ≤ K₀ := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.mpr hb] with x hx hbx hxE
  exact le_of_tendsto_of_tendsto hx.norm (hK.comp hns.tendsto_atTop)
    (Eventually.of_forall fun n => hbx (ns n) hxE)

theorem adj_lintegral_affine (x₀ : Vec d) {R : ℝ} (hR : 0 < R) {h : Vec d → ℝ≥0∞}
    (hh : Measurable h) :
    (∫⁻ z, h (x₀ + R • z)) = ENNReal.ofReal (R ^ d)⁻¹ * ∫⁻ y, h y := by
  rw [← lintegral_map (μ := volume) hh (adj_qmp x₀ hR).measurable, adj_map_affine x₀ hR,
    lintegral_smul_measure, smul_eq_mul]


/-- The unit scale sup bound. -/
theorem adj_core_sup (d : ℕ) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c ≤ 1 ∧
    ∀ A : C(Vec d, Mat d), (∀ x, S5Elliptic (A x) Λ) →
    ∀ (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 1 →
    ∀ (X Y : ℝ × Vec d → ℂ) (J : ℝ → Vec d → Fin d → ℂ)
      (u' : ℝ → Lp ℂ 2 (volume : Measure (Vec d))),
      Measurable X → Continuous u' →
      (∀ s ∈ Icc (-1 : ℝ) 1, (fun z => X (s, z)) =ᵐ[volume] u' s) →
      MemLp Y 2 ((volume.restrict (Icc (-1 : ℝ) 1)).prod
        (volume.restrict (Metric.closedBall (0 : Vec d) 1))) →
      (∀ j, MemLp (fun p : ℝ × Vec d => J p.1 p.2 j) 2 ((volume.restrict (Icc (-1 : ℝ) 1)).prod
        (volume.restrict (Metric.closedBall (0 : Vec d) 1)))) →
      (∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : Vec d) 1), ∀ L : ℂ →L[ℝ] ℝ,
        ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ (-1) = 0 → ψ 1 = 0 →
          (∫ s in (-1 : ℝ)..1,
            deriv ψ s * L (X (s, x)) + ψ s * L (Y (s, x))) = 0) →
      (∀ s ∈ Icc (-1 : ℝ) 1,
        HasWeakGradient (PDE.euclideanBall (0 : PDE.Vec d) 1)
          (fun x => (X (s, x)).re) (fun x j => (J s x j).re) ∧
        HasWeakGradient (PDE.euclideanBall (0 : PDE.Vec d) 1)
          (fun x => (X (s, x)).im) (fun x j => (J s x j).im)) →
      (∀ s ∈ Icc (-1 : ℝ) 1, ∀ L : ℂ →L[ℝ] ℝ,
        HasWeakDivergence (Metric.closedBall (0 : Vec d) 1)
          (fun x j => L ((∑ k, (A x j k : ℂ) * J s x k) - 2 * ζ * (A x j i : ℂ) * X (s, x)))
          (fun x => L (2 * Y (s, x)))) →
    ∀ N : ℝ, 0 ≤ N →
      (∀ s ∈ Icc (-1 : ℝ) 1,
        (∫⁻ w in PDE.euclideanBall (0 : PDE.Vec d) 1, ‖X (s, w)‖ₑ ^ 2) ≤
          ENNReal.ofReal (N ^ 2)) →
      ∀ᵐ z ∂volume, euclideanNorm z < c → ‖u' 0 z‖ ≤ C * N := by
  obtain ⟨C₁, hC₁, hmax⟩ :=
    Blueprint.short_time_transpose_normalized_lift_local_max (d := d) Λ 1 hΛ zero_le_one
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hsΛ : 1 ≤ √Λ := Real.one_le_sqrt.mpr hΛ
  set q : ℝ := (2 * √Λ)⁻¹ with hqdef
  have hq : 0 < q := inv_pos.mpr (by positivity)
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h4q : 4 * Λ * q ^ 2 = 1 := by
    have hs : √Λ ^ 2 = Λ := Real.sq_sqrt hΛ0.le
    rw [hqdef, inv_pow, mul_pow, hs]
    field_simp
    ring
  set V₂ : ℝ := (volume (PDE.euclideanBall (0 : PDE.Vec 2) (1 / 2))).toReal with hV₂
  have hV₂0 : 0 ≤ V₂ := ENNReal.toReal_nonneg
  set C₂ : ℝ := 4 * V₂ * (q ^ d)⁻¹ with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set C₃ : ℝ := (1 + 4 * Real.pi / (q * (3 / 8))) * (C₁ * √C₂) with hC₃
  have hC₃0 : 0 ≤ C₃ := by
    have := Real.pi_pos
    positivity
  have hq316 : 3 * q / 16 ≤ 1 := by linarith
  refine ⟨C₃ + 1, 3 * q / 16, by positivity, by positivity, hq316, ?_⟩
  intro A hA i ζ hζ X Y J u' hXm hu'c hX hY2 hJ2 htime hgrad hspace N hN hN1
  set K : Set (Vec d) := Metric.closedBall 0 1 with hK
  set U : Set (Vec d) := PDE.euclideanBall (0 : PDE.Vec d) 1 with hU
  have hUo : IsOpen U := adj_isOpen_ball 1
  have hUK : U ⊆ K := adj_ball_subset_closedBall one_pos
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hX2 := (adj_memLp_joint isCompact_Icc hu'c hXm hX).mono_measure
    (Measure.prod_mono le_rfl Measure.restrict_le_self :
      (volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict K) ≤
        (volume.restrict (Icc (-1 : ℝ) 1)).prod volume)
  have hslice : ∀ s ∈ Icc (-1 : ℝ) 1, MemLp (fun x => X (s, x)) 2 (volume.restrict K) :=
    fun s hs => ((Lp.memLp (u' s)).ae_eq (hX s hs).symm).mono_measure Measure.restrict_le_self
  have hcont : ∀ r ∈ Icc (-1 : ℝ) 1,
      Tendsto (fun s => ∫ x in K, ‖X (s, x) - X (r, x)‖ ^ 2)
        (𝓝[Icc (-1 : ℝ) 1] r) (𝓝 0) := by
    intro r hr
    have hlim : Tendsto (fun s => ‖u' s - u' r‖ ^ 2) (𝓝[Icc (-1 : ℝ) 1] r) (𝓝 0) := by
      have h : Tendsto (fun s => ‖u' s - u' r‖ ^ 2) (𝓝 r) (𝓝 (‖u' r - u' r‖ ^ 2)) :=
        ((hu'c.sub continuous_const).norm.pow 2).tendsto r
      rw [sub_self, norm_zero, zero_pow two_ne_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun s => integral_nonneg fun x => sq_nonneg _)
      ?_ hlim
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    rw [adj_norm_sq_eq_integral]
    have hae : (fun x => ‖X (s, x) - X (r, x)‖ ^ 2) =ᵐ[volume]
        fun x => ‖(u' s - u' r) x‖ ^ 2 := by
      filter_upwards [hX s hs, hX r hr, Lp.coeFn_sub (u' s) (u' r)] with x h1 h2 h3
      rw [h1, h2, h3]
      rfl
    rw [integral_congr_ae (ae_restrict_of_ae hae)]
    exact setIntegral_le_integral (Lp.memLp (u' s - u' r)).norm.integrable_sq
      (ae_of_all _ fun x => sq_nonneg _)
  -- the lift and the local maximum principle
  have hV2f : volume (PDE.euclideanBall (0 : PDE.Vec 2) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono (adj_ball_subset_closedBall one_pos))
      (isCompact_closedBall _ _).measure_lt_top
  have hr : ∀ y ∈ PDE.euclideanBall (0 : PDE.Vec 2) 1, y 0 ≤ 1 := fun y hy =>
    (le_abs_self _).trans ((adj_abs_apply_le y 0).trans ((adj_mem_ball one_pos y).mp hy).le)
  obtain ⟨w, hw, hweak⟩ := adj_transpose_lift K U hKc hUo hUK
    (PDE.euclideanBall (0 : PDE.Vec 2) 1) (adj_isOpen_ball 1) hV2f 1 hr
    (fun x => A x) A.continuous (fun x j k => (hA _).symm j k) i ζ X Y J
    hX2 hY2 hJ2 hslice hcont htime hgrad hspace
  have hsup := (hmax A (fun x => hA _) i ζ hζ X w hw hweak q hq hq1 0
    (by rw [h4q]; norm_num) zero_le_one).2
  simp only [zero_add, h4q, one_mul] at hsup
  let Z : PDE.Vec d × ℝ → ℂ := fun p => X (p.2, q • p.1)
  have hZm : Measurable Z :=
    hXm.comp (measurable_snd.prodMk (measurable_fst.const_smul q))
  have hinner : ∀ s ∈ Icc (-1 : ℝ) 1,
      (∫⁻ y in PDE.euclideanBall (0 : PDE.Vec d) (1 / 2), ‖Z (y, s)‖ₑ ^ 2) ≤
        ENNReal.ofReal ((q ^ d)⁻¹ * N ^ 2) := by
    intro s hs
    set B1 : Set (Vec d) := PDE.euclideanBall (0 : PDE.Vec d) 1 with hB1
    have hB1m : MeasurableSet B1 := (adj_isOpen_ball 1).measurableSet
    have hXsm : Measurable fun w => ‖X (s, w)‖ₑ ^ 2 :=
      ((hXm.comp measurable_prodMk_left).enorm).pow_const 2
    have h1 : (∫⁻ y in PDE.euclideanBall (0 : PDE.Vec d) (1 / 2), ‖Z (y, s)‖ₑ ^ 2) ≤
        ∫⁻ y, B1.indicator (fun w => ‖X (s, w)‖ₑ ^ 2) (0 + q • y) := by
      rw [← lintegral_indicator (adj_isOpen_ball _).measurableSet]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ PDE.euclideanBall (0 : PDE.Vec d) (1 / 2)
      · have hy' : (0 : Vec d) + q • y ∈ B1 := by
          rw [hB1, adj_mem_ball one_pos, zero_add, adj_euclideanNorm_smul hq.le]
          have h := (adj_mem_ball (by norm_num : (0 : ℝ) < 1 / 2) y).mp hy
          have h0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
          nlinarith
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy', zero_add]
      · rw [Set.indicator_of_notMem hy]
        exact zero_le
    refine h1.trans ?_
    rw [adj_lintegral_affine 0 hq (hXsm.indicator hB1m), lintegral_indicator hB1m,
      ENNReal.ofReal_mul (p := (q ^ d)⁻¹) (by positivity)]
    gcongr
    exact hN1 s hs
  set Kc : ℝ := √C₂ * N with hKcdef
  have hKc0 : 0 ≤ Kc := by positivity
  have hKsq : Kc ^ 2 = C₂ * N ^ 2 := by
    rw [hKcdef, mul_pow, Real.sq_sqrt hC₂0]
  have hRHS : (∫⁻ z in EinsteinFull.SignedLocalMax.moserCylZ (d + 2) (1 / 2) (-3 / 4),
      ENNReal.ofReal |(Complex.exp ⟨q * z.1 (Fin.natAdd d (0 : Fin 2)),
          q * z.1 (Fin.natAdd d (1 : Fin 2))⟩ *
        X (z.2, q • (PDE.vecAppendEquiv d 2 z.1).1)).re| ^ (2 : ℝ)) ≤
      ENNReal.ofReal (Kc ^ 2) := by
    set Bd : Set (PDE.Vec d) := PDE.euclideanBall (0 : PDE.Vec d) (1 / 2) with hBd
    set B2 : Set (PDE.Vec 2) := PDE.euclideanBall (0 : PDE.Vec 2) (1 / 2) with hB2
    set I : Set ℝ := Ioo (-3 / 4 : ℝ) 0 with hI
    set S : Set (PDE.Vec (d + 2)) := PDE.vecAppendEquiv d 2 ⁻¹' (Bd ×ˢ B2) with hS
    have hBdm : MeasurableSet Bd := (adj_isOpen_ball _).measurableSet
    have hB2m : MeasurableSet B2 := (adj_isOpen_ball _).measurableSet
    have hgm : Measurable fun z : PDE.Vec (d + 2) × ℝ =>
        4 * ‖Z ((PDE.vecAppendEquiv d 2 z.1).1, z.2)‖ₑ ^ 2 :=
      measurable_const.mul (((hZm.comp
        ((measurable_fst.comp ((PDE.vecAppendEquiv d 2).continuous.measurable.comp
          measurable_fst)).prodMk measurable_snd)).enorm).pow_const 2)
    have hstep : (∫⁻ z in EinsteinFull.SignedLocalMax.moserCylZ (d + 2) (1 / 2) (-3 / 4),
          ENNReal.ofReal |(Complex.exp ⟨q * z.1 (Fin.natAdd d (0 : Fin 2)),
              q * z.1 (Fin.natAdd d (1 : Fin 2))⟩ *
            X (z.2, q • (PDE.vecAppendEquiv d 2 z.1).1)).re| ^ (2 : ℝ)) ≤
        ∫⁻ z in S ×ˢ I, 4 * ‖Z ((PDE.vecAppendEquiv d 2 z.1).1, z.2)‖ₑ ^ 2 := by
      have hsub : EinsteinFull.SignedLocalMax.moserCylZ (d + 2) (1 / 2) (-3 / 4) ⊆ S ×ˢ I :=
        prod_mono (PDE.euclideanBall_subset_preimage_vecAppendEquiv_prod d 2
          (by norm_num : (0 : ℝ) < 1 / 2)) subset_rfl
      refine le_trans ?_ (lintegral_mono_set hsub)
      refine setLIntegral_mono hgm fun z hz => ?_
      have hz1 : euclideanNorm z.1 < 1 / 2 := (adj_mem_ball (by norm_num) z.1).mp hz.1
      have hnorm : |(Complex.exp ⟨q * z.1 (Fin.natAdd d (0 : Fin 2)),
              q * z.1 (Fin.natAdd d (1 : Fin 2))⟩ *
            X (z.2, q • (PDE.vecAppendEquiv d 2 z.1).1)).re| ≤
          2 * ‖Z ((PDE.vecAppendEquiv d 2 z.1).1, z.2)‖ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_exp]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hle : q * z.1 (Fin.natAdd d (0 : Fin 2)) ≤ 1 / 2 := by
          have h1 := ((le_abs_self _).trans (adj_abs_apply_le z.1
            (Fin.natAdd d (0 : Fin 2)))).trans hz1.le
          calc q * z.1 (Fin.natAdd d (0 : Fin 2)) ≤ q * (1 / 2) :=
                mul_le_mul_of_nonneg_left h1 hq.le
            _ ≤ 1 / 2 := by nlinarith
        refine (Real.exp_le_exp.mpr hle).trans ?_
        have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
          rw [← Real.exp_add]
          norm_num
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
      rw [ENNReal.rpow_two]
      refine (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hnorm) 2).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul zero_le_two, ofReal_norm_eq_enorm, mul_pow]
      norm_num
    refine hstep.trans ?_
    have hfib : ∀ s : ℝ, (∫⁻ x in S, 4 * ‖Z ((PDE.vecAppendEquiv d 2 x).1, s)‖ₑ ^ 2) =
        volume B2 * (4 * ∫⁻ y in Bd, ‖Z (y, s)‖ₑ ^ 2) := by
      intro s
      have hsm : Measurable fun y : PDE.Vec d => ‖Z (y, s)‖ₑ ^ 2 :=
        ((hZm.comp measurable_prodMk_right).enorm).pow_const 2
      have hg : Measurable fun p : PDE.Vec d × PDE.Vec 2 => 4 * ‖Z (p.1, s)‖ₑ ^ 2 :=
        measurable_const.mul (hsm.comp measurable_fst)
      rw [(PDE.measurePreserving_vecAppendEquiv_restrict d 2 hBdm hB2m).lintegral_comp hg,
        lintegral_prod _ hg.aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply_univ]
      have h := lintegral_mul_const (μ := volume.restrict Bd) (volume B2)
        (f := fun y => 4 * ‖Z (y, s)‖ₑ ^ 2) (measurable_const.mul hsm)
      rw [h, lintegral_const_mul _ hsm, mul_comm]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ hgm.aemeasurable]
    have hbound : (∫⁻ s in I, ∫⁻ x in S, 4 * ‖Z ((PDE.vecAppendEquiv d 2 x).1, s)‖ₑ ^ 2) ≤
        ∫⁻ _ in I, volume B2 * (4 * ENNReal.ofReal ((q ^ d)⁻¹ * N ^ 2)) := by
      refine setLIntegral_mono measurable_const fun s hs => ?_
      rw [hfib s]
      gcongr
      exact hinner s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine hbound.trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    have hI1 : volume I ≤ 1 := by
      rw [hI, Real.volume_Ioo, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    refine (mul_le_of_le_one_right' hI1).trans (le_of_eq ?_)
    have hB2f : volume B2 ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (adj_ball_subset_closedBall (by norm_num : (0:ℝ) < 1 / 2)))
        (isCompact_closedBall _ _).measure_lt_top).ne
    have hB2v : volume B2 = ENNReal.ofReal V₂ := (ENNReal.ofReal_toReal hB2f).symm
    rw [hB2v, hKsq, hC₂, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hV₂0]
    congr 1
    ring
  have hsupK : essSup (fun z : PDE.Vec (d + 2) × ℝ =>
        ENNReal.ofReal |(Complex.exp ⟨q * z.1 (Fin.natAdd d (0 : Fin 2)),
          q * z.1 (Fin.natAdd d (1 : Fin 2))⟩ *
          Z ((PDE.vecAppendEquiv d 2 z.1).1, z.2)).re|)
        (volume.restrict (PDE.euclideanBall (0 : PDE.Vec (d + 2)) (3 / 8) ×ˢ
          Ioo (-11 / 16 : ℝ) 0)) ≤ ENNReal.ofReal (C₁ * Kc) := by
    refine hsup.trans ?_
    rw [ENNReal.ofReal_mul hC₁.le]
    gcongr
    refine (ENNReal.rpow_le_rpow hRHS (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_pow hKc0]
    exact_mod_cast ENNReal.pow_rpow_inv_natCast two_ne_zero (ENNReal.ofReal Kc)
  have hc := Blueprint.short_time_transpose_complex_bound_of_lift_essSup_quantitative
    (d := d) hZm (R := 3 / 8) (q := q) (L := C₁ * Kc) (by norm_num) (by positivity) hq
    (by nlinarith [Real.two_le_pi]) (I := Ioo (-11 / 16 : ℝ) 0) hsupK
  set B : ℝ := (1 + 4 * Real.pi / (q * (3 / 8))) * (C₁ * Kc) with hB
  have h1 : ∀ᵐ s ∂volume.restrict (Ioo (-11 / 16 : ℝ) 0),
      ∀ᵐ y ∂volume.restrict (PDE.euclideanBall (0 : PDE.Vec d) (3 / 8 / 2)),
        ‖Z (y, s)‖ ≤ B := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hc
    have h := Measure.ae_ae_of_ae_prod hc
    exact (Measure.ae_ae_comm (p := fun y s => ‖Z (y, s)‖ ≤ B)
      (measurableSet_le hZm.norm measurable_const)).mp h
  set E' : Set (Vec d) := {z | euclideanNorm z < 3 * q / 16} with hE'
  have h2 : ∀ᵐ s ∂volume.restrict (Ioo (-11 / 16 : ℝ) 0),
      ∀ᵐ z ∂volume, z ∈ E' → ‖u' s z‖ ≤ B := by
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with s hs hsI
    have hs' : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
    rw [ae_restrict_iff' (adj_isOpen_ball _).measurableSet] at hs
    have h3 := (adj_qmp (d := d) 0 (inv_pos.mpr hq)).ae hs
    filter_upwards [h3, hX s hs'] with z h3 hXz hz
    have e : q • ((0 : Vec d) + q⁻¹ • z) = z := by
      rw [zero_add, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
    have hmem : (0 : Vec d) + q⁻¹ • z ∈ PDE.euclideanBall (0 : PDE.Vec d) (3 / 8 / 2) := by
      rw [adj_mem_ball (by norm_num), zero_add, adj_euclideanNorm_smul (inv_pos.mpr hq).le,
        inv_mul_lt_iff₀ hq]
      change euclideanNorm z < 3 * q / 16 at hz
      linarith
    have h4 := h3 hmem
    change ‖X (s, q • ((0 : Vec d) + q⁻¹ • z))‖ ≤ B at h4
    rwa [e, hXz] at h4
  have h4 : ∀ n : ℕ, ∃ s, s ∈ Ioo (-(1 / ((n : ℝ) + 2))) 0 ∧
      ∀ᵐ z ∂volume, z ∈ E' → ‖u' s z‖ ≤ B := by
    intro n
    have hn : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [n.cast_nonneg (α := ℝ)])
    have hsub : Ioo (-(1 / ((n : ℝ) + 2))) 0 ⊆ Ioo (-11 / 16 : ℝ) 0 :=
      Ioo_subset_Ioo_left (by linarith)
    refine Measure.exists_mem_of_measure_ne_zero_of_ae ?_
      (ae_restrict_of_ae_restrict_of_subset hsub h2)
    rw [Real.volume_Ioo, sub_neg_eq_add, zero_add]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  choose sn hsn hsb using h4
  have htend : Tendsto sn atTop (𝓝 0) := by
    have hl : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h' := h.neg
      rw [neg_zero] at h'
      refine h'.congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun n => (hsn n).1.le) (fun n => (hsn n).2.le)
  have h5 := adj_ae_bound_of_tendsto ((hu'c.tendsto 0).comp htend) tendsto_const_nhds hsb
  filter_upwards [h5] with z hz hzc
  refine (hz hzc).trans ?_
  have hBC : B = C₃ * N := by
    rw [hB, hC₃, hKcdef]
    ring
  rw [hBC]
  exact mul_le_mul_of_nonneg_right (by linarith) hN

end EinsteinFull
