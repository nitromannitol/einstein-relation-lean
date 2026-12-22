import EinsteinFull.Dec19.RescaledLocalBound

/-!
# Local maximum principle on a small ball

A solution of the forward equation, or of its transpose, in a ball of radius `r`
with `r ‖ζ‖ ≤ 1`, on a time window of length `4Λr²`, is bounded at the final time
on a smaller ball by its `L²` norms on the window.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace EinsteinFull

open EinsteinRelation

variable {d : ℕ}

/-- A continuous function times an integrable function on the unit cylinder. -/
private theorem integrableOn_cylinder_continuous_mul (g f : Vec d × ℝ → ℂ)
    (hg : Continuous g)
    (hf : IntegrableOn f (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) :
    IntegrableOn (fun z => g z * f z)
      (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
  obtain ⟨M, hM⟩ := ((PDE.isCompact_euclideanClosedBall (0 : Vec d) zero_le_one).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 0))).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.bdd_mul (c := M) hf hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (((PDE.isOpen_euclideanBall (0 : Vec d) 1).measurableSet).prod
    measurableSet_Ioc)] with z hz
  exact hM z ⟨PDE.euclideanBall_subset_euclideanClosedBall _ _ hz.1, Ioc_subset_Icc_self hz.2⟩

/-- A continuous function times an integrable function on the unit ball. -/
private theorem integrableOn_unitBall_continuous_mul (g f : Vec d → ℂ)
    (hg : Continuous g) (hf : IntegrableOn f (PDE.euclideanBall (0 : Vec d) 1)) :
    IntegrableOn (fun x => g x * f x) (PDE.euclideanBall (0 : Vec d) 1) := by
  obtain ⟨M, hM⟩ := (PDE.isCompact_euclideanClosedBall (0 : Vec d) zero_le_one
    ).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.bdd_mul (c := M) hf hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (PDE.isOpen_euclideanBall (0 : Vec d) 1).measurableSet]
    with x hx
  exact hM x (PDE.euclideanBall_subset_euclideanClosedBall _ _ hx)

/-- The bilinear form with vanishing zeroth order term and twist. -/
private theorem physicalBilinearForm_zero_zero (a : Vec d → Mat d)
    (ha : ∀ j k, MemLp (fun x => (a x j k : ℂ)) ∞ volume) (i : Fin d)
    (v : Lp ℂ 2 (volume : Measure (Vec d)))
    (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (u : Lp ℂ 2 (volume : Measure (Vec d)))
    (G : Fin d → Lp ℂ 2 (volume : Measure (Vec d))) (f : Fin d → Vec d → ℂ)
    (hf : ∀ j, (fun y => J j y) =ᵐ[volume] f j) :
    physicalBilinearForm volume a ha i 0 0 v J u G =
      (1 / 2 : ℂ) * ∫ y, ∑ j, ∑ k, (a y j k : ℂ) * G k y * f j y := by
  unfold physicalBilinearForm
  simp only [Complex.ofReal_zero, zero_mul, zero_add, sub_zero]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr hf] with y hy
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hy j]
  ring

/-- The test function, its spatial derivatives, the weak graph which they form,
and the support property, for one time slice of a moved test function. -/
private theorem exists_moved_slice_graph (y₀ : Vec d) {r : ℝ} (hr : 0 < r)
    (ψ : PDE.ParTestFunction (PDE.euclideanBall (0 : Vec d) 1) (interior (Ioc (-1 : ℝ) 0)))
    (τ : ℝ) :
    ∃ (v : Lp ℂ 2 (volume : Measure (Vec d)))
      (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) v J ∧
      (∀ᵐ y ∂volume, y ∉ PDE.euclideanBall y₀ r → v y = 0) ∧
      (fun y => v y) =ᵐ[volume] (fun y => (movedTest y₀ r ψ.toFun (y, τ) : ℂ)) ∧
      (∀ j, (fun y => J j y) =ᵐ[volume] fun y =>
        (coordinateDerivative j (fun y => movedTest y₀ r ψ.toFun (y, τ)) y : ℂ)) := by
  set Φ := movedTest y₀ r ψ.toFun with hΦ
  have hΦd : ContDiff ℝ 1 Φ := contDiff_movedTest y₀ r ψ.contDiff
  have hΦc : HasCompactSupport Φ := hasCompactSupport_movedTest y₀ hr.ne' ψ.hasCompactSupport
  have hslice : ContDiff ℝ 1 fun y : Vec d => Φ (y, τ) :=
    hΦd.comp (contDiff_id.prodMk contDiff_const)
  have hcd : ∀ (j : Fin d) (y : Vec d), coordinateDerivative j (fun y => Φ (y, τ)) y =
      fderiv ℝ Φ (y, τ) (unitVector j, 0) := by
    intro j y
    have h := ((hΦd.differentiable one_ne_zero) (y, τ)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) y τ)
    change fderiv ℝ (Φ ∘ fun y => (y, τ)) y (unitVector j) = _
    rw [h.fderiv]
    rfl
  have hgc : ∀ j : Fin d, Continuous fun p => fderiv ℝ Φ p (unitVector j, 0) := fun j =>
    (hΦd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgs : ∀ j : Fin d, HasCompactSupport fun p => fderiv ℝ Φ p (unitVector j, 0) :=
    fun j => hΦc.fderiv_apply (𝕜 := ℝ) (unitVector j, 0)
  set v : Lp ℂ 2 (volume : Measure (Vec d)) :=
    (memLp_two_time_slice Φ hΦd.continuous hΦc τ).toLp _ with hv
  set J : Fin d → Lp ℂ 2 (volume : Measure (Vec d)) := fun j =>
    (memLp_two_time_slice (fun p => fderiv ℝ Φ p (unitVector j, 0)) (hgc j) (hgs j) τ).toLp _
    with hJ
  have hvr : (fun y => v y) =ᵐ[volume] fun y => (Φ (y, τ) : ℂ) := MemLp.coeFn_toLp _
  have hJr : ∀ j, (fun y => J j y) =ᵐ[volume]
      fun y => (coordinateDerivative j (fun y => Φ (y, τ)) y : ℂ) := by
    intro j
    simp only [hcd]
    exact MemLp.coeFn_toLp _
  refine ⟨v, J, physicalH1Graph_of_contDiff _ hslice v J hvr hJr, ?_, hvr, hJr⟩
  filter_upwards [hvr] with y hy hyB
  have hn : r⁻¹ • (y - y₀) ∉ PDE.euclideanBall (0 : Vec d) 1 := by
    intro hc
    have := (affine_mem_euclideanBall_iff y₀ (r⁻¹ • (y - y₀)) hr).mpr hc
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel] at this
    exact hyB this
  rw [hy, hΦ]
  simp only [movedTest]
  rw [(parTest_eq_zero_of_notMem ψ _ τ (Or.inl hn)).1, Complex.ofReal_zero]

/-- Passing a bound on the unit cylinder back to the ball of radius `r`. -/
private theorem ae_ball_of_ae_unitBall (y₀ : Vec d) {r : ℝ} (hr : 0 < r)
    (f : Vec d → ℂ) (B : ℝ) (u : Vec d → ℂ)
    (hu : ∀ᵐ x ∂volume.restrict (PDE.euclideanBall (0 : Vec d) 1), u x = f (y₀ + r • x))
    (h : ∀ᵐ x ∂volume.restrict (PDE.euclideanBall (0 : Vec d) (3 / 16)), ‖u x‖ ≤ B) :
    ∀ᵐ y ∂volume, y ∈ PDE.euclideanBall y₀ (3 * r / 16) → ‖f y‖ ≤ B := by
  rw [ae_restrict_iff' (PDE.isOpen_euclideanBall _ _).measurableSet] at hu h
  have hq := quasiMeasurePreserving_affine (-(r⁻¹ • y₀)) (inv_ne_zero hr.ne')
  filter_upwards [hq.ae hu, hq.ae h] with y h1 h2 hy
  have he : -(r⁻¹ • y₀) + r⁻¹ • y = r⁻¹ • (y - y₀) := by
    rw [smul_sub]
    abel
  have hback : y₀ + r • (-(r⁻¹ • y₀) + r⁻¹ • y) = y := by
    rw [he, smul_inv_smul₀ hr.ne', add_sub_cancel]
  have h316 : -(r⁻¹ • y₀) + r⁻¹ • y ∈ PDE.euclideanBall (0 : Vec d) (3 / 16) := by
    rw [mem_euclideanBall_iff_euclideanNorm_lt _ _ (by norm_num), sub_zero, he,
      euclideanNorm_smul_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr]
    rw [mem_euclideanBall_iff_euclideanNorm_lt _ _ (by positivity)] at hy
    linarith
  have h1' : -(r⁻¹ • y₀) + r⁻¹ • y ∈ PDE.euclideanBall (0 : Vec d) 1 := by
    rw [mem_euclideanBall_iff_euclideanNorm_lt _ _ (by norm_num)] at h316
    rw [mem_euclideanBall_iff_euclideanNorm_lt _ _ one_pos]
    linarith
  have h3 := h2 h316
  rwa [h1 h1', hback] at h3

/-- If on every time slice the flux terms integrate against the test function
to minus the time derivative, then the weak equation on the unit cylinder
holds. -/
private theorem rescaled_weak_form (y₀ : Vec d) {r h t : ℝ} (hr : 0 < r) (hh : 0 < h)
    (ht : h < t) (w w' : ℝ → Lp ℂ 2 (volume : Measure (Vec d)))
    (hw : ContinuousOn w (Icc 0 t)) (hder : ∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s)
    (hw' : ContinuousOn w' (Ioc 0 t))
    (ψ : PDE.ParTestFunction (PDE.euclideanBall (0 : Vec d) 1) (interior (Ioc (-1 : ℝ) 0)))
    (e : ℂ) (u : Vec d × ℝ → ℂ)
    (huL : MemLp u 2 (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)))
    (hu : ∀ τ ∈ Ioo (-1 : ℝ) 0, ∀ᵐ x ∂volume.restrict (PDE.euclideanBall (0 : Vec d) 1),
      u (x, τ) = w (t + h * τ) (y₀ + r • x))
    (X : Fin d → Vec d × ℝ → ℂ) (Y : Vec d × ℝ → ℂ)
    (hX : ∀ j, IntegrableOn (X j) (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))
    (hY : IntegrableOn Y (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))
    (hslice : ∀ τ ∈ Ioo (-1 : ℝ) 0,
      (∫ x in PDE.euclideanBall (0 : Vec d) 1,
        ((∑ j, X j (x, τ) * (PDE.parSpaceGrad ψ.toFun (x, τ) j : ℂ)) -
          Y (x, τ) * (ψ.toFun (x, τ) : ℂ))) =
        -((h : ℂ) * ∫ x, (ψ.toFun (x, τ) : ℂ) * w' (t + h * τ) (y₀ + r • x))) :
    (∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
      -((e * u z).re * PDE.parTimeDeriv ψ.toFun z) +
        (∑ j, (e * X j z).re * PDE.parSpaceGrad ψ.toFun z j) -
        (e * Y z).re * ψ.toFun z) = 0 := by
  let U : Set (Vec d) := PDE.euclideanBall (0 : Vec d) 1
  have hψ0 : Continuous ψ.toFun := ψ.contDiff.continuous
  have hψt : Continuous fun z => PDE.parTimeDeriv ψ.toFun z :=
    (ψ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψx : ∀ j, Continuous fun z => PDE.parSpaceGrad ψ.toFun z j := fun j =>
    (ψ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  set F : Vec d × ℝ → ℂ := fun z =>
    (∑ j, X j z * (PDE.parSpaceGrad ψ.toFun z j : ℂ)) - Y z * (ψ.toFun z : ℂ) with hF
  set H : Vec d × ℝ → ℂ := fun z =>
    -((PDE.parTimeDeriv ψ.toFun z : ℂ) * u z) + F z with hH
  have key : ∀ (z : ℂ) (c : ℝ), (e * (z * (c : ℂ))).re = (e * z).re * c := by
    intro z c
    rw [← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsum : ∀ (V : Fin d → ℂ) (g : Fin d → ℝ),
      (e * ∑ j, V j * (g j : ℂ)).re = ∑ j, (e * V j).re * g j := by
    intro V g
    rw [Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => key _ _
  have hre : ∀ z, -((e * u z).re * PDE.parTimeDeriv ψ.toFun z) +
        (∑ j, (e * X j z).re * PDE.parSpaceGrad ψ.toFun z j) -
        (e * Y z).re * ψ.toFun z = (e * H z).re := by
    intro z
    rw [hH, hF]
    simp only
    rw [mul_add, mul_sub, mul_neg, Complex.add_re, Complex.sub_re, Complex.neg_re,
      mul_comm ((PDE.parTimeDeriv ψ.toFun z : ℝ) : ℂ) (u z), key, key, hsum]
    ring
  haveI : IsFiniteMeasure (volume.restrict (U ×ˢ Ioc (-1 : ℝ) 0)) := by
    refine isFiniteMeasure_restrict.mpr ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (PDE.volume_euclideanBall_ne_top _ zero_le_one)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hui : IntegrableOn u (U ×ˢ Ioc (-1 : ℝ) 0) := huL.integrable one_le_two
  have hFi : IntegrableOn F (U ×ˢ Ioc (-1 : ℝ) 0) := by
    refine Integrable.sub (integrable_finsetSum Finset.univ fun j _ => ?_) ?_
    · refine Integrable.congr (integrableOn_cylinder_continuous_mul
        (fun z => (PDE.parSpaceGrad ψ.toFun z j : ℂ)) _
        (Complex.continuous_ofReal.comp (hψx j)) (hX j)) (Eventually.of_forall fun z => ?_)
      exact mul_comm _ _
    · refine Integrable.congr (integrableOn_cylinder_continuous_mul
        (fun z => (ψ.toFun z : ℂ)) _ (Complex.continuous_ofReal.comp hψ0) hY)
        (Eventually.of_forall fun z => ?_)
      exact mul_comm _ _
  have hHi : IntegrableOn H (U ×ˢ Ioc (-1 : ℝ) 0) :=
    (integrableOn_cylinder_continuous_mul _ _
      (Complex.continuous_ofReal.comp hψt) hui).neg.add hFi
  have hsplit : (volume.restrict (U ×ˢ Ioc (-1 : ℝ) 0) : Measure (Vec d × ℝ)) =
      (volume.restrict U).prod (volume.restrict (Ioc (-1 : ℝ) 0)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hzero : (∫ z in U ×ˢ Ioc (-1 : ℝ) 0, H z) = 0 := by
    have hHi' : Integrable H ((volume.restrict U).prod (volume.restrict (Ioc (-1 : ℝ) 0))) := by
      rw [← hsplit]
      exact hHi
    have hFi' : Integrable F ((volume.restrict U).prod (volume.restrict (Ioc (-1 : ℝ) 0))) := by
      rw [← hsplit]
      exact hFi
    rw [hsplit, integral_prod_symm H hHi']
    have hid := rescaled_time_identity y₀ hr hh ht w w' hw hder hw' ψ
    set E : ℝ → ℂ := fun τ =>
      (∫ x, (PDE.parTimeDeriv ψ.toFun (x, τ) : ℂ) * w (t + h * τ) (y₀ + r • x)) +
        (h : ℂ) * ∫ x, (ψ.toFun (x, τ) : ℂ) * w' (t + h * τ) (y₀ + r • x) with hE
    have hsl : ∀ᵐ τ ∂volume.restrict (Ioc (-1 : ℝ) 0), (∫ x in U, H (x, τ)) = -E τ := by
      have hIoo : ∀ᵐ τ ∂volume.restrict (Ioc (-1 : ℝ) 0), τ ∈ Ioo (-1 : ℝ) 0 := by
        rw [← restrict_Ioo_eq_restrict_Ioc]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hIoo, hFi'.prod_left_ae] with τ hτ hFτ
      set f0 : Vec d → ℂ := fun x =>
        (PDE.parTimeDeriv ψ.toFun (x, τ) : ℂ) * w (t + h * τ) (y₀ + r • x) with hf0
      have o0 : (∫ x in U, f0 x) = ∫ x, f0 x := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        simp [hf0, PDE.parTimeDeriv, (parTest_eq_zero_of_notMem ψ x τ (Or.inl hx)).2]
      have hsx : Continuous fun x : Vec d => (x, τ) := continuous_id.prodMk continuous_const
      haveI : IsFiniteMeasure (volume.restrict U) :=
        isFiniteMeasure_restrict.mpr (PDE.volume_euclideanBall_ne_top _ zero_le_one)
      have i0 : IntegrableOn f0 U :=
        integrableOn_unitBall_continuous_mul _ _
          (Complex.continuous_ofReal.comp (hψt.comp hsx))
          ((memLp_two_ball_comp_affine y₀ hr ((Lp.memLp (w (t + h * τ))).restrict
            (PDE.euclideanBall y₀ r))).integrable one_le_two)
      have hHae : (∫ x in U, H (x, τ)) = ∫ x in U, (-f0 x + F (x, τ)) := by
        refine integral_congr_ae ?_
        filter_upwards [hu τ hτ] with x hx
        simp only [hH, hf0, hx]
      have j0 : Integrable (fun x => -f0 x) (volume.restrict U) := i0.neg
      rw [hHae, integral_add j0 hFτ, integral_neg, o0]
      have hs := hslice τ hτ
      change (∫ x in U, F (x, τ)) = _ at hs
      rw [hs]
      change _ = -((∫ x, f0 x) + (h : ℂ) * ∫ x, (ψ.toFun (x, τ) : ℂ) *
        w' (t + h * τ) (y₀ + r • x))
      ring
    rw [integral_congr_ae hsl, integral_neg, hid, neg_zero]
  calc _ = ∫ z in U ×ˢ Ioc (-1 : ℝ) 0, Complex.reCLM (e * H z) :=
        integral_congr_ae (Eventually.of_forall fun z => hre z)
    _ = Complex.reCLM (∫ z in U ×ˢ Ioc (-1 : ℝ) 0, e * H z) :=
        Complex.reCLM.integral_comp_comm (hHi.const_mul e)
    _ = 0 := by rw [integral_const_mul, hzero, mul_zero, map_zero]

/-- **Local maximum principle on a small ball** for the forward equation. -/
theorem local_bound_on_small_ball (d : ℕ) (Λ : ℝ) (hΛ1 : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a : Vec d → Mat d) (hEll : IsElliptic Λ a)
      (hc : ∀ j k, Continuous (fun x => a x j k)) (i : Fin d) (ζ : ℂ)
      (y₀ : Vec d) (r t N : ℝ), 0 < r → r * ‖ζ‖ ≤ 1 → 4 * Λ * r ^ 2 < t →
    ∀ (w w' : ℝ → Lp ℂ 2 (volume : Measure (Vec d)))
      (G : ℝ → Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      ContinuousOn w (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s) →
      ContinuousOn w' (Ioc 0 t) →
      (∀ s ∈ Ioo 0 t, IsPhysicalH1Graph volume (Or.inl rfl) (w s) (G s)) →
      (∀ j, ContinuousOn (fun s => G s j) (Ioc 0 t)) →
      (∀ s ∈ Ioo 0 t, ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
          (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
        IsPhysicalH1Graph volume (Or.inl rfl) v J →
        (∀ᵐ y ∂volume, y ∉ PDE.euclideanBall y₀ r → v y = 0) →
        (∫ y, v y * w' s y) + physicalBilinearForm volume a
            (memLp_complex_elliptic_entry volume a Λ (lt_of_lt_of_le zero_lt_one hΛ1) hEll hc)
            i 0 0 v J (w s) (G s) -
          ζ * (∫ y, v y * (∑ j, (a y j i : ℂ) * G s j y)) = 0) →
      (∀ s ∈ Icc (t - 4 * Λ * r ^ 2) t,
        (∫ y in PDE.euclideanBall y₀ r, ‖w s y‖ ^ 2) ≤ N) →
      ∀ᵐ y ∂volume, y ∈ PDE.euclideanBall y₀ (3 * r / 16) →
        ‖w t y‖ ≤ C * Real.sqrt ((r ^ d)⁻¹ * N) := by
  obtain ⟨C, hC, hmax⟩ := local_max_unit_cylinder d Λ 1 hΛ1 zero_le_one
  refine ⟨C, hC, ?_⟩
  intro a hEll hc i ζ y₀ r t N hr hrζ hrt w w' G hw hder hw' hG hGc heq hN
  have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  set h : ℝ := 4 * Λ * r ^ 2 with hh
  have hh0 : 0 < h := by positivity
  set s : ℝ → ℝ := fun τ => t + h * max (-1) (min τ 0) with hs
  have hsc : Continuous s := by fun_prop
  have hsr : ∀ τ, s τ ∈ Icc (t - h) t := by
    intro τ
    have h1 : (-1 : ℝ) ≤ max (-1) (min τ 0) := le_max_left _ _
    have h2 : max (-1) (min τ 0) ≤ 0 := max_le (by norm_num) (min_le_right _ _)
    have h3 : h * (-1) ≤ h * max (-1) (min τ 0) := mul_le_mul_of_nonneg_left h1 hh0.le
    have h4 : h * max (-1) (min τ 0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh0.le h2
    simp only [hs]
    constructor <;> linarith
  have hsin : ∀ τ ∈ Ioo (-1 : ℝ) 0, s τ = t + h * τ ∧ t + h * τ ∈ Ioo 0 t := by
    intro τ hτ
    have h1 : h * (-1) < h * τ := mul_lt_mul_of_pos_left hτ.1 hh0
    have h2 : h * τ < 0 := mul_neg_of_pos_of_neg hh0 hτ.2
    refine ⟨by simp only [hs, min_eq_left hτ.2.le, max_eq_right hτ.1.le], ?_, ?_⟩ <;>
      linarith
  obtain ⟨u, D, hum, huL, hDL, huN, hgrad, huslice, hcont, hae⟩ :=
    exists_rescaled_solution y₀ hr hh0 hrt s hsc hsr w G hw hGc hG
      (fun τ hτ => by rw [(hsin τ hτ).1]; exact (hsin τ hτ).2) hN
  have hTc : Continuous fun x : Vec d => y₀ + r • x := by fun_prop
  set ar : CoefficientField d :=
    ⟨fun x => a (y₀ + r • x), continuous_matrix fun j k => (hc j k).comp hTc⟩ with har
  have harc : ∀ j k, Continuous fun x : Vec d => (a (y₀ + r • x) j k : ℂ) := fun j k =>
    Complex.continuous_ofReal.comp ((hc j k).comp hTc)
  have hS : ∀ x ∈ PDE.euclideanBall (0 : Vec d) 1, S5Elliptic (ar x) Λ := fun x _ =>
    s5Elliptic_of_isElliptic hΛ1 hEll (y₀ + r • x)
  have hζ : ‖(r : ℂ) * ζ‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact hrζ
  have hweak : ∀ ψ : PDE.ParTestFunction (PDE.euclideanBall (0 : Vec d) 1)
        (interior (Ioc (-1 : ℝ) 0)), ∀ e : ℂ,
      (∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        -((e * u z).re * PDE.parTimeDeriv ψ.toFun z) +
          (∑ j, (e * ((4 * Λ : ℝ) * ((1 / 2 : ℂ) * ∑ k, (ar z.1 j k : ℂ) * D k z))).re *
            PDE.parSpaceGrad ψ.toFun z j) -
          (e * ((4 * Λ : ℝ) * (((r : ℂ) * ζ) * ∑ k, (ar z.1 k i : ℂ) * D k z))).re *
            ψ.toFun z) = 0 := by
    intro ψ e
    let U : Set (Vec d) := PDE.euclideanBall (0 : Vec d) 1
    have hψ0 : Continuous ψ.toFun := ψ.contDiff.continuous
    have hψx : ∀ j, Continuous fun z => PDE.parSpaceGrad ψ.toFun z j := fun j =>
      (ψ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
    haveI : IsFiniteMeasure (volume.restrict (U ×ˢ Ioc (-1 : ℝ) 0)) := by
      refine isFiniteMeasure_restrict.mpr ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (PDE.volume_euclideanBall_ne_top _ zero_le_one)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hDi : ∀ k, IntegrableOn (D k) (U ×ˢ Ioc (-1 : ℝ) 0) := fun k =>
      (hDL k).integrable one_le_two
    have haD : ∀ j k l, IntegrableOn (fun z => (ar z.1 j k : ℂ) * D l z)
        (U ×ˢ Ioc (-1 : ℝ) 0) := fun j k l =>
      integrableOn_cylinder_continuous_mul _ _ ((harc j k).comp continuous_fst) (hDi l)
    refine rescaled_weak_form y₀ hr hh0 hrt w w' hw hder hw' ψ e u huL (fun τ hτ => ?_)
      (fun j z => (4 * Λ : ℝ) * ((1 / 2 : ℂ) * ∑ k, (ar z.1 j k : ℂ) * D k z))
      (fun z => (4 * Λ : ℝ) * (((r : ℂ) * ζ) * ∑ k, (ar z.1 k i : ℂ) * D k z))
      (fun j => ((integrable_finsetSum Finset.univ fun k _ => haD j k k).const_mul
        (1 / 2 : ℂ)).const_mul ((4 * Λ : ℝ) : ℂ))
      (((integrable_finsetSum Finset.univ fun k _ => haD k i k).const_mul
        ((r : ℂ) * ζ)).const_mul ((4 * Λ : ℝ) : ℂ))
      (fun τ hτ => ?_)
    · filter_upwards [hae τ] with x hx
      rw [hx.1, (hsin τ hτ).1]
    obtain ⟨hsτ, hσ⟩ := hsin τ hτ
    set σ := t + h * τ with hσdef
    obtain ⟨v, J, hvJ, hv0, hvr, hJr⟩ := exists_moved_slice_graph y₀ hr ψ τ
    have he := heq σ hσ v J hvJ hv0
    rw [physicalBilinearForm_zero_zero a _ i v J (w σ) (G σ) _ hJr] at he
    have e1 : (∫ y, v y * w' σ y) =
        ∫ y, (movedTest y₀ r ψ.toFun (y, τ) : ℂ) * w' σ y := by
      refine integral_congr_ae ?_
      filter_upwards [hvr] with y hy
      rw [hy]
    have e3 : (∫ y, v y * (∑ j, (a y j i : ℂ) * G σ j y)) =
        ∫ y, (movedTest y₀ r ψ.toFun (y, τ) : ℂ) * (∑ j, (a y j i : ℂ) * G σ j y) := by
      refine integral_congr_ae ?_
      filter_upwards [hvr] with y hy
      rw [hy]
    rw [e1, e3] at he
    set f1 : Vec d → ℂ := fun x => (ψ.toFun (x, τ) : ℂ) * w' σ (y₀ + r • x) with hf1
    set f2 : Vec d → ℂ := fun x => ∑ j, ∑ k, (a (y₀ + r • x) j k : ℂ) *
      G σ k (y₀ + r • x) * ((r⁻¹ * PDE.parSpaceGrad ψ.toFun (x, τ) j : ℝ) : ℂ) with hf2
    set f3 : Vec d → ℂ := fun x => (ψ.toFun (x, τ) : ℂ) *
      (∑ j, (a (y₀ + r • x) j i : ℂ) * G σ j (y₀ + r • x)) with hf3
    have c1 : (∫ x, f1 x) = (r ^ d)⁻¹ •
        ∫ y, (movedTest y₀ r ψ.toFun (y, τ) : ℂ) * w' σ y := by
      rw [← integral_comp_affine y₀ hr]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hf1, movedTest_affine y₀ hr.ne']
    have c2 : (∫ x, f2 x) = (r ^ d)⁻¹ • ∫ y, ∑ j, ∑ k, (a y j k : ℂ) * G σ k y *
        (coordinateDerivative j (fun y => movedTest y₀ r ψ.toFun (y, τ)) y : ℂ) := by
      rw [← integral_comp_affine y₀ hr]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hf2, coordinateDerivative_movedTest y₀ hr.ne' ψ.contDiff]
    have c3 : (∫ x, f3 x) = (r ^ d)⁻¹ • ∫ y, (movedTest y₀ r ψ.toFun (y, τ) : ℂ) *
        (∑ j, (a y j i : ℂ) * G σ j y) := by
      rw [← integral_comp_affine y₀ hr]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hf3, movedTest_affine y₀ hr.ne']
    have hxeq : (∫ x, f1 x) + (1 / 2 : ℂ) * (∫ x, f2 x) - ζ * (∫ x, f3 x) = 0 := by
      rw [c1, c2, c3]
      simp only [Complex.real_smul]
      linear_combination (((r ^ d)⁻¹ : ℝ) : ℂ) * he
    have h0out : ∀ x ∉ U, ψ.toFun (x, τ) = 0 ∧ fderiv ℝ ψ.toFun (x, τ) = 0 := fun x hx =>
      parTest_eq_zero_of_notMem ψ x τ (Or.inl hx)
    have o2 : (∫ x in U, f2 x) = ∫ x, f2 x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      simp [hf2, PDE.parSpaceGrad, (h0out x hx).2]
    have o3 : (∫ x in U, f3 x) = ∫ x, f3 x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      simp [hf3, (h0out x hx).1]
    have hL : ∀ p : Lp ℂ 2 (volume : Measure (Vec d)),
        IntegrableOn (fun x => p (y₀ + r • x)) U := by
      intro p
      haveI : IsFiniteMeasure (volume.restrict U) :=
        isFiniteMeasure_restrict.mpr (PDE.volume_euclideanBall_ne_top _ zero_le_one)
      exact (memLp_two_ball_comp_affine y₀ hr
        ((Lp.memLp p).restrict (PDE.euclideanBall y₀ r))).integrable one_le_two
    have hsx : Continuous fun x : Vec d => (x, τ) := continuous_id.prodMk continuous_const
    have i2 : IntegrableOn f2 U := by
      refine integrable_finsetSum Finset.univ fun j _ =>
        integrable_finsetSum Finset.univ fun k _ => ?_
      have hg : Continuous fun x : Vec d => (a (y₀ + r • x) j k : ℂ) *
          ((r⁻¹ * PDE.parSpaceGrad ψ.toFun (x, τ) j : ℝ) : ℂ) :=
        (harc j k).mul (Complex.continuous_ofReal.comp
          (continuous_const.mul ((hψx j).comp hsx)))
      refine Integrable.congr (integrableOn_unitBall_continuous_mul _ _ hg (hL (G σ k)))
        (Eventually.of_forall fun x => ?_)
      simp only
      ring
    have i3 : IntegrableOn f3 U := by
      refine integrableOn_unitBall_continuous_mul _ _
        (Complex.continuous_ofReal.comp (hψ0.comp hsx)) ?_
      exact integrable_finsetSum Finset.univ fun j _ =>
        integrableOn_unitBall_continuous_mul _ _ (harc j i) (hL (G σ j))
    have hFae : (∫ x in U,
          ((∑ j, ((4 * Λ : ℝ) * ((1 / 2 : ℂ) * ∑ k, (ar x j k : ℂ) * D k (x, τ))) *
              (PDE.parSpaceGrad ψ.toFun (x, τ) j : ℂ)) -
            ((4 * Λ : ℝ) * (((r : ℂ) * ζ) * ∑ k, (ar x k i : ℂ) * D k (x, τ))) *
              (ψ.toFun (x, τ) : ℂ))) =
        ∫ x in U, (h : ℂ) * ((1 / 2 : ℂ) * f2 x - ζ * f3 x) := by
      refine integral_congr_ae ?_
      filter_upwards [hae τ] with x hx
      rw [hsτ] at hx
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hD : ∀ k, D k (x, τ) = (r : ℂ) * G σ k (y₀ + r • x) := hx.2
      have s2 : (∑ j, ((4 * Λ : ℝ) * ((1 / 2 : ℂ) *
            ∑ k, (ar x j k : ℂ) * D k (x, τ))) *
              (PDE.parSpaceGrad ψ.toFun (x, τ) j : ℂ)) =
          (h : ℂ) * ((1 / 2 : ℂ) * f2 x) := by
        simp only [hf2, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [hD k, hh]
        change _ * (_ * ((a (y₀ + r • x) j k : ℂ) * _)) * _ = _
        push_cast
        field_simp
      have s3 : ((4 * Λ : ℝ) * (((r : ℂ) * ζ) * ∑ k, (ar x k i : ℂ) * D k (x, τ))) *
          (ψ.toFun (x, τ) : ℂ) = (h : ℂ) * (ζ * f3 x) := by
        simp only [hf3, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hD k, hh]
        change _ * (_ * ((a (y₀ + r • x) k i : ℂ) * _)) * _ = _
        push_cast
        ring
      rw [s2, s3]
      ring
    have j2 : Integrable (fun x => (1 / 2 : ℂ) * f2 x) (volume.restrict U) := i2.const_mul _
    have j3 : Integrable (fun x => ζ * f3 x) (volume.restrict U) := i3.const_mul _
    rw [hFae, integral_const_mul, integral_sub j2 j3, integral_const_mul, integral_const_mul,
      o2, o3]
    change _ = -((h : ℂ) * ∫ x, f1 x)
    linear_combination (h : ℂ) * hxeq
  have hbound := hmax ar hS i ((r : ℂ) * ζ) hζ u D hum huL hDL hgrad
    (fun τ _ => huslice τ) hcont hweak 0 ⟨by norm_num, le_rfl⟩
  have hs0 : s 0 = t := by
    simp only [hs, min_self, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), mul_zero, add_zero]
  have hb2 : ∀ᵐ x ∂volume.restrict (PDE.euclideanBall (0 : Vec d) (3 / 16)),
      ‖u (x, 0)‖ ≤ C * Real.sqrt ((r ^ d)⁻¹ * N) := by
    filter_upwards [hbound] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huN) hC.le)
  refine ae_ball_of_ae_unitBall y₀ hr (fun y => w t y) _ (fun x => u (x, 0)) ?_ hb2
  filter_upwards [hae 0] with x hx
  rw [hx.1, hs0]

/-- **Local maximum principle on a small ball** for the transpose equation. -/
theorem transpose_local_bound_on_small_ball (d : ℕ) (Λ : ℝ) (hΛ1 : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a : Vec d → Mat d) (hEll : IsElliptic Λ a)
      (hc : ∀ j k, Continuous (fun x => a x j k)) (i : Fin d) (ζ : ℂ)
      (y₀ : Vec d) (r t N : ℝ), 0 < r → r * ‖ζ‖ ≤ 1 → 4 * Λ * r ^ 2 < t →
    ∀ (w w' : ℝ → Lp ℂ 2 (volume : Measure (Vec d)))
      (G : ℝ → Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      ContinuousOn w (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s) →
      ContinuousOn w' (Ioc 0 t) →
      (∀ s ∈ Ioo 0 t, IsPhysicalH1Graph volume (Or.inl rfl) (w s) (G s)) →
      (∀ j, ContinuousOn (fun s => G s j) (Ioc 0 t)) →
      (∀ s ∈ Ioo 0 t, ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
          (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
        IsPhysicalH1Graph volume (Or.inl rfl) v J →
        (∀ᵐ y ∂volume, y ∉ PDE.euclideanBall y₀ r → v y = 0) →
        (∫ y, v y * w' s y) + physicalBilinearForm volume a
            (memLp_complex_elliptic_entry volume a Λ (lt_of_lt_of_le zero_lt_one hΛ1) hEll hc)
            i 0 0 v J (w s) (G s) -
          ζ * (∫ y, w s y * (∑ j, (a y j i : ℂ) * J j y)) = 0) →
      (∀ s ∈ Icc (t - 4 * Λ * r ^ 2) t,
        (∫ y in PDE.euclideanBall y₀ r, ‖w s y‖ ^ 2) ≤ N) →
      ∀ᵐ y ∂volume, y ∈ PDE.euclideanBall y₀ (3 * r / 16) →
        ‖w t y‖ ≤ C * Real.sqrt ((r ^ d)⁻¹ * N) := by
  obtain ⟨C, hC, hmax⟩ := transpose_local_max_unit_cylinder d Λ 1 hΛ1 zero_le_one
  refine ⟨C, hC, ?_⟩
  intro a hEll hc i ζ y₀ r t N hr hrζ hrt w w' G hw hder hw' hG hGc heq hN
  have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  set h : ℝ := 4 * Λ * r ^ 2 with hh
  have hh0 : 0 < h := by positivity
  set s : ℝ → ℝ := fun τ => t + h * max (-1) (min τ 0) with hs
  have hsc : Continuous s := by fun_prop
  have hsr : ∀ τ, s τ ∈ Icc (t - h) t := by
    intro τ
    have h1 : (-1 : ℝ) ≤ max (-1) (min τ 0) := le_max_left _ _
    have h2 : max (-1) (min τ 0) ≤ 0 := max_le (by norm_num) (min_le_right _ _)
    have h3 : h * (-1) ≤ h * max (-1) (min τ 0) := mul_le_mul_of_nonneg_left h1 hh0.le
    have h4 : h * max (-1) (min τ 0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh0.le h2
    simp only [hs]
    constructor <;> linarith
  have hsin : ∀ τ ∈ Ioo (-1 : ℝ) 0, s τ = t + h * τ ∧ t + h * τ ∈ Ioo 0 t := by
    intro τ hτ
    have h1 : h * (-1) < h * τ := mul_lt_mul_of_pos_left hτ.1 hh0
    have h2 : h * τ < 0 := mul_neg_of_pos_of_neg hh0 hτ.2
    refine ⟨by simp only [hs, min_eq_left hτ.2.le, max_eq_right hτ.1.le], ?_, ?_⟩ <;>
      linarith
  obtain ⟨u, D, hum, huL, hDL, huN, hgrad, huslice, hcont, hae⟩ :=
    exists_rescaled_solution y₀ hr hh0 hrt s hsc hsr w G hw hGc hG
      (fun τ hτ => by rw [(hsin τ hτ).1]; exact (hsin τ hτ).2) hN
  have hTc : Continuous fun x : Vec d => y₀ + r • x := by fun_prop
  set ar : CoefficientField d :=
    ⟨fun x => a (y₀ + r • x), continuous_matrix fun j k => (hc j k).comp hTc⟩ with har
  have harc : ∀ j k, Continuous fun x : Vec d => (a (y₀ + r • x) j k : ℂ) := fun j k =>
    Complex.continuous_ofReal.comp ((hc j k).comp hTc)
  have hS : ∀ x ∈ PDE.euclideanBall (0 : Vec d) 1, S5Elliptic (ar x) Λ := fun x _ =>
    s5Elliptic_of_isElliptic hΛ1 hEll (y₀ + r • x)
  have hζ : ‖(r : ℂ) * ζ‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact hrζ
  have hweak : ∀ ψ : PDE.ParTestFunction (PDE.euclideanBall (0 : Vec d) 1)
        (interior (Ioc (-1 : ℝ) 0)), ∀ e : ℂ,
      (∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        -((e * u z).re * PDE.parTimeDeriv ψ.toFun z) +
          ∑ j, (e * ((4 * Λ : ℝ) * ((1 / 2 : ℂ) * ∑ k, (ar z.1 k j : ℂ) * D k z -
            ((r : ℂ) * ζ) * (ar z.1 j i : ℂ) * u z))).re *
              PDE.parSpaceGrad ψ.toFun z j) = 0 := by
    intro ψ e
    let U : Set (Vec d) := PDE.euclideanBall (0 : Vec d) 1
    have hψ0 : Continuous ψ.toFun := ψ.contDiff.continuous
    have hψx : ∀ j, Continuous fun z => PDE.parSpaceGrad ψ.toFun z j := fun j =>
      (ψ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
    haveI : IsFiniteMeasure (volume.restrict (U ×ˢ Ioc (-1 : ℝ) 0)) := by
      refine isFiniteMeasure_restrict.mpr ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (PDE.volume_euclideanBall_ne_top _ zero_le_one)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hDi : ∀ k, IntegrableOn (D k) (U ×ˢ Ioc (-1 : ℝ) 0) := fun k =>
      (hDL k).integrable one_le_two
    have haD : ∀ j k l, IntegrableOn (fun z => (ar z.1 j k : ℂ) * D l z)
        (U ×ˢ Ioc (-1 : ℝ) 0) := fun j k l =>
      integrableOn_cylinder_continuous_mul _ _ ((harc j k).comp continuous_fst) (hDi l)
    have hui : IntegrableOn u (U ×ˢ Ioc (-1 : ℝ) 0) := huL.integrable one_le_two
    have hXi : ∀ j, IntegrableOn (fun z => (4 * Λ : ℝ) *
        ((1 / 2 : ℂ) * ∑ k, (ar z.1 k j : ℂ) * D k z -
          ((r : ℂ) * ζ) * (ar z.1 j i : ℂ) * u z)) (U ×ˢ Ioc (-1 : ℝ) 0) := by
      intro j
      refine Integrable.const_mul (Integrable.sub
        ((integrable_finsetSum Finset.univ fun k _ => haD k j k).const_mul (1 / 2 : ℂ)) ?_)
        ((4 * Λ : ℝ) : ℂ)
      have hau : IntegrableOn (fun z => (ar z.1 j i : ℂ) * u z) (U ×ˢ Ioc (-1 : ℝ) 0) :=
        integrableOn_cylinder_continuous_mul _ _ ((harc j i).comp continuous_fst) hui
      refine Integrable.congr (hau.const_mul ((r : ℂ) * ζ)) (Eventually.of_forall fun z => ?_)
      exact (mul_assoc _ _ _).symm
    have hmain := fun h1 => rescaled_weak_form y₀ hr hh0 hrt w w' hw hder hw' ψ e u huL h1
      (fun j z => (4 * Λ : ℝ) * ((1 / 2 : ℂ) * ∑ k, (ar z.1 k j : ℂ) * D k z -
        ((r : ℂ) * ζ) * (ar z.1 j i : ℂ) * u z))
      (fun _ => 0) hXi (integrable_zero _ _ _)
    simp only [mul_zero, Complex.zero_re, zero_mul, sub_zero] at hmain
    refine hmain (fun τ hτ => ?_) (fun τ hτ => ?_)
    · filter_upwards [hae τ] with x hx
      rw [hx.1, (hsin τ hτ).1]
    obtain ⟨hsτ, hσ⟩ := hsin τ hτ
    set σ := t + h * τ with hσdef
    obtain ⟨v, J, hvJ, hv0, hvr, hJr⟩ := exists_moved_slice_graph y₀ hr ψ τ
    have he := heq σ hσ v J hvJ hv0
    rw [physicalBilinearForm_zero_zero a _ i v J (w σ) (G σ) _ hJr] at he
    have e1 : (∫ y, v y * w' σ y) =
        ∫ y, (movedTest y₀ r ψ.toFun (y, τ) : ℂ) * w' σ y := by
      refine integral_congr_ae ?_
      filter_upwards [hvr] with y hy
      rw [hy]
    have e3 : (∫ y, w σ y * (∑ j, (a y j i : ℂ) * J j y)) =
        ∫ y, w σ y * (∑ j, (a y j i : ℂ) *
          (coordinateDerivative j (fun y => movedTest y₀ r ψ.toFun (y, τ)) y : ℂ)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hJr] with y hy
      simp only [hy]
    rw [e1, e3] at he
    set f1 : Vec d → ℂ := fun x => (ψ.toFun (x, τ) : ℂ) * w' σ (y₀ + r • x) with hf1
    set f2 : Vec d → ℂ := fun x => ∑ j, ∑ k, (a (y₀ + r • x) j k : ℂ) *
      G σ k (y₀ + r • x) * ((r⁻¹ * PDE.parSpaceGrad ψ.toFun (x, τ) j : ℝ) : ℂ) with hf2
    set f3 : Vec d → ℂ := fun x => w σ (y₀ + r • x) * (∑ j, (a (y₀ + r • x) j i : ℂ) *
      ((r⁻¹ * PDE.parSpaceGrad ψ.toFun (x, τ) j : ℝ) : ℂ)) with hf3
    have c1 : (∫ x, f1 x) = (r ^ d)⁻¹ •
        ∫ y, (movedTest y₀ r ψ.toFun (y, τ) : ℂ) * w' σ y := by
      rw [← integral_comp_affine y₀ hr]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hf1, movedTest_affine y₀ hr.ne']
    have c2 : (∫ x, f2 x) = (r ^ d)⁻¹ • ∫ y, ∑ j, ∑ k, (a y j k : ℂ) * G σ k y *
        (coordinateDerivative j (fun y => movedTest y₀ r ψ.toFun (y, τ)) y : ℂ) := by
      rw [← integral_comp_affine y₀ hr]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hf2, coordinateDerivative_movedTest y₀ hr.ne' ψ.contDiff]
    have c3 : (∫ x, f3 x) = (r ^ d)⁻¹ • ∫ y, w σ y * (∑ j, (a y j i : ℂ) *
        (coordinateDerivative j (fun y => movedTest y₀ r ψ.toFun (y, τ)) y : ℂ)) := by
      rw [← integral_comp_affine y₀ hr]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hf3, coordinateDerivative_movedTest y₀ hr.ne' ψ.contDiff]
    have hxeq : (∫ x, f1 x) + (1 / 2 : ℂ) * (∫ x, f2 x) - ζ * (∫ x, f3 x) = 0 := by
      rw [c1, c2, c3]
      simp only [Complex.real_smul]
      linear_combination (((r ^ d)⁻¹ : ℝ) : ℂ) * he
    have h0out : ∀ x ∉ U, ψ.toFun (x, τ) = 0 ∧ fderiv ℝ ψ.toFun (x, τ) = 0 := fun x hx =>
      parTest_eq_zero_of_notMem ψ x τ (Or.inl hx)
    have o2 : (∫ x in U, f2 x) = ∫ x, f2 x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      simp [hf2, PDE.parSpaceGrad, (h0out x hx).2]
    have o3 : (∫ x in U, f3 x) = ∫ x, f3 x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      simp [hf3, PDE.parSpaceGrad, (h0out x hx).2]
    have hL : ∀ p : Lp ℂ 2 (volume : Measure (Vec d)),
        IntegrableOn (fun x => p (y₀ + r • x)) U := by
      intro p
      haveI : IsFiniteMeasure (volume.restrict U) :=
        isFiniteMeasure_restrict.mpr (PDE.volume_euclideanBall_ne_top _ zero_le_one)
      exact (memLp_two_ball_comp_affine y₀ hr
        ((Lp.memLp p).restrict (PDE.euclideanBall y₀ r))).integrable one_le_two
    have hsx : Continuous fun x : Vec d => (x, τ) := continuous_id.prodMk continuous_const
    have i2 : IntegrableOn f2 U := by
      refine integrable_finsetSum Finset.univ fun j _ =>
        integrable_finsetSum Finset.univ fun k _ => ?_
      have hg : Continuous fun x : Vec d => (a (y₀ + r • x) j k : ℂ) *
          ((r⁻¹ * PDE.parSpaceGrad ψ.toFun (x, τ) j : ℝ) : ℂ) :=
        (harc j k).mul (Complex.continuous_ofReal.comp
          (continuous_const.mul ((hψx j).comp hsx)))
      refine Integrable.congr (integrableOn_unitBall_continuous_mul _ _ hg (hL (G σ k)))
        (Eventually.of_forall fun x => ?_)
      simp only
      ring
    have i3 : IntegrableOn f3 U := by
      have hg : ∀ j, Continuous fun x : Vec d => (a (y₀ + r • x) j i : ℂ) *
          ((r⁻¹ * PDE.parSpaceGrad ψ.toFun (x, τ) j : ℝ) : ℂ) := fun j =>
        (harc j i).mul (Complex.continuous_ofReal.comp
          (continuous_const.mul ((hψx j).comp hsx)))
      refine Integrable.congr (integrableOn_unitBall_continuous_mul _ _
        (continuous_finsetSum Finset.univ fun j _ => hg j) (hL (w σ)))
        (Eventually.of_forall fun x => ?_)
      simp only [hf3]
      exact mul_comm _ _
    have hFae : (∫ x in U,
          ((∑ j, ((4 * Λ : ℝ) * ((1 / 2 : ℂ) * ∑ k, (ar x k j : ℂ) * D k (x, τ) -
              ((r : ℂ) * ζ) * (ar x j i : ℂ) * u (x, τ))) *
              (PDE.parSpaceGrad ψ.toFun (x, τ) j : ℂ)))) =
        ∫ x in U, (h : ℂ) * ((1 / 2 : ℂ) * f2 x - ζ * f3 x) := by
      refine integral_congr_ae ?_
      filter_upwards [hae τ] with x hx
      rw [hsτ] at hx
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hD : ∀ k, D k (x, τ) = (r : ℂ) * G σ k (y₀ + r • x) := hx.2
      have hsym : ∀ j k, a (y₀ + r • x) k j = a (y₀ + r • x) j k := fun j k =>
        congrFun (congrFun (hEll (y₀ + r • x)).1 j) k
      have s2 : (∑ j, ((4 * Λ : ℝ) * ((1 / 2 : ℂ) *
            ∑ k, (ar x k j : ℂ) * D k (x, τ))) *
              (PDE.parSpaceGrad ψ.toFun (x, τ) j : ℂ)) =
          (h : ℂ) * ((1 / 2 : ℂ) * f2 x) := by
        simp only [hf2, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [hD k, hh]
        change _ * (_ * ((a (y₀ + r • x) k j : ℂ) * _)) * _ = _
        rw [hsym j k]
        push_cast
        field_simp
      have s3 : (∑ j, ((4 * Λ : ℝ) * (((r : ℂ) * ζ) * (ar x j i : ℂ) * u (x, τ))) *
            (PDE.parSpaceGrad ψ.toFun (x, τ) j : ℂ)) = (h : ℂ) * (ζ * f3 x) := by
        simp only [hf3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hx.1, hh]
        change _ * (_ * (a (y₀ + r • x) j i : ℂ) * _) * _ = _
        push_cast
        field_simp
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
      rw [s2, s3]
    have j2 : Integrable (fun x => (1 / 2 : ℂ) * f2 x) (volume.restrict U) := i2.const_mul _
    have j3 : Integrable (fun x => ζ * f3 x) (volume.restrict U) := i3.const_mul _
    rw [hFae, integral_const_mul, integral_sub j2 j3, integral_const_mul, integral_const_mul,
      o2, o3]
    change _ = -((h : ℂ) * ∫ x, f1 x)
    linear_combination (h : ℂ) * hxeq
  have hbound := hmax ar hS i ((r : ℂ) * ζ) hζ u D hum huL hDL hgrad
    (fun τ _ => huslice τ) hcont hweak 0 ⟨by norm_num, le_rfl⟩
  have hs0 : s 0 = t := by
    simp only [hs, min_self, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), mul_zero, add_zero]
  have hb2 : ∀ᵐ x ∂volume.restrict (PDE.euclideanBall (0 : Vec d) (3 / 16)),
      ‖u (x, 0)‖ ≤ C * Real.sqrt ((r ^ d)⁻¹ * N) := by
    filter_upwards [hbound] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huN) hC.le)
  refine ae_ball_of_ae_unitBall y₀ hr (fun y => w t y) _ (fun x => u (x, 0)) ?_ hb2
  filter_upwards [hae 0] with x hx
  rw [hx.1, hs0]

end EinsteinFull
