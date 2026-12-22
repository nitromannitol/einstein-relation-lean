import EinsteinFull.Dec19.WeightedEnergyOnBall
import EinsteinFull.Calculus.C18PhysicalEvolutionSmoothing

/-!
# Weighted energy estimate for the difference of two evolutions

Two smooth elliptic fields and two data agree on a ball. The difference of the
two evolutions solves the equation of the first field in that ball, with zero
data there, so the weighted energy estimate applies to it. Both the forward
evolution and its transpose are treated.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace EinsteinFull

open EinsteinRelation

variable {d : ℕ}

/-- At every positive time the orbit of a semigroup whose positive-time values
lie in the generator domain is differentiable. -/
theorem S5Semigroup.hasDerivAt_orbit_of_positive_generator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : ℝ≥0 → E →L[ℂ] E} {Gen : E → E → Prop} (hP : S5Semigroup P Gen)
    (hreg : ∀ (f : E) (t : ℝ≥0), 0 < t → ∃ g, Gen (P t f) g)
    (f : E) (s : ℝ) (hs : 0 < s) :
    ∃ g : E, Gen (P s.toNNReal f) g ∧ HasDerivAt (fun r : ℝ => P r.toNNReal f) g s := by
  set τ : ℝ≥0 := s.toNNReal / 2 with hτdef
  have hτ : 0 < τ := by
    have : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs
    positivity
  have hτs : (τ : ℝ) = s / 2 := by
    rw [hτdef, NNReal.coe_div, Real.coe_toNNReal s hs.le, NNReal.coe_ofNat]
  have hττ : τ + τ = s.toNNReal := add_halves _
  obtain ⟨g0, hg0⟩ := hreg f τ hτ
  set F : ℝ → E := fun r => P r.toNNReal (P τ f) with hF
  set F' : ℝ → E := fun r => P r.toNNReal g0 with hF'
  have hFc : Continuous F := (hP.cont _).comp continuous_real_toNNReal
  have hF'c : Continuous F' := (hP.cont _).comp continuous_real_toNNReal
  have hFd : ∀ r, 0 ≤ r → HasDerivWithinAt F (F' r) (Ici r) r := fun r hr =>
    hP.hasDerivWithinAt_orbit hg0 r hr
  have hint : ∀ r, 0 ≤ r → F r = F 0 + ∫ x in (0 : ℝ)..r, F' x := by
    intro r hr
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr hFc.continuousOn
      (fun x hx => (hFd x hx.1.le).mono Ioi_subset_Ici_self)
      (hF'c.intervalIntegrable 0 r)
    rw [h]
    abel
  have hτpos : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hFat : HasDerivAt F (F' τ) τ := by
    have h := (hF'c.integral_hasStrictDerivAt 0 (τ : ℝ)).hasDerivAt.const_add (F 0)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hτpos] with r hr
    exact hint r hr.le
  have hsub : s - (τ : ℝ) = τ := by rw [hτs]; ring
  have hF'τ : F' τ = P τ g0 := by simp only [hF', Real.toNNReal_coe]
  refine ⟨P τ g0, ?_, ?_⟩
  · have h := hP.map_gen hg0 τ
    have hc : P τ (P τ f) = P s.toNNReal f := by
      rw [← ContinuousLinearMap.comp_apply, ← hP.add, hττ]
    rwa [hc] at h
  · rw [← hF'τ]
    have h : HasDerivAt (fun r => F (r - τ)) (F' τ) s := by
      apply HasDerivAt.comp_sub_const
      rwa [hsub]
    refine h.congr_of_eventuallyEq ?_
    have hτlt : (τ : ℝ) < s := by rw [hτs]; linarith
    filter_upwards [eventually_gt_nhds hτlt] with r hr
    have hadd : (r - (τ : ℝ)).toNNReal + τ = r.toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_add, Real.coe_toNNReal _ (by linarith),
        Real.coe_toNNReal _ (by linarith [τ.coe_nonneg])]
      ring
    simp only [hF]
    rw [← ContinuousLinearMap.comp_apply, ← hP.add, hadd]

/-- A difference of two physical weak graphs is a physical weak graph. -/
theorem physicalH1Graph_sub
    {u v : Lp ℂ 2 (volume : Measure (Vec d))}
    {G H : Fin d → Lp ℂ 2 (volume : Measure (Vec d))}
    (hu : IsPhysicalH1Graph volume (Or.inl rfl) u G)
    (hv : IsPhysicalH1Graph volume (Or.inl rfl) v H) :
    IsPhysicalH1Graph volume (Or.inl rfl) (u - v) (fun j => G j - H j) := by
  rw [isPhysicalH1Graph_iff_representatives volume (Or.inl rfl)
    (u - v) (fun j => G j - H j) _ _ (Lp.coeFn_sub u v)
    (fun j => Lp.coeFn_sub (G j) (H j))]
  exact ⟨fun j => by simpa only [Pi.sub_apply, Complex.sub_re] using
      Correctors.hasWeakPartialDerivative_sub (hu.1 j) (hv.1 j),
    fun j => by simpa only [Pi.sub_apply, Complex.sub_im] using
      Correctors.hasWeakPartialDerivative_sub (hu.2 j) (hv.2 j)⟩

/-- A Euclidean sphere has Lebesgue measure zero. -/
theorem volume_euclidean_sphere (hd : 1 ≤ d) (x₀ : Vec d) (ρ : ℝ) :
    volume {y : Vec d | euclideanNorm (y - x₀) = ρ} = 0 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hnorm : ∀ y : Vec d,
      euclideanNorm (y - x₀) = dist (WithLp.toLp 2 y) (WithLp.toLp 2 x₀) := by
    intro y
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    unfold euclideanNorm euclideanSq dot
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    rfl
  have h : {y : Vec d | euclideanNorm (y - x₀) = ρ} =
      WithLp.toLp 2 ⁻¹' Metric.sphere (WithLp.toLp 2 x₀) ρ := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_sphere, hnorm]
  rw [h, (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    Metric.isClosed_sphere.measurableSet.nullMeasurableSet]
  exact Measure.addHaar_sphere volume _ _

/-- The weak gradient of a function vanishing outside a ball vanishes outside
the ball. -/
theorem physicalH1Graph_gradient_ae_zero_outside_ball (hd : 1 ≤ d) (x₀ : Vec d) (ρ : ℝ)
    {v : Lp ℂ 2 (volume : Measure (Vec d))}
    {J : Fin d → Lp ℂ 2 (volume : Measure (Vec d))}
    (hv : IsPhysicalH1Graph volume (Or.inl rfl) v J)
    (h0 : ∀ᵐ y ∂volume, y ∉ {y | euclideanNorm (y - x₀) < ρ} → v y = 0) (j : Fin d) :
    ∀ᵐ y ∂volume, y ∉ {y | euclideanNorm (y - x₀) < ρ} → J j y = 0 := by
  set W : Set (Vec d) := {y | ρ < euclideanNorm (y - x₀)} with hW
  have hnormc : Continuous fun y : Vec d => euclideanNorm (y - x₀) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  have hWo : IsOpen W := isOpen_lt continuous_const hnormc
  have key : ∀ u g : Vec d → ℝ, HasWeakPartialDerivative Set.univ j u g →
      (∀ᵐ y ∂volume, y ∈ W → u y = 0) → ∀ᵐ y ∂volume, y ∈ W → g y = 0 := by
    intro u g h hu
    refine hWo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (h.2.1.mono_set (Set.subset_univ W)) fun ψ hψ hψc hψW => ?_
    have htest : IsSpatialTest Set.univ ψ := ⟨hψ, hψc, Set.subset_univ _⟩
    have he := h.2.2 ψ htest
    simp only [Measure.restrict_univ] at he
    have hz : (∫ y, u y * coordinateDerivative j ψ y) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hu] with y hy
      by_cases hyW : y ∈ W
      · simp [hy hyW]
      · have : coordinateDerivative j ψ y = 0 := by
          have hn : y ∉ tsupport ψ := fun hc => hyW (hψW hc)
          simp [coordinateDerivative, fderiv_of_notMem_tsupport (𝕜 := ℝ) hn]
        simp [this]
    rw [hz] at he
    calc (∫ y, ψ y • g y) = ∫ y, g y * ψ y := by
          simp only [smul_eq_mul, mul_comm]
      _ = 0 := by linarith
  have h0W : ∀ᵐ y ∂volume, y ∈ W → v y = 0 := by
    filter_upwards [h0] with y hy hyW
    exact hy (not_lt.mpr (le_of_lt hyW))
  have hre := key _ _ (hv.1 j) (by
    filter_upwards [h0W] with y hy hyW
    rw [hy hyW, Complex.zero_re])
  have him := key _ _ (hv.2 j) (by
    filter_upwards [h0W] with y hy hyW
    rw [hy hyW, Complex.zero_im])
  have hs : ∀ᵐ y ∂(volume : Measure (Vec d)), euclideanNorm (y - x₀) ≠ ρ := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using volume_euclidean_sphere hd x₀ ρ
  filter_upwards [hre, him, hs] with y h1 h2 h3 hy
  have hyW : y ∈ W := lt_of_le_of_ne (not_lt.mp hy) (Ne.symm h3)
  exact Complex.ext (h1 hyW) (h2 hyW)

/-- Integrability of a product of two square integrable functions with a bounded
coefficient. -/
theorem integrable_mul_coefficient_mul
    (u v : Lp ℂ 2 (volume : Measure (Vec d))) {b : Vec d → ℂ} (hb : MemLp b ∞ volume) :
    Integrable (fun x => u x * (b x * v x)) volume :=
  (Lp.memLp u).integrable_mul (hb.mul' (r := 2) (Lp.memLp v))

/-- The difference of two forward weak generator identities for fields agreeing
on a ball is the weak equation of the first field in that ball. -/
theorem difference_weak_equation {Λ : ℝ} (hΛ : 0 < Λ) (hd : 1 ≤ d)
    (a b : Vec d → Mat d) (hEa : IsElliptic Λ a) (hEb : IsElliptic Λ b)
    (hca : ∀ j k, Continuous (fun x => a x j k))
    (hcb : ∀ j k, Continuous (fun x => b x j k))
    (i : Fin d) (ζ : ℂ) (x₀ : Vec d) (ρ : ℝ)
    (hab : ∀ y, euclideanNorm (y - x₀) < ρ → a y = b y)
    (f f' g g' : Lp ℂ 2 (volume : Measure (Vec d)))
    (Gf Gf' : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (heq : ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
      (Gv : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) v Gv →
      (∫ x, g x * v x) =
        -(1 / 2 : ℂ) * (∫ x, ∑ j, ∑ k, (a x j k : ℂ) * Gf k x * Gv j x) +
        ζ * (∫ x, (∑ j, (a x j i : ℂ) * Gf j x) * v x))
    (heq' : ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
      (Gv : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) v Gv →
      (∫ x, g' x * v x) =
        -(1 / 2 : ℂ) * (∫ x, ∑ j, ∑ k, (b x j k : ℂ) * Gf' k x * Gv j x) +
        ζ * (∫ x, (∑ j, (b x j i : ℂ) * Gf' j x) * v x))
    (v : Lp ℂ 2 (volume : Measure (Vec d)))
    (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hv : IsPhysicalH1Graph volume (Or.inl rfl) v J)
    (hvU : ∀ᵐ y ∂volume, y ∉ {y | euclideanNorm (y - x₀) < ρ} → v y = 0) :
    (∫ y, v y * (g - g' : Lp ℂ 2 (volume : Measure (Vec d))) y) +
      physicalBilinearForm volume a
        (memLp_complex_elliptic_entry volume a Λ hΛ hEa hca) i 0 0 v J (f - f')
        (fun j => Gf j - Gf' j) -
      ζ * (∫ y, v y *
        (∑ j, (a y j i : ℂ) * (Gf j - Gf' j : Lp ℂ 2 (volume : Measure (Vec d))) y)) = 0 := by
  have ha := memLp_complex_elliptic_entry volume a Λ hΛ hEa hca
  have hb := memLp_complex_elliptic_entry volume b Λ hΛ hEb hcb
  have hJ : ∀ᵐ y ∂volume, ∀ j, y ∉ {y | euclideanNorm (y - x₀) < ρ} → J j y = 0 :=
    ae_all_iff.mpr fun j =>
      physicalH1Graph_gradient_ae_zero_outside_ball hd x₀ ρ hv hvU j
  have h1 := heq v J hv
  have h2 := heq' v J hv
  -- the second identity may be written with the first field
  have hB : (∫ x, ∑ j, ∑ k, (b x j k : ℂ) * Gf' k x * J j x) =
      ∫ x, ∑ j, ∑ k, (a x j k : ℂ) * Gf' k x * J j x := by
    refine integral_congr_ae ?_
    filter_upwards [hJ] with y hy
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hyU : y ∈ {y | euclideanNorm (y - x₀) < ρ}
    · rw [hab y hyU]
    · rw [hy j hyU, mul_zero, mul_zero]
  have hD : (∫ x, (∑ j, (b x j i : ℂ) * Gf' j x) * v x) =
      ∫ x, (∑ j, (a x j i : ℂ) * Gf' j x) * v x := by
    refine integral_congr_ae ?_
    filter_upwards [hvU] with y hy
    by_cases hyU : y ∈ {y | euclideanNorm (y - x₀) < ρ}
    · rw [hab y hyU]
    · rw [hy hyU, mul_zero, mul_zero]
  rw [hB, hD] at h2
  -- integrability
  have iV : ∀ h : Lp ℂ 2 (volume : Measure (Vec d)),
      Integrable (fun x => h x * v x) volume := fun h =>
    (Lp.memLp h).integrable_mul (Lp.memLp v)
  have iB : ∀ G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
      Integrable (fun x => ∑ j, ∑ k, (a x j k : ℂ) * G k x * J j x) volume := by
    intro G
    refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ?_
    refine (integrable_mul_coefficient_mul (J j) (G k) (ha j k)).congr
      (Eventually.of_forall fun x => by ring)
  have iD : ∀ G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
      Integrable (fun x => (∑ j, (a x j i : ℂ) * G j x) * v x) volume := by
    intro G
    simp only [Finset.sum_mul]
    refine integrable_finsetSum _ fun j _ => ?_
    refine (integrable_mul_coefficient_mul v (G j) (ha j i)).congr
      (Eventually.of_forall fun x => by ring)
  have hcG : ∀ᵐ x ∂volume, ∀ j,
      (Gf j - Gf' j : Lp ℂ 2 (volume : Measure (Vec d))) x = Gf j x - Gf' j x :=
    ae_all_iff.mpr fun j => Lp.coeFn_sub (Gf j) (Gf' j)
  have e1 : (∫ y, v y * (g - g' : Lp ℂ 2 (volume : Measure (Vec d))) y) =
      (∫ x, g x * v x) - ∫ x, g' x * v x := by
    rw [← integral_sub (iV g) (iV g')]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub g g'] with x hx
    rw [hx, Pi.sub_apply]
    ring
  have e2 : physicalBilinearForm volume a ha i 0 0 v J (f - f') (fun j => Gf j - Gf' j) =
      (1 / 2 : ℂ) * ((∫ x, ∑ j, ∑ k, (a x j k : ℂ) * Gf k x * J j x) -
        ∫ x, ∑ j, ∑ k, (a x j k : ℂ) * Gf' k x * J j x) := by
    unfold physicalBilinearForm
    simp only [Complex.ofReal_zero, zero_mul, zero_add, sub_zero]
    rw [← integral_sub (iB Gf) (iB Gf')]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hcG] with x hx
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hx k]
    ring
  have e3 : (∫ y, v y *
        (∑ j, (a y j i : ℂ) * (Gf j - Gf' j : Lp ℂ 2 (volume : Measure (Vec d))) y)) =
      (∫ x, (∑ j, (a x j i : ℂ) * Gf j x) * v x) -
        ∫ x, (∑ j, (a x j i : ℂ) * Gf' j x) * v x := by
    rw [← integral_sub (iD Gf) (iD Gf')]
    refine integral_congr_ae ?_
    filter_upwards [hcG] with x hx
    simp only [hx, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e1, e2, e3, h1, h2]
  ring

/-- The same for the transpose weak generator identities. -/
theorem difference_transpose_weak_equation {Λ : ℝ} (hΛ : 0 < Λ) (hd : 1 ≤ d)
    (a b : Vec d → Mat d) (hEa : IsElliptic Λ a) (hEb : IsElliptic Λ b)
    (hca : ∀ j k, Continuous (fun x => a x j k))
    (hcb : ∀ j k, Continuous (fun x => b x j k))
    (i : Fin d) (ζ : ℂ) (x₀ : Vec d) (ρ : ℝ)
    (hab : ∀ y, euclideanNorm (y - x₀) < ρ → a y = b y)
    (f f' g g' : Lp ℂ 2 (volume : Measure (Vec d)))
    (Gf Gf' : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (heq : ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
      (Gv : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) v Gv →
      (∫ x, g x * v x) =
        -(1 / 2 : ℂ) * (∫ x, ∑ j, ∑ k, (a x k j : ℂ) * Gf k x * Gv j x) +
        ζ * (∫ x, f x * (∑ j, (a x j i : ℂ) * Gv j x)))
    (heq' : ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
      (Gv : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) v Gv →
      (∫ x, g' x * v x) =
        -(1 / 2 : ℂ) * (∫ x, ∑ j, ∑ k, (b x k j : ℂ) * Gf' k x * Gv j x) +
        ζ * (∫ x, f' x * (∑ j, (b x j i : ℂ) * Gv j x)))
    (v : Lp ℂ 2 (volume : Measure (Vec d)))
    (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hv : IsPhysicalH1Graph volume (Or.inl rfl) v J)
    (hvU : ∀ᵐ y ∂volume, y ∉ {y | euclideanNorm (y - x₀) < ρ} → v y = 0) :
    (∫ y, v y * (g - g' : Lp ℂ 2 (volume : Measure (Vec d))) y) +
      physicalBilinearForm volume a
        (memLp_complex_elliptic_entry volume a Λ hΛ hEa hca) i 0 0 v J (f - f')
        (fun j => Gf j - Gf' j) -
      ζ * (∫ y, (f - f' : Lp ℂ 2 (volume : Measure (Vec d))) y *
        (∑ j, (a y j i : ℂ) * J j y)) = 0 := by
  have ha := memLp_complex_elliptic_entry volume a Λ hΛ hEa hca
  have hJ : ∀ᵐ y ∂volume, ∀ j, y ∉ {y | euclideanNorm (y - x₀) < ρ} → J j y = 0 :=
    ae_all_iff.mpr fun j =>
      physicalH1Graph_gradient_ae_zero_outside_ball hd x₀ ρ hv hvU j
  have hsym : ∀ x j k, a x k j = a x j k := fun x j k =>
    congrFun (congrFun (hEa x).1 j) k
  have h1 := heq v J hv
  have h2 := heq' v J hv
  have hB : (∫ x, ∑ j, ∑ k, (b x k j : ℂ) * Gf' k x * J j x) =
      ∫ x, ∑ j, ∑ k, (a x j k : ℂ) * Gf' k x * J j x := by
    refine integral_congr_ae ?_
    filter_upwards [hJ] with y hy
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hyU : y ∈ {y | euclideanNorm (y - x₀) < ρ}
    · rw [← hab y hyU, hsym y j k]
    · rw [hy j hyU, mul_zero, mul_zero]
  have hD : (∫ x, f' x * (∑ j, (b x j i : ℂ) * J j x)) =
      ∫ x, f' x * (∑ j, (a x j i : ℂ) * J j x) := by
    refine integral_congr_ae ?_
    filter_upwards [hJ] with y hy
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hyU : y ∈ {y | euclideanNorm (y - x₀) < ρ}
    · rw [hab y hyU]
    · rw [hy j hyU, mul_zero, mul_zero]
  rw [hB, hD] at h2
  have hA : (∫ x, ∑ j, ∑ k, (a x k j : ℂ) * Gf k x * J j x) =
      ∫ x, ∑ j, ∑ k, (a x j k : ℂ) * Gf k x * J j x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hsym x j k]
  rw [hA] at h1
  have iV : ∀ h : Lp ℂ 2 (volume : Measure (Vec d)),
      Integrable (fun x => h x * v x) volume := fun h =>
    (Lp.memLp h).integrable_mul (Lp.memLp v)
  have iB : ∀ G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
      Integrable (fun x => ∑ j, ∑ k, (a x j k : ℂ) * G k x * J j x) volume := by
    intro G
    refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ?_
    refine (integrable_mul_coefficient_mul (J j) (G k) (ha j k)).congr
      (Eventually.of_forall fun x => by ring)
  have iD : ∀ h : Lp ℂ 2 (volume : Measure (Vec d)),
      Integrable (fun x => h x * (∑ j, (a x j i : ℂ) * J j x)) volume := by
    intro h
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun j _ => integrable_mul_coefficient_mul h (J j) (ha j i)
  have hcG : ∀ᵐ x ∂volume, ∀ j,
      (Gf j - Gf' j : Lp ℂ 2 (volume : Measure (Vec d))) x = Gf j x - Gf' j x :=
    ae_all_iff.mpr fun j => Lp.coeFn_sub (Gf j) (Gf' j)
  have e1 : (∫ y, v y * (g - g' : Lp ℂ 2 (volume : Measure (Vec d))) y) =
      (∫ x, g x * v x) - ∫ x, g' x * v x := by
    rw [← integral_sub (iV g) (iV g')]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub g g'] with x hx
    rw [hx, Pi.sub_apply]
    ring
  have e2 : physicalBilinearForm volume a ha i 0 0 v J (f - f') (fun j => Gf j - Gf' j) =
      (1 / 2 : ℂ) * ((∫ x, ∑ j, ∑ k, (a x j k : ℂ) * Gf k x * J j x) -
        ∫ x, ∑ j, ∑ k, (a x j k : ℂ) * Gf' k x * J j x) := by
    unfold physicalBilinearForm
    simp only [Complex.ofReal_zero, zero_mul, zero_add, sub_zero]
    rw [← integral_sub (iB Gf) (iB Gf')]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hcG] with x hx
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hx k]
    ring
  have e3 : (∫ y, (f - f' : Lp ℂ 2 (volume : Measure (Vec d))) y *
        (∑ j, (a y j i : ℂ) * J j y)) =
      (∫ x, f x * (∑ j, (a x j i : ℂ) * J j x)) -
        ∫ x, f' x * (∑ j, (a x j i : ℂ) * J j x) := by
    rw [← integral_sub (iD f) (iD f')]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f f'] with x hx
    rw [hx, Pi.sub_apply]
    ring
  rw [e1, e2, e3, h1, h2]
  ring

/-- Weighted energy estimate for the difference of the forward evolutions of two
smooth elliptic fields which agree on a ball, with data agreeing on the ball. -/
theorem weighted_energy_difference_on_ball (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ1 : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M M' : ℕ → ℝ) (ω ω' : FieldPair d),
      IsElliptic Λ ω.1 → IsElliptic Λ ω'.1 →
      IsSmoothWithBounds M ω → IsSmoothWithBounds M' ω' →
    ∀ (i : Fin d) (ζ : ℂ)
      (P Pdag P' Pdag' : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalComplexSemigroup ω.1 i ζ P →
      IsPhysicalComplexTransposeSemigroup ω.1 i ζ P Pdag →
      IsPhysicalComplexSemigroup ω'.1 i ζ P' →
      IsPhysicalComplexTransposeSemigroup ω'.1 i ζ P' Pdag' →
    ∀ (x₀ : Vec d) (ρ q K : ℝ) (t : ℝ≥0), 0 < ρ → 0 ≤ q → 0 ≤ K →
      (∀ y, euclideanNorm (y - x₀) < ρ → ω.1 y = ω'.1 y) →
    ∀ (f f' : Lp ℂ 2 (volume : Measure (Vec d))),
      (∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → f y = f' y) →
      (∀ s : ℝ≥0, s ≤ t → ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ →
        ‖P s f y - P' s f' y‖ ≤ K) →
      (∫ y in {y | euclideanNorm (y - x₀) ≤ ρ / 2},
          Real.exp (-(2 * q * euclideanNorm (y - x₀))) * ‖P t f y - P' t f' y‖ ^ 2) ≤
        C * t * ρ ^ (d - 2) * K ^ 2 *
          Real.exp (C * (q ^ 2 + ‖ζ‖ ^ 2) * t - q * ρ) := by
  have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  have hd1 : 1 ≤ d := le_trans one_le_two hd
  obtain ⟨C, hC, h⟩ := weighted_energy_on_ball d hd Λ hΛ hΛ1
  refine ⟨C, hC, ?_⟩
  intro M M' ω ω' hE hE' hS hS' i ζ P Pdag P' Pdag' hP hPd hP' hPd' x₀ ρ q K t hρ hq hK hab
    f f' hff hbound
  have hca : ∀ j k, Continuous (fun x => ω.1 x j k) := fun j k => (hS.1.1 j k).continuous
  have hcb : ∀ j k, Continuous (fun x => ω'.1 x j k) := fun j k => (hS'.1.1 j k).continuous
  have hsg : S5Semigroup P (IsPhysicalComplexGeneratorPair ω.1 i ζ) :=
    ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2⟩
  have hsg' : S5Semigroup P' (IsPhysicalComplexGeneratorPair ω'.1 i ζ) :=
    ⟨hP'.1, hP'.2.1, hP'.2.2.1, hP'.2.2.2⟩
  have horb := fun s hs => S5Semigroup.hasDerivAt_orbit_of_positive_generator hsg
    (fun g r hr => (c18_physical_positive_time_generator_pairs hΛ1 hE hS hP hPd g r hr).1)
    f s hs
  have horb' := fun s hs => S5Semigroup.hasDerivAt_orbit_of_positive_generator hsg'
    (fun g r hr => (c18_physical_positive_time_generator_pairs hΛ1 hE' hS' hP' hPd' g r hr).1)
    f' s hs
  choose! g hgen hder using horb
  choose! g' hgen' hder' using horb'
  choose! Gf hGf heq using hgen
  choose! Gf' hGf' heq' using hgen'
  set w : ℝ → Lp ℂ 2 (volume : Measure (Vec d)) :=
    fun s => P s.toNNReal f - P' s.toNNReal f' with hw
  have hwt : ∀ᵐ y ∂volume, w t y = P t f y - P' t f' y := by
    have : w t = P t f - P' t f' := by simp only [hw, Real.toNNReal_coe]
    rw [this]
    exact Lp.coeFn_sub _ _
  have hwc : Continuous w := ((hsg.cont f).comp continuous_real_toNNReal).sub
    ((hsg'.cont f').comp continuous_real_toNNReal)
  have main := h ω.1 hE hca i ζ x₀ ρ t q K hρ t.coe_nonneg hq hK w (fun s => g s - g' s)
    (fun s j => Gf s j - Gf' s j) hwc.continuousOn
    (fun s hs => (hder s hs.1).sub (hder' s hs.1))
    (by
      have h0 : w 0 = f - f' := by
        simp only [hw, Real.toNNReal_zero, hsg.zero, hsg'.zero, ContinuousLinearMap.id_apply]
      rw [h0]
      filter_upwards [hff, Lp.coeFn_sub f f'] with y h1 h2 hy
      rw [h2, Pi.sub_apply, h1 hy, sub_self])
    (fun s hs => physicalH1Graph_sub (hGf s hs.1) (hGf' s hs.1))
    (fun s hs v J hv hvU => difference_weak_equation hΛ hd1 ω.1 ω'.1 hE hE' hca hcb i ζ
      x₀ ρ hab (P s.toNNReal f) (P' s.toNNReal f') (g s) (g' s) (Gf s) (Gf' s)
      (heq s hs.1) (heq' s hs.1) v J hv hvU)
    (fun s hs => by
      have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      filter_upwards [hbound s.toNNReal hst,
        Lp.coeFn_sub (P s.toNNReal f) (P' s.toNNReal f')] with y h1 h2 hy
      simp only [hw]
      rw [h2, Pi.sub_apply]
      exact h1 hy)
  refine le_trans (le_of_eq ?_) main
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hwt] with y hy
  rw [hy]

/-- Weighted energy estimate for the difference of the transpose evolutions of
two smooth elliptic fields which agree on a ball, with data agreeing on the
ball. -/
theorem transpose_weighted_energy_difference_on_ball (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ)
    (hΛ1 : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M M' : ℕ → ℝ) (ω ω' : FieldPair d),
      IsElliptic Λ ω.1 → IsElliptic Λ ω'.1 →
      IsSmoothWithBounds M ω → IsSmoothWithBounds M' ω' →
    ∀ (i : Fin d) (ζ : ℂ)
      (P Pdag P' Pdag' : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalComplexSemigroup ω.1 i ζ P →
      IsPhysicalComplexTransposeSemigroup ω.1 i ζ P Pdag →
      IsPhysicalComplexSemigroup ω'.1 i ζ P' →
      IsPhysicalComplexTransposeSemigroup ω'.1 i ζ P' Pdag' →
    ∀ (x₀ : Vec d) (ρ q K : ℝ) (t : ℝ≥0), 0 < ρ → 0 ≤ q → 0 ≤ K →
      (∀ y, euclideanNorm (y - x₀) < ρ → ω.1 y = ω'.1 y) →
    ∀ (f f' : Lp ℂ 2 (volume : Measure (Vec d))),
      (∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → f y = f' y) →
      (∀ s : ℝ≥0, s ≤ t → ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ →
        ‖Pdag s f y - Pdag' s f' y‖ ≤ K) →
      (∫ y in {y | euclideanNorm (y - x₀) ≤ ρ / 2},
          Real.exp (-(2 * q * euclideanNorm (y - x₀))) *
            ‖Pdag t f y - Pdag' t f' y‖ ^ 2) ≤
        C * t * ρ ^ (d - 2) * K ^ 2 *
          Real.exp (C * (q ^ 2 + ‖ζ‖ ^ 2) * t - q * ρ) := by
  have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  have hd1 : 1 ≤ d := le_trans one_le_two hd
  obtain ⟨C, hC, h⟩ := transpose_weighted_energy_on_ball d hd Λ hΛ
  refine ⟨C, hC, ?_⟩
  intro M M' ω ω' hE hE' hS hS' i ζ P Pdag P' Pdag' hP hPd hP' hPd' x₀ ρ q K t hρ hq hK hab
    f f' hff hbound
  have hca : ∀ j k, Continuous (fun x => ω.1 x j k) := fun j k => (hS.1.1 j k).continuous
  have hcb : ∀ j k, Continuous (fun x => ω'.1 x j k) := fun j k => (hS'.1.1 j k).continuous
  have hsg : S5Semigroup Pdag (IsPhysicalComplexTransposeGeneratorPair ω.1 i ζ) :=
    ⟨hPd.1, hPd.2.1, hPd.2.2.1, hPd.2.2.2.1⟩
  have hsg' : S5Semigroup Pdag' (IsPhysicalComplexTransposeGeneratorPair ω'.1 i ζ) :=
    ⟨hPd'.1, hPd'.2.1, hPd'.2.2.1, hPd'.2.2.2.1⟩
  have horb := fun s hs => S5Semigroup.hasDerivAt_orbit_of_positive_generator hsg
    (fun g r hr => (c18_physical_positive_time_generator_pairs hΛ1 hE hS hP hPd g r hr).2)
    f s hs
  have horb' := fun s hs => S5Semigroup.hasDerivAt_orbit_of_positive_generator hsg'
    (fun g r hr => (c18_physical_positive_time_generator_pairs hΛ1 hE' hS' hP' hPd' g r hr).2)
    f' s hs
  choose! g hgen hder using horb
  choose! g' hgen' hder' using horb'
  choose! Gf hGf heq using hgen
  choose! Gf' hGf' heq' using hgen'
  set w : ℝ → Lp ℂ 2 (volume : Measure (Vec d)) :=
    fun s => Pdag s.toNNReal f - Pdag' s.toNNReal f' with hw
  have hwt : ∀ᵐ y ∂volume, w t y = Pdag t f y - Pdag' t f' y := by
    have : w t = Pdag t f - Pdag' t f' := by simp only [hw, Real.toNNReal_coe]
    rw [this]
    exact Lp.coeFn_sub _ _
  have hwc : Continuous w := ((hsg.cont f).comp continuous_real_toNNReal).sub
    ((hsg'.cont f').comp continuous_real_toNNReal)
  have main := h ω.1 hE hca i ζ x₀ ρ t q K hρ t.coe_nonneg hq hK w (fun s => g s - g' s)
    (fun s j => Gf s j - Gf' s j) hwc.continuousOn
    (fun s hs => (hder s hs.1).sub (hder' s hs.1))
    (by
      have h0 : w 0 = f - f' := by
        simp only [hw, Real.toNNReal_zero, hsg.zero, hsg'.zero, ContinuousLinearMap.id_apply]
      rw [h0]
      filter_upwards [hff, Lp.coeFn_sub f f'] with y h1 h2 hy
      rw [h2, Pi.sub_apply, h1 hy, sub_self])
    (fun s hs => physicalH1Graph_sub (hGf s hs.1) (hGf' s hs.1))
    (fun s hs v J hv hvU => difference_transpose_weak_equation hΛ hd1 ω.1 ω'.1 hE hE' hca
      hcb i ζ x₀ ρ hab (Pdag s.toNNReal f) (Pdag' s.toNNReal f') (g s) (g' s) (Gf s) (Gf' s)
      (heq s hs.1) (heq' s hs.1) v J hv hvU)
    (fun s hs => by
      have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      filter_upwards [hbound s.toNNReal hst,
        Lp.coeFn_sub (Pdag s.toNNReal f) (Pdag' s.toNNReal f')] with y h1 h2 hy
      simp only [hw]
      rw [h2, Pi.sub_apply]
      exact h1 hy)
  refine le_trans (le_of_eq ?_) main
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hwt] with y hy
  rw [hy]

end EinsteinFull

