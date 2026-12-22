import EinsteinFull.Dec19.LocalizedEvolution
import EinsteinFull.Dec19.WeightedEnergyDifference
import EinsteinFull.Work.W6.PhysicalLocalEnergySupport

/-!
# Gradient bounds at one time from the generator equation

If `(u, V)` belongs to the graph of the generator and `u`, `V` are bounded on a ball, then the
gradient of `u` is bounded in `L²` of the smaller ball. The semigroup maps the graph of its
generator into itself, so this bounds the gradient of the evolution at every time.
-/

open MeasureTheory Filter
open scoped Topology NNReal ENNReal BigOperators

namespace EinsteinFull.Dec19

open EinsteinRelation

variable {d : ℕ}

/-- The semigroup maps the graph of its generator into itself. -/
theorem generatorPair_semigroup {a : Vec d → Mat d} {i : Fin d} {ζ : ℂ}
    {S : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Vec d))}
    (hS : IsPhysicalComplexSemigroup a i ζ S) {g h : Lp ℂ 2 (volume : Measure (Vec d))}
    (hgh : IsPhysicalComplexGeneratorPair a i ζ g h) (t : ℝ≥0) :
    IsPhysicalComplexGeneratorPair a i ζ (S t g) (S t h) := by
  have hcomm (s : ℝ≥0) (f : Lp ℂ 2 (volume : Measure (Vec d))) : S t (S s f) = S s (S t f) := by
    change (S t).comp (S s) f = (S s).comp (S t) f
    rw [← hS.2.1, ← hS.2.1, add_comm]
  refine (hS.2.2.2 _ _).1 ?_
  refine (((S t).continuous.tendsto h).comp ((hS.2.2.2 g h).2 hgh)).congr fun s => ?_
  simp only [Function.comp_apply, map_smul, map_sub, hcomm]

/-- The adjoint semigroup maps the graph of its generator into itself. -/
theorem transposeGeneratorPair_semigroup {a : Vec d → Mat d} {i : Fin d} {ζ : ℂ}
    {S Sdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Vec d))}
    (hS : IsPhysicalComplexTransposeSemigroup a i ζ S Sdag)
    {g h : Lp ℂ 2 (volume : Measure (Vec d))}
    (hgh : IsPhysicalComplexTransposeGeneratorPair a i ζ g h) (t : ℝ≥0) :
    IsPhysicalComplexTransposeGeneratorPair a i ζ (Sdag t g) (Sdag t h) := by
  have hcomm (s : ℝ≥0) (f : Lp ℂ 2 (volume : Measure (Vec d))) :
      Sdag t (Sdag s f) = Sdag s (Sdag t f) := by
    change (Sdag t).comp (Sdag s) f = (Sdag s).comp (Sdag t) f
    rw [← hS.2.1, ← hS.2.1, add_comm]
  refine (hS.2.2.2.1 _ _).1 ?_
  refine (((Sdag t).continuous.tendsto h).comp ((hS.2.2.2.1 g h).2 hgh)).congr fun s => ?_
  simp only [Function.comp_apply, map_smul, map_sub, hcomm]

/-- The gradient bound on the unit ball from an energy inequality with cutoff. -/
theorem gradient_bound_of_cutoff_energy (d : ℕ) (χ : C(Vec d, ℝ)) (hχ : IsUnitCutoff χ)
    (κ c : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (ζ : ℂ), ‖ζ‖ ≤ 4 →
    ∀ (u V : Lp ℂ 2 (volume : Measure (Vec d)))
      (G : Fin d → Lp ℂ 2 (volume : Measure (Vec d))) (x₀ : Vec d) (M : ℝ), 0 ≤ M →
      (∀ᵐ y ∂volume, y ∈ openBall x₀ 2 → ‖u y‖ ≤ M) →
      (∀ᵐ y ∂volume, y ∈ openBall x₀ 2 → ‖V y‖ ≤ M) →
      (∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        Function.support φ ⊆ openBall x₀ 2 →
        κ * (∫ y, φ y ^ 2 * (∑ j, ‖G j y‖ ^ 2)) ≤
          -(∫ y, (φ y : ℂ) ^ 2 * star (u y) * V y).re +
          c * ∫ y, (‖ζ‖ ^ 2 * φ y ^ 2 +
            (∑ j, (coordinateDerivative j φ y) ^ 2)) * ‖u y‖ ^ 2) →
      (∫ y in openBall x₀ 1, ∑ j, ‖G j y‖ ^ 2) ≤ C * M ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := locCutoff_iteratedFDeriv_bound hχ
  set A : ℝ := 16 + d * K 1 ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨κ⁻¹ * ((1 + c * A) * 4 ^ d), by positivity, ?_⟩
  intro ζ hζ u V G x₀ M hM hu hV hE
  set φ : Vec d → ℝ := ⇑(locCutoff χ 1 x₀) with hφdef
  have hφs : ContDiff ℝ (⊤ : ℕ∞) φ := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun y => χ ((1 : ℝ)⁻¹ • (y - x₀)))
    exact hχ.smooth.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have hφ01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1 := fun y => hχ.mem_unit _
  have hφ0 : ∀ y, y ∉ openBall x₀ 2 → φ y = 0 := fun y hy =>
    locCutoff_eq_zero hχ one_pos x₀ y (by rwa [mul_one])
  have hsupp : Function.support φ ⊆ openBall x₀ 2 := fun y hy => by
    by_contra h
    exact hy (hφ0 y h)
  have hφc : HasCompactSupport φ :=
    HasCompactSupport.intro (isCompact_closedBall x₀ 2) fun y hy =>
      hφ0 y fun h => hy (openBall_subset_closedBall x₀ 2 h)
  have hφ1 : ∀ y ∈ openBall x₀ 1, φ y = 1 := by
    intro y hy
    refine hχ.eq_one _ ?_
    rw [inv_one, one_smul]
    exact le_of_lt hy
  have hder : ∀ (j : Fin d) (y : Vec d), |coordinateDerivative j φ y| ≤ K 1 := by
    intro j y
    have h1 := hK 1 1 le_rfl x₀ y
    rw [norm_iteratedFDeriv_one] at h1
    have h2 : ‖(unitVector j : Vec d)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
      simp only [unitVector, Pi.single_apply]
      split <;> simp
    unfold coordinateDerivative
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact (mul_le_mul h1 h2 (norm_nonneg _) (hK0 1)).trans_eq (mul_one _)
  have hder0 : ∀ (j : Fin d) (y : Vec d), y ∉ openBall x₀ 2 →
      coordinateDerivative j φ y = 0 := by
    intro j y hy
    have he : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      locCutoff_eventually_zero hχ one_pos (by rw [mul_one]; exact not_lt.1 hy)
    unfold coordinateDerivative
    rw [he.fderiv_eq]
    simp
  -- the ball of radius two
  have hBm : MeasurableSet (openBall x₀ 2) := (isOpen_openBall x₀ 2).measurableSet
  have hBt : (volume : Measure (Vec d)) (openBall x₀ 2) ≠ ∞ := (volume_openBall_lt_top x₀ 2).ne
  have hvol : (volume : Measure (Vec d)).real (openBall x₀ 2) ≤ 4 ^ d := by
    have h1 : (volume : Measure (Vec d)).real (openBall x₀ 2) ≤
        (volume : Measure (Vec d)).real (Metric.closedBall x₀ 2) :=
      measureReal_mono (openBall_subset_closedBall x₀ 2) measure_closedBall_lt_top.ne
    refine h1.trans_eq ?_
    rw [measureReal_def, Real.volume_pi_closedBall x₀ zero_le_two, Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
    norm_num
  have hind : ∀ b : ℝ, Integrable ((openBall x₀ 2).indicator fun _ => b)
      (volume : Measure (Vec d)) := fun b => (integrableOn_const hBt).integrable_indicator hBm
  have hindint : ∀ b : ℝ, 0 ≤ b →
      (∫ y, (openBall x₀ 2).indicator (fun _ => b) y) ≤ b * 4 ^ d := by
    intro b hb
    rw [integral_indicator_const b hBm, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hvol hb
  -- the cross term
  have h1 : -(∫ y, (φ y : ℂ) ^ 2 * star (u y) * V y).re ≤ M ^ 2 * 4 ^ d := by
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    refine (norm_integral_le_of_norm_le (hind (M ^ 2)) ?_).trans (hindint _ (sq_nonneg _))
    filter_upwards [hu, hV] with y huy hVy
    by_cases hy : y ∈ openBall x₀ 2
    · rw [Set.indicator_of_mem hy, norm_mul, norm_mul, norm_pow, norm_star, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hφ01 y).1, sq M]
      refine mul_le_mul ?_ (hVy hy) (norm_nonneg _) hM
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (hφ01 y).1 (hφ01 y).2)).trans (huy hy)
    · rw [Set.indicator_of_notMem hy, hφ0 y hy]
      simp
  -- the term with the solution alone
  have h2 : (∫ y, (‖ζ‖ ^ 2 * φ y ^ 2 +
      (∑ j, (coordinateDerivative j φ y) ^ 2)) * ‖u y‖ ^ 2) ≤ A * M ^ 2 * 4 ^ d := by
    have hAM : 0 ≤ A * M ^ 2 := mul_nonneg hA0 (sq_nonneg _)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) (hind (A * M ^ 2))
      ?_).trans (hindint _ hAM)
    · exact mul_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
    · filter_upwards [hu] with y huy
      by_cases hy : y ∈ openBall x₀ 2
      · rw [Set.indicator_of_mem hy]
        refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (huy hy) 2) (sq_nonneg _) hA0
        have hz : ‖ζ‖ ^ 2 * φ y ^ 2 ≤ 16 := by
          have hz1 : ‖ζ‖ ^ 2 ≤ 16 :=
            (pow_le_pow_left₀ (norm_nonneg _) hζ 2).trans_eq (by norm_num)
          exact (mul_le_of_le_one_right (sq_nonneg _)
            (pow_le_one₀ (hφ01 y).1 (hφ01 y).2)).trans hz1
        have hs : ∑ j, (coordinateDerivative j φ y) ^ 2 ≤ d * K 1 ^ 2 := by
          refine (Finset.sum_le_sum fun j _ => ?_).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hder j y) 2
        exact add_le_add hz hs
      · rw [Set.indicator_of_notMem hy, hφ0 y hy]
        simp [hder0 _ y hy]
  -- the left side
  have hGi : Integrable (fun y => ∑ j, ‖G j y‖ ^ 2) (volume : Measure (Vec d)) :=
    integrable_finsetSum _ fun j _ => (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (G j))).1 (Lp.memLp (G j))
  have hφG : Integrable (fun y => φ y ^ 2 * ∑ j, ‖G j y‖ ^ 2) (volume : Measure (Vec d)) := by
    refine hGi.bdd_mul (c := 1) (hφs.continuous.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hφ01 y).1 (hφ01 y).2
  have h3 : (∫ y in openBall x₀ 1, ∑ j, ‖G j y‖ ^ 2) ≤
      ∫ y, φ y ^ 2 * ∑ j, ‖G j y‖ ^ 2 := by
    rw [← integral_indicator (isOpen_openBall x₀ 1).measurableSet]
    refine integral_mono (hGi.indicator (isOpen_openBall x₀ 1).measurableSet) hφG fun y => ?_
    by_cases hy : y ∈ openBall x₀ 1
    · rw [Set.indicator_of_mem hy, hφ1 y hy, one_pow, one_mul]
    · rw [Set.indicator_of_notMem hy]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h4 := hE φ hφs hφc hsupp
  have h5 : κ * (∫ y in openBall x₀ 1, ∑ j, ‖G j y‖ ^ 2) ≤
      (1 + c * A) * 4 ^ d * M ^ 2 := by
    refine (mul_le_mul_of_nonneg_left h3 hκ.le).trans (h4.trans ?_)
    refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hc)).trans_eq ?_
    ring
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀' hκ]
  exact h5

/-- The energy inequality with cutoff for a solution of the weak equation at one time. -/
theorem energy_of_weak_equation (a : Vec d → Mat d) (Λ : ℝ) (hΛ : 0 < Λ) (hEll : IsElliptic Λ a)
    (hc : ∀ j k, Continuous (fun x => a x j k)) (i : Fin d) (ζ : ℂ)
    (U : Set (Vec d)) (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφU : Function.support φ ⊆ U)
    (u V : Lp ℂ 2 (volume : Measure (Vec d)))
    (G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hu : IsPhysicalH1Graph volume (Or.inl rfl) u G)
    (hweak : ∀ (w : Lp ℂ 2 (volume : Measure (Vec d)))
      (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) w J →
      (∀ᵐ x ∂volume, x ∉ U → w x = 0) →
      (∫ x, w x * V x) + physicalBilinearForm volume a
        (memLp_complex_elliptic_entry volume a Λ hΛ hEll hc) i 0 0 w J u G -
        ζ * (∫ x, w x * (∑ j, (a x j i : ℂ) * G j x)) = 0) :
    (Λ⁻¹ / 4) * (∫ y, φ y ^ 2 * (∑ j, ‖G j y‖ ^ 2)) ≤
      -(∫ y, (φ y : ℂ) ^ 2 * star (u y) * V y).re +
      (2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3) * ∫ y, (‖ζ‖ ^ 2 * φ y ^ 2 +
        (∑ j, (coordinateDerivative j φ y) ^ 2)) * ‖u y‖ ^ 2 := by
  have h0 := physicalLocalEnergy_compactCutoff a Λ hΛ hEll hc i ζ U φ hφ hφc hφU
    u V 0 G hu (fun w J hw hwU => ?_)
  · refine h0.trans_eq (congrArg (· + _) ?_)
    rw [← Complex.neg_re, ← integral_neg]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Vec d))] with y hy
    rw [hy, Pi.zero_apply]
    ring
  · have hr : (∫ y, w y * (0 : Lp ℂ 2 (volume : Measure (Vec d))) y) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Vec d))] with y hy
      rw [hy, Pi.zero_apply, mul_zero]
    rw [hr]
    exact hweak w J hw hwU

/-- The gradient on the unit ball of an element of the domain of the generator. -/
theorem static_caccioppoli (d : ℕ) (Λ : ℝ) (hΛ : 1 ≤ Λ) (χ : C(Vec d, ℝ)) (hχ : IsUnitCutoff χ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a : Vec d → Mat d), IsElliptic Λ a → (∀ j k, Continuous (fun x => a x j k)) →
    ∀ (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 4 →
    ∀ u V : Lp ℂ 2 (volume : Measure (Vec d)), IsPhysicalComplexGeneratorPair a i ζ u V →
    ∀ (x₀ : Vec d) (M : ℝ), 0 ≤ M →
      (∀ᵐ y ∂volume, y ∈ openBall x₀ 2 → ‖u y‖ ≤ M) →
      (∀ᵐ y ∂volume, y ∈ openBall x₀ 2 → ‖V y‖ ≤ M) →
      ∃ G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
        IsPhysicalH1Graph volume (Or.inl rfl) u G ∧
        (∫ y in openBall x₀ 1, ∑ j, ‖G j y‖ ^ 2) ≤ C * M ^ 2 := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  obtain ⟨C, hC, h⟩ := gradient_bound_of_cutoff_energy d χ hχ (Λ⁻¹ / 4)
    (2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3) (by positivity) (by positivity)
  refine ⟨C, hC, fun a hEll hc i ζ hζ u V huV x₀ M hM hu hV => ?_⟩
  obtain ⟨G, hG, hweak⟩ := huV
  refine ⟨G, hG, h ζ hζ u V G x₀ M hM hu hV fun φ hφ hφc hφU =>
    energy_of_weak_equation a Λ hΛ0 hEll hc i ζ (openBall x₀ 2) φ hφ hφc hφU u V G hG
      fun w J hw _ => ?_⟩
  have hform : physicalBilinearForm volume a
      (memLp_complex_elliptic_entry volume a Λ hΛ0 hEll hc) i 0 0 w J u G =
      (1 / 2 : ℂ) * ∫ y, ∑ j, ∑ k, (a y j k : ℂ) * G k y * J j y := by
    unfold physicalBilinearForm
    rw [Complex.ofReal_zero, zero_mul, zero_add]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hl : (∫ y, w y * V y) = ∫ y, V y * w y :=
    integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  have hz : (∫ y, w y * (∑ j, (a y j i : ℂ) * G j y)) =
      ∫ y, (∑ j, (a y j i : ℂ) * G j y) * w y :=
    integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  rw [hform, hl, hz, hweak w J hw]
  ring

/-- For two coefficient fields which agree on a ball, the gradient of the difference on the smaller
ball is bounded by the difference of the functions and of their images under the generators. -/
theorem static_caccioppoli_difference (d : ℕ) (hd : 1 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (χ : C(Vec d, ℝ)) (hχ : IsUnitCutoff χ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a b : Vec d → Mat d), IsElliptic Λ a → IsElliptic Λ b →
      (∀ j k, Continuous (fun x => a x j k)) → (∀ j k, Continuous (fun x => b x j k)) →
    ∀ (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 4 →
    ∀ (x₀ : Vec d), (∀ y ∈ openBall x₀ 2, a y = b y) →
    ∀ u V u' V' : Lp ℂ 2 (volume : Measure (Vec d)),
      IsPhysicalComplexGeneratorPair a i ζ u V → IsPhysicalComplexGeneratorPair b i ζ u' V' →
    ∀ (M : ℝ), 0 ≤ M →
      (∀ᵐ y ∂volume, y ∈ openBall x₀ 2 → ‖u y - u' y‖ ≤ M) →
      (∀ᵐ y ∂volume, y ∈ openBall x₀ 2 → ‖V y - V' y‖ ≤ M) →
      ∃ G G' : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
        IsPhysicalH1Graph volume (Or.inl rfl) u G ∧
        IsPhysicalH1Graph volume (Or.inl rfl) u' G' ∧
        (∫ y in openBall x₀ 1, ∑ j, ‖G j y - G' j y‖ ^ 2) ≤ C * M ^ 2 := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  obtain ⟨C, hC, h⟩ := gradient_bound_of_cutoff_energy d χ hχ (Λ⁻¹ / 4)
    (2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3) (by positivity) (by positivity)
  refine ⟨C, hC, fun a b hEa hEb hca hcb i ζ hζ x₀ hab u V u' V' huV huV' M hM hu hV => ?_⟩
  obtain ⟨G, hG, heq⟩ := huV
  obtain ⟨G', hG', heq'⟩ := huV'
  refine ⟨G, G', hG, hG', ?_⟩
  have hsub : ∀ f f' : Lp ℂ 2 (volume : Measure (Vec d)),
      (∀ᵐ y ∂volume, y ∈ openBall x₀ 2 → ‖f y - f' y‖ ≤ M) →
      ∀ᵐ y ∂volume, y ∈ openBall x₀ 2 → ‖(f - f' : Lp ℂ 2 (volume : Measure (Vec d))) y‖ ≤ M := by
    intro f f' hf
    filter_upwards [hf, Lp.coeFn_sub f f'] with y hy he hmem
    rw [he]
    exact hy hmem
  have h1 := h ζ hζ (u - u') (V - V') (fun j => G j - G' j) x₀ M hM (hsub u u' hu) (hsub V V' hV)
    fun φ hφ hφc hφU => energy_of_weak_equation a Λ hΛ0 hEa hca i ζ (openBall x₀ 2) φ hφ hφc hφU
      (u - u') (V - V') (fun j => G j - G' j) (physicalH1Graph_sub hG hG')
      fun w J hw hwU => difference_weak_equation hΛ0 hd a b hEa hEb hca hcb i ζ x₀ 2 hab
        u u' V V' G G' heq heq' w J hw hwU
  refine le_of_eq_of_le (integral_congr_ae (ae_restrict_of_ae ?_)) h1
  filter_upwards [ae_all_iff.2 fun j => Lp.coeFn_sub (G j) (G' j)] with y hy
  exact Finset.sum_congr rfl fun j _ => by rw [hy j, Pi.sub_apply]

/-- The gradient on the unit ball of an element of the domain of the adjoint generator, from the
energy inequality with the gradient kept. -/
theorem static_caccioppoli_transpose (d : ℕ) (Λ : ℝ) (hΛ : 1 ≤ Λ) (χ : C(Vec d, ℝ))
    (hχ : IsUnitCutoff χ)
    (energy : ∀ (a : Vec d → Mat d) (hEll : IsElliptic Λ a)
      (hc : ∀ j k, Continuous (fun x => a x j k)) (i : Fin d) (ζ : ℂ)
      (U : Set (Vec d)) (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Function.support φ ⊆ U →
      ∀ (u V : Lp ℂ 2 (volume : Measure (Vec d)))
        (G : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) u G →
      (∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
        (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
        IsPhysicalH1Graph volume (Or.inl rfl) v J →
        (∀ᵐ x ∂volume, x ∉ U → v x = 0) →
        (∫ x, v x * V x) + physicalBilinearForm volume a
          (memLp_complex_elliptic_entry volume a Λ (zero_lt_one.trans_le hΛ) hEll hc)
            i 0 0 v J u G -
          ζ * (∫ x, u x * (∑ j, (a x j i : ℂ) * J j x)) = 0) →
      (Λ⁻¹ / 8) * (∫ x, φ x ^ 2 * (∑ j, ‖G j x‖ ^ 2)) ≤
        -(∫ x, (φ x : ℂ) ^ 2 * star (u x) * V x).re +
        (2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 + (d : ℝ) * (2 * Λ ^ 3 + Λ)) *
          ∫ x, (‖ζ‖ ^ 2 * φ x ^ 2 +
            (∑ j, (coordinateDerivative j φ x) ^ 2)) * ‖u x‖ ^ 2) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a : Vec d → Mat d), IsElliptic Λ a → (∀ j k, Continuous (fun x => a x j k)) →
    ∀ (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 4 →
    ∀ u V : Lp ℂ 2 (volume : Measure (Vec d)),
      IsPhysicalComplexTransposeGeneratorPair a i ζ u V →
    ∀ (x₀ : Vec d) (M : ℝ), 0 ≤ M →
      (∀ᵐ y ∂volume, y ∈ openBall x₀ 2 → ‖u y‖ ≤ M) →
      (∀ᵐ y ∂volume, y ∈ openBall x₀ 2 → ‖V y‖ ≤ M) →
      ∃ G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
        IsPhysicalH1Graph volume (Or.inl rfl) u G ∧
        (∫ y in openBall x₀ 1, ∑ j, ‖G j y‖ ^ 2) ≤ C * M ^ 2 := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  obtain ⟨C, hC, h⟩ := gradient_bound_of_cutoff_energy d χ hχ (Λ⁻¹ / 8)
    (2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 + (d : ℝ) * (2 * Λ ^ 3 + Λ))
    (by positivity) (by positivity)
  refine ⟨C, hC, fun a hEll hc i ζ hζ u V huV x₀ M hM hu hV => ?_⟩
  obtain ⟨G, hG, hweak⟩ := huV
  refine ⟨G, hG, h ζ hζ u V G x₀ M hM hu hV fun φ hφ hφc hφU =>
    energy a hEll hc i ζ (openBall x₀ 2) φ hφ hφc hφU u V G hG fun v J hv _ => ?_⟩
  have hform : physicalBilinearForm volume a
      (memLp_complex_elliptic_entry volume a Λ hΛ0 hEll hc) i 0 0 v J u G =
      (1 / 2 : ℂ) * ∫ y, ∑ j, ∑ k, (a y k j : ℂ) * G k y * J j y := by
    unfold physicalBilinearForm
    rw [Complex.ofReal_zero, zero_mul, zero_add]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hsym : ∀ j k, a y k j = a y j k := fun j k =>
      congrFun (congrFun (hEll y).1 j) k
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hsym j k]
    ring
  have hl : (∫ y, v y * V y) = ∫ y, V y * v y :=
    integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  rw [hform, hl, hweak v J hv]
  ring

end EinsteinFull.Dec19
