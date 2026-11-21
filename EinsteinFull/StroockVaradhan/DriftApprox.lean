import EinsteinFull.StroockVaradhan.OccupationLimit

/-!
# Approximation of bounded measurable functions

A bounded measurable function `g` with `|g| ≤ Λ` is the limit, in `Lᵖ` on every ball, of
uniformly continuous functions bounded by `Λ`: approximate `g` on the ball of radius `n` by a
continuous compactly supported function in `Lᵖ` and clamp it to `[-Λ, Λ]`, which can only reduce
the distance to `g`. Two auxiliary facts for limits in the drift: sequences in a tight set of path
laws have weak cluster points, and time integrals of nonnegative functions over `[s, t]` are at
most `e^{λ t}` times the discounted occupation.
-/

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem abs_clamp_sub_le {Λ x y : ℝ} (hy : |y| ≤ Λ) :
    |max (-Λ) (min Λ x) - y| ≤ |x - y| := by
  rw [abs_le] at hy
  rcases le_total x Λ with hx | hx <;> rcases le_total (-Λ) x with hx' | hx'
  · rw [min_eq_right hx, max_eq_right hx']
  · rw [min_eq_right hx, max_eq_left hx']
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_left hx, max_eq_right (by linarith)]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have h1 : Λ = 0 := by linarith [hy.1, hy.2]
    have h2 : x = 0 := by linarith
    subst h1
    subst h2
    simp

/-- Uniformly continuous approximations of a bounded measurable function, in `Lᵖ` on balls. -/
theorem exists_uniformContinuous_approx {g : Vec d → ℝ} (hg : Measurable g) {Λ : ℝ}
    (hgb : ∀ y, |g y| ≤ Λ) {p : ℝ≥0∞} (hptop : p ≠ ∞) :
    ∃ gs : ℕ → Vec d → ℝ, (∀ n, UniformContinuous (gs n)) ∧ (∀ n y, |gs n y| ≤ Λ) ∧
      ∀ n, eLpNorm (fun y => gs n y - g y) p (volume.restrict (closedBall 0 n)) ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (hgb 0)
  have hstep : ∀ n : ℕ, ∃ φ : Vec d → ℝ, HasCompactSupport φ ∧ Continuous φ ∧
      eLpNorm (fun y => φ y - g y) p (volume.restrict (closedBall 0 n)) ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : Vec d) n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall 0 _).measure_lt_top⟩
    have hgm : MemLp g p (volume.restrict (closedBall (0 : Vec d) n)) :=
      MemLp.of_bound hg.aestronglyMeasurable Λ
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hgb y)
    have hK : MeasurableSet (closedBall (0 : Vec d) n) := measurableSet_closedBall
    have hgi : MemLp ((closedBall (0 : Vec d) n).indicator g) p volume :=
      (memLp_indicator_iff_restrict hK).mpr hgm
    obtain ⟨φ, hφc, hφe, hφcont, -⟩ := hgi.exists_hasCompactSupport_eLpNorm_sub_le hptop
      (ε := ENNReal.ofReal (1 / ((n : ℝ) + 1))) (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    refine ⟨φ, hφc, hφcont, ?_⟩
    have h1 : eLpNorm (fun y => φ y - g y) p (volume.restrict (closedBall 0 n)) =
        eLpNorm (fun y => φ y - (closedBall (0 : Vec d) n).indicator g y) p
          (volume.restrict (closedBall 0 n)) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem hK] with y hy
      rw [Set.indicator_of_mem hy]
    rw [h1]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    have h2 : (fun y => φ y - (closedBall (0 : Vec d) n).indicator g y) =
        -((closedBall (0 : Vec d) n).indicator g - φ) := by
      funext y
      simp
    rw [h2, eLpNorm_neg]
    exact hφe
  choose φ hφc hφcont hφe using hstep
  refine ⟨fun n y => max (-Λ) (min Λ (φ n y)), fun n => ?_, fun n y => ?_, fun n => ?_⟩
  · have hc : Continuous fun y => max (-Λ) (min Λ (φ n y)) :=
      continuous_const.max (continuous_const.min (hφcont n))
    have hcs : HasCompactSupport fun y => max (-Λ) (min Λ (φ n y)) := by
      refine (hφc n).mono fun y hy => ?_
      intro h0
      apply hy
      simp [h0, hΛ]
    exact hcs.uniformContinuous_of_continuous hc
  · rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · have hm : AEStronglyMeasurable (fun y => max (-Λ) (min Λ (φ n y)) - g y)
        (volume.restrict (closedBall (0 : Vec d) n)) :=
      ((continuous_const.max (continuous_const.min (hφcont n))).measurable.sub hg).aestronglyMeasurable
    refine (eLpNorm_mono hm fun y => ?_).trans (hφe n)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_clamp_sub_le (hgb y)

/-- Every sequence of probability laws on paths in a tight set has a weak cluster point. -/
theorem exists_mapClusterPt_of_isTight {Pn : ℕ → ProbabilityMeasure (Path d)}
    (hT : IsTightMeasureSet (Set.range fun n => ((Pn n : ProbabilityMeasure (Path d)) :
      Measure (Path d)))) :
    ∃ P : ProbabilityMeasure (Path d), MapClusterPt P atTop Pn := by
  have hT' : IsTightMeasureSet {((μ : ProbabilityMeasure (Path d)) : Measure (Path d)) |
      μ ∈ Set.range Pn} := by
    refine hT.subset ?_
    rintro _ ⟨μ, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨P, -, hP⟩ := (isCompact_closure_of_isTightMeasureSet hT').exists_mapClusterPt
    (f := atTop) (u := Pn)
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.univ_mem' fun n =>
      subset_closure ⟨n, rfl⟩)))
  exact ⟨P, hP⟩

/-- Time integrals of nonnegative functions over `[s, t]` are controlled by the discounted
occupation. -/
theorem setIntegral_le_exp_mul_occFun {lam : ℝ} (hlam : 0 < lam) {g : Vec d → ℝ}
    (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) {C : ℝ} (hC : ∀ y, |g y| ≤ C) (γ : Path d)
    {s t : ℝ} (hs : 0 ≤ s) :
    ∫ u in Ioc s t, g (γ u.toNNReal) ≤ Real.exp (lam * t) * occFun lam g γ := by
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-lam * u) * g (γ u.toNNReal)) (Ioi 0) := by
    refine ((exp_neg_integrableOn_Ioi 0 hlam).const_mul C).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hg.comp (γ.continuous.comp continuous_real_toNNReal))).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (Real.exp_pos _).le
  have hsub : Ioc s t ⊆ Ioi 0 ∪ {0} := fun u hu => Or.inl (lt_of_le_of_lt hs hu.1)
  have h1 : ∫ u in Ioc s t, g (γ u.toNNReal) ≤
      ∫ u in Ioc s t, Real.exp (lam * t) * (Real.exp (-lam * u) * g (γ u.toNNReal)) := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun u hu => ?_
    · refine (integrable_const C : Integrable (fun _ : ℝ => C)
        (volume.restrict (Ioc s t))).mono'
        (hg.comp (γ.continuous.comp continuous_real_toNNReal)).aestronglyMeasurable
        (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs]
      exact hC _
    · exact (hint.mono_set fun u hu => lt_of_le_of_lt hs hu.1).const_mul _
    · rw [← mul_assoc, ← Real.exp_add]
      have : 0 ≤ lam * t + -lam * u := by nlinarith [hu.2]
      have h1 : 1 ≤ Real.exp (lam * t + -lam * u) := Real.one_le_exp this
      nlinarith [hg0 (γ u.toNNReal)]
  refine h1.trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  unfold occFun
  exact setIntegral_mono_set hint (Eventually.of_forall fun u => mul_nonneg (Real.exp_pos _).le
    (hg0 _)) (Eventually.of_forall fun u hu => lt_of_le_of_lt hs hu.1)

end EinsteinFull.StroockVaradhan
