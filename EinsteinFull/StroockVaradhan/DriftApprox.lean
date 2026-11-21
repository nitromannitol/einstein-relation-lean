import EinsteinFull.StroockVaradhan.OccupationLimit

/-!
# Approximation of bounded measurable functions

A bounded measurable function `g` with `|g| ≤ Λ` is the limit, in `Lᵖ` on every ball, of
uniformly continuous functions bounded by `Λ`: approximate `g` on the ball of radius `n` by a
continuous compactly supported function in `Lᵖ` and clamp it to `[-Λ, Λ]`, which can only reduce
the distance to `g`.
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
    (hgb : ∀ y, |g y| ≤ Λ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) :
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

end EinsteinFull.StroockVaradhan
