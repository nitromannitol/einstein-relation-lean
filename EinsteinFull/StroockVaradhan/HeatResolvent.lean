import EinsteinFull.StroockVaradhan.HeatSemigroup
import EinsteinFull.StroockVaradhan.ResolventIdentity

/-!
# The resolvent of the heat semigroup

For a smooth `g` with bounded first and second derivatives and `λ > 0`,
`∫₀^∞ e^{-λ t} heat t (λ g - ½ Δ g) x dt = g x`: the function `t ↦ -e^{-λ t} heat t g x` has
derivative `e^{-λ t} (λ heat t g x - ½ heat t (Δ g) x)` by the heat equation.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem BoundedC2.continuous_D2' {g : Vec d → ℝ} {m : ℝ} (hg : BoundedC2 m g) (i j : Fin d) :
    Continuous (D2 g i j) := by
  have h1 : ContDiff ℝ 1 (D1 g j) :=
    (hg.1.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiff_const
  exact (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem BoundedC2.continuous_lap {g : Vec d → ℝ} {m : ℝ} (hg : BoundedC2 m g) :
    Continuous (lap g) :=
  continuous_finsetSum _ fun i _ => hg.continuous_D2' i i

theorem BoundedC2.abs_lap_le {g : Vec d → ℝ} {m : ℝ} (hg : BoundedC2 m g) (y : Vec d) :
    |lap g y| ≤ d * m := by
  unfold lap
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |D2 g i i y| ≤ ∑ _i : Fin d, m := Finset.sum_le_sum fun i _ => hg.abs_D2_le i i y
    _ = d * m := by simp

/-- The resolvent identity of the heat semigroup at a point. -/
theorem integral_exp_heat_sub_lap {g : Vec d → ℝ} {m : ℝ} (hg : BoundedC2 m g) {lam : ℝ}
    (hlam : 0 < lam) (x : Vec d) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (lam * heat t g x - (1 / 2 : ℝ) * heat t (lap g) x) =
      g x := by
  have hm := hg.nonneg
  have hgc : Continuous g := hg.1.continuous
  have hFc : Continuous fun t : ℝ => heat t g x := continuous_heat_time hgc hg.abs_le x
  have hGc : Continuous fun t : ℝ => heat t (lap g) x :=
    continuous_heat_time hg.continuous_lap hg.abs_lap_le x
  set f : ℝ → ℝ := fun t => -(Real.exp (-lam * t) * heat t g x) with hf
  have hexp (t : ℝ) : HasDerivAt (fun t => Real.exp (-lam * t)) (Real.exp (-lam * t) * (-lam)) t := by
    have h1 : HasDerivAt (fun t : ℝ => -lam * t) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    exact (Real.hasDerivAt_exp (-lam * t)).comp t h1
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f
      (Real.exp (-lam * t) * (lam * heat t g x - (1 / 2 : ℝ) * heat t (lap g) x)) t := by
    intro t ht
    have h := ((hexp t).mul (hasDerivAt_heat hg x ht)).neg
    refine h.congr_deriv ?_
    ring
  have hcont : ContinuousWithinAt f (Ici 0) 0 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hFc).neg.continuousWithinAt
  have hbd : ∀ t, |lam * heat t g x - (1 / 2 : ℝ) * heat t (lap g) x| ≤
      lam * m + (1 / 2 : ℝ) * (d * m) := by
    intro t
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hlam]
      exact mul_le_mul_of_nonneg_left (abs_heat_le hg.abs_le t x) hlam.le
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (abs_heat_le hg.abs_lap_le t x) (by norm_num)
  have hint : IntegrableOn (fun t => Real.exp (-lam * t) *
      (lam * heat t g x - (1 / 2 : ℝ) * heat t (lap g) x)) (Ioi 0) :=
    integrableOn_exp_mul_of_bound ((continuous_const.mul hFc).sub
      (continuous_const.mul hGc)).aestronglyMeasurable (fun t _ => hbd t) hlam
  have hlim : Tendsto f atTop (𝓝 0) := by
    have he : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hlam)
      refine this.congr fun t => ?_
      simp [Function.comp_def, neg_mul]
    refine squeeze_zero_norm (a := fun t => Real.exp (-lam * t) * m) (fun t => ?_) ?_
    · rw [hf, norm_neg, Real.norm_eq_abs, abs_mul, Real.abs_exp]
      exact mul_le_mul_of_nonneg_left (abs_heat_le hg.abs_le t x) (Real.exp_pos _).le
    · simpa using he.mul_const m
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
  simp [hf, heat_zero]

end EinsteinFull.StroockVaradhan
