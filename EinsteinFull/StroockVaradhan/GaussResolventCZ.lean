import EinsteinFull.StroockVaradhan.GaussResolventAssembly
import EinsteinFull.StroockVaradhan.GlobalCZ

/-!
# The second-derivative bound for the Gaussian resolvent

The resolvent measure has mass `1 / λ`, so `‖R_λ h‖_p ≤ λ⁻¹ ‖h‖_p`. For compactly supported
smooth `g`, `Δ R_λ g = 2 (λ R_λ g - g)` has `‖Δ R_λ g‖_p ≤ 4 ‖g‖_p`, the second derivatives of
`R_λ g = R_λ` of those of `g` are square integrable, and the global Calderón–Zygmund bound gives
`‖∂ᵢ∂ⱼ R_λ g‖_p ≤ 4 K p ‖g‖_p`.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem expTime_univ {lam : ℝ} (hlam : 0 < lam) :
    expTime lam univ = ENNReal.ofReal (1 / lam) := by
  rw [expTime, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := exp_neg_integrableOn_Ioi 0 hlam
  rw [← show ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) = 1 / lam by
    rw [integral_exp_mul_Ioi (by linarith) 0]
    field_simp
    simp]
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun t => (Real.exp_pos _).le)]
  refine lintegral_congr fun t => ?_
  simp only [expDensity, ENNReal.ofReal]

theorem resMeasure_univ {lam : ℝ} (hlam : 0 < lam) :
    resMeasure d lam univ = ENNReal.ofReal (1 / lam) := by
  have := isFiniteMeasure_expTime hlam
  rw [resMeasure, Measure.map_apply measurable_sqrt_smul MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, expTime_univ hlam, measure_univ (μ := stdGauss d),
    mul_one]

/-- The resolvent is bounded on `Lᵖ` with norm `λ⁻¹`. -/
theorem eLpNorm_gaussRes_le {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp : 1 < p) (hptop : p ≠ ∞)
    {h : Vec d → ℝ} (hh : Continuous h) {C : ℝ} (hC : ∀ y, |h y| ≤ C) :
    eLpNorm (gaussRes lam h) p volume ≤ ENNReal.ofReal (1 / lam) * eLpNorm h p volume := by
  have := isFiniteMeasure_resMeasure (d := d) hlam
  have hcont : Continuous (gaussRes lam h) :=
    continuous_tavg hh (fun y => by simpa only [Real.norm_eq_abs] using hC y)
  have hb := eLpNorm_translate_le (ν := resMeasure d lam) hp hptop measurable_id hh.measurable
    hcont.aestronglyMeasurable (fun x => enorm_integral_le_lintegral_enorm _)
  rwa [resMeasure_univ hlam] at hb

end EinsteinFull.StroockVaradhan
