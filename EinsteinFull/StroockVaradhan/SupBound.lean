import EinsteinFull.StroockVaradhan.GradientBound
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The supremum bound for the resolvent

The standard Gaussian product law has density `∏ φ(zᵢ) ≤ (2π)^{-d/2}`, so by scaling
`∫ G(x + √t z) dN(0, I) ≤ (2π t)^{-d/2} ∫ G`. With Jensen's inequality,
`|heat t g x| ≤ (2π t)^{-d/(2p)} ‖g‖_p`, and integrating in time,
`|R_λ g(x)| ≤ C∞ ‖g‖_p` for `p > d / 2`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The standard Gaussian product law has the product density. -/
theorem stdGauss_eq_withDensity :
    stdGauss d = volume.withDensity
      (fun z : Vec d => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i))) := by
  unfold stdGauss
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : ∀ z : Vec d, (Set.univ.pi s).indicator
      (fun z => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i))) z =
        ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 1) (z i)) := by
    intro z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hz i (mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hz]
      obtain ⟨i, hi⟩ : ∃ i, z i ∉ s i := by simpa [Set.mem_univ_pi] using hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind]
  have hnn : ∀ i x, 0 ≤ (s i).indicator (gaussianPDFReal 0 1) x := fun i x =>
    Set.indicator_nonneg (fun y _ => gaussianPDFReal_nonneg 0 1 y) x
  rw [show (volume : Measure (Vec d)) = Measure.pi fun _ => volume from rfl]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod fun i => (integrable_gaussianPDFReal 0 1).indicator (hs i))
    (ae_of_all _ fun z => Finset.prod_nonneg fun i _ => hnn i _)]
  rw [integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun x => hnn i x)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, integral_indicator (hs i)]

theorem gaussianPDFReal_zero_one_le (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussianPDFReal_zero_one]
  have h1 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have h2 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = _ := mul_one _

/-- The Gaussian density is bounded by `(2π)^{-d/2}`. -/
theorem lintegral_stdGauss_le {G : Vec d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, G z ∂stdGauss d ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d) * ∫⁻ z, G z := by
  have hdm : Measurable fun z : Vec d => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i)) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i))
  rw [stdGauss_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ hdm hG,
    ← lintegral_const_mul _ hG]
  refine lintegral_mono fun z => ?_
  simp only [Pi.mul_apply]
  gcongr
  calc ∏ i, gaussianPDFReal 0 1 (z i) ≤ ∏ _i : Fin d, (Real.sqrt (2 * Real.pi))⁻¹ :=
        Finset.prod_le_prod₀ (fun i _ => gaussianPDFReal_nonneg 0 1 _)
          fun i _ => gaussianPDFReal_zero_one_le _
    _ = _ := by simp

/-- Scaling: `∫ G(x + c z) dN(0, I) ≤ (2π)^{-d/2} |c|^{-d} ∫ G`. -/
theorem lintegral_stdGauss_translate_smul_le {G : Vec d → ℝ≥0∞} (hG : Measurable G) (x : Vec d)
    {c : ℝ} (hc : c ≠ 0) :
    ∫⁻ z, G (x + c • z) ∂stdGauss d ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d) * ENNReal.ofReal (|c ^ d|⁻¹) *
        ∫⁻ y, G y := by
  have hGx : Measurable fun z : Vec d => G (x + c • z) :=
    hG.comp (measurable_const.add (measurable_const_smul c))
  refine (lintegral_stdGauss_le hGx).trans ?_
  rw [mul_assoc]
  gcongr
  have hmap := MeasureTheory.Measure.map_addHaar_smul (volume : Measure (Vec d)) hc
  rw [Module.finrank_fin_fun] at hmap
  refine le_of_eq ?_
  calc ∫⁻ z, G (x + c • z) = ∫⁻ w, G (x + w) ∂(Measure.map (c • ·) (volume : Measure (Vec d))) := by
        rw [lintegral_map (f := fun w => G (x + w)) (hG.comp (measurable_const_add x))
          (measurable_const_smul c)]
    _ = ENNReal.ofReal (|c ^ d|⁻¹) * ∫⁻ w, G (x + w) := by
        rw [hmap, lintegral_smul_measure]
        simp [abs_inv]
    _ = ENNReal.ofReal (|c ^ d|⁻¹) * ∫⁻ y, G y := by
        rw [lintegral_add_left_eq_self (fun w => G w) x]

/-- Jensen and the density bound: `‖heat t g x‖ₑ ≤ K_t^{1/p} ‖g‖_p`. -/
theorem enorm_heat_le {p : ℝ≥0∞} (hp : 1 < p) (hptop : p ≠ ∞) {g : Vec d → ℝ}
    (hg : Measurable g) {t : ℝ} (ht : 0 < t) (x : Vec d) :
    ‖heat t g x‖ₑ ≤ (ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d) *
      ENNReal.ofReal (|Real.sqrt t ^ d|⁻¹)) ^ (1 / p.toReal) * eLpNorm g p volume := by
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
  have hpr : 1 < p.toReal := by
    have := ENNReal.toReal_strict_mono hptop hp
    simpa using this
  have hpr0 : 0 < p.toReal := lt_trans zero_lt_one hpr
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  set K := ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d) * ENNReal.ofReal (|Real.sqrt t ^ d|⁻¹)
  set A := ∫⁻ z, ‖g (x + Real.sqrt t • z)‖ₑ ∂stdGauss d with hA
  have h1 : ‖heat t g x‖ₑ ≤ A := enorm_integral_le_lintegral_enorm _
  have hGm : Measurable fun y => ‖g y‖ₑ ^ p.toReal := hg.enorm.pow_const _
  have h2 : A ^ p.toReal ≤ K * ∫⁻ y, ‖g y‖ₑ ^ p.toReal := by
    have hmz : Measurable fun z : Vec d => ‖g (x + Real.sqrt t • z)‖ₑ :=
      (hg.comp (by fun_prop : Continuous fun z : Vec d => x + Real.sqrt t • z).measurable).enorm
    have hj := lintegral_rpow_le (ν := stdGauss d) hpr hmz.aemeasurable
    rw [measure_univ, ENNReal.one_rpow, one_mul] at hj
    exact hj.trans (lintegral_stdGauss_translate_smul_le hGm x hst)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hg.aestronglyMeasurable]
  calc ‖heat t g x‖ₑ ≤ A := h1
    _ = (A ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]
    _ ≤ (K * ∫⁻ y, ‖g y‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow h2 (by positivity)
    _ = K ^ (1 / p.toReal) * (∫⁻ y, ‖g y‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)

end EinsteinFull.StroockVaradhan
