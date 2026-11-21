import EinsteinFull.StroockVaradhan.BoundedTests
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gaussian integration by parts

For the standard Gaussian law on `ℝ`, `E[Z h(Z)] = E[h'(Z)]` for bounded `h` with bounded
derivative (Stein's identity). For the standard Gaussian product law on `Vec d` the same holds in
each coordinate, by Fubini's theorem after separating that coordinate.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

/-- The standard Gaussian density. -/
theorem gaussianPDFReal_zero_one (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp

theorem hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const 2
    convert this using 1
    ring
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have hfun : gaussianPDFReal 0 1 = fun y => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) :=
    funext gaussianPDFReal_zero_one
  rw [hfun]
  convert h2 using 1
  ring

theorem integrable_mul_gaussianPDFReal_zero_one :
    Integrable fun x : ℝ => x * gaussianPDFReal 0 1 x := by
  have h := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [gaussianPDFReal_zero_one]
  ring_nf

/-- Stein's identity for the standard Gaussian law on `ℝ`. -/
theorem integral_mul_gaussianReal {h h' : ℝ → ℝ} (hh : ∀ x, HasDerivAt h (h' x) x)
    (hm' : Measurable h') {C C' : ℝ} (hC : ∀ x, |h x| ≤ C) (hC' : ∀ x, |h' x| ≤ C') :
    ∫ x, x * h x ∂(gaussianReal 0 1) = ∫ x, h' x ∂(gaussianReal 0 1) := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  have hhm : Measurable h := continuous_iff_continuousAt.mpr (fun x => (hh x).continuousAt)
    |>.measurable
  have hφ := integrable_gaussianPDFReal 0 1
  have hxφ := integrable_mul_gaussianPDFReal_zero_one
  have i1 : Integrable fun x => h x * (-x * gaussianPDFReal 0 1 x) := by
    refine Integrable.mono' (hxφ.norm.const_mul C) (hhm.aestronglyMeasurable.mul
      (hxφ.aestronglyMeasurable.neg.congr (Eventually.of_forall fun x => by simp only [Pi.neg_apply]; ring)))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have : |-x * gaussianPDFReal 0 1 x| = |x * gaussianPDFReal 0 1 x| := by
      rw [neg_mul, abs_neg]
    rw [this]
    exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)
  have i2 : Integrable fun x => h' x * gaussianPDFReal 0 1 x := by
    refine Integrable.mono' (hφ.const_mul C') (hm'.aestronglyMeasurable.mul
      hφ.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    exact mul_le_mul_of_nonneg_right (hC' x) (gaussianPDFReal_nonneg 0 1 x)
  have i3 : Integrable fun x => h x * gaussianPDFReal 0 1 x := by
    refine Integrable.mono' (hφ.const_mul C) (hhm.aestronglyMeasurable.mul
      hφ.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    exact mul_le_mul_of_nonneg_right (hC x) (gaussianPDFReal_nonneg 0 1 x)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := h) (u' := h')
    (v := gaussianPDFReal 0 1) (v' := fun x => -x * gaussianPDFReal 0 1 x)
    (fun x _ => hh x) (fun x _ => hasDerivAt_gaussianPDFReal_zero_one x) i1 i2 i3
  have hl : ∫ x, gaussianPDFReal 0 1 x * (x * h x) =
      -∫ x, h x * (-x * gaussianPDFReal 0 1 x) := by
    rw [← integral_neg]
    congr 1
    funext x
    ring
  have hr : ∫ x, gaussianPDFReal 0 1 x * h' x = ∫ x, h' x * gaussianPDFReal 0 1 x := by
    congr 1
    funext x
    ring
  rw [hl, hr, hibp, neg_neg]

end EinsteinFull.StroockVaradhan
