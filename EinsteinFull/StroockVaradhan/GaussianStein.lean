import EinsteinFull.StroockVaradhan.BoundedTests
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Pi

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

/-- The standard Gaussian product law on `Vec d`. -/
noncomputable def stdGauss (d : ℕ) : Measure (Vec d) := Measure.pi fun _ : Fin d => gaussianReal 0 1

instance (d : ℕ) : IsProbabilityMeasure (stdGauss d) := by
  unfold stdGauss
  infer_instance

/-- Separating one coordinate of the standard Gaussian product law. -/
theorem integral_stdGauss_insertNth {n : ℕ} (i : Fin (n + 1)) {F : Vec (n + 1) → ℝ}
    (hF : Integrable F (stdGauss (n + 1))) :
    ∫ z, F z ∂stdGauss (n + 1) = ∫ y, ∫ x, F (Fin.insertNth i x y) ∂gaussianReal 0 1
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) i
  have hint : Integrable (F ∘ e.symm)
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) :=
    ((hmp.symm e).integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  calc ∫ z, F z ∂stdGauss (n + 1) = ∫ z, (F ∘ e.symm) (e z) ∂stdGauss (n + 1) := by
        congr 1
        funext z
        simp
    _ = ∫ p, (F ∘ e.symm) p ∂((gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n => gaussianReal 0 1)) := hmp.integral_comp' _
    _ = ∫ y, ∫ x, (F ∘ e.symm) (x, y) ∂gaussianReal 0 1
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := integral_prod_symm _ hint
    _ = _ := rfl

theorem integrable_coord_stdGauss {d : ℕ} (i : Fin d) :
    Integrable (fun z : Vec d => z i) (stdGauss d) := by
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hmp : MeasurePreserving (fun z : Vec d => z i) (stdGauss d) (gaussianReal 0 1) := by
    unfold stdGauss
    exact measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
  have h2 := (hmp.integrable_comp (g := fun x : ℝ => x) h1.aestronglyMeasurable).mpr h1
  exact h2

/-- Stein's identity in a coordinate of the standard Gaussian product law. -/
theorem integral_coord_mul_stdGauss {d : ℕ} (i : Fin d) {H : Vec d → ℝ}
    (hH : ContDiff ℝ 1 H) {C C' : ℝ} (hC : ∀ z, |H z| ≤ C) (hC' : ∀ z, |D1 H i z| ≤ C') :
    ∫ z, z i * H z ∂stdGauss d = ∫ z, D1 H i z ∂stdGauss d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := i.pos; omega⟩
  have hHc : Continuous H := hH.continuous
  have hDc : Continuous (D1 H i) := (hH.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hL : Integrable (fun z : Vec (n + 1) => z i * H z) (stdGauss (n + 1)) := by
    refine Integrable.mono' ((integrable_coord_stdGauss i).norm.mul_const C)
      (((continuous_apply i).mul hHc).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC z) (abs_nonneg _)
  have hR : Integrable (D1 H i) (stdGauss (n + 1)) :=
    Integrable.of_bound hDc.aestronglyMeasurable C'
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hC' z)
  rw [integral_stdGauss_insertNth i hL, integral_stdGauss_insertNth i hR]
  congr 1
  funext y
  simp only [Fin.insertNth_apply_same]
  set v : Vec (n + 1) := Fin.insertNth i 0 y with hv
  have hupd (x : ℝ) : Fin.insertNth i x y = Function.update v i x := by
    rw [hv, Fin.update_insertNth]
  have hder (x : ℝ) : HasDerivAt (fun x => H (Fin.insertNth i x y))
      (D1 H i (Fin.insertNth i x y)) x := by
    have hfun : (fun x => H (Fin.insertNth i x y)) = H ∘ Function.update v i := by
      funext x
      rw [Function.comp_apply, hupd]
    rw [hfun, hupd]
    exact ((hH.differentiable one_ne_zero) (Function.update v i x)).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_update v i x)
  have hmeas : Measurable fun x : ℝ => D1 H i (Fin.insertNth i x y) := by
    refine hDc.measurable.comp ?_
    have : (fun x : ℝ => Fin.insertNth i x y) = Function.update v i := funext hupd
    rw [this]
    exact (continuous_const.update i continuous_id).measurable
  exact integral_mul_gaussianReal hder hmeas (fun x => hC _) (fun x => hC' _)

end EinsteinFull.StroockVaradhan
