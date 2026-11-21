import EinsteinFull.StroockVaradhan.GaussResolventFacts
import EinsteinFull.StroockVaradhan.Young
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The `Lᵖ` bound for the gradient of the resolvent

By Stein's identity `heat t (∂ⱼ g) x = t^{-1/2} E[Zⱼ g(x + √t Z)]`, so
`|∂ⱼ R_λ g(x)| ≤ ∫ |g(x + √t z)| dνⱼ(t, z)` for the finite measure
`νⱼ = e^{-λ t} t^{-1/2} |zⱼ| dt ⊗ N(0, I)` of mass `λ^{-1/2} Γ(1/2) E|Z₁|`. The bound for averages
of translates gives `‖∂ⱼ R_λ g‖_p ≤ νⱼ(univ) ‖g‖_p`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The heat semigroup of a coordinate derivative, by Stein's identity. -/
theorem heat_D1 {g : Vec d → ℝ} {m : ℝ} (hg : BoundedC2 m g) {t : ℝ} (ht : 0 < t) (j : Fin d)
    (x : Vec d) :
    heat t (D1 g j) x = (Real.sqrt t)⁻¹ * ∫ z, z j * g (x + Real.sqrt t • z) ∂stdGauss d := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  let H : Vec d → ℝ := fun z => g (x + Real.sqrt t • z)
  have hgd : Differentiable ℝ g := (hg.1.of_le (by exact_mod_cast le_top) :
    ContDiff ℝ 1 g).differentiable one_ne_zero
  have hHd (z : Vec d) : HasFDerivAt H ((fderiv ℝ g (x + Real.sqrt t • z)).comp
      (Real.sqrt t • ContinuousLinearMap.id ℝ (Vec d))) z := by
    have h1 : HasFDerivAt (fun z : Vec d => x + Real.sqrt t • z)
        (Real.sqrt t • ContinuousLinearMap.id ℝ (Vec d)) z :=
      ((hasFDerivAt_id z).const_smul (Real.sqrt t)).const_add x
    exact (hgd (x + Real.sqrt t • z)).hasFDerivAt.comp z h1
  have hD1H (z : Vec d) : D1 H j z = Real.sqrt t * D1 g j (x + Real.sqrt t • z) := by
    show fderiv ℝ H z (unitVector j) = _
    rw [(hHd z).fderiv]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    rfl
  have hHC1 : ContDiff ℝ 1 H :=
    (hg.1.of_le (by exact_mod_cast le_top) : ContDiff ℝ 1 g).comp
      (by fun_prop : ContDiff ℝ 1 fun z : Vec d => x + Real.sqrt t • z)
  have hstein := integral_coord_mul_stdGauss j hHC1 (C := m) (C' := Real.sqrt t * m)
    (fun z => hg.abs_le _) (fun z => by
      rw [hD1H, abs_mul, abs_of_pos hst]
      exact mul_le_mul_of_nonneg_left (hg.abs_D1_le j _) hst.le)
  simp_rw [hD1H] at hstein
  rw [integral_const_mul] at hstein
  change heat t (D1 g j) x = (Real.sqrt t)⁻¹ * ∫ z, z j * H z ∂stdGauss d
  rw [hstein, ← mul_assoc, inv_mul_cancel₀ hst.ne', one_mul]
  rfl

/-- The finite measure `e^{-λ t} t^{-1/2} |zⱼ| dt ⊗ N(0, I)`. -/
noncomputable def gradMeasure (d : ℕ) (lam : ℝ) (j : Fin d) : Measure (ℝ × Vec d) :=
  ((volume.restrict (Ioi (0 : ℝ))).prod (stdGauss d)).withDensity fun q =>
    ENNReal.ofReal (Real.exp (-lam * q.1) * (Real.sqrt q.1)⁻¹ * |q.2 j|)

theorem measurable_gradDensity (lam : ℝ) (j : Fin d) :
    Measurable fun q : ℝ × Vec d =>
      ENNReal.ofReal (Real.exp (-lam * q.1) * (Real.sqrt q.1)⁻¹ * |q.2 j|) := by
  refine ENNReal.measurable_ofReal.comp ?_
  refine ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable.mul
    ((Real.continuous_sqrt.comp continuous_fst).measurable.inv)).mul ?_
  exact (continuous_abs.comp ((continuous_apply j).comp continuous_snd)).measurable

/-- The pointwise bound of the gradient of the resolvent by an average of translates. -/
theorem enorm_D1_gaussRes_le {lam : ℝ} (hlam : 0 < lam) {g : Vec d → ℝ} (hg : AllDerivBounded g)
    (j : Fin d) (x : Vec d) :
    ‖D1 (gaussRes lam g) j x‖ₑ ≤
      ∫⁻ q, ‖g (x + Real.sqrt q.1 • q.2)‖ₑ ∂gradMeasure d lam j := by
  have := isFiniteMeasure_resMeasure (d := d) hlam
  obtain ⟨m, hm⟩ := hg.boundedC2
  have hD1c : Continuous (D1 g j) := hm.continuous_D1 j
  rw [show D1 (gaussRes lam g) j x = gaussRes lam (D1 g j) x from D1_tavg hg j x,
    gaussRes_eq_integral_heat hlam hD1c.measurable (hm.abs_D1_le j) x]
  let f : ℝ → Vec d → ℝ := fun t z =>
    Real.exp (-lam * t) * (Real.sqrt t)⁻¹ * (z j * g (x + Real.sqrt t • z))
  have hcongr : ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * heat t (D1 g j) x =
      ∫ t in Ioi (0 : ℝ), ∫ z, f t z ∂stdGauss d := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [f]
    rw [heat_D1 hm ht j x, integral_const_mul, mul_assoc]
  rw [hcongr]
  have hfm : Measurable (Function.uncurry f) := by
    refine ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable.mul
      ((Real.continuous_sqrt.comp continuous_fst).measurable.inv)).mul ?_
    refine ((continuous_apply j).comp continuous_snd).measurable.mul ?_
    exact (hg.1.continuous.comp (by fun_prop : Continuous fun q : ℝ × Vec d =>
      x + Real.sqrt q.1 • q.2)).measurable
  calc ‖∫ t in Ioi (0 : ℝ), ∫ z, f t z ∂stdGauss d‖ₑ
      ≤ ∫⁻ t in Ioi (0 : ℝ), ‖∫ z, f t z ∂stdGauss d‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z, ‖f t z‖ₑ ∂stdGauss d :=
        lintegral_mono fun t => enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ q, ‖f q.1 q.2‖ₑ ∂((volume.restrict (Ioi (0 : ℝ))).prod (stdGauss d)) :=
        (lintegral_prod _ hfm.enorm.aemeasurable).symm
    _ = ∫⁻ q, ENNReal.ofReal (Real.exp (-lam * q.1) * (Real.sqrt q.1)⁻¹ * |q.2 j|) *
          ‖g (x + Real.sqrt q.1 • q.2)‖ₑ ∂((volume.restrict (Ioi (0 : ℝ))).prod (stdGauss d)) := by
        refine lintegral_congr fun q => ?_
        have h1 : f q.1 q.2 = (Real.exp (-lam * q.1) * (Real.sqrt q.1)⁻¹ * q.2 j) *
            g (x + Real.sqrt q.1 • q.2) := by
          simp only [f]
          ring
        rw [h1, enorm_mul, Real.enorm_eq_ofReal_abs (Real.exp (-lam * q.1) * _ * _)]
        congr 2
        rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (inv_nonneg.mpr (Real.sqrt_nonneg _)))]
    _ = ∫⁻ q, ‖g (x + Real.sqrt q.1 • q.2)‖ₑ ∂gradMeasure d lam j := by
        have hgm : Measurable fun q : ℝ × Vec d => ‖g (x + Real.sqrt q.1 • q.2)‖ₑ :=
          (hg.1.continuous.comp (by fun_prop : Continuous fun q : ℝ × Vec d =>
            x + Real.sqrt q.1 • q.2)).measurable.enorm
        rw [gradMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_gradDensity lam j)
          hgm]
        rfl

/-- The mean absolute value of a standard Gaussian. -/
noncomputable def gaussAbsMean : ℝ := ∫ x, |x| ∂gaussianReal 0 1

theorem gaussAbsMean_nonneg : 0 ≤ gaussAbsMean := integral_nonneg fun x => abs_nonneg x

/-- The constant of the gradient bound, `λ^{-1/2} Γ(1/2) E|Z|`. -/
noncomputable def gradConst (lam : ℝ) : ℝ :=
  (1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) * gaussAbsMean

theorem gradConst_nonneg {lam : ℝ} (hlam : 0 < lam) : 0 ≤ gradConst lam := by
  unfold gradConst
  have : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have := gaussAbsMean_nonneg
  positivity

theorem gradMeasure_univ {lam : ℝ} (hlam : 0 < lam) (j : Fin d) :
    gradMeasure d lam j univ = ENNReal.ofReal (gradConst lam) := by
  rw [gradMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hsplit : ∀ q : ℝ × Vec d, ENNReal.ofReal (Real.exp (-lam * q.1) * (Real.sqrt q.1)⁻¹ * |q.2 j|)
      = ENNReal.ofReal (Real.exp (-lam * q.1) * (Real.sqrt q.1)⁻¹) * ENNReal.ofReal |q.2 j| :=
    fun q => ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  simp_rw [hsplit]
  rw [lintegral_prod_mul (f := fun t : ℝ => ENNReal.ofReal (Real.exp (-lam * t) * (Real.sqrt t)⁻¹))
    (g := fun z : Vec d => ENNReal.ofReal |z j|)
    (ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).measurable.mul Real.continuous_sqrt.measurable.inv)).aemeasurable
    (ENNReal.measurable_ofReal.comp (continuous_abs.comp (continuous_apply j)).measurable).aemeasurable]
  have hint : IntegrableOn (fun t : ℝ => t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(lam * t))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 / 2 : ℝ) - 1) (p := 1) (b := lam)
      (by norm_num) one_pos hlam
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp [neg_mul]
  have h1 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t) * (Real.sqrt t)⁻¹) =
      ENNReal.ofReal ((1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)) := by
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hlam,
      ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
          mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    congr 1
    have ht' : (0 : ℝ) ≤ t := le_of_lt ht
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg ht', ← Real.sqrt_eq_rpow,
      neg_mul, mul_comm]
  have h2 : ∫⁻ z, ENNReal.ofReal |z j| ∂stdGauss d = ENNReal.ofReal gaussAbsMean := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_coord_stdGauss j).abs
      (Eventually.of_forall fun z => abs_nonneg _)]
    congr 1
    have hmp : MeasurePreserving (fun z : Vec d => z j) (stdGauss d) (gaussianReal 0 1) := by
      unfold stdGauss
      exact measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j
    unfold gaussAbsMean
    rw [← hmp.map_eq]
    exact (integral_map (φ := fun z : Vec d => z j) (continuous_apply j).measurable.aemeasurable
      continuous_abs.aestronglyMeasurable).symm
  rw [h1, h2, ← ENNReal.ofReal_mul (by
    have : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity)]
  rfl

theorem isFiniteMeasure_gradMeasure {lam : ℝ} (hlam : 0 < lam) (j : Fin d) :
    IsFiniteMeasure (gradMeasure d lam j) :=
  ⟨by rw [gradMeasure_univ hlam j]; exact ENNReal.ofReal_lt_top⟩

/-- The `Lᵖ` bound for the gradient of the resolvent. -/
theorem memLp_D1_gaussRes {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp : 1 < p) (hptop : p ≠ ∞)
    {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) (j : Fin d) :
    MemLp (D1 (gaussRes lam g) j) p volume ∧
      (eLpNorm (D1 (gaussRes lam g) j) p volume).toReal ≤
        gradConst lam * (eLpNorm g p volume).toReal := by
  have := isFiniteMeasure_gradMeasure (d := d) hlam j
  have hgb := allDerivBounded_of_hasCompactSupport hg hgc
  obtain ⟨m, hm⟩ := boundedC2_gaussRes hlam hgb
  have hgLp : MemLp g p volume := hg.continuous.memLp_of_hasCompactSupport hgc
  have hb := eLpNorm_translate_le (ν := gradMeasure d lam j) hp hptop measurable_sqrt_smul
    hg.continuous.measurable (hm.continuous_D1 j).aestronglyMeasurable
    (enorm_D1_gaussRes_le hlam hgb j)
  rw [gradMeasure_univ hlam j] at hb
  have hfin : ENNReal.ofReal (gradConst lam) * eLpNorm g p volume ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgLp.eLpNorm_ne_top
  have hmem : MemLp (D1 (gaussRes lam g) j) p volume :=
    lt_of_le_of_lt hb (lt_top_iff_ne_top.mpr hfin)
  refine ⟨hmem, ?_⟩
  refine (ENNReal.toReal_mono hfin hb).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (gradConst_nonneg hlam)]

end EinsteinFull.StroockVaradhan
