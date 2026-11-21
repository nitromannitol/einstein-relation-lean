import EinsteinFull.StroockVaradhan.GaussianStein
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The heat semigroup on `Vec d`

`heat t g x = E g(x + √t Z)` for a standard Gaussian vector `Z`. For a smooth `g` with bounded
first and second derivatives, `t ↦ heat t g x` is continuous on `[0, ∞)` with `heat 0 g x = g x`
and has derivative `½ heat t (Δ g) x` for `t > 0`: differentiating under the expectation gives
`E[∇g(x + √t Z) · Z] / (2√t)`, and Stein's identity in each coordinate turns it into
`½ E[Δ g(x + √t Z)]`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The heat semigroup `heat t g x = E g(x + √t Z)`. -/
noncomputable def heat (t : ℝ) (g : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ z, g (x + Real.sqrt t • z) ∂stdGauss d

/-- The coordinate Laplacian `Σᵢ ∂ᵢ∂ᵢ g`. -/
noncomputable def lap (g : Vec d → ℝ) (y : Vec d) : ℝ := ∑ i, D2 g i i y

theorem eq_sum_smul_unitVector (z : Vec d) : z = ∑ i, z i • unitVector i := by
  funext j
  simp [unitVector, Pi.single_apply, Finset.sum_apply]

theorem fderiv_apply_eq_sum {g : Vec d → ℝ} (y z : Vec d) :
    fderiv ℝ g y z = ∑ i, z i * D1 g i y := by
  conv_lhs => rw [eq_sum_smul_unitVector z]
  rw [map_sum]
  simp [D1, map_smul, smul_eq_mul]

theorem heat_zero (g : Vec d → ℝ) (x : Vec d) : heat 0 g x = g x := by
  simp [heat]

theorem abs_heat_le {g : Vec d → ℝ} {C : ℝ} (hC : ∀ y, |g y| ≤ C) (t : ℝ) (x : Vec d) :
    |heat t g x| ≤ C := by
  unfold heat
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C)
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hC _)).trans ?_
  simp

theorem continuous_heat_time {g : Vec d → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) (x : Vec d) : Continuous fun t : ℝ => heat t g x := by
  unfold heat
  have hc (t : ℝ) : Continuous fun z : Vec d => x + Real.sqrt t • z := by fun_prop
  refine continuous_of_dominated (bound := fun _ => C)
    (fun t => (hg.comp' (hc t)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hC _)
    (integrable_const C) (Eventually.of_forall fun z => ?_)
  exact hg.comp' (by fun_prop : Continuous fun t : ℝ => x + Real.sqrt t • z)

/-- The time derivative of the heat semigroup. -/
theorem hasDerivAt_heat {g : Vec d → ℝ} {m : ℝ} (hg : BoundedC2 m g) (x : Vec d) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun s => heat s g x) ((1 / 2 : ℝ) * heat t (lap g) x) t := by
  have hg1 : ContDiff ℝ 1 g := hg.1.of_le (by exact_mod_cast le_top)
  have hgd : Differentiable ℝ g := hg1.differentiable one_ne_zero
  have hm := hg.nonneg
  -- the pointwise derivative
  let F' : ℝ → Vec d → ℝ := fun s z =>
    (1 / (2 * Real.sqrt s)) * ∑ i, z i * D1 g i (x + Real.sqrt s • z)
  have hpt (s : ℝ) (hs : 0 < s) (z : Vec d) :
      HasDerivAt (fun r => g (x + Real.sqrt r • z)) (F' s z) s := by
    have h1 : HasDerivAt (fun r => x + Real.sqrt r • z) ((1 / (2 * Real.sqrt s)) • z) s :=
      ((Real.hasDerivAt_sqrt hs.ne').smul_const z).const_add x
    have h2 := (hgd (x + Real.sqrt s • z)).hasFDerivAt.comp_hasDerivAt s h1
    refine h2.congr_deriv ?_
    rw [map_smul, smul_eq_mul, fderiv_apply_eq_sum]
  -- domination on a neighbourhood
  set B : Vec d → ℝ := fun z => (1 / (2 * Real.sqrt (t / 2))) * ∑ i, |z i| * m with hB
  have hBint : Integrable B (stdGauss d) := by
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum _ fun i _ => ((integrable_coord_stdGauss i).abs.mul_const m)
  have hball : Metric.ball t (t / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t (half_pos ht)
  have hpos (s : ℝ) (hs : s ∈ Metric.ball t (t / 2)) : t / 2 < s := by
    have := (Metric.mem_ball.mp hs)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have hc (s : ℝ) : Continuous fun z : Vec d => x + Real.sqrt s • z := by fun_prop
  have hmeasF (s : ℝ) : AEStronglyMeasurable (fun z : Vec d => g (x + Real.sqrt s • z))
      (stdGauss d) :=
    (hg.1.continuous.comp' (hc s)).aestronglyMeasurable
  have hD1c (i : Fin d) : Continuous (D1 g i) :=
    (hg.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hmeasF' : AEStronglyMeasurable (F' t) (stdGauss d) := by
    refine (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul ((hD1c i).comp' (hc t)))).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂stdGauss d, ∀ s ∈ Metric.ball t (t / 2), ‖F' s z‖ ≤ B z := by
    refine Eventually.of_forall fun z s hs => ?_
    have hs' := hpos s hs
    have hsq : Real.sqrt (t / 2) ≤ Real.sqrt s := Real.sqrt_le_sqrt hs'.le
    have hsq0 : 0 < Real.sqrt (t / 2) := Real.sqrt_pos.mpr (half_pos ht)
    rw [Real.norm_eq_abs, abs_mul]
    have hsq0' : 0 < Real.sqrt s := Real.sqrt_pos.mpr (lt_trans (half_pos ht) hs')
    have hc : |1 / (2 * Real.sqrt s)| ≤ 1 / (2 * Real.sqrt (t / 2)) := by
      rw [abs_of_pos (one_div_pos.mpr (mul_pos two_pos hsq0'))]
      exact one_div_le_one_div_of_le (mul_pos two_pos hsq0) (by linarith)
    have hsum : |∑ i, z i * D1 g i (x + Real.sqrt s • z)| ≤ ∑ i, |z i| * m := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hg.abs_D1_le i _) (abs_nonneg _)
    exact mul_le_mul hc hsum (abs_nonneg _) (by positivity)
  have hint0 : Integrable (fun z : Vec d => g (x + Real.sqrt t • z)) (stdGauss d) :=
    Integrable.of_bound (hmeasF t) m (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hg.abs_le _)
  obtain ⟨-, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGauss d)
    (F := fun s z => g (x + Real.sqrt s • z)) (F' := F') (x₀ := t) hball
    (Eventually.of_forall hmeasF) hint0 hmeasF' hbound hBint
    (Eventually.of_forall fun z s hs => hpt s (lt_trans (half_pos ht) (hpos s hs)) z)
  refine hderiv.congr_deriv ?_
  -- Stein's identity in each coordinate
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  let H : Fin d → Vec d → ℝ := fun i z => D1 g i (x + Real.sqrt t • z)
  have hD1diff (i : Fin d) : Differentiable ℝ (D1 g i) :=
    ((hg.1.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
      contDiff_const).differentiable one_ne_zero
  have hHd (i : Fin d) (z : Vec d) : HasFDerivAt (H i)
      ((fderiv ℝ (D1 g i) (x + Real.sqrt t • z)).comp
        (Real.sqrt t • ContinuousLinearMap.id ℝ (Vec d))) z := by
    have h1 : HasFDerivAt (fun z : Vec d => x + Real.sqrt t • z)
        (Real.sqrt t • ContinuousLinearMap.id ℝ (Vec d)) z :=
      ((hasFDerivAt_id z).const_smul (Real.sqrt t)).const_add x
    exact (hD1diff i (x + Real.sqrt t • z)).hasFDerivAt.comp z h1
  have hD1H (i : Fin d) (z : Vec d) :
      D1 (H i) i z = Real.sqrt t * D2 g i i (x + Real.sqrt t • z) := by
    show fderiv ℝ (H i) z (unitVector i) = _
    rw [(hHd i z).fderiv]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    rfl
  have hHC1 (i : Fin d) : ContDiff ℝ 1 (H i) := by
    have : ContDiff ℝ 1 (D1 g i) := (hg.1.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
      contDiff_const
    exact this.comp (by fun_prop : ContDiff ℝ 1 fun z : Vec d => x + Real.sqrt t • z)
  have hstein (i : Fin d) : ∫ z, z i * H i z ∂stdGauss d =
      Real.sqrt t * ∫ z, D2 g i i (x + Real.sqrt t • z) ∂stdGauss d := by
    rw [integral_coord_mul_stdGauss i (hHC1 i) (C := m) (C' := Real.sqrt t * m)
      (fun z => hg.abs_D1_le i _) (fun z => by
        rw [hD1H, abs_mul, abs_of_pos hst]
        exact mul_le_mul_of_nonneg_left (hg.abs_D2_le i i _) hst.le)]
    simp_rw [hD1H]
    rw [integral_const_mul]
  have hint (i : Fin d) : Integrable (fun z : Vec d => z i * H i z) (stdGauss d) := by
    refine Integrable.mono' ((integrable_coord_stdGauss i).norm.mul_const m)
      (((continuous_apply i).mul ((hD1diff i).continuous.comp' (hc t))).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hg.abs_D1_le i _) (abs_nonneg _)
  have hD2c (i : Fin d) : Continuous fun z : Vec d => D2 g i i (x + Real.sqrt t • z) := by
    have h1 : ContDiff ℝ 1 (D1 g i) :=
      (hg.1.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiff_const
    have h2 : Continuous (D2 g i i) := (h1.continuous_fderiv one_ne_zero).clm_apply
      continuous_const
    exact h2.comp' (hc t)
  have hD2int (i : Fin d) : Integrable (fun z : Vec d => D2 g i i (x + Real.sqrt t • z))
      (stdGauss d) :=
    Integrable.of_bound (hD2c i).aestronglyMeasurable m
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hg.abs_D2_le i i _)
  have hF'eq : ∫ z, F' t z ∂stdGauss d =
      (1 / (2 * Real.sqrt t)) * ∑ i, ∫ z, z i * H i z ∂stdGauss d := by
    simp only [F']
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
  have hheat : heat t (lap g) x = ∑ i, ∫ z, D2 g i i (x + Real.sqrt t • z) ∂stdGauss d := by
    unfold heat lap
    rw [integral_finsetSum _ fun i _ => hD2int i]
  rw [hF'eq, hheat]
  simp_rw [hstein]
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  field_simp

end EinsteinFull.StroockVaradhan
