import EinsteinFull.StroockVaradhan.LinearTransport

/-!
# Gaussian averages with drift and covariance

`gaff S c r g p = E g(p + r c + √r S Z)` for a standard Gaussian vector `Z`. For `g` with bounded
derivatives up to order two, `r ↦ gaff S c r g p` has derivative `gaff S c r (L g) p` for `r > 0`,
where `L = ½ Σ (S Sᵀ)ᵢⱼ ∂ᵢ∂ⱼ + Σ cᵢ ∂ᵢ` is the generator with constant coefficients: the drift
contributes `c · ∇g` and Stein's identity in each coordinate turns the Gaussian term into the
second-order part.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The Gaussian average `E g(p + r c + √r S Z)`. -/
noncomputable def gaff (S : Mat d) (c : Vec d) (r : ℝ) (g : Vec d → ℝ) (p : Vec d) : ℝ :=
  ∫ z, g (p + r • c + Real.sqrt r • S.mulVec z) ∂stdGauss d

theorem gaff_zero (S : Mat d) (c : Vec d) (g : Vec d → ℝ) (p : Vec d) : gaff S c 0 g p = g p := by
  simp [gaff]

theorem abs_gaff_le (S : Mat d) (c : Vec d) {g : Vec d → ℝ} {C : ℝ} (hC : ∀ y, |g y| ≤ C)
    (r : ℝ) (p : Vec d) : |gaff S c r g p| ≤ C := by
  unfold gaff
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C)
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hC _)).trans ?_
  simp

theorem continuous_gaff_time (S : Mat d) (c : Vec d) {g : Vec d → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) (p : Vec d) : Continuous fun r : ℝ => gaff S c r g p := by
  unfold gaff
  have hS : Continuous fun z : Vec d => S.mulVec z := (matCLM S).continuous
  have hc (r : ℝ) : Continuous fun z : Vec d => p + r • c + Real.sqrt r • S.mulVec z :=
    continuous_const.add (Continuous.smul (f := fun _ => Real.sqrt r) continuous_const hS)
  refine continuous_of_dominated (bound := fun _ => C)
    (fun r => (hg.comp' (hc r)).aestronglyMeasurable)
    (fun r => Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hC _)
    (integrable_const C) (Eventually.of_forall fun z => ?_)
  exact hg.comp' ((continuous_const.add (continuous_id.smul continuous_const)).add
    (Real.continuous_sqrt.smul continuous_const))

/-- The generator with constant coefficients `(S Sᵀ, c)`. -/
theorem svGenerator_const_apply (S : Mat d) (c : Vec d) (g : Vec d → ℝ) (y : Vec d) :
    External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c) g y =
      (1 / 2 : ℝ) * ∑ i, ∑ j, (∑ l, S i l * S j l) * D2 g i j y + ∑ i, c i * D1 g i y := by
  unfold External.Draft.svGenerator
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rfl

/-- The time derivative of the Gaussian average with drift and covariance. -/
theorem hasDerivAt_gaff (S : Mat d) (c : Vec d) {g : Vec d → ℝ} {m : ℝ} (hg : BoundedC2 m g)
    (p : Vec d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => gaff S c r g p)
      (gaff S c t (External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c) g) p) t := by
  have hg1 : ContDiff ℝ 1 g := hg.1.of_le (by exact_mod_cast le_top)
  have hgd : Differentiable ℝ g := hg1.differentiable one_ne_zero
  have hm := hg.nonneg
  have hS : Continuous fun z : Vec d => S.mulVec z := (matCLM S).continuous
  set q : ℝ → Vec d → Vec d := fun r z => p + r • c + Real.sqrt r • S.mulVec z with hq
  have hqc (r : ℝ) : Continuous (q r) := continuous_const.add (Continuous.smul (f := fun _ => Real.sqrt r) continuous_const hS)
  -- the pointwise derivative
  let F' : ℝ → Vec d → ℝ := fun s z =>
    ∑ i, (c i + (1 / (2 * Real.sqrt s)) * S.mulVec z i) * D1 g i (q s z)
  have hpt (s : ℝ) (hs : 0 < s) (z : Vec d) :
      HasDerivAt (fun r => g (q r z)) (F' s z) s := by
    have h1 : HasDerivAt (fun r => p + r • c + Real.sqrt r • S.mulVec z)
        ((1 : ℝ) • c + (1 / (2 * Real.sqrt s)) • S.mulVec z) s :=
      (((hasDerivAt_id' s).smul_const c).const_add p).add
        ((Real.hasDerivAt_sqrt hs.ne').smul_const (S.mulVec z))
    have h2 := (hgd (q s z)).hasFDerivAt.comp_hasDerivAt s h1
    refine h2.congr_deriv ?_
    rw [fderiv_apply_eq_sum]
    simp only [one_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, F']
  -- domination on a neighbourhood
  set B : Vec d → ℝ := fun z => ∑ i, (|c i| + (1 / (2 * Real.sqrt (t / 2))) *
    ∑ l, |S i l| * |z l|) * m with hB
  have hBint : Integrable B (stdGauss d) := by
    refine integrable_finsetSum _ fun i _ => Integrable.mul_const ?_ _
    refine (integrable_const _).add (Integrable.const_mul ?_ _)
    exact integrable_finsetSum _ fun l _ => (integrable_coord_stdGauss l).abs.const_mul _
  have hball : Metric.ball t (t / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t (half_pos ht)
  have hpos (s : ℝ) (hs : s ∈ Metric.ball t (t / 2)) : t / 2 < s := by
    have := (Metric.mem_ball.mp hs)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have hmeasF (s : ℝ) : AEStronglyMeasurable (fun z : Vec d => g (q s z)) (stdGauss d) :=
    (hg.1.continuous.comp' (hqc s)).aestronglyMeasurable
  have hD1c (i : Fin d) : Continuous (D1 g i) :=
    (hg.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hmeasF' : AEStronglyMeasurable (F' t) (stdGauss d) := by
    refine (continuous_finsetSum _ fun i _ => (continuous_const.add (continuous_const.mul
      ((continuous_apply i).comp hS))).mul ((hD1c i).comp' (hqc t))).aestronglyMeasurable
  have hSz : ∀ (z : Vec d) (i : Fin d), |S.mulVec z i| ≤ ∑ l, |S i l| * |z l| := fun z i => by
    simp only [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun l _ => abs_mul _ _
  have hbound : ∀ᵐ z ∂stdGauss d, ∀ s ∈ Metric.ball t (t / 2), ‖F' s z‖ ≤ B z := by
    refine Eventually.of_forall fun z s hs => ?_
    have hs' := hpos s hs
    have hsq : Real.sqrt (t / 2) ≤ Real.sqrt s := Real.sqrt_le_sqrt hs'.le
    have hsq0 : 0 < Real.sqrt (t / 2) := Real.sqrt_pos.mpr (half_pos ht)
    have hsq0' : 0 < Real.sqrt s := Real.sqrt_pos.mpr (lt_trans (half_pos ht) hs')
    have hcoef : |1 / (2 * Real.sqrt s)| ≤ 1 / (2 * Real.sqrt (t / 2)) := by
      rw [abs_of_pos (one_div_pos.mpr (mul_pos two_pos hsq0'))]
      exact one_div_le_one_div_of_le (mul_pos two_pos hsq0) (by linarith)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_mul ?_ (hg.abs_D1_le i _) (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul hcoef (hSz z i) (abs_nonneg _) (by positivity)
  have hint0 : Integrable (fun z : Vec d => g (q t z)) (stdGauss d) :=
    Integrable.of_bound (hmeasF t) m (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hg.abs_le _)
  obtain ⟨-, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGauss d)
    (F := fun s z => g (q s z)) (F' := F') (x₀ := t) hball
    (Eventually.of_forall hmeasF) hint0 hmeasF' hbound hBint
    (Eventually.of_forall fun z s hs => hpt s (lt_trans (half_pos ht) (hpos s hs)) z)
  refine hderiv.congr_deriv ?_
  -- Stein's identity in each coordinate
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  let H : Fin d → Vec d → ℝ := fun i z => D1 g i (q t z)
  have hD1C1 (i : Fin d) : ContDiff ℝ 1 (D1 g i) :=
    (hg.1.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiff_const
  have hD1diff (i : Fin d) : Differentiable ℝ (D1 g i) := (hD1C1 i).differentiable one_ne_zero
  have hqd (z : Vec d) : HasFDerivAt (q t) (Real.sqrt t • matCLM S) z := by
    have h1 : HasFDerivAt (fun z : Vec d => Real.sqrt t • S.mulVec z) (Real.sqrt t • matCLM S) z :=
      ((matCLM S).hasFDerivAt.const_smul (Real.sqrt t))
    exact h1.const_add _
  have hHd (i : Fin d) (z : Vec d) : HasFDerivAt (H i)
      ((fderiv ℝ (D1 g i) (q t z)).comp (Real.sqrt t • matCLM S)) z :=
    (hD1diff i (q t z)).hasFDerivAt.comp z (hqd z)
  have hD1H (i l : Fin d) (z : Vec d) :
      D1 (H i) l z = Real.sqrt t * ∑ k, S k l * D2 g k i (q t z) := by
    show fderiv ℝ (H i) z (unitVector l) = _
    rw [(hHd i z).fderiv, ContinuousLinearMap.comp_apply, smul_apply,
      map_smul, fderiv_apply_eq_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [matCLM_apply, mulVec_unitVector]
    rfl
  have hHC1 (i : Fin d) : ContDiff ℝ 1 (H i) :=
    (hD1C1 i).comp (contDiff_const.add ((matCLM S).contDiff.const_smul (Real.sqrt t)))
  have hD2c (k i : Fin d) : Continuous fun z : Vec d => D2 g k i (q t z) :=
    (((hD1C1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const).comp' (hqc t)
  have hD2int (k i : Fin d) : Integrable (fun z : Vec d => D2 g k i (q t z)) (stdGauss d) :=
    Integrable.of_bound (hD2c k i).aestronglyMeasurable m
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hg.abs_D2_le k i _)
  have hD1int (i : Fin d) : Integrable (fun z : Vec d => D1 g i (q t z)) (stdGauss d) :=
    Integrable.of_bound ((hD1c i).comp' (hqc t)).aestronglyMeasurable m
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hg.abs_D1_le i _)
  have hzint (l i : Fin d) : Integrable (fun z : Vec d => z l * H i z) (stdGauss d) := by
    refine Integrable.mono' ((integrable_coord_stdGauss l).norm.mul_const m)
      (((continuous_apply l).mul ((hD1c i).comp' (hqc t))).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hg.abs_D1_le i _) (abs_nonneg _)
  have hstein (l i : Fin d) : ∫ z, z l * H i z ∂stdGauss d =
      Real.sqrt t * ∑ k, S k l * ∫ z, D2 g k i (q t z) ∂stdGauss d := by
    rw [integral_coord_mul_stdGauss l (hHC1 i) (C := m)
      (C' := Real.sqrt t * ∑ k, |S k l| * m) (fun z => hg.abs_D1_le i _) (fun z => by
        rw [hD1H, abs_mul, abs_of_pos hst]
        refine mul_le_mul_of_nonneg_left ?_ hst.le
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hg.abs_D2_le k i _) (abs_nonneg _))]
    simp_rw [hD1H]
    rw [integral_const_mul, integral_finsetSum _ fun k _ => (hD2int k i).const_mul _]
    simp_rw [integral_const_mul]
  -- the derivative integral
  have hF'eq : ∫ z, F' t z ∂stdGauss d = ∑ i, (c i * ∫ z, D1 g i (q t z) ∂stdGauss d +
      (1 / (2 * Real.sqrt t)) * ∑ l, S i l * ∫ z, z l * H i z ∂stdGauss d) := by
    have hexp : ∀ z, F' t z = ∑ i, (c i * D1 g i (q t z) +
        (1 / (2 * Real.sqrt t)) * ∑ l, S i l * (z l * H i z)) := fun z => by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, H, Finset.mul_sum]
      rw [add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    simp_rw [hexp]
    have hi1 : ∀ i, Integrable (fun z : Vec d => c i * D1 g i (q t z)) (stdGauss d) :=
      fun i => (hD1int i).const_mul _
    have hi2 : ∀ i, Integrable (fun z : Vec d => (1 / (2 * Real.sqrt t)) *
        ∑ l, S i l * (z l * H i z)) (stdGauss d) := fun i =>
      (integrable_finsetSum _ fun l _ => (hzint l i).const_mul _).const_mul _
    have hi12 : ∀ i, Integrable (fun z : Vec d => c i * D1 g i (q t z) + (1 / (2 * Real.sqrt t)) *
        ∑ l, S i l * (z l * H i z)) (stdGauss d) := fun i => (hi1 i).add (hi2 i)
    rw [integral_finsetSum _ fun i _ => hi12 i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add (hi1 i) (hi2 i), integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun l _ => (hzint l i).const_mul _]
    simp_rw [integral_const_mul]
  have hgen : gaff S c t (External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c) g) p =
      (1 / 2 : ℝ) * ∑ i, ∑ j, (∑ l, S i l * S j l) * ∫ z, D2 g i j (q t z) ∂stdGauss d +
        ∑ i, c i * ∫ z, D1 g i (q t z) ∂stdGauss d := by
    unfold gaff
    simp_rw [svGenerator_const_apply]
    rw [integral_add ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hD2int i j).const_mul _).const_mul _)
        (integrable_finsetSum _ fun i _ => (hD1int i).const_mul _),
      integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hD2int i j).const_mul _, integral_finsetSum _ fun i _ => (hD1int i).const_mul _]
    simp_rw [integral_finsetSum _ fun j _ => (hD2int _ j).const_mul _, integral_const_mul]
  rw [hF'eq, hgen]
  simp_rw [hstein]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  have hrw : ∀ i l k : Fin d, 1 / (2 * Real.sqrt t) * (S i l * (Real.sqrt t * (S k l *
      ∫ z, D2 g k i (q t z) ∂stdGauss d))) =
      1 / 2 * (S k l * S i l * ∫ z, D2 g k i (q t z) ∂stdGauss d) := by
    intro i l k
    field_simp
  simp_rw [hrw]
  simp only [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

end EinsteinFull.StroockVaradhan
