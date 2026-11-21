import EinsteinFull.StroockVaradhan.BrownianMP
import EinsteinFull.StroockVaradhan.GaussAffine
import EinsteinFull.StroockVaradhan.ConstantExistence

/-!
# Existence for constant coefficients with drift

For a Brownian law `W` with identity covariance, a matrix `S` and a vector `c`, the law of
`X_t = x + S γ_t + t c` with `x` distributed by `μ` and `γ` by `W` solves the martingale problem
for the constant coefficients `(S Sᵀ, c)` with initial law `μ`. By the Markov property,
`∫_B f(X_u) dW = ∫_B gaff S c (u - s) f (X_s) dW` for past events `B`, and the time derivative of
`gaff` closes the martingale identity. With `S` the symmetric square root of a symmetric positive
definite `A₀` this gives existence for `(A₀, c)`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The affine image `t ↦ x + S γ_t + t c` of a path. -/
noncomputable def affPath (S : Mat d) (c : Vec d) (x : Vec d) (γ : Path d) : Path d :=
  ⟨fun t => x + S.mulVec (γ t) + (t : ℝ) • c,
    (continuous_const.add ((matCLM S).continuous.comp γ.continuous)).add
      (NNReal.continuous_coe.smul continuous_const)⟩

@[simp] theorem affPath_apply (S : Mat d) (c : Vec d) (x : Vec d) (γ : Path d) (t : ℝ≥0) :
    affPath S c x γ t = x + S.mulVec (γ t) + (t : ℝ) • c := rfl

theorem continuous_affPath_uncurry (S : Mat d) (c : Vec d) :
    Continuous fun p : Vec d × Path d => affPath S c p.1 p.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact ((continuous_fst.comp continuous_fst).add ((matCLM S).continuous.comp
    (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).add
    ((NNReal.continuous_coe.comp continuous_snd).smul continuous_const)

theorem measurableSet_affPath_preimage (S : Mat d) (c : Vec d) (x : Vec d) (s : ℝ≥0)
    {B : Set (Path d)} (hB : MeasurableSet[pathFiltration d s] B) :
    MeasurableSet[pathFiltration d s] (affPath S c x ⁻¹' B) := by
  have hle : MeasurableSpace.comap (affPath S c x) (pathFiltration d s) ≤ pathFiltration d s := by
    change MeasurableSpace.comap _ (⨆ j ≤ s, MeasurableSpace.comap (pathPosition j) _) ≤
      ⨆ j ≤ s, MeasurableSpace.comap (pathPosition j) _
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup₂_le fun j hj => le_iSup₂_of_le j hj ?_
    have e : pathPosition j ∘ affPath (d := d) S c x =
        (fun y => x + S.mulVec y + (j : ℝ) • c) ∘ pathPosition j := rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((continuous_const.add (matCLM S).continuous).add continuous_const).measurable.comap_le
  exact hle _ ⟨B, hB, rfl⟩

theorem measurable_gaff_uncurry (S : Mat d) (c : Vec d) {g : Vec d → ℝ} (hg : Measurable g) :
    Measurable fun p : ℝ × Vec d => gaff S c p.1 g p.2 := by
  have h : Measurable fun q : (ℝ × Vec d) × Vec d =>
      g (q.1.2 + q.1.1 • c + Real.sqrt q.1.1 • S.mulVec q.2) :=
    hg.comp (((measurable_snd.comp measurable_fst).add
      ((measurable_fst.comp measurable_fst).smul measurable_const)).add
      ((Real.continuous_sqrt.measurable.comp (measurable_fst.comp measurable_fst)).smul
        ((matCLM S).continuous.measurable.comp measurable_snd)))
  unfold gaff
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- The Markov property along the affine image of Brownian motion. -/
theorem setIntegral_affine_markov {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    (S : Mat d) (c x : Vec d) {s u : ℝ≥0} (hsu : s ≤ u) {B : Set (Path d)}
    (hB : MeasurableSet[pathFiltration d s] B) {g : Vec d → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) :
    ∫ γ in B, g (x + S.mulVec (γ u) + (u : ℝ) • c) ∂W =
      ∫ γ in B, gaff S c ((u : ℝ) - s) g (x + S.mulVec (γ s) + (s : ℝ) • c) ∂W := by
  have hm : Measurable fun z : Vec d => g (x + S.mulVec z + (u : ℝ) • c) :=
    hg.comp ((continuous_const.add (matCLM S).continuous).add continuous_const).measurable
  rw [setIntegral_brownian_markov hW hsu hB hm (fun y => hC _)]
  refine setIntegral_congr_fun ((pathFiltration d).le s _ hB) fun γ _ => ?_
  unfold heat gaff
  rw [NNReal.coe_sub hsu]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  congr 1
  ext i
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The bound for the generator with constant coefficients. -/
theorem abs_svGenerator_const_le (S : Mat d) (c : Vec d) {g : Vec d → ℝ} {m : ℝ}
    (hg : BoundedC2 m g) (y : Vec d) :
    |External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c) g y| ≤
      (1 / 2) * ∑ i : Fin d, ∑ j : Fin d, |∑ l, S i l * S j l| * m + ∑ i, |c i| * m := by
  rw [svGenerator_const_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg.abs_D2_le i j y) (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg.abs_D1_le i y) (abs_nonneg _)

theorem continuous_svGenerator_const (S : Mat d) (c : Vec d) {g : Vec d → ℝ} {m : ℝ}
    (hg : BoundedC2 m g) :
    Continuous (External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c) g) := by
  have h : (External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c) g) =
      fun y => (1 / 2 : ℝ) * ∑ i, ∑ j, (∑ l, S i l * S j l) * D2 g i j y + ∑ i, c i * D1 g i y :=
    funext fun y => svGenerator_const_apply S c g y
  rw [h]
  exact (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (hg.continuous_D2' i j))).add
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hg.continuous_D1 i))

/-- The integrated form of the time derivative of `gaff`. -/
theorem integral_gaff_gen (S : Mat d) (c : Vec d) {f : Vec d → ℝ} {m : ℝ} (hf : BoundedC2 m f)
    (p : Vec d) {T : ℝ} (hT : 0 ≤ T) :
    ∫ r in (0 : ℝ)..T,
      gaff S c r (External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c) f) p =
      gaff S c T f p - f p := by
  have hc : Continuous fun r => gaff S c r f p :=
    continuous_gaff_time S c hf.1.continuous (fun y => hf.abs_le y) p
  have hcl : Continuous fun r =>
      gaff S c r (External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c) f) p :=
    continuous_gaff_time S c (continuous_svGenerator_const S c hf)
      (fun y => abs_svGenerator_const_le S c hf y) p
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc.continuousOn
    (fun r hr => hasDerivAt_gaff S c hf p hr.1) (hcl.intervalIntegrable 0 T), gaff_zero]

end EinsteinFull.StroockVaradhan
