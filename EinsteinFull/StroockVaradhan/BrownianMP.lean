import EinsteinFull.StroockVaradhan.BrownianMarkov
import EinsteinFull.StroockVaradhan.GaussResolventFacts
import EinsteinFull.StroockVaradhan.MarginalUniqueness

/-!
# Brownian motion solves the martingale problem for half the Laplacian

For a Brownian law `W` with identity covariance, a smooth compactly supported `f`, `s ≤ t` and a
past event `B` at time `s`,
`∫_B (f(γ t) - f(γ s) - ∫ₛᵗ ½ Δf(γ u) du) dW = 0`. By the Markov property both
`∫_B f(γ t)` and `∫_B ½ Δf(γ u)` are expressed through the heat semigroup at `γ s`, and the heat
equation `∂ᵣ heat r f = ½ heat r (Δ f)` closes the identity.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The generator with identity diffusion matrix and zero drift is half the Laplacian. -/
theorem svGenerator_one_zero (f : Vec d → ℝ) (y : Vec d) :
    External.Draft.svGenerator (fun _ => (1 : Mat d)) (fun _ => 0) f y = (1 / 2) * lap f y := by
  unfold External.Draft.svGenerator lap
  have h1 : ∀ i, ∑ j, (1 : Mat d) i j *
      fderiv ℝ (fun y => fderiv ℝ f y (unitVector j)) y (unitVector i) = D2 f i i y := by
    intro i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne (Ne.symm hj), zero_mul])
      (by simp), Matrix.one_apply_eq, one_mul]
    rfl
  simp only [h1, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]

theorem measurable_heat_uncurry {g : Vec d → ℝ} (hg : Measurable g) :
    Measurable fun p : ℝ × Vec d => heat p.1 g p.2 := by
  have h : Measurable fun q : (ℝ × Vec d) × Vec d => g (q.1.2 + Real.sqrt q.1.1 • q.2) :=
    hg.comp ((measurable_snd.comp measurable_fst).add
      ((Real.continuous_sqrt.measurable.comp (measurable_fst.comp measurable_fst)).smul
        measurable_snd))
  unfold heat
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem heat_const_mul (c : ℝ) (g : Vec d → ℝ) (r : ℝ) (x : Vec d) :
    heat r (fun y => c * g y) x = c * heat r g x := by
  unfold heat
  exact integral_const_mul c _

/-- The heat equation in integrated form. -/
theorem integral_heat_lap {f : Vec d → ℝ} {m : ℝ} (hf : BoundedC2 m f) (x : Vec d) {T : ℝ}
    (hT : 0 ≤ T) : ∫ r in (0 : ℝ)..T, (1 / 2) * heat r (lap f) x = heat T f x - f x := by
  have hc : Continuous fun r => heat r f x :=
    continuous_heat_time hf.1.continuous (fun y => hf.abs_le y) x
  have hcl : Continuous fun r => (1 / 2) * heat r (lap f) x :=
    continuous_const.mul (continuous_heat_time hf.continuous_lap (fun y => hf.abs_lap_le y) x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc.continuousOn
    (fun r hr => hasDerivAt_heat hf x hr.1) (hcl.intervalIntegrable 0 T), heat_zero]

/-- The martingale identity for Brownian motion and half the Laplacian. -/
theorem setIntegral_compensatedTest_brownian {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) {s t : ℝ≥0} (hst : s ≤ t) {B : Set (Path d)}
    (hB : MeasurableSet[pathFiltration d s] B) :
    ∫ γ in B, (compensatedTest (External.Draft.svGenerator (fun _ => (1 : Mat d)) (fun _ => 0))
        f t γ -
      compensatedTest (External.Draft.svGenerator (fun _ => (1 : Mat d)) (fun _ => 0)) f s γ)
        ∂W = 0 := by
  have := hW.1
  obtain ⟨m, hm⟩ := (allDerivBounded_of_hasCompactSupport hf hc).boundedC2
  have hm0 := hm.nonneg
  set L := External.Draft.svGenerator (fun _ => (1 : Mat d)) (fun _ => 0) with hLdef
  have hL : ∀ y, L f y = (1 / 2) * lap f y := svGenerator_one_zero f
  have hBm : MeasurableSet B := (pathFiltration d).le s _ hB
  have hlapc := hm.continuous_lap
  have hlapb : ∀ y, |lap f y| ≤ d * m := hm.abs_lap_le
  have hfb : ∀ y, |f y| ≤ m := hm.abs_le
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hcont_path : ∀ γ : Path d, Continuous fun u : ℝ => (1 / 2) * lap f (γ u.toNNReal) :=
    fun γ => continuous_const.mul (hlapc.comp (γ.continuous.comp continuous_real_toNNReal))
  have hdiff : ∀ γ : Path d, compensatedTest L f t γ - compensatedTest L f s γ =
      f (γ t) - f (γ s) - ∫ u in Ioc (s : ℝ) t, (1 / 2) * lap f (γ u.toNNReal) := by
    intro γ
    unfold compensatedTest
    simp only [hL]
    rw [← intervalIntegral.integral_of_le hst',
      ← intervalIntegral.integral_interval_sub_left ((hcont_path γ).intervalIntegrable 0 t)
        ((hcont_path γ).intervalIntegrable 0 s)]
    ring
  simp_rw [hdiff]
  -- integrability
  have hfm : ∀ r : ℝ≥0, Measurable fun γ : Path d => f (γ r) := fun r =>
    hf.continuous.measurable.comp (measurable_pathPosition r)
  have hfi : ∀ r : ℝ≥0, IntegrableOn (fun γ : Path d => f (γ r)) B W := fun r =>
    ((integrable_const m).mono' (hfm r).aestronglyMeasurable
      (Filter.Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact hfb _)).integrableOn
  have hhm : Measurable fun γ : Path d => heat ((t : ℝ) - s) f (γ s) :=
    (measurable_heat hf.continuous.measurable _).comp (measurable_pathPosition s)
  have hhi : IntegrableOn (fun γ : Path d => heat ((t : ℝ) - s) f (γ s)) B W :=
    ((integrable_const m).mono' hhm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun γ => by
        rw [Real.norm_eq_abs]; exact abs_heat_le hfb _ _)).integrableOn
  set G : Path d × ℝ → ℝ := fun p => (1 / 2) * lap f (p.1 p.2.toNNReal) with hGdef
  have hGm : Measurable G := by
    refine measurable_const.mul (hlapc.measurable.comp ?_)
    exact (continuous_eval.comp (continuous_fst.prodMk
      (continuous_real_toNNReal.comp continuous_snd))).measurable
  have hGb : ∀ p, ‖G p‖ ≤ (1 / 2) * (d * m) := fun p => by
    rw [Real.norm_eq_abs, hGdef, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (hlapb _) (by norm_num)
  set H : Path d × ℝ → ℝ := fun p => (1 / 2) * heat (p.2 - s) (lap f) (p.1 s) with hHdef
  have hHm : Measurable H :=
    measurable_const.mul ((measurable_heat_uncurry hlapc.measurable).comp
      ((measurable_snd.sub_const _).prodMk ((measurable_pathPosition s).comp measurable_fst)))
  have hHb : ∀ p, ‖H p‖ ≤ (1 / 2) * (d * m) := fun p => by
    rw [Real.norm_eq_abs, hHdef, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (abs_heat_le hlapb _ _) (by norm_num)
  have hGi : Integrable G ((W.restrict B).prod (volume.restrict (Ioc (s : ℝ) t))) :=
    (integrable_const _).mono' hGm.aestronglyMeasurable (Filter.Eventually.of_forall hGb)
  have hHi : Integrable H ((W.restrict B).prod (volume.restrict (Ioc (s : ℝ) t))) :=
    (integrable_const _).mono' hHm.aestronglyMeasurable (Filter.Eventually.of_forall hHb)
  have hIi : IntegrableOn (fun γ : Path d => ∫ u in Ioc (s : ℝ) t,
      (1 / 2) * lap f (γ u.toNNReal)) B W := hGi.integral_prod_left
  -- the time integral through the heat semigroup
  have hswap : ∫ γ in B, (∫ u in Ioc (s : ℝ) t, (1 / 2) * lap f (γ u.toNNReal)) ∂W =
      ∫ γ in B, (heat ((t : ℝ) - s) f (γ s) - f (γ s)) ∂W := by
    have e1 := integral_integral_swap (f := fun γ u => G (γ, u)) hGi
    have e2 := integral_integral_swap (f := fun γ u => H (γ, u)) hHi
    simp only [hGdef, hHdef] at e1 e2
    rw [e1]
    have e3 : ∫ u in Ioc (s : ℝ) t, ∫ γ in B, (1 / 2) * lap f (γ u.toNNReal) ∂W =
        ∫ u in Ioc (s : ℝ) t, ∫ γ in B, (1 / 2) * heat (u - s) (lap f) (γ s) ∂W := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hu0 : (0 : ℝ) ≤ u := (NNReal.coe_nonneg s).trans hu.1.le
      have hsu : s ≤ u.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu0]
        exact hu.1.le
      have hmk := setIntegral_brownian_markov hW hsu hB (g := fun y => (1 / 2) * lap f y)
        (measurable_const.mul hlapc.measurable) (C := (1 / 2) * (d * m)) (fun y => by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact mul_le_mul_of_nonneg_left (hlapb _) (by norm_num))
      rw [hmk]
      refine setIntegral_congr_fun hBm fun γ _ => ?_
      rw [heat_const_mul, NNReal.coe_sub hsu, Real.coe_toNNReal u hu0]
    rw [e3, ← e2]
    refine setIntegral_congr_fun hBm fun γ _ => ?_
    have hT : (0 : ℝ) ≤ (t : ℝ) - s := by linarith
    rw [← intervalIntegral.integral_of_le hst',
      intervalIntegral.integral_comp_sub_right (fun r => (1 / 2) * heat r (lap f) (γ s)), sub_self,
      integral_heat_lap hm _ hT]
  have hmarkov : ∫ γ in B, f (γ t) ∂W = ∫ γ in B, heat ((t : ℝ) - s) f (γ s) ∂W := by
    rw [setIntegral_brownian_markov hW hst hB hf.continuous.measurable hfb, NNReal.coe_sub hst]
  have h12 : IntegrableOn (fun γ : Path d => f (γ t) - f (γ s)) B W := (hfi t).sub (hfi s)
  rw [integral_sub h12 hIi, integral_sub (hfi t) (hfi s), hswap,
    integral_sub hhi (hfi s), hmarkov]
  ring

end EinsteinFull.StroockVaradhan
