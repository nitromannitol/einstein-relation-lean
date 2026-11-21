import EinsteinFull.StroockVaradhan.HeatResolvent
import EinsteinFull.StroockVaradhan.TranslationAverage

/-!
# The resolvent of `½ Δ` as an average of translates

`resMeasure d λ` is the image of `e^{-λ t} dt ⊗ N(0, I)` on `(0, ∞) × Vec d` under
`(t, z) ↦ √t z`, a finite measure of mass `1 / λ`, and `gaussRes λ g x = ∫ g(x + w) dρ(w)`.
Then `gaussRes λ g x = ∫₀^∞ e^{-λ t} heat t g x dt`, `gaussRes λ g` is smooth with bounded
derivatives, its coordinate derivatives are the resolvents of the coordinate derivatives, and
`λ gaussRes λ g - ½ Δ gaussRes λ g = g` for smooth `g` with bounded derivatives.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The exponential time density `e^{-λ t}`. -/
noncomputable def expDensity (lam t : ℝ) : ℝ≥0 := (Real.exp (-lam * t)).toNNReal

/-- The measure `e^{-λ t} dt` on `(0, ∞)`. -/
noncomputable def expTime (lam : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun t => (expDensity lam t : ℝ≥0∞)

/-- The resolvent measure `∫₀^∞ e^{-λ t} N(0, t I) dt`. -/
noncomputable def resMeasure (d : ℕ) (lam : ℝ) : Measure (Vec d) :=
  ((expTime lam).prod (stdGauss d)).map fun p => Real.sqrt p.1 • p.2

/-- The resolvent of `½ Δ` at `λ`. -/
noncomputable def gaussRes (lam : ℝ) (g : Vec d → ℝ) : Vec d → ℝ := tavg (resMeasure d lam) g

theorem measurable_expDensity (lam : ℝ) : Measurable (expDensity lam) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.real_toNNReal

theorem isFiniteMeasure_expTime {lam : ℝ} (hlam : 0 < lam) : IsFiniteMeasure (expTime lam) := by
  refine ⟨?_⟩
  rw [expTime, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := (exp_neg_integrableOn_Ioi 0 hlam).hasFiniteIntegral
  refine lt_of_le_of_lt (le_of_eq ?_) h
  refine lintegral_congr fun t => ?_
  simp only [expDensity, Real.enorm_eq_ofReal (Real.exp_pos _).le]
  rfl

theorem isFiniteMeasure_resMeasure {lam : ℝ} (hlam : 0 < lam) :
    IsFiniteMeasure (resMeasure d lam) := by
  have := isFiniteMeasure_expTime hlam
  unfold resMeasure
  infer_instance

theorem measurable_sqrt_smul : Measurable fun p : ℝ × Vec d => Real.sqrt p.1 • p.2 :=
  (Real.continuous_sqrt.comp continuous_fst).smul continuous_snd |>.measurable

/-- Integrals against the resolvent measure. -/
theorem integral_resMeasure {lam : ℝ} (hlam : 0 < lam) {F : Vec d → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ y, |F y| ≤ C) :
    ∫ w, F w ∂resMeasure d lam =
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ∫ z, F (Real.sqrt t • z) ∂stdGauss d := by
  have := isFiniteMeasure_expTime hlam
  rw [resMeasure, integral_map measurable_sqrt_smul.aemeasurable hF.aestronglyMeasurable]
  have hint : Integrable (fun p : ℝ × Vec d => F (Real.sqrt p.1 • p.2))
      ((expTime lam).prod (stdGauss d)) :=
    Integrable.of_bound (hF.comp measurable_sqrt_smul).aestronglyMeasurable C
      (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hC _)
  rw [integral_prod _ hint, expTime, integral_withDensity_eq_integral_smul
    (measurable_expDensity lam)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [expDensity, NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, smul_eq_mul]

theorem gaussRes_eq_integral_heat {lam : ℝ} (hlam : 0 < lam) {g : Vec d → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ y, |g y| ≤ C) (x : Vec d) :
    gaussRes lam g x = ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * heat t g x :=
  integral_resMeasure hlam (F := fun w => g (x + w)) (hg.comp (measurable_const_add x))
    (fun _ => hC _)

theorem heat_sub_const_mul {g h : Vec d → ℝ} (hg : Measurable g) (hh : Measurable h) {C : ℝ}
    (hgC : ∀ y, |g y| ≤ C) (hhC : ∀ y, |h y| ≤ C) (a b t : ℝ) (x : Vec d) :
    heat t (fun y => a * g y - b * h y) x = a * heat t g x - b * heat t h x := by
  have hmeas (f : Vec d → ℝ) (hf : Measurable f) : Measurable fun z : Vec d => f (x + Real.sqrt t • z) :=
    hf.comp (by fun_prop : Continuous fun z : Vec d => x + Real.sqrt t • z).measurable
  have ig : Integrable (fun z : Vec d => g (x + Real.sqrt t • z)) (stdGauss d) :=
    Integrable.of_bound (hmeas g hg).aestronglyMeasurable C
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hgC _)
  have ih : Integrable (fun z : Vec d => h (x + Real.sqrt t • z)) (stdGauss d) :=
    Integrable.of_bound (hmeas h hh).aestronglyMeasurable C
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hhC _)
  unfold heat
  rw [integral_sub (ig.const_mul a) (ih.const_mul b), integral_const_mul, integral_const_mul]

/-- The resolvent identity `gaussRes λ (λ g - ½ Δ g) = g`. -/
theorem gaussRes_resolvent {lam : ℝ} (hlam : 0 < lam) {g : Vec d → ℝ} {m : ℝ}
    (hg : BoundedC2 m g) (x : Vec d) :
    gaussRes lam (fun y => lam * g y - (1 / 2 : ℝ) * lap g y) x = g x := by
  have hgm : Measurable g := hg.1.continuous.measurable
  have hlm : Measurable (lap g) := hg.continuous_lap.measurable
  have hC : ∀ y, |g y| ≤ max m (d * m) := fun y => (hg.abs_le y).trans (le_max_left _ _)
  have hC' : ∀ y, |lap g y| ≤ max m (d * m) := fun y => (hg.abs_lap_le y).trans (le_max_right _ _)
  have hbd : ∀ y, |lam * g y - (1 / 2 : ℝ) * lap g y| ≤ lam * max m (d * m) +
      (1 / 2 : ℝ) * max m (d * m) := fun y => by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hlam]
      exact mul_le_mul_of_nonneg_left (hC y) hlam.le
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (hC' y) (by norm_num)
  rw [gaussRes_eq_integral_heat hlam (g := fun y => lam * g y - (1 / 2 : ℝ) * lap g y)
    ((measurable_const.mul hgm).sub (measurable_const.mul hlm)) hbd x]
  simp_rw [heat_sub_const_mul hgm hlm hC hC']
  exact integral_exp_heat_sub_lap hg hlam x

end EinsteinFull.StroockVaradhan
