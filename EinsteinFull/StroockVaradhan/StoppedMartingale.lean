import EinsteinFull.StroockVaradhan.NearConstant
import EinsteinFull.Calculus.S4OptionalStoppingSupport
import EinsteinFull.Calculus.S4PathClockSupport
import MarkovProcess.Path.RandomShiftMeasurability
import MarkovProcess.Path.StoppedValueMeasurability

/-!
# Compensated tests at bounded stopping times

For a solution of the martingale problem with an operator bounded and measurable on tests, the
compensated test process is a martingale which is continuous in time and bounded on bounded time
intervals. By continuous-time optional stopping, its increment between bounded stopping times
`T₁ ≤ T₂` integrates to zero over every event of the σ-algebra at `T₁`.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem abs_compensatedTest_le {L : (Vec d → ℝ) → Vec d → ℝ} {f : Vec d → ℝ} {Cf CL : ℝ}
    (hCf : ∀ y, |f y| ≤ Cf) (hCL : ∀ y, |L f y| ≤ CL) (t : ℝ≥0) (γ : Path d) :
    |compensatedTest L f t γ| ≤ Cf + Cf + CL * t := by
  unfold compensatedTest
  have h := abs_timeIntegral_le hCL γ (s := 0) (t := t) t.2
  rw [sub_zero] at h
  calc |f (γ t) - f (γ 0) - ∫ u in (0 : ℝ)..(t : ℝ), L f (γ u.toNNReal)|
      ≤ |f (γ t)| + |f (γ 0)| + |∫ u in (0 : ℝ)..(t : ℝ), L f (γ u.toNNReal)| := by
        exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ Cf + Cf + CL * t := add_le_add (add_le_add (hCf _) (hCf _)) h

theorem continuous_compensatedTest_time {L : (Vec d → ℝ) → Vec d → ℝ} {f : Vec d → ℝ}
    (hf : Continuous f) (hLf : Measurable (L f)) {CL : ℝ} (hCL : ∀ y, |L f y| ≤ CL)
    (γ : Path d) : Continuous fun t : ℝ≥0 => compensatedTest L f t γ := by
  unfold compensatedTest
  have hprim : Continuous fun b : ℝ => ∫ u in (0 : ℝ)..b, L f (γ u.toNNReal) :=
    intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_path hLf hCL γ a b) 0
  exact ((hf.comp γ.continuous).sub continuous_const).sub
    (hprim.comp NNReal.continuous_coe)

theorem measurable_compensatedTest {L : (Vec d → ℝ) → Vec d → ℝ} {f : Vec d → ℝ}
    (hf : Continuous f) (hLf : Measurable (L f)) (t : ℝ≥0) :
    Measurable (compensatedTest L f t) :=
  ((stronglyAdapted_compensatedTest_of_measurable L f hf hLf t).mono
    ((pathFiltration d).le t)).measurable

theorem measurable_compensatedTest_uncurry {L : (Vec d → ℝ) → Vec d → ℝ} {f : Vec d → ℝ}
    (hf : Continuous f) (hLf : Measurable (L f)) {CL : ℝ} (hCL : ∀ y, |L f y| ≤ CL) :
    Measurable (Function.uncurry fun (t : ℝ≥0) (γ : Path d) => compensatedTest L f t γ) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun γ => continuous_compensatedTest_time hf hLf hCL γ)
    (fun t => measurable_compensatedTest hf hLf t)

/-- The compensated test process of a solution is a martingale. -/
theorem martingale_compensatedTest {L : (Vec d → ℝ) → Vec d → ℝ} (hL : BoundedOnTests L)
    {μ : Measure (Vec d)} {P : Measure (Path d)} (hP : SolvesMPLaw L μ P) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    Martingale (compensatedTest L f) (pathFiltration d) P := by
  have := hP.1
  obtain ⟨hLm, CL, hCL⟩ := hL f hf hc
  obtain ⟨Cf, hCf⟩ := hf.continuous.bounded_above_of_compact_support hc
  have hCf' : ∀ y, |f y| ≤ Cf := fun y => by simpa only [Real.norm_eq_abs] using hCf y
  have had := stronglyAdapted_compensatedTest_of_measurable L f hf.continuous hLm
  have hint : ∀ t, Integrable (compensatedTest L f t) P := fun t =>
    Integrable.of_bound (measurable_compensatedTest hf.continuous hLm t).aestronglyMeasurable
      (Cf + Cf + CL * t) (Eventually.of_forall fun γ => by
        rw [Real.norm_eq_abs]; exact abs_compensatedTest_le hCf' hCL t γ)
  refine ⟨had, fun s t hst => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((pathFiltration d).le s) (hint t)
    (fun _ _ _ => (hint s).integrableOn) (fun B hB _ => ?_) (had s).aestronglyMeasurable
  have h0 := hP.2.2 f hf hc s t hst B hB
  rw [integral_sub (hint t).integrableOn (hint s).integrableOn, sub_eq_zero] at h0
  exact h0.symm

/-- The increment of a compensated test between bounded stopping times integrates to zero over
events at the first stopping time. -/
theorem setIntegral_compensatedTest_stoppingTime_sub {L : (Vec d → ℝ) → Vec d → ℝ}
    (hL : BoundedOnTests L) {μ : Measure (Vec d)} {P : Measure (Path d)}
    (hP : SolvesMPLaw L μ P) {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) {T₁ T₂ : Path d → ℝ≥0}
    (hT₁ : IsStoppingTime (pathFiltration d) fun ω => (T₁ ω : WithTop ℝ≥0))
    (hT₂ : IsStoppingTime (pathFiltration d) fun ω => (T₂ ω : WithTop ℝ≥0))
    (h12 : ∀ ω, T₁ ω ≤ T₂ ω) {K : ℝ≥0} (hK : ∀ ω, T₂ ω ≤ K) {B : Set (Path d)}
    (hB : MeasurableSet[hT₁.measurableSpace] B) :
    ∫ ω in B, (compensatedTest L f (T₂ ω) ω - compensatedTest L f (T₁ ω) ω) ∂P = 0 := by
  have := hP.1
  obtain ⟨hLm, CL, hCL⟩ := hL f hf hc
  obtain ⟨Cf, hCf⟩ := hf.continuous.bounded_above_of_compact_support hc
  have hCf' : ∀ y, |f y| ≤ Cf := fun y => by simpa only [Real.norm_eq_abs] using hCf y
  have hM := martingale_compensatedTest hL hP hf hc
  have hjoint := measurable_compensatedTest_uncurry hf.continuous hLm hCL
  have hTm : ∀ {T : Path d → ℝ≥0},
      IsStoppingTime (pathFiltration d) (fun ω => (T ω : WithTop ℝ≥0)) → Measurable T := by
    intro T hT
    rw [pathFiltration_eq_canonical] at hT
    exact MarkovProcess.ContinuousPath.measurable_of_isStoppingTime T hT
  have hCL0 : 0 ≤ CL := (abs_nonneg _).trans (hCL 0)
  have hintT : ∀ {T : Path d → ℝ≥0}, Measurable T → (∀ ω, T ω ≤ K) →
      Integrable (fun ω => compensatedTest L f (T ω) ω) P := by
    intro T hT hTK
    refine Integrable.of_bound (hjoint.comp (hT.prodMk measurable_id)).aestronglyMeasurable
      (Cf + Cf + CL * K) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_compensatedTest_le hCf' hCL (T ω) ω).trans ?_
    have : (T ω : ℝ) ≤ K := by exact_mod_cast hTK ω
    nlinarith
  have h1 := hintT (hTm hT₁) fun ω => (h12 ω).trans (hK ω)
  have h2 := hintT (hTm hT₂) hK
  have heq := setIntegral_stoppedValue_eq hM
    (fun v => ⟨Cf + Cf + CL * v, fun t ht γ => by
      rw [Real.norm_eq_abs]
      refine (abs_compensatedTest_le hCf' hCL t γ).trans ?_
      have : (t : ℝ) ≤ v := by exact_mod_cast ht
      nlinarith⟩)
    (fun γ v => (continuous_compensatedTest_time hf.continuous hLm hCL γ).continuousWithinAt)
    hT₁ hT₂ h12 (fun ω => (h12 ω).trans (hK ω)) hK h1 h2 hB
  rw [integral_sub h2.integrableOn h1.integrableOn, heq, sub_self]

end EinsteinFull.StroockVaradhan
