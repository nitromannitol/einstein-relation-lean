import EinsteinFull.StroockVaradhan.LocalUniqueness

/-!
# Restarting a solution at a bounded stopping time

Let `P` solve the martingale problem and let `σ` be a bounded stopping time. Conditioning `P` on
an event of the σ-algebra at `σ` and restarting the path at `σ` gives a solution with the
conditioned law of the position at `σ` as initial law (Stroock–Varadhan, *Multidimensional
Diffusion Processes*, Theorem 6.1.3, in the form of conditioning on events). The martingale
identity of the restarted law is the optional stopping identity between the stopping times
`σ + s ≤ σ + t`, first on cylinder events of the restarted path and then on all its past events.
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open MarkovProcess.ContinuousPath
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem continuous_restartPath_uncurry :
    Continuous fun q : ℝ≥0 × Path d => restartPath q.1 q.2 :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_eval.comp
    ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_fst).add continuous_snd)))

theorem measurable_restartPath_random {σ : Path d → ℝ≥0} (hσ : Measurable σ) :
    Measurable fun ω => restartPath (σ ω) ω :=
  continuous_restartPath_uncurry.measurable.comp (hσ.prodMk measurable_id)

theorem measurable_of_isStoppingTime_path {σ : Path d → ℝ≥0}
    (hσ : IsStoppingTime (pathFiltration d) fun ω => (σ ω : WithTop ℝ≥0)) : Measurable σ := by
  rw [pathFiltration_eq_canonical] at hσ
  exact measurable_of_isStoppingTime σ hσ

/-- The position at a stopping time is measurable for the σ-algebra at that time. -/
theorem measurable_eval_isStoppingTime_path {σ : Path d → ℝ≥0}
    (hσ : IsStoppingTime (pathFiltration d) fun ω => (σ ω : WithTop ℝ≥0)) :
    Measurable[hσ.measurableSpace] fun ω => ω (σ ω) := by
  revert hσ
  rw [pathFiltration_eq_canonical]
  intro hσ
  exact measurable_eval_stoppingTime σ hσ

/-- A stopping time shifted by a deterministic time is a stopping time. -/
theorem isStoppingTime_add_const_path {σ : Path d → ℝ≥0}
    (hσ : IsStoppingTime (pathFiltration d) fun ω => (σ ω : WithTop ℝ≥0)) (u : ℝ≥0) :
    IsStoppingTime (pathFiltration d) fun ω => ((σ ω + u : ℝ≥0) : WithTop ℝ≥0) := by
  intro t
  by_cases hut : u ≤ t
  · have heq : {ω : Path d | ((σ ω + u : ℝ≥0) : WithTop ℝ≥0) ≤ t} =
        {ω | ((σ ω : ℝ≥0) : WithTop ℝ≥0) ≤ ((t - u : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_ofPred_eq, WithTop.coe_le_coe]
      exact (le_tsub_iff_right hut).symm
    rw [heq]
    exact (pathFiltration d).mono tsub_le_self _ (hσ (t - u))
  · have heq : {ω : Path d | ((σ ω + u : ℝ≥0) : WithTop ℝ≥0) ≤ t} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => ?_
      simp only [mem_ofPred_eq, WithTop.coe_le_coe] at hω
      exact hut (le_add_self.trans hω)
    rw [heq]
    exact @MeasurableSet.empty _ (pathFiltration d t)

/-- A function integrating to zero over the preimages of past closed cylinders integrates to
zero over the preimages of all past events. -/
theorem setIntegral_preimage_eq_zero_of_cylinders {P : Measure (Path d)} [IsFiniteMeasure P]
    {Ψ : Path d → ℝ} (hΨ : Integrable Ψ P) {θ : Path d → Path d} (hθ : Measurable θ)
    {u : ℝ≥0} (hcyl : ∀ C ∈ pastClosedCylinders d u, ∫ ω in θ ⁻¹' C, Ψ ω ∂P = 0)
    {C : Set (Path d)} (hC : MeasurableSet[pathFiltration d u] C) :
    ∫ ω in θ ⁻¹' C, Ψ ω ∂P = 0 := by
  set νp := (P.withDensity fun ω => ENNReal.ofReal (Ψ ω)).map θ with hνp
  set νn := (P.withDensity fun ω => ENNReal.ofReal (-Ψ ω)).map θ with hνn
  have : IsFiniteMeasure (P.withDensity fun ω => ENNReal.ofReal (Ψ ω)) :=
    isFiniteMeasure_withDensity_ofReal hΨ.2
  have : IsFiniteMeasure (P.withDensity fun ω => ENNReal.ofReal (-Ψ ω)) :=
    isFiniteMeasure_withDensity_ofReal hΨ.neg.2
  have : IsFiniteMeasure νp := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure νn := Measure.isFiniteMeasure_map _ _
  have key : ∀ E : Set (Path d), MeasurableSet E →
      ∫ ω in θ ⁻¹' E, Ψ ω ∂P = (νp E).toReal - (νn E).toReal := by
    intro E hE
    rw [hνp, hνn, Measure.map_apply hθ hE, Measure.map_apply hθ hE,
      withDensity_apply _ (hθ hE), withDensity_apply _ (hθ hE)]
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hΨ.integrableOn
  have hcylm : ∀ E ∈ pastClosedCylinders d u, νp E = νn E := by
    rintro _ ⟨n, v, D, hv, hD, rfl⟩
    have hE : MeasurableSet ((fun η : Path d => fun k => η (v k)) ⁻¹' D) :=
      (continuous_pi fun k => continuous_eval_const (v k)).measurable hD.measurableSet
    have h0 := hcyl _ ⟨n, v, D, hv, hD, rfl⟩
    rw [key _ hE, sub_eq_zero] at h0
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h0
  have huniv : univ ∈ pastClosedCylinders d u :=
    ⟨0, Fin.elim0, univ, fun k => k.elim0, isClosed_univ, by simp⟩
  have hCm : MeasurableSet C := (pathFiltration d).le u _ hC
  have heq := ext_on_measurableSpace_of_generate_finite _ (pastClosedCylinders d u) hcylm
    ((pathFiltration d).le u) (pathFiltration_eq_generateFrom_closed u)
    (isPiSystem_pastClosedCylinders u) (hcylm univ huniv) hC
  rw [key C hCm, heq, sub_self]

/-- The law of a solution conditioned on an event and restarted at a random time. -/
noncomputable def stopRestart (P : Measure (Path d)) (B : Set (Path d)) (σ : Path d → ℝ≥0) :
    Measure (Path d) :=
  (P B)⁻¹ • (P.restrict B).map fun ω => restartPath (σ ω) ω

/-- Conditioning on an event at a bounded stopping time and restarting there preserves the
martingale problem, with the conditioned law of the position at the stopping time as initial
law. -/
theorem solvesMPLaw_stopRestart {L : (Vec d → ℝ) → Vec d → ℝ} (hL : BoundedOnTests L)
    {μ : Measure (Vec d)} {P : Measure (Path d)} (hP : SolvesMPLaw L μ P)
    {σ : Path d → ℝ≥0} (hσ : IsStoppingTime (pathFiltration d) fun ω => (σ ω : WithTop ℝ≥0))
    {N : ℝ≥0} (hσN : ∀ ω, σ ω ≤ N) {B : Set (Path d)}
    (hB : MeasurableSet[hσ.measurableSpace] B) (hpos : P B ≠ 0) :
    SolvesMPLaw L ((P B)⁻¹ • (P.restrict B).map fun ω => ω (σ ω)) (stopRestart P B σ) := by
  have := hP.1
  have hσm := measurable_of_isStoppingTime_path hσ
  have hθ := measurable_restartPath_random hσm
  have hBm : MeasurableSet B := hσ.measurableSpace_le _ hB
  have htop : P B ≠ ∞ := measure_ne_top P B
  refine ⟨⟨?_⟩, ?_, fun f hf hc s t hst C hC => ?_⟩
  · rw [stopRestart, Measure.smul_apply, Measure.map_apply hθ MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hpos htop]
  · rw [stopRestart, Measure.map_smul, Measure.map_map (measurable_pathPosition 0) hθ]
    have hcomp : (pathPosition 0 ∘ fun ω => restartPath (σ ω) ω) = fun ω : Path d => ω (σ ω) := by
      funext ω
      change ω (σ ω + 0) = ω (σ ω)
      rw [add_zero]
    rw [hcomp]
    exact (measurable_pathPosition 0).aemeasurable
  · obtain ⟨hLm, CL, hCL⟩ := hL f hf hc
    obtain ⟨Cf, hCf⟩ := hf.continuous.bounded_above_of_compact_support hc
    have hCf' : ∀ y, |f y| ≤ Cf := fun y => by simpa only [Real.norm_eq_abs] using hCf y
    have hmeas := measurable_compensatedTest hf.continuous hLm
    have hjoint := measurable_compensatedTest_uncurry hf.continuous hLm hCL
    have hCm : MeasurableSet C := (pathFiltration d).le s _ hC
    rw [stopRestart, Measure.restrict_smul, integral_smul_measure,
      setIntegral_map (f := fun γ => compensatedTest L f t γ - compensatedTest L f s γ) hCm
        ((hmeas t).sub (hmeas s)).aestronglyMeasurable hθ.aemeasurable,
      Measure.restrict_restrict (hθ hCm)]
    simp_rw [compensatedTest_restartPath_sub hLm hCL]
    -- the increment between `σ + s` and `σ + t`
    set Ψ : Path d → ℝ := fun ω =>
      compensatedTest L f (σ ω + t) ω - compensatedTest L f (σ ω + s) ω with hΨ
    have hΨm : Measurable Ψ :=
      (hjoint.comp ((hσm.add measurable_const).prodMk measurable_id)).sub
        (hjoint.comp ((hσm.add measurable_const).prodMk measurable_id))
    have hΨb : ∀ ω, |Ψ ω| ≤ (Cf + Cf + CL * (N + t)) + (Cf + Cf + CL * (N + t)) := by
      intro ω
      have hCL0 : 0 ≤ CL := (abs_nonneg _).trans (hCL 0)
      have e1 : ((σ ω + t : ℝ≥0) : ℝ) ≤ N + t := by
        exact_mod_cast add_le_add (hσN ω) (le_refl t)
      have e2 : ((σ ω + s : ℝ≥0) : ℝ) ≤ N + t := by
        exact_mod_cast add_le_add (hσN ω) hst
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · exact (abs_compensatedTest_le hCf' hCL _ ω).trans (by nlinarith)
      · exact (abs_compensatedTest_le hCf' hCL _ ω).trans (by nlinarith)
    have hΨi : Integrable (B.indicator Ψ) P :=
      (Integrable.of_bound hΨm.aestronglyMeasurable _ (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hΨb ω)).indicator hBm
    have hσs := isStoppingTime_add_const_path hσ s
    have hσt := isStoppingTime_add_const_path hσ t
    have hzero : ∫ ω in (fun ω => restartPath (σ ω) ω) ⁻¹' C, B.indicator Ψ ω ∂P = 0 := by
      refine setIntegral_preimage_eq_zero_of_cylinders hΨi hθ (fun E hE => ?_) hC
      obtain ⟨n, v, D, hv, hD, rfl⟩ := hE
      have hEs : MeasurableSet[hσs.measurableSpace]
          ((fun ω => restartPath (σ ω) ω) ⁻¹' ((fun η : Path d => fun k => η (v k)) ⁻¹' D) ∩ B) := by
        have h2 : MeasurableSet[hσs.measurableSpace] B :=
          hσ.measurableSpace_mono hσs (fun ω => by
            simp only [WithTop.coe_le_coe]; exact le_self_add) _ hB
        have hcoord : ∀ k, Measurable[hσs.measurableSpace] fun ω : Path d => ω (σ ω + v k) := by
          intro k
          have hσk := isStoppingTime_add_const_path hσ (v k)
          exact (measurable_eval_isStoppingTime_path hσk).mono
            (hσk.measurableSpace_mono hσs fun ω => by
              simp only [WithTop.coe_le_coe]; exact add_le_add le_rfl (hv k)) le_rfl
        have hvec : MeasurableSpace.comap (fun ω : Path d => fun k => ω (σ ω + v k))
            (inferInstance : MeasurableSpace (Fin n → Vec d)) ≤ hσs.measurableSpace := by
          show MeasurableSpace.comap _
            (⨆ k, MeasurableSpace.comap (fun g : Fin n → Vec d => g k) inferInstance) ≤ _
          rw [MeasurableSpace.comap_iSup]
          refine iSup_le fun k => ?_
          rw [MeasurableSpace.comap_comp]
          exact (hcoord k).comap_le
        have h1 : MeasurableSet[hσs.measurableSpace] ((fun ω => restartPath (σ ω) ω) ⁻¹'
            ((fun η : Path d => fun k => η (v k)) ⁻¹' D)) :=
          hvec _ ⟨D, hD.measurableSet, rfl⟩
        exact @MeasurableSet.inter _ hσs.measurableSpace _ _ h1 h2
      rw [setIntegral_indicator hBm]
      exact setIntegral_compensatedTest_stoppingTime_sub hL hP hf hc hσs hσt
        (fun ω => add_le_add le_rfl hst) (fun ω => add_le_add (hσN ω) le_rfl) hEs
    rw [setIntegral_indicator hBm] at hzero
    rw [hzero, smul_zero]

end EinsteinFull.StroockVaradhan
