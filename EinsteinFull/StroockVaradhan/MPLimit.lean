import EinsteinFull.StroockVaradhan.FrozenError

/-!
# From continuous past weights to past events

If a bounded function `Ψ` on paths integrates to zero against every bounded continuous weight
measurable for the path filtration at time `s`, then it integrates to zero over every event of
that filtration. Indicators of closed cylinder events are limits of thickened indicators, which
are continuous weights; closed cylinder events form a π-system generating the filtration.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- Set integrals over closed cylinder events vanish. -/
theorem setIntegral_closedCylinder_eq_zero {P : Measure (Path d)} [IsFiniteMeasure P]
    {s : ℝ≥0} {Ψ : Path d → ℝ} (hΨ : Integrable Ψ P)
    (h : ∀ H : Path d →ᵇ ℝ, StronglyMeasurable[pathFiltration d s] H →
      ∫ η, H η * Ψ η ∂P = 0)
    {n : ℕ} {v : Fin n → ℝ≥0} (hv : ∀ k, v k ≤ s) {D : Set (Fin n → Vec d)} (hD : IsClosed D) :
    ∫ η in (fun η : Path d => fun k => η (v k)) ⁻¹' D, Ψ η ∂P = 0 := by
  set Y : Path d → (Fin n → Vec d) := fun η k => η (v k) with hYdef
  have hYc : Continuous Y := continuous_pi fun k => continuous_eval_const (v k)
  have hYm : Measurable[pathFiltration d s] Y := by
    let : MeasurableSpace (Path d) := pathFiltration d s
    exact measurable_pi_iff.mpr fun k => measurable_pathPosition_pathFiltration (hv k)
  set δs : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hδs
  have hδpos : ∀ j, 0 < δs j := fun j => by positivity
  have hδlim : Tendsto δs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbd : ∀ j y, (thickenedIndicator (hδpos j) D y : ℝ) ∈ Icc (0 : ℝ) 1 := fun j y =>
    ⟨NNReal.coe_nonneg _, by exact_mod_cast thickenedIndicator_le_one (hδpos j) D y⟩
  let Hj : ℕ → Path d →ᵇ ℝ := fun j => BoundedContinuousFunction.mkOfBound
    ⟨fun η => (thickenedIndicator (hδpos j) D (Y η) : ℝ),
      NNReal.continuous_coe.comp ((thickenedIndicator (hδpos j) D).continuous.comp hYc)⟩ 1
    (fun a b => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have ha := hbd j (Y a)
      have hb := hbd j (Y b)
      rw [abs_le]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2])
  have hHj : ∀ j η, Hj j η = (thickenedIndicator (hδpos j) D (Y η) : ℝ) := fun j η => rfl
  have hHs : ∀ j, StronglyMeasurable[pathFiltration d s] (Hj j) := by
    intro j
    have hc : Continuous fun y : Fin n → Vec d => (thickenedIndicator (hδpos j) D y : ℝ) :=
      NNReal.continuous_coe.comp (thickenedIndicator (hδpos j) D).continuous
    have hm : Measurable[pathFiltration d s] fun η => (thickenedIndicator (hδpos j) D (Y η) : ℝ) :=
      hc.measurable.comp hYm
    exact hm.stronglyMeasurable
  have hlim : ∀ η, Tendsto (fun j => Hj j η * Ψ η) atTop
      (𝓝 (D.indicator (fun _ => (1 : ℝ)) (Y η) * Ψ η)) := by
    intro η
    have h1 := tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure hδpos hδlim D) (Y η)
    rw [hD.closure_eq] at h1
    have h2 := (NNReal.continuous_coe.tendsto _).comp h1
    have h3 := h2.mul_const (Ψ η)
    have e : ((D.indicator (fun _ => (1 : ℝ≥0)) (Y η) : ℝ≥0) : ℝ) =
        D.indicator (fun _ => (1 : ℝ)) (Y η) := by
      by_cases hy : Y η ∈ D <;> simp [hy]
    rw [e] at h3
    exact h3
  have hdom := tendsto_integral_of_dominated_convergence (μ := P) (fun η => |Ψ η|)
    (F := fun j η => Hj j η * Ψ η) (f := fun η => D.indicator (fun _ => (1 : ℝ)) (Y η) * Ψ η)
    (fun j => ((Hj j).continuous.measurable.aestronglyMeasurable.mul hΨ.aestronglyMeasurable))
    hΨ.abs (fun j => Eventually.of_forall fun η => by
      rw [Real.norm_eq_abs, abs_mul]
      have := hbd j (Y η)
      rw [hHj, abs_of_nonneg this.1]
      exact mul_le_of_le_one_left (abs_nonneg _) this.2)
    (Eventually.of_forall hlim)
  have hzero : ∀ j, ∫ η, Hj j η * Ψ η ∂P = 0 := fun j => h (Hj j) (hHs j)
  simp_rw [hzero] at hdom
  have hval := tendsto_nhds_unique hdom tendsto_const_nhds
  rw [← integral_indicator ((hYc.measurable) hD.measurableSet)]
  rw [← hval]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  by_cases hy : Y η ∈ D
  · simp [hy]
  · simp [hy]

/-- Closed cylinder events at times in `[0, s]`. -/
def pastClosedCylinders (d : ℕ) (s : ℝ≥0) : Set (Set (Path d)) :=
  {B | ∃ (n : ℕ) (v : Fin n → ℝ≥0) (D : Set (Fin n → Vec d)), (∀ k, v k ≤ s) ∧
    IsClosed D ∧ B = (fun η : Path d => fun k => η (v k)) ⁻¹' D}

theorem isPiSystem_pastClosedCylinders (s : ℝ≥0) : IsPiSystem (pastClosedCylinders d s) := by
  rintro _ ⟨n₁, v₁, D₁, hv₁, hD₁, rfl⟩ _ ⟨n₂, v₂, D₂, hv₂, hD₂, rfl⟩ _
  refine ⟨n₁ + n₂, Fin.append v₁ v₂, {y | (fun k => y (Fin.castAdd n₂ k)) ∈ D₁ ∧
    (fun k => y (Fin.natAdd n₁ k)) ∈ D₂}, ?_, ?_, ?_⟩
  · intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [Fin.append_left]
      exact hv₁ i
    · rw [Fin.append_right]
      exact hv₂ j
  · exact (hD₁.preimage (continuous_pi fun k => continuous_apply (Fin.castAdd n₂ k))).inter
      (hD₂.preimage (continuous_pi fun k => continuous_apply (Fin.natAdd n₁ k)))
  · ext γ
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Fin.append_left, Fin.append_right]

theorem pathFiltration_eq_generateFrom_closed (s : ℝ≥0) :
    pathFiltration d s = MeasurableSpace.generateFrom (pastClosedCylinders d s) := by
  apply le_antisymm
  · change (⨆ j ≤ s, MeasurableSpace.comap (pathPosition j) _) ≤ _
    refine iSup₂_le fun j hj => ?_
    rw [BorelSpace.measurable_eq (α := Vec d), borel_eq_generateFrom_isClosed,
      MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨C, hC, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨1, fun _ => j, {y | y 0 ∈ C}, fun _ => hj, (show IsClosed C from hC).preimage
        (continuous_apply (0 : Fin 1) : Continuous fun y : Fin 1 → Vec d => y 0), ?_⟩
    ext γ
    rfl
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, v, D, hv, hD, rfl⟩
    have hm : Measurable[pathFiltration d s] fun γ : Path d => fun k => γ (v k) := by
      let : MeasurableSpace (Path d) := pathFiltration d s
      exact measurable_pi_iff.mpr fun k => measurable_pathPosition_pathFiltration (hv k)
    exact hm hD.measurableSet

/-- A function integrating to zero against bounded continuous past weights integrates to zero
over past events. -/
theorem setIntegral_eq_zero_of_continuous_weights {P : Measure (Path d)} [IsFiniteMeasure P]
    {s : ℝ≥0} {Ψ : Path d → ℝ} (hΨ : Integrable Ψ P)
    (h : ∀ H : Path d →ᵇ ℝ, StronglyMeasurable[pathFiltration d s] H →
      ∫ η, H η * Ψ η ∂P = 0)
    {B : Set (Path d)} (hB : MeasurableSet[pathFiltration d s] B) :
    ∫ η in B, Ψ η ∂P = 0 := by
  have : IsFiniteMeasure (P.withDensity fun η => ENNReal.ofReal (Ψ η)) :=
    isFiniteMeasure_withDensity_ofReal hΨ.2
  have : IsFiniteMeasure (P.withDensity fun η => ENNReal.ofReal (-Ψ η)) :=
    isFiniteMeasure_withDensity_ofReal hΨ.neg.2
  have key : ∀ E : Set (Path d), MeasurableSet E →
      ∫ η in E, Ψ η ∂P = ((P.withDensity fun η => ENNReal.ofReal (Ψ η)) E).toReal -
        ((P.withDensity fun η => ENNReal.ofReal (-Ψ η)) E).toReal := by
    intro E hE
    rw [withDensity_apply _ hE, withDensity_apply _ hE]
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hΨ.integrableOn
  have hcyl : ∀ E ∈ pastClosedCylinders d s,
      (P.withDensity fun η => ENNReal.ofReal (Ψ η)) E =
        (P.withDensity fun η => ENNReal.ofReal (-Ψ η)) E := by
    rintro _ ⟨n, v, D, hv, hD, rfl⟩
    have hE : MeasurableSet ((fun η : Path d => fun k => η (v k)) ⁻¹' D) :=
      (continuous_pi fun k => continuous_eval_const (v k)).measurable hD.measurableSet
    have h0 := setIntegral_closedCylinder_eq_zero hΨ h hv hD
    rw [key _ hE, sub_eq_zero] at h0
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h0
  have huniv : univ ∈ pastClosedCylinders d s :=
    ⟨0, Fin.elim0, univ, fun k => k.elim0, isClosed_univ, by simp⟩
  have hBm : MeasurableSet B := (pathFiltration d).le s _ hB
  have heq := ext_on_measurableSpace_of_generate_finite _ (pastClosedCylinders d s) hcyl
    ((pathFiltration d).le s) (pathFiltration_eq_generateFrom_closed s)
    (isPiSystem_pastClosedCylinders s) (hcyl univ huniv) hB
  rw [key B hBm, heq, sub_self]

end EinsteinFull.StroockVaradhan
