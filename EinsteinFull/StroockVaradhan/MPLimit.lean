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

end EinsteinFull.StroockVaradhan
