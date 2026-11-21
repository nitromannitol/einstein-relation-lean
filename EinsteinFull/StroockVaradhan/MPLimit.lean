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

/-- The difference of compensated tests is the martingale functional. -/
theorem compensatedTest_sub_eq_mpFunctional {L : (Vec d → ℝ) → Vec d → ℝ} {f : Vec d → ℝ}
    (hLf : Continuous (L f)) {s t : ℝ≥0} (η : Path d) :
    compensatedTest L f t η - compensatedTest L f s η = mpFunctional f (L f) s t η := by
  have hc : Continuous fun u : ℝ => L f (η u.toNNReal) :=
    hLf.comp (η.continuous.comp continuous_real_toNNReal)
  unfold compensatedTest mpFunctional
  rw [← intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 t)
    (hc.intervalIntegrable 0 s)]
  ring

/-- A weak cluster point of Euler laws with steps tending to zero and horizons tending to
infinity solves the martingale problem from the starting point. -/
theorem solvesMPLaw_of_mapClusterPt {σ : Vec d → Mat d} {β : Vec d → Vec d}
    {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W) (hσ : Measurable σ)
    (hβ : Measurable β) {Mσ Mβ : ℝ} (hσ0 : 0 ≤ Mσ) (hσb : ∀ y i j, |σ y i j| ≤ Mσ)
    (hβb : ∀ y i, |β y i| ≤ Mβ)
    (hσu : ∀ i j, UniformContinuous fun y => (σ y * (σ y).transpose) i j)
    (hβu : ∀ i, UniformContinuous fun y => β y i) (x : Vec d) {hs : ℕ → ℝ≥0}
    (hpos : ∀ n, 0 < hs n) (hlim : Tendsto (fun n => (hs n : ℝ)) atTop (𝓝 0)) {ks : ℕ → ℕ}
    (hcover : ∀ T : ℝ, ∀ᶠ n in atTop, T ≤ (((ks n : ℝ≥0) * hs n : ℝ≥0) : ℝ))
    {P : ProbabilityMeasure (Path d)}
    (hP : MapClusterPt P atTop (fun n => eulerLaw hW hσ hβ (hs n) (ks n) x)) :
    SolvesMPLaw (External.Draft.svGenerator (fun y => σ y * (σ y).transpose) β)
      (Measure.dirac x) (P : Measure (Path d)) := by
  have := hW.1
  have hPprob : IsProbabilityMeasure (P : Measure (Path d)) := inferInstance
  refine ⟨hPprob, ?_, fun f hf hc s t hst B hB => ?_⟩
  · -- the initial law
    have hm0 : Measurable (pathPosition (d := d) 0) := measurable_pathPosition 0
    have : IsProbabilityMeasure ((P : Measure (Path d)).map (pathPosition 0)) :=
      ⟨by rw [Measure.map_apply hm0 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    rw [integral_map hm0.aemeasurable φ.continuous.aestronglyMeasurable, integral_dirac]
    let g0 : C(Path d, Vec d) := ⟨fun η => η 0, continuous_eval_const (0 : ℝ≥0)⟩
    let Φ : Path d →ᵇ ℝ := φ.compContinuous g0 - BoundedContinuousFunction.const _ (φ x)
    have hΦ : ∀ η, Φ η = φ (η 0) - φ x := fun η => rfl
    have hzero : ∀ n, ∫ η, Φ η ∂((eulerLaw hW hσ hβ (hs n) (ks n) x : ProbabilityMeasure (Path d)) :
        Measure (Path d)) = 0 := by
      intro n
      show ∫ η, Φ η ∂(W.map (eulerPath (hs n) σ β (ks n) x)) = 0
      rw [integral_map (measurable_eulerPath hσ hβ (ks n) x).aemeasurable
        Φ.continuous.aestronglyMeasurable]
      simp_rw [hΦ, eulerPath_apply_zero, sub_self, integral_zero]
    have h := integral_eq_zero_of_mapClusterPt hP Φ (by simp_rw [hzero]; exact tendsto_const_nhds)
    have hi : Integrable (fun η : Path d => φ (η 0)) (P : Measure (Path d)) :=
      (φ.compContinuous g0).integrable _
    simp_rw [hΦ] at h
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_eq_zero] at h
    exact h
  · -- the martingale identity
    obtain ⟨m, hm⟩ := (allDerivBounded_of_hasCompactSupport hf hc).boundedC2
    have hgc := continuous_frozenGen_diag hσu hβu hm
    have hLf : Continuous (External.Draft.svGenerator (fun y => σ y * (σ y).transpose) β f) :=
      hgc
    have hgb : ∀ y, |frozenGen σ β y f y| ≤
        ((1 / 2) * (d * (d * (d * (Mσ * Mσ)))) + d * Mβ) * m :=
      fun y => abs_frozenGen_le hσb hβb hm y y
    simp_rw [compensatedTest_sub_eq_mpFunctional hLf]
    have hΨc : Continuous (mpFunctional f
        (External.Draft.svGenerator (fun y => σ y * (σ y).transpose) β f) s t) :=
      continuous_mpFunctional hf.continuous hLf s t
    have hΨi : Integrable (mpFunctional f
        (External.Draft.svGenerator (fun y => σ y * (σ y).transpose) β f) s t)
        (P : Measure (Path d)) :=
      (integrable_const _).mono' hΨc.aestronglyMeasurable (Eventually.of_forall fun η => by
        rw [Real.norm_eq_abs]
        exact abs_mpFunctional_le (fun y => hm.abs_le y) hgb hst η)
    refine setIntegral_eq_zero_of_continuous_weights hΨi (fun H hH => ?_) hB
    exact integral_mpFunctional_eq_zero_of_mapClusterPt hW hσ hβ hσ0 hσb hβb hσu hβu x hpos hlim
      hcover hP hf hc hst H hH

/-- Existence from a point for bounded measurable dispersions and drifts with uniformly
continuous diffusion matrix `σ σᵀ` and drift: a weak cluster point of Euler laws solves the
martingale problem. -/
theorem exists_solvesMPLaw_dirac {σ : Vec d → Mat d} {β : Vec d → Vec d} (hσ : Measurable σ)
    (hβ : Measurable β) {Mσ Mβ : ℝ} (hσ0 : 0 ≤ Mσ) (hσb : ∀ y i j, |σ y i j| ≤ Mσ)
    (hβb : ∀ y i, |β y i| ≤ Mβ)
    (hσu : ∀ i j, UniformContinuous fun y => (σ y * (σ y).transpose) i j)
    (hβu : ∀ i, UniformContinuous fun y => β y i) (x : Vec d) :
    ∃ P : Measure (Path d), SolvesMPLaw
      (External.Draft.svGenerator (fun y => σ y * (σ y).transpose) β) (Measure.dirac x) P := by
  have hW := External.DFGW.isBrownianLaw_independentBrownianPaths d
  set W := External.DFGW.independentBrownianPaths d
  have := hW.1
  set hs : ℕ → ℝ≥0 := fun n => (1 / ((n : ℝ) + 1)).toNNReal with hhs
  have hpos : ∀ n, 0 < hs n := fun n => by
    rw [hhs, Real.toNNReal_pos]
    positivity
  have hcoe : ∀ n, ((hs n : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := fun n =>
    Real.coe_toNNReal _ (by positivity)
  have hlim : Tendsto (fun n => (hs n : ℝ)) atTop (𝓝 0) := by
    simp_rw [hcoe]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  set ks : ℕ → ℕ := fun n => (n + 1) ^ 2 with hks
  have hprod : ∀ n, ((((ks n : ℝ≥0) * hs n : ℝ≥0)) : ℝ) = (n : ℝ) + 1 := fun n => by
    rw [NNReal.coe_mul, hcoe, NNReal.coe_natCast, hks]
    push_cast
    field_simp
  have hcover : ∀ T : ℝ, ∀ᶠ n in atTop, T ≤ (((ks n : ℝ≥0) * hs n : ℝ≥0) : ℝ) := by
    intro T
    filter_upwards [eventually_ge_atTop ⌈T⌉₊] with n hn
    rw [hprod]
    have h1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
    have h2 : (⌈T⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨P, hP⟩ := exists_mapClusterPt_eulerLaw hW hσ hβ hσ0 hσb hβb x hpos ks
  exact ⟨P, solvesMPLaw_of_mapClusterPt hW hσ hβ hσ0 hσb hβb hσu hβu x hpos hlim hcover hP⟩

end EinsteinFull.StroockVaradhan
