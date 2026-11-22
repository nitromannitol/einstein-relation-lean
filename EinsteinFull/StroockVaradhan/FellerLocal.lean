import EinsteinFull.StroockVaradhan.PathOps

/-!
# Continuity of unique solutions in the starting point

Suppose the martingale problem for a continuous diffusion matrix and a bounded measurable drift
has at most one solution for each initial law, every solution obeys a Krylov bound, and the
solutions from points obey uniform stopped fourth-moment bounds. Then the solution depends
continuously on its starting point: laws from convergent starting points are tight, and each
weak cluster point solves the problem from the limit point, hence is the solution from that
point. A continuous family of probability laws is a measurable family of measures, so the
solutions form a Markov kernel.
-/

open MeasureTheory Filter Set Topology Metric ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- A family of path laws with starting points in a compact set and uniform stopped
fourth-moment bounds is tight. -/
theorem isTightMeasureSet_of_stopped_bounds_compact {S : Set (Measure (Path d))}
    {K₀ : Set (Vec d)} (hK₀ : IsCompact K₀)
    (hstart : ∀ μ ∈ S, μ {η : Path d | η 0 ∉ K₀} = 0) (C : ℝ≥0 → ℝ)
    (hC0 : ∀ T, 0 ≤ C T)
    (hC : ∀ μ ∈ S, ∀ T a b : ℝ≥0, ∫⁻ η, edist (η (min a T)) (η (min b T)) ^ (4 : ℝ) ∂μ ≤
      ENNReal.ofReal (C T * dist a b ^ 2)) :
    IsTightMeasureSet S := by
  refine MarkovProcess.ContinuousPath.isTightMeasureSet_of_measure_compl_modulusSet_le
    (alpha := Vec d) (K0 := K₀) hK₀ hstart ?_
  intro T r hr eps heps
  obtain ⟨δ, hδ, hbound⟩ := MarkovProcess.ContinuousPath.exists_measure_compl_modulusSet_le
    (alpha := Vec d) (p := 4) (q := 2) (M := Real.toNNReal (C T))
    (gamma := 1 / 8) (by norm_num) (by norm_num) (by norm_num) T hr heps
  refine ⟨δ, hδ, fun μ hμ => ?_⟩
  have hS := (continuous_stopPath (d := d) T).measurable
  have hK : IsKolmogorovProcess (fun (t : ℝ≥0) (η : Path d) => η t) (μ.map (stopPath T)) 4 2
      (Real.toNNReal (C T)) := {
    measurablePair := fun s t =>
      ((continuous_eval_const s).prodMk (continuous_eval_const t)).borel_measurable
    kolmogorovCondition := fun s t => by
      have hc : Measurable fun η : Path d => edist (η s) (η t) ^ (4 : ℝ) :=
        ((continuous_eval_const s).edist (continuous_eval_const t)).measurable.pow_const _
      rw [lintegral_map hc hS]
      simp only [stopPath_apply]
      refine (hC μ hμ T s t).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (hC0 T), edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg
        (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rfl
    p_pos := by norm_num
    q_pos := by norm_num }
  have hb := hbound _ hK
  rw [Measure.map_apply hS
    (MarkovProcess.ContinuousPath.measurableSet_modulusSet T δ r).compl, Set.preimage_compl,
    stopPath_preimage_modulusSet] at hb
  exact hb

/-- The starting point of a solution from `x` is `x` almost surely. -/
theorem measure_start_ne_eq_zero {L : (Vec d → ℝ) → Vec d → ℝ} {x : Vec d}
    {P : Measure (Path d)} (hP : SolvesMPLaw L (Measure.dirac x) P) :
    P {η : Path d | η 0 ≠ x} = 0 := by
  have h1 := hP.2.1
  have hm0 : Measurable (pathPosition (d := d) 0) := measurable_pathPosition 0
  have h2 := congrArg (fun ν : Measure (Vec d) => ν ({x}ᶜ)) h1
  rw [Measure.map_apply hm0 (measurableSet_singleton x).compl,
    Measure.dirac_apply' _ (measurableSet_singleton x).compl] at h2
  have h3 : P (pathPosition 0 ⁻¹' ({x} : Set (Vec d))ᶜ) = 0 := by
    rw [h2]
    simp
  exact h3

/-- Unique solutions with uniform moment bounds depend continuously on the starting point. -/
theorem continuous_of_unique_solutions {A : Vec d → Mat d} (hA : Continuous A)
    {b : Vec d → Vec d} (hb : Measurable b) {Λ : ℝ} (hbb : ∀ y i, |b y i| ≤ Λ)
    {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {C : ℝ} (hC : 0 ≤ C)
    (hkry : ∀ {μ : Measure (Vec d)} {P : Measure (Path d)},
      SolvesMPLaw (External.Draft.svGenerator A b) μ P →
      ∀ {F : Vec d → ℝ}, Measurable F → (∃ B, ∀ y, |F y| ≤ B) → HasCompactSupport F →
        |occ P lam F| ≤ C * (eLpNorm F p volume).toReal)
    (huniq : ∀ {μ : Measure (Vec d)} {P Q : Measure (Path d)},
      SolvesMPLaw (External.Draft.svGenerator A b) μ P →
      SolvesMPLaw (External.Draft.svGenerator A b) μ Q → P = Q)
    {Cm : ℝ≥0 → ℝ} (hCm : ∀ T, 0 ≤ Cm T) (Q : Vec d → ProbabilityMeasure (Path d))
    (hQ : ∀ x, SolvesMPLaw (External.Draft.svGenerator A b) (Measure.dirac x)
      (Q x : Measure (Path d)))
    (hQm : ∀ x, ∀ T a c : ℝ≥0, ∫⁻ η, edist (η (min a T)) (η (min c T)) ^ (4 : ℝ)
      ∂(Q x : Measure (Path d)) ≤ ENNReal.ofReal (Cm T * dist a c ^ 2)) :
    Continuous Q := by
  rw [continuous_iff_seqContinuous]
  intro xs x hx
  set S : Set (Measure (Path d)) :=
    Set.range fun n => ((Q (xs n) : ProbabilityMeasure (Path d)) : Measure (Path d))
  have hK₀ : IsCompact (insert x (Set.range xs)) := hx.isCompact_insert_range
  have hT : IsTightMeasureSet {((μ : ProbabilityMeasure (Path d)) : Measure (Path d)) |
      μ ∈ Set.range fun n => Q (xs n)} := by
    refine isTightMeasureSet_of_stopped_bounds_compact hK₀ ?_ Cm hCm ?_
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      refine measure_mono_null (fun η hη => ?_) (measure_start_ne_eq_zero (hQ (xs n)))
      simp only [mem_ofPred_eq] at hη ⊢
      intro h
      exact hη (h ▸ Set.mem_insert_of_mem _ ⟨n, rfl⟩)
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact hQm (xs n)
  have hcpt := isCompact_closure_of_isTightMeasureSet hT
  refine hcpt.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure ⟨n, rfl⟩) fun P _ hP => ?_
  have hK : ∀ R : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n, ∀ F : Vec d → ℝ, Measurable F →
      (∃ B, ∀ y, |F y| ≤ B) → (∀ y, R < ‖y‖ → F y = 0) →
        |occ ((Q (xs n) : ProbabilityMeasure (Path d)) : Measure (Path d)) lam F| ≤
          C' * (eLpNorm F p volume).toReal := by
    intro R
    refine ⟨C, hC, fun n F hF hFb hFR => hkry (hQ (xs n)) hF hFb ?_⟩
    exact HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) R) fun y hy => hFR y (by
      rw [mem_closedBall, dist_zero_right] at hy
      exact not_le.mp hy)
  have hsol := solvesMPLaw_of_mapClusterPt_drift hA (As := fun _ => A)
    (fun R => Eventually.of_forall fun n y _ => rfl) hb (bs := fun _ => b)
    (fun _ => hb) hbb (fun _ => hbb) hp1 hptop
    (fun R i => by simp only [sub_self, eLpNorm_fun_zero]; exact tendsto_const_nhds) hlam hK hx
    (fun n => hQ (xs n)) hP
  exact Subtype.ext (huniq hsol (hQ x))

/-- A continuous family of probability laws on paths is a measurable family of measures. -/
theorem measurable_coe_of_continuous {Q : Vec d → ProbabilityMeasure (Path d)}
    (hQ : Continuous Q) : Measurable fun x => (Q x : Measure (Path d)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  induction s, hs using MeasurableSpace.induction_on_inter
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_isClosed (α := Path d)))
    (isPiSystem_isClosed (α := Path d)) with
  | empty => simp
  | basic F hF =>
    have hFc : IsClosed F := hF
    have hlim : Tendsto (fun n x => ∫⁻ η, hFc.apprSeq n η ∂(Q x : Measure (Path d))) atTop
        (𝓝 fun x => (Q x : Measure (Path d)) F) :=
      tendsto_pi_nhds.mpr fun x => HasOuterApproxClosed.tendsto_lintegral_apprSeq hFc _
    refine measurable_of_tendsto_metrizable (fun n => ?_) hlim
    exact (ProbabilityMeasure.continuous_iff_forall_continuous_lintegral.1 hQ
      (hFc.apprSeq n)).measurable
  | compl t htm ht =>
    have heq : (fun x => (Q x : Measure (Path d)) tᶜ) =
        fun x => 1 - (Q x : Measure (Path d)) t := funext fun x => prob_compl_eq_one_sub htm
    rw [heq]
    exact measurable_const.sub ht
  | iUnion f hdisj hfm hf =>
    have heq : (fun x => (Q x : Measure (Path d)) (⋃ i, f i)) =
        fun x => ⨆ n, ∑ i ∈ Finset.range n, (Q x : Measure (Path d)) (f i) :=
      funext fun x => by rw [measure_iUnion hdisj hfm, ENNReal.tsum_eq_iSup_nat]
    rw [heq]
    exact Measurable.iSup fun n => Finset.measurable_sum _ fun i _ => hf i

/-- The Markov kernel of a continuous family of probability laws on paths. -/
noncomputable def pathKernel {Q : Vec d → ProbabilityMeasure (Path d)} (hQ : Continuous Q) :
    Kernel (Vec d) (Path d) :=
  ⟨fun x => (Q x : Measure (Path d)), measurable_coe_of_continuous hQ⟩

theorem pathKernel_apply {Q : Vec d → ProbabilityMeasure (Path d)} (hQ : Continuous Q)
    (x : Vec d) : pathKernel hQ x = (Q x : Measure (Path d)) := rfl

instance isMarkovKernel_pathKernel {Q : Vec d → ProbabilityMeasure (Path d)}
    (hQ : Continuous Q) : IsMarkovKernel (pathKernel hQ) :=
  ⟨fun x => by rw [pathKernel_apply]; infer_instance⟩

end EinsteinFull.StroockVaradhan
