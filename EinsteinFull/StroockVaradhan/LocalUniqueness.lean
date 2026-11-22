import EinsteinFull.StroockVaradhan.FellerLocal
import MarkovProcess.Path.ExitTime

/-!
# Uniqueness up to the exit from a region where two problems agree

Let the diffusion matrices `A` and `A'` agree on the closure of an open set `V`, let `P` solve
the martingale problem for `A` and a drift `b`, and let `κ` be a Markov kernel of solutions of
the problem for `A'` and `b` from every point. Let `T` be the exit time from `V` truncated at a
horizon. Concatenating `P` at `T` with `κ` from the exit position gives a solution of the problem
for `A'` with the same initial law, whose law of the path stopped at `T` is that of `P`
(Stroock–Varadhan, *Multidimensional Diffusion Processes*, Theorem 6.1.2 and the proof of
Theorem 6.6.1). Hence, when the problem for `A'` has at most one solution for each initial law,
all solutions of the problem for `A` with a common initial law have the same law of the path
stopped at `T`.
-/

open MeasureTheory Filter Set Topology Metric ProbabilityTheory
open MarkovProcess.ContinuousPath
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-! ### Truncated exit times -/

section ExitTimes

variable {V : Set (Vec d)} {N : ℝ≥0}

theorem coe_exitTimeTrunc_le_exitTime (ω : Path d) :
    ((exitTimeTrunc V N ω : ℝ≥0) : ℝ≥0∞) ≤ exitTime V ω := by
  have h : ((exitTimeTrunc V N ω : ℝ≥0) : WithTop ℝ≥0) ≤ exitTimeTop V ω := by
    rw [coe_exitTimeTrunc]
    exact min_le_left _ _
  exact h

theorem lt_exitTime_of_lt_exitTimeTrunc {ω : Path d} {u : ℝ≥0}
    (hu : u < exitTimeTrunc V N ω) : (u : ℝ≥0∞) < exitTime V ω :=
  lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hu) (coe_exitTimeTrunc_le_exitTime ω)

theorem mem_of_lt_exitTimeTrunc {ω : Path d} {u : ℝ≥0} (hu : u < exitTimeTrunc V N ω) :
    ω u ∈ V :=
  mem_of_lt_exitTime V ω u (lt_exitTime_of_lt_exitTimeTrunc hu)

theorem mem_of_exitTimeTrunc_pos {ω : Path d} (h : 0 < exitTimeTrunc V N ω) : ω 0 ∈ V :=
  mem_of_lt_exitTimeTrunc h

theorem exitTimeTrunc_le_horizon (ω : Path d) : exitTimeTrunc V N ω ≤ N :=
  MarkovProcess.ContinuousPath.exitTimeTrunc_le V N ω

/-- Up to the truncated exit time, a path started in `V` stays in the closure of `V`. -/
theorem mem_closure_of_le_exitTimeTrunc (hV : IsOpen V) {ω : Path d} (h0 : ω 0 ∈ V) {u : ℝ≥0}
    (hu : u ≤ exitTimeTrunc V N ω) : ω u ∈ closure V := by
  by_cases hlt : (u : ℝ≥0∞) < exitTime V ω
  · exact subset_closure (mem_of_lt_exitTime V ω u hlt)
  · have hle : (u : ℝ≥0∞) ≤ exitTime V ω :=
      (ENNReal.coe_le_coe.mpr hu).trans (coe_exitTimeTrunc_le_exitTime ω)
    have heq : (u : ℝ≥0∞) = exitTime V ω := le_antisymm hle (not_lt.mp hlt)
    have hfin : exitTime V ω ≠ ⊤ := heq ▸ ENNReal.coe_ne_top
    have h := coordinate_exitTime_mem_frontier V hV ω h0 hfin
    rw [← heq, ENNReal.toNNReal_coe] at h
    exact frontier_subset_closure h

/-- At a finite exit time, the path is outside the open set. -/
theorem notMem_at_exitTime (hV : IsOpen V) {ω : Path d} (hfin : exitTime V ω ≠ ⊤) :
    ω ((exitTime V ω).toNNReal) ∉ V := by
  by_cases h0 : ω 0 ∈ V
  · have h := coordinate_exitTime_mem_frontier V hV ω h0 hfin
    rw [hV.frontier_eq] at h
    exact h.2
  · have hle := exitTime_le_of_notMem V ω 0 h0
    have h00 : exitTime V ω = 0 := le_antisymm (by simpa using hle) zero_le
    rw [h00]
    simpa using h0

/-- The truncated exit time is decided by the path up to that time. -/
theorem exitTimeTrunc_eq_of_eqOn (hV : IsOpen V) {ω ω' : Path d}
    (h : ∀ u ≤ exitTimeTrunc V N ω, ω u = ω' u) :
    exitTimeTrunc V N ω' = exitTimeTrunc V N ω := by
  set a := exitTimeTrunc V N ω with ha
  have hcoe : ∀ γ : Path d, ((exitTimeTrunc V N γ : ℝ≥0) : WithTop ℝ≥0) =
      min (exitTimeTop V γ) (N : WithTop ℝ≥0) := fun γ => coe_exitTimeTrunc V N γ
  -- the exit time of `ω'` is at least `a`
  have h1 : (a : ℝ≥0∞) ≤ exitTime V ω' := by
    by_contra hlt
    rw [not_le] at hlt
    have hfin : exitTime V ω' ≠ ⊤ := ne_top_of_lt hlt
    set e := (exitTime V ω').toNNReal with he
    have hecoe : (e : ℝ≥0∞) = exitTime V ω' := ENNReal.coe_toNNReal hfin
    obtain ⟨s, hs⟩ := (exitTime_le_iff_mem_hitsSetBy V hV e ω').mp (le_of_eq hecoe.symm)
    have hsa : (s : ℝ≥0) < a := by
      have : (e : ℝ≥0∞) < a := hecoe ▸ hlt
      exact lt_of_le_of_lt s.property (ENNReal.coe_lt_coe.mp this)
    exact hs (h s hsa.le ▸ mem_of_lt_exitTimeTrunc hsa)
  apply WithTop.coe_injective
  rw [hcoe ω', ha, hcoe ω]
  by_cases haN : a = N
  · have hN : (N : WithTop ℝ≥0) ≤ exitTimeTop V ω' := by
      rw [← haN]; exact h1
    have hN' : (N : WithTop ℝ≥0) ≤ exitTimeTop V ω := by
      have := hcoe ω
      rw [← ha, haN] at this
      exact this ▸ min_le_left _ _
    rw [min_eq_right hN, min_eq_right hN']
  · have haN' : a < N := lt_of_le_of_ne (exitTimeTrunc_le_horizon ω) haN
    have hexit : (a : WithTop ℝ≥0) = exitTimeTop V ω := by
      have := hcoe ω
      rw [← ha] at this
      rcases min_choice (exitTimeTop V ω) (N : WithTop ℝ≥0) with hm | hm
      · rw [hm] at this; exact this
      · rw [hm] at this; exact absurd (WithTop.coe_injective this) haN
    have hfin : exitTime V ω ≠ ⊤ := by
      intro htop
      have : (a : WithTop ℝ≥0) = ⊤ := hexit.trans htop
      exact WithTop.coe_ne_top this
    have hat : (exitTime V ω).toNNReal = a := by
      have : (a : ℝ≥0∞) = exitTime V ω := hexit
      rw [← this, ENNReal.toNNReal_coe]
    have hnot : ω' a ∉ V := by
      rw [← h a le_rfl, ← hat]
      exact notMem_at_exitTime hV hfin
    have h2 : exitTime V ω' ≤ (a : ℝ≥0∞) := exitTime_le_of_notMem V ω' a hnot
    have h3 : exitTimeTop V ω' = (a : WithTop ℝ≥0) := le_antisymm h2 h1
    rw [h3, ← hexit]

end ExitTimes

/-! ### Concatenation of a path law with a kernel -/

section Concatenation

variable {V : Set (Vec d)}

theorem isStoppingTime_exitTimeTrunc_path (hV : IsOpen V) (N : ℝ≥0) :
    IsStoppingTime (pathFiltration d)
      (fun ω => ((exitTimeTrunc V N ω : ℝ≥0) : WithTop ℝ≥0)) := by
  rw [pathFiltration_eq_canonical]
  exact isStoppingTime_exitTimeTrunc V hV N

theorem measurable_exitTimeTrunc (hV : IsOpen V) (N : ℝ≥0) : Measurable (exitTimeTrunc (alpha := Vec d) V N) := by
  have h := isStoppingTime_exitTimeTrunc V hV N
  exact MarkovProcess.ContinuousPath.measurable_of_isStoppingTime _ h

theorem measurable_eval_exitTimeTrunc (hV : IsOpen V) (N : ℝ≥0) :
    Measurable fun ω : Path d => ω (exitTimeTrunc V N ω) :=
  measurable_eval_of_measurable _ (measurable_exitTimeTrunc hV N)

/-- The law of the path `ω ∼ P` up to the truncated exit time from `V`, continued by a path
drawn from `κ` at the exit position. -/
noncomputable def concatLaw (hV : IsOpen V) (N : ℝ≥0) (P : Measure (Path d)) (κ : Kernel (Vec d) (Path d)) :
    Measure (Path d) :=
  (P ⊗ₘ κ.comap (fun ω : Path d => ω (exitTimeTrunc V N ω))
    (measurable_eval_exitTimeTrunc hV N)).map
      fun q => concatPath (exitTimeTrunc V N q.1) q.1 q.2

theorem measurable_concat_exitTimeTrunc (hV : IsOpen V) (N : ℝ≥0) :
    Measurable fun q : Path d × Path d => concatPath (exitTimeTrunc V N q.1) q.1 q.2 :=
  continuous_concatPath_uncurry.measurable.comp
    (((measurable_exitTimeTrunc hV N).comp measurable_fst).prodMk
      (measurable_fst.prodMk measurable_snd))

theorem measurable_stopAt_exitTimeTrunc (hV : IsOpen V) (N : ℝ≥0) :
    Measurable fun ω : Path d => stopAt (exitTimeTrunc V N ω) ω :=
  measurable_stopAt_random (measurable_exitTimeTrunc hV N)

/-- Stopping the concatenation at the truncated exit time gives the stopped first path. -/
theorem stopAt_exitTimeTrunc_concatPath (hV : IsOpen V) (N : ℝ≥0) (ω η : Path d) :
    stopAt (exitTimeTrunc V N (concatPath (exitTimeTrunc V N ω) ω η))
      (concatPath (exitTimeTrunc V N ω) ω η) = stopAt (exitTimeTrunc V N ω) ω := by
  have heq : exitTimeTrunc V N (concatPath (exitTimeTrunc V N ω) ω η) = exitTimeTrunc V N ω :=
    exitTimeTrunc_eq_of_eqOn hV fun u hu => (concatPath_apply_of_le hu ω η).symm
  rw [heq, stopAt_concatPath]

theorem isProbabilityMeasure_concatLaw (hV : IsOpen V) (N : ℝ≥0) {P : Measure (Path d)} [IsProbabilityMeasure P]
    {κ : Kernel (Vec d) (Path d)} [IsMarkovKernel κ] :
    IsProbabilityMeasure (concatLaw hV N P κ) :=
  ⟨by rw [concatLaw, Measure.map_apply (measurable_concat_exitTimeTrunc hV N) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- The concatenation has the law of the first path up to the truncated exit time. -/
theorem map_stopAt_concatLaw (hV : IsOpen V) (N : ℝ≥0) {P : Measure (Path d)} [IsProbabilityMeasure P]
    {κ : Kernel (Vec d) (Path d)} [IsMarkovKernel κ] :
    (concatLaw hV N P κ).map (fun ω => stopAt (exitTimeTrunc V N ω) ω) =
      P.map fun ω => stopAt (exitTimeTrunc V N ω) ω := by
  unfold concatLaw
  rw [Measure.map_map (measurable_stopAt_exitTimeTrunc hV N)
    (measurable_concat_exitTimeTrunc hV N)]
  have hcomp : ((fun ω => stopAt (exitTimeTrunc V N ω) ω) ∘
      fun q : Path d × Path d => concatPath (exitTimeTrunc V N q.1) q.1 q.2) =
      (fun ω => stopAt (exitTimeTrunc V N ω) ω) ∘ Prod.fst := by
    funext q
    exact stopAt_exitTimeTrunc_concatPath hV N q.1 q.2
  rw [hcomp, ← Measure.map_map (measurable_stopAt_exitTimeTrunc hV N) measurable_fst]
  congr 1
  exact Measure.fst_compProd P _

end Concatenation

/-! ### The concatenation solves the problem of the agreeing coefficients -/

theorem compensatedTest_congr_of_eqOn {L L' : (Vec d → ℝ) → Vec d → ℝ} {f : Vec d → ℝ}
    {u : ℝ≥0} {ω : Path d} (h : ∀ v ≤ u, L' f (ω v) = L f (ω v)) :
    compensatedTest L' f u ω = compensatedTest L f u ω := by
  unfold compensatedTest
  congr 1
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [Set.uIcc_of_le u.coe_nonneg] at hv
  exact h _ (Real.toNNReal_le_iff_le_coe.mpr hv.2)

/-- Concatenation at the truncated exit time solves the martingale problem for coefficients that
agree with the original ones on the closure of `V`. -/
theorem solvesMPLaw_concatLaw {A A' : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}
    (hglob : BddCoef A b M) (hloc : BddCoef A' b M) {V : Set (Vec d)} (hV : IsOpen V)
    (hAV : ∀ y ∈ closure V, A' y = A y) (N : ℝ≥0) {κ : Kernel (Vec d) (Path d)}
    [IsMarkovKernel κ]
    (hκ : ∀ y, SolvesMPLaw (External.Draft.svGenerator A' b) (Measure.dirac y) (κ y))
    {μ : Measure (Vec d)} {P : Measure (Path d)}
    (hP : SolvesMPLaw (External.Draft.svGenerator A b) μ P) :
    SolvesMPLaw (External.Draft.svGenerator A' b) μ (concatLaw hV N P κ) := by
  have := hP.1
  have hRprob := isProbabilityMeasure_concatLaw hV N (P := P) (κ := κ)
  have hc := measurable_concat_exitTimeTrunc hV N
  have hTm := measurable_exitTimeTrunc hV N
  refine ⟨hRprob, ?_, fun f hf hcf s t hst D hD => ?_⟩
  · -- the initial law
    unfold concatLaw
    rw [Measure.map_map (measurable_pathPosition 0) hc]
    have hcomp : (pathPosition 0 ∘ fun q : Path d × Path d =>
        concatPath (exitTimeTrunc V N q.1) q.1 q.2) = pathPosition 0 ∘ Prod.fst := by
      funext q
      exact concatPath_zero _ q.1 q.2
    rw [hcomp, ← Measure.map_map (measurable_pathPosition 0) measurable_fst,
      show Measure.map Prod.fst (P ⊗ₘ κ.comap (fun ω : Path d => ω (exitTimeTrunc V N ω))
        (measurable_eval_exitTimeTrunc hV N)) = P from Measure.fst_compProd P _]
    exact hP.2.1
  · -- the martingale identity
    obtain ⟨hLm', CL, hCL⟩ := boundedOnTests_of_bddCoef hloc f hf hcf
    obtain ⟨hLm, -, -⟩ := boundedOnTests_of_bddCoef hglob f hf hcf
    obtain ⟨Cf, hCf⟩ := hf.continuous.bounded_above_of_compact_support hcf
    have hCf' : ∀ y, |f y| ≤ Cf := fun y => by simpa only [Real.norm_eq_abs] using hCf y
    have hCL0 : 0 ≤ CL := (abs_nonneg _).trans (hCL 0)
    set T : Path d → ℝ≥0 := exitTimeTrunc V N with hTdef
    set G' := compensatedTest (External.Draft.svGenerator A' b) f with hG'
    set G := compensatedTest (External.Draft.svGenerator A b) f with hG
    have hG'm : ∀ u, Measurable (G' u) := measurable_compensatedTest hf.continuous hLm'
    have hG'b : ∀ u γ, |G' u γ| ≤ Cf + Cf + CL * u := fun u γ =>
      abs_compensatedTest_le hCf' hCL u γ
    have hDm : MeasurableSet D := (pathFiltration d).le s _ hD
    -- the inner integrals
    have hinner : ∀ ω : Path d, ∫ η, D.indicator (fun γ => G' t γ - G' s γ)
        (concatPath (T ω) ω η) ∂(κ (ω (T ω))) =
        (D ∩ {ω | s < T ω}).indicator (fun ω => G' (min t (T ω)) ω - G' (min s (T ω)) ω) ω := by
      intro ω
      set y := ω (T ω) with hy
      have hstart : ∀ᵐ η ∂(κ y), η 0 = y := by
        have h0 := measure_start_ne_eq_zero (hκ y)
        rw [ae_iff]
        simpa only [ne_eq] using h0
      set E := {η : Path d | concatPath (T ω) ω η ∈ D} with hEdef
      have hE : MeasurableSet[pathFiltration d (s - T ω)] E :=
        measurableSet_concatPath_preimage (T ω) ω hD
      have hEm : MeasurableSet E := (pathFiltration d).le _ _ hE
      have hdec : ∀ᵐ η ∂(κ y), D.indicator (fun γ => G' t γ - G' s γ) (concatPath (T ω) ω η) =
          E.indicator (fun _ => G' (min t (T ω)) ω - G' (min s (T ω)) ω) η +
            E.indicator (fun η => G' (t - T ω) η - G' (s - T ω) η) η := by
        filter_upwards [hstart] with η hη
        by_cases hηE : η ∈ E
        · have hmem : concatPath (T ω) ω η ∈ D := hηE
          rw [indicator_of_mem hmem, indicator_of_mem hηE, indicator_of_mem hηE, hG',
            compensatedTest_concatPath hLm' hCL (T ω) hη t,
            compensatedTest_concatPath hLm' hCL (T ω) hη s]
          ring
        · have hmem : concatPath (T ω) ω η ∉ D := hηE
          rw [indicator_of_notMem hmem, indicator_of_notMem hηE, indicator_of_notMem hηE,
            add_zero]
      have hi1 : Integrable (E.indicator fun _ => G' (min t (T ω)) ω - G' (min s (T ω)) ω)
          (κ y) := (integrable_const _).indicator hEm
      have hi2 : Integrable (E.indicator fun η => G' (t - T ω) η - G' (s - T ω) η) (κ y) := by
        refine (Integrable.of_bound ((hG'm _).sub (hG'm _)).aestronglyMeasurable
          ((Cf + Cf + CL * (t - T ω : ℝ≥0)) + (Cf + Cf + CL * (s - T ω : ℝ≥0)))
          (Eventually.of_forall fun η => ?_)).indicator hEm
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add (hG'b _ η) (hG'b _ η))
      rw [integral_congr_ae hdec, integral_add hi1 hi2, integral_indicator hEm,
        integral_indicator hEm, setIntegral_const]
      have hMP := (hκ y).2.2 f hf hcf (s - T ω) (t - T ω) (tsub_le_tsub_right hst _) E hE
      rw [hMP, add_zero]
      by_cases hsT : s < T ω
      · have hiff : ∀ η, η ∈ E ↔ ω ∈ D := fun η => by
          show concatPath (T ω) ω η ∈ D ↔ ω ∈ D
          exact mem_iff_of_eqOn hD fun u hu => concatPath_apply_of_le (hu.trans hsT.le) ω η
        by_cases hωD : ω ∈ D
        · have hEuniv : E = univ := eq_univ_of_forall fun η => (hiff η).mpr hωD
          rw [hEuniv, probReal_univ, one_smul, indicator_of_mem (show ω ∈ D ∩ {ω | s < T ω}
            from ⟨hωD, hsT⟩)]
        · have hEempty : E = ∅ := eq_empty_of_forall_notMem fun η h => hωD ((hiff η).mp h)
          rw [hEempty, measureReal_empty, zero_smul, indicator_of_notMem (show
            ω ∉ D ∩ {ω | s < T ω} from fun h => hωD h.1)]
      · have hTs : T ω ≤ s := not_lt.mp hsT
        rw [min_eq_right (hTs.trans hst), min_eq_right hTs, sub_self, smul_zero,
          indicator_of_notMem (show ω ∉ D ∩ {ω | s < T ω} from fun h => hsT h.2)]
    -- the stopping times `s ∧ T ≤ t ∧ T`
    have hTst := isStoppingTime_exitTimeTrunc_path hV N
    have hstop : ∀ u : ℝ≥0, IsStoppingTime (pathFiltration d)
        (fun ω => ((min u (T ω) : ℝ≥0) : WithTop ℝ≥0)) := fun u => by
      have h := hTst.min_const u
      have heq : (fun ω => ((min u (T ω) : ℝ≥0) : WithTop ℝ≥0)) =
          fun ω => min ((T ω : ℝ≥0) : WithTop ℝ≥0) (u : WithTop ℝ≥0) := by
        funext ω
        rw [min_comm, WithTop.coe_min]
      rw [heq]
      exact h
    have hsTm : MeasurableSet[pathFiltration d s] {ω | s < T ω} := by
      have h := hTst s
      have heq : {ω | s < T ω} = {ω | ((T ω : ℝ≥0) : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)}ᶜ := by
        ext ω
        simp only [mem_ofPred_eq, mem_compl_iff, WithTop.coe_le_coe, not_le]
      rw [heq]
      exact h.compl
    have hB : MeasurableSet[(hstop s).measurableSpace] (D ∩ {ω | s < T ω}) := by
      refine ⟨le_iSup (pathFiltration d) s _ (hD.inter hsTm), fun u => ?_⟩
      by_cases hsu : s ≤ u
      · have heq : D ∩ {ω | s < T ω} ∩ {ω | ((min s (T ω) : ℝ≥0) : WithTop ℝ≥0) ≤ u} =
            D ∩ {ω | s < T ω} := by
          refine inter_eq_left.mpr fun ω _ => ?_
          simp only [mem_ofPred_eq, WithTop.coe_le_coe]
          exact (min_le_left _ _).trans hsu
        rw [heq]
        exact (pathFiltration d).mono hsu _ (hD.inter hsTm)
      · have heq : D ∩ {ω | s < T ω} ∩ {ω | ((min s (T ω) : ℝ≥0) : WithTop ℝ≥0) ≤ u} = ∅ := by
          refine eq_empty_of_forall_notMem fun ω hω => ?_
          simp only [mem_inter_iff, mem_ofPred_eq, WithTop.coe_le_coe] at hω
          rw [min_eq_left hω.1.2.le] at hω
          exact hsu hω.2
        rw [heq]
        exact @MeasurableSet.empty _ (pathFiltration d u)
    -- assemble
    set κ' := κ.comap (fun ω : Path d => ω (T ω)) (measurable_eval_exitTimeTrunc hV N) with hκ'
    have hFm : Measurable (D.indicator fun γ => G' t γ - G' s γ) :=
      ((hG'm t).sub (hG'm s)).indicator hDm
    have hFb : ∀ γ, |D.indicator (fun γ => G' t γ - G' s γ) γ| ≤
        (Cf + Cf + CL * t) + (Cf + Cf + CL * s) := fun γ => by
      by_cases hγ : γ ∈ D
      · rw [indicator_of_mem hγ]
        exact (abs_sub _ _).trans (add_le_add (hG'b t γ) (hG'b s γ))
      · rw [indicator_of_notMem hγ, abs_zero]
        have := abs_nonneg (G' t γ)
        have := hG'b t γ
        have := abs_nonneg (G' s γ)
        have := hG'b s γ
        linarith
    have hint : Integrable (fun q : Path d × Path d =>
        D.indicator (fun γ => G' t γ - G' s γ) (concatPath (T q.1) q.1 q.2)) (P ⊗ₘ κ') :=
      Integrable.of_bound (hFm.comp hc).aestronglyMeasurable _
        (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hFb _)
    have hBm : MeasurableSet (D ∩ {ω | s < T ω}) := hDm.inter ((pathFiltration d).le s _ hsTm)
    have hpw : ∀ ω ∈ D ∩ {ω | s < T ω}, G' (min t (T ω)) ω - G' (min s (T ω)) ω =
        G (min t (T ω)) ω - G (min s (T ω)) ω := by
      intro ω hω
      have hpos : 0 < T ω := lt_of_le_of_lt zero_le hω.2
      have h0 : ω 0 ∈ V := mem_of_exitTimeTrunc_pos hpos
      have hagree : ∀ u ≤ T ω, ∀ v ≤ u, External.Draft.svGenerator A' b f (ω v) =
          External.Draft.svGenerator A b f (ω v) := fun u hu v hv => by
        have hcl := mem_closure_of_le_exitTimeTrunc hV h0 (hv.trans hu)
        simp only [External.Draft.svGenerator, hAV _ hcl]
      rw [hG', hG, compensatedTest_congr_of_eqOn (hagree _ (min_le_right _ _)),
        compensatedTest_congr_of_eqOn (hagree _ (min_le_right _ _))]
    calc ∫ γ in D, (G' t γ - G' s γ) ∂(concatLaw hV N P κ)
        = ∫ γ, D.indicator (fun γ => G' t γ - G' s γ) γ ∂(concatLaw hV N P κ) :=
          (integral_indicator hDm).symm
      _ = ∫ q, D.indicator (fun γ => G' t γ - G' s γ) (concatPath (T q.1) q.1 q.2)
          ∂(P ⊗ₘ κ') := by
          unfold concatLaw
          exact integral_map hc.aemeasurable hFm.aestronglyMeasurable
      _ = ∫ ω, ∫ η, D.indicator (fun γ => G' t γ - G' s γ) (concatPath (T ω) ω η) ∂(κ' ω) ∂P :=
          Measure.integral_compProd hint
      _ = ∫ ω, (D ∩ {ω | s < T ω}).indicator
          (fun ω => G' (min t (T ω)) ω - G' (min s (T ω)) ω) ω ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          simp only [hκ', Kernel.comap_apply]
          exact hinner ω
      _ = ∫ ω in D ∩ {ω | s < T ω}, (G (min t (T ω)) ω - G (min s (T ω)) ω) ∂P := by
          rw [integral_indicator hBm]
          exact setIntegral_congr_fun hBm hpw
      _ = 0 := setIntegral_compensatedTest_stoppingTime_sub (boundedOnTests_of_bddCoef hglob) hP
          hf hcf (hstop s) (hstop t) (fun ω => min_le_min_right _ hst) (fun ω => min_le_left _ _)
          hB

/-- All solutions with a common initial law have the same law of the path stopped at the
truncated exit time from a region where the coefficients agree with uniquely solvable ones. -/
theorem map_stopAt_eq_of_solvesMPLaw {A A' : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}
    (hglob : BddCoef A b M) (hloc : BddCoef A' b M) {V : Set (Vec d)} (hV : IsOpen V)
    (hAV : ∀ y ∈ closure V, A' y = A y) (N : ℝ≥0) {κ : Kernel (Vec d) (Path d)}
    [IsMarkovKernel κ]
    (hκ : ∀ y, SolvesMPLaw (External.Draft.svGenerator A' b) (Measure.dirac y) (κ y))
    (huniq : ∀ {μ : Measure (Vec d)} {P Q : Measure (Path d)},
      SolvesMPLaw (External.Draft.svGenerator A' b) μ P →
      SolvesMPLaw (External.Draft.svGenerator A' b) μ Q → P = Q)
    {μ : Measure (Vec d)} {P P' : Measure (Path d)}
    (hP : SolvesMPLaw (External.Draft.svGenerator A b) μ P)
    (hP' : SolvesMPLaw (External.Draft.svGenerator A b) μ P') :
    P.map (fun ω => stopAt (exitTimeTrunc V N ω) ω) =
      P'.map (fun ω => stopAt (exitTimeTrunc V N ω) ω) := by
  have := hP.1
  have := hP'.1
  have heq := huniq (solvesMPLaw_concatLaw hglob hloc hV hAV N hκ hP)
    (solvesMPLaw_concatLaw hglob hloc hV hAV N hκ hP')
  rw [← map_stopAt_concatLaw hV N (P := P) (κ := κ), heq, map_stopAt_concatLaw hV N]

end EinsteinFull.StroockVaradhan
