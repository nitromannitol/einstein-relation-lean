import EinsteinFull.StroockVaradhan.StoppingRestart

/-!
# Uniqueness is a local property

Suppose the balls `ball (c j) (r j / 2)` cover the space, and on each ball `ball (c j) (r j)` the
diffusion matrix agrees with one whose martingale problem has a Markov kernel of solutions and
at most one solution for each initial law. Then the martingale problem has at most one solution
for each initial law (Stroock–Varadhan, *Multidimensional Diffusion Processes*, Theorem 6.6.1).

The path is cut at successive exit times: `σ` is the exit time, truncated at a horizon `N`, from
the ball attached to the starting point, and `stopIter (k + 1)` follows the path up to `σ` and
then `stopIter k` of the path restarted at `σ`. The laws of `stopIter k` are the same for all
solutions with a common initial law, by induction on `k`: the law of the path stopped at `σ` is
determined by uniqueness up to the exit, and the conditioned restarted laws are solutions with
determined initial laws. The cutting times tend to infinity along every path, since a path that
started in the inner ball and left the outer one has moved by half the radius.
-/

open MeasureTheory Filter Set Topology Metric ProbabilityTheory
open MarkovProcess.ContinuousPath
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- A countable family of balls covering the space by their halves, with coefficients agreeing
on each ball with uniquely solvable ones that have a Markov kernel of solutions. -/
structure LocalCover (A : Vec d → Mat d) (b : Vec d → Vec d) (M : ℝ) where
  /-- The centres. -/
  c : ℕ → Vec d
  /-- The radii. -/
  r : ℕ → ℝ
  r_pos : ∀ j, 0 < r j
  cover : ∀ y, ∃ j, y ∈ ball (c j) (r j / 2)
  /-- The local diffusion matrices. -/
  A' : ℕ → Vec d → Mat d
  bdd : ∀ j, BddCoef (A' j) b M
  agree : ∀ j, ∀ y ∈ closure (ball (c j) (r j)), A' j y = A y
  /-- The kernels of local solutions. -/
  κ : ℕ → Kernel (Vec d) (Path d)
  markov : ∀ j, IsMarkovKernel (κ j)
  solves : ∀ j y, SolvesMPLaw (External.Draft.svGenerator (A' j) b) (Measure.dirac y) (κ j y)
  uniq : ∀ j {μ : Measure (Vec d)} {P Q : Measure (Path d)},
    SolvesMPLaw (External.Draft.svGenerator (A' j) b) μ P →
    SolvesMPLaw (External.Draft.svGenerator (A' j) b) μ Q → P = Q

namespace LocalCover

variable {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ} (C : LocalCover A b M)

/-- The index of the first ball whose half contains a point. -/
noncomputable def idx (y : Vec d) : ℕ := by
  classical exact Nat.find (C.cover y)

theorem mem_idx (y : Vec d) : y ∈ ball (C.c (C.idx y)) (C.r (C.idx y) / 2) := by
  classical exact Nat.find_spec (C.cover y)

theorem idx_le {y : Vec d} {j : ℕ} (hj : y ∈ ball (C.c j) (C.r j / 2)) : C.idx y ≤ j := by
  classical exact Nat.find_min' (C.cover y) hj

theorem idx_preimage (j : ℕ) : C.idx ⁻¹' {j} =
    ball (C.c j) (C.r j / 2) \ ⋃ k ∈ Finset.range j, ball (C.c k) (C.r k / 2) := by
  ext y
  constructor
  · intro hy
    have hy' : C.idx y = j := hy
    refine ⟨hy' ▸ C.mem_idx y, fun hmem => ?_⟩
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hmem
    have := C.idx_le hyk
    rw [Finset.mem_range] at hk
    omega
  · rintro ⟨hy, hmin⟩
    show C.idx y = j
    exact le_antisymm (C.idx_le hy) (not_lt.mp fun hlt =>
      hmin (mem_iUnion₂.mpr ⟨_, Finset.mem_range.mpr hlt, C.mem_idx y⟩))

theorem measurable_idx : Measurable C.idx :=
  measurable_to_countable' fun j => by
    rw [idx_preimage]
    exact measurableSet_ball.diff (Finset.measurableSet_biUnion _ fun k _ => measurableSet_ball)

/-- The exit time, truncated at `N`, from the ball attached to the starting point. -/
noncomputable def σ (N : ℝ≥0) (ω : Path d) : ℝ≥0 :=
  exitTimeTrunc (ball (C.c (C.idx (ω 0))) (C.r (C.idx (ω 0)))) N ω

theorem σ_le (N : ℝ≥0) (ω : Path d) : C.σ N ω ≤ N :=
  exitTimeTrunc_le_horizon ω

theorem σ_eq_of_idx {N : ℝ≥0} {ω : Path d} {j : ℕ} (h : C.idx (ω 0) = j) :
    C.σ N ω = exitTimeTrunc (ball (C.c j) (C.r j)) N ω := by
  unfold σ
  rw [h]

theorem isStoppingTime_σ (N : ℝ≥0) :
    IsStoppingTime (pathFiltration d) fun ω => ((C.σ N ω : ℝ≥0) : WithTop ℝ≥0) := by
  intro t
  have heq : {ω : Path d | ((C.σ N ω : ℝ≥0) : WithTop ℝ≥0) ≤ t} =
      ⋃ j, {ω : Path d | C.idx (ω 0) = j} ∩
        {ω | ((exitTimeTrunc (ball (C.c j) (C.r j)) N ω : ℝ≥0) : WithTop ℝ≥0) ≤ t} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      exact ⟨_, rfl, by rw [← C.σ_eq_of_idx rfl]; exact h⟩
    · rintro ⟨j, hj, h⟩
      rw [C.σ_eq_of_idx hj]
      exact h
  rw [heq]
  refine MeasurableSet.iUnion fun j => MeasurableSet.inter ?_
    (isStoppingTime_exitTimeTrunc_path isOpen_ball N t)
  have h0 : MeasurableSet[pathFiltration d 0] {ω : Path d | C.idx (ω 0) = j} :=
    (C.measurable_idx.comp (measurable_pathPosition_pathFiltration le_rfl))
      (measurableSet_singleton j)
  exact (pathFiltration d).mono zero_le _ h0

theorem measurable_σ (N : ℝ≥0) : Measurable (C.σ N) :=
  measurable_of_isStoppingTime_path (C.isStoppingTime_σ N)

/-- The cutting time is decided by the path up to that time. -/
theorem σ_eq_of_eqOn {N : ℝ≥0} {ω ω' : Path d} (h : ∀ u ≤ C.σ N ω, ω u = ω' u) :
    C.σ N ω' = C.σ N ω := by
  have h0 : ω' 0 = ω 0 := (h 0 zero_le).symm
  rw [C.σ_eq_of_idx (j := C.idx (ω 0)) (by rw [h0]), C.σ_eq_of_idx rfl]
  exact exitTimeTrunc_eq_of_eqOn isOpen_ball fun u hu => h u (by rw [C.σ_eq_of_idx rfl]; exact hu)

/-! ### Uniqueness up to the cutting time -/

theorem measurableSet_idx_start (j : ℕ) :
    MeasurableSet[pathFiltration d 0] {ω : Path d | C.idx (ω 0) = j} :=
  (C.measurable_idx.comp (measurable_pathPosition_pathFiltration le_rfl))
    (measurableSet_singleton j)

theorem restartPath_zero (ω : Path d) : restartPath 0 ω = ω := by
  ext t i
  simp [restartPath_apply]

/-- All solutions with a common initial law have the same law of the path stopped at the
cutting time. -/
theorem map_stopAt_σ_eq (hglob : BddCoef A b M) (N : ℝ≥0) {μ : Measure (Vec d)}
    {P P' : Measure (Path d)} (hP : SolvesMPLaw (External.Draft.svGenerator A b) μ P)
    (hP' : SolvesMPLaw (External.Draft.svGenerator A b) μ P') :
    P.map (fun ω => stopAt (C.σ N ω) ω) = P'.map (fun ω => stopAt (C.σ N ω) ω) := by
  have := hP.1
  have := hP'.1
  have hm := measurable_stopAt_random (C.measurable_σ N)
  ext E hE
  rw [Measure.map_apply hm hE, Measure.map_apply hm hE]
  set B : ℕ → Set (Path d) := fun j => {ω | C.idx (ω 0) = j} with hBdef
  have hBm : ∀ j, MeasurableSet (B j) := fun j => (pathFiltration d).le 0 _ (C.measurableSet_idx_start j)
  have hdisj : Pairwise (Function.onFun Disjoint
      fun j => B j ∩ (fun ω => stopAt (C.σ N ω) ω) ⁻¹' E) := by
    intro j k hjk
    refine Set.disjoint_left.mpr fun ω h1 h2 => hjk ?_
    exact h1.1.symm.trans h2.1
  have hunion : (fun ω => stopAt (C.σ N ω) ω) ⁻¹' E =
      ⋃ j, B j ∩ (fun ω => stopAt (C.σ N ω) ω) ⁻¹' E := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  have hmeasj : ∀ j, MeasurableSet (B j ∩ (fun ω => stopAt (C.σ N ω) ω) ⁻¹' E) :=
    fun j => (hBm j).inter (hm hE)
  rw [hunion, measure_iUnion hdisj hmeasj, measure_iUnion hdisj hmeasj]
  congr 1
  funext j
  set τ := exitTimeTrunc (ball (C.c j) (C.r j)) N with hτ
  have hset : B j ∩ (fun ω => stopAt (C.σ N ω) ω) ⁻¹' E =
      (fun ω => stopAt (τ ω) ω) ⁻¹' E ∩ B j := by
    ext ω
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hj, h⟩
      exact ⟨by rw [hτ, ← C.σ_eq_of_idx hj]; exact h, hj⟩
    · rintro ⟨h, hj⟩
      exact ⟨hj, by rw [C.σ_eq_of_idx hj]; exact h⟩
  rw [hset]
  have hm0 : Measurable (pathPosition (d := d) 0) := measurable_pathPosition 0
  have hpre : B j = pathPosition 0 ⁻¹' (C.idx ⁻¹' {j}) := rfl
  have hidxm : MeasurableSet (C.idx ⁻¹' {j}) := C.measurable_idx (measurableSet_singleton j)
  have hPB : P (B j) = P' (B j) := by
    rw [hpre, ← Measure.map_apply hm0 hidxm, ← Measure.map_apply hm0 hidxm, hP.2.1, hP'.2.1]
  have hτm := measurable_stopAt_exitTimeTrunc isOpen_ball (V := ball (C.c j) (C.r j)) N
  by_cases h0 : P (B j) = 0
  · rw [measure_mono_null inter_subset_right h0,
      measure_mono_null inter_subset_right (hPB ▸ h0)]
  · have h0' : P' (B j) ≠ 0 := hPB ▸ h0
    have hT := solvesMPLaw_tiltRestart (boundedOnTests_of_bddCoef hglob) hP
      (C.measurableSet_idx_start j) h0
    have hT' := solvesMPLaw_tiltRestart (boundedOnTests_of_bddCoef hglob) hP'
      (C.measurableSet_idx_start j) h0'
    have hinit : (P (B j))⁻¹ • (P.restrict (B j)).map (pathPosition 0) =
        (P' (B j))⁻¹ • (P'.restrict (B j)).map (pathPosition 0) := by
      rw [hPB, hpre, ← Measure.restrict_map hm0 hidxm, ← Measure.restrict_map hm0 hidxm,
        hP.2.1, hP'.2.1]
    rw [hinit] at hT
    have := C.markov j
    have hLU := map_stopAt_eq_of_solvesMPLaw hglob (C.bdd j) isOpen_ball (C.agree j) N
      (κ := C.κ j) (C.solves j) (C.uniq j) hT hT'
    have hval : ((tiltRestart P (B j) 0).map (fun ω => stopAt (τ ω) ω)) E =
        ((tiltRestart P' (B j) 0).map (fun ω => stopAt (τ ω) ω)) E := by rw [hLU]
    have hid : (restartPath (d := d) 0) = id := funext restartPath_zero
    have key : ∀ Q : Measure (Path d), ((tiltRestart Q (B j) 0).map
        (fun ω => stopAt (τ ω) ω)) E =
        (Q (B j))⁻¹ * Q ((fun ω => stopAt (τ ω) ω) ⁻¹' E ∩ B j) := by
      intro Q
      rw [Measure.map_apply hτm hE, tiltRestart, hid, Measure.map_id, Measure.smul_apply,
        Measure.restrict_apply (hτm hE), smul_eq_mul]
    rw [key, key, hPB] at hval
    exact (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr h0')).mp hval

end LocalCover

end EinsteinFull.StroockVaradhan
