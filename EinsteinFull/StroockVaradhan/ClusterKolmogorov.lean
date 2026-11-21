import EinsteinFull.StroockVaradhan.LocalWellPosed

/-!
# Kolmogorov moments at cluster points of Euler laws

The fourth moment bound of the stopped Euler laws passes to weak cluster points: truncations
`min R ‖η a - η b‖⁴` are bounded continuous, their integrals are bounded along the sequence, the set
of laws obeying such a bound is closed, and monotone convergence removes the truncation. Families
of path laws from a common point with uniform stopped bounds are tight, and the solutions built
from Euler laws obey bounds depending only on the dimension, the coefficient bounds and the horizon.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- A closed condition holding along a sequence holds at its cluster points. -/
theorem mem_of_mapClusterPt_of_isClosed {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsClosed S) {x : X} {u : ℕ → X} (hx : MapClusterPt x atTop u) (hu : ∀ n, u n ∈ S) :
    x ∈ S := by
  by_contra hxS
  have h := hx.frequently (p := fun y => y ∈ Sᶜ) (hS.isOpen_compl.mem_nhds hxS)
  obtain ⟨n, hn⟩ := h.exists
  exact hn (hu n)

/-- The truncated fourth power of the distance between two positions. -/
noncomputable def truncDist4 (R : ℝ) (a b : ℝ≥0) : C(Path d, ℝ) :=
  ⟨fun η => min R (dist (η a) (η b) ^ 4),
    continuous_const.min (((continuous_eval_const a).dist (continuous_eval_const b)).pow 4)⟩

/-- Fourth moments bounded along a sequence of probability laws stay bounded at cluster
points. -/
theorem lintegral_edist_le_of_mapClusterPt {P : ProbabilityMeasure (Path d)}
    {Pn : ℕ → ProbabilityMeasure (Path d)} (hP : MapClusterPt P atTop Pn) (a b : ℝ≥0) {c : ℝ}
    (hc : 0 ≤ c) (hn : ∀ n, ∫⁻ η, edist (η a) (η b) ^ (4 : ℝ) ∂(Pn n : Measure (Path d)) ≤
      ENNReal.ofReal c) :
    ∫⁻ η, edist (η a) (η b) ^ (4 : ℝ) ∂(P : Measure (Path d)) ≤ ENNReal.ofReal c := by
  have hpt : ∀ η : Path d, edist (η a) (η b) ^ (4 : ℝ) = ENNReal.ofReal (dist (η a) (η b) ^ 4) := by
    intro η
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  -- truncations
  have hR : ∀ R : ℕ, ∫ η, min (R : ℝ) (dist (η a) (η b) ^ 4) ∂(P : Measure (Path d)) ≤ c := by
    intro R
    let φ : Path d →ᵇ ℝ := BoundedContinuousFunction.mkOfBound (truncDist4 (R : ℝ) a b) R
      (fun η ζ => by
        simp only [truncDist4, ContinuousMap.coe_mk, Real.dist_eq]
        have h1 : 0 ≤ min (R : ℝ) (dist (η a) (η b) ^ 4) :=
          le_min (Nat.cast_nonneg R) (by positivity)
        have h2 : 0 ≤ min (R : ℝ) (dist (ζ a) (ζ b) ^ 4) :=
          le_min (Nat.cast_nonneg R) (by positivity)
        have h3 := min_le_left (R : ℝ) (dist (η a) (η b) ^ 4)
        have h4 := min_le_left (R : ℝ) (dist (ζ a) (ζ b) ^ 4)
        rw [abs_le]
        constructor <;> linarith)
    have hφ : ∀ η, φ η = min (R : ℝ) (dist (η a) (η b) ^ 4) := fun η => rfl
    have hS : IsClosed {μ : ProbabilityMeasure (Path d) | ∫ η, φ η ∂(μ : Measure (Path d)) ≤ c} :=
      isClosed_le (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ)
        continuous_const
    have hmem : ∀ n, Pn n ∈ {μ : ProbabilityMeasure (Path d) |
        ∫ η, φ η ∂(μ : Measure (Path d)) ≤ c} := by
      intro n
      show ∫ η, φ η ∂(Pn n : Measure (Path d)) ≤ c
      have hnn : ∀ η, 0 ≤ φ η := fun η => by
        rw [hφ]; exact le_min (Nat.cast_nonneg R) (by positivity)
      have hi : Integrable (fun η => φ η) (Pn n : Measure (Path d)) := φ.integrable _
      rw [← ENNReal.ofReal_le_ofReal_iff hc, ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall hnn)]
      refine le_trans (lintegral_mono fun η => ?_) (hn n)
      rw [hpt, hφ]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    have := mem_of_mapClusterPt_of_isClosed hS hP hmem
    simpa only [Set.mem_ofPred_eq, hφ] using this
  -- monotone convergence
  have hmono : Monotone fun (R : ℕ) (η : Path d) =>
      ENNReal.ofReal (min (R : ℝ) (dist (η a) (η b) ^ 4)) := by
    intro R S hRS η
    exact ENNReal.ofReal_le_ofReal (min_le_min (by exact_mod_cast hRS) le_rfl)
  have hsup : ∀ η : Path d, ⨆ R : ℕ, ENNReal.ofReal (min (R : ℝ) (dist (η a) (η b) ^ 4)) =
      edist (η a) (η b) ^ (4 : ℝ) := by
    intro η
    rw [hpt]
    refine le_antisymm (iSup_le fun R => ENNReal.ofReal_le_ofReal (min_le_right _ _)) ?_
    obtain ⟨R, hR⟩ := exists_nat_ge (dist (η a) (η b) ^ 4)
    exact le_iSup_of_le R (le_of_eq (by rw [min_eq_right hR]))
  have hmeas : ∀ R : ℕ, Measurable fun η : Path d =>
      ENNReal.ofReal (min (R : ℝ) (dist (η a) (η b) ^ 4)) := fun R =>
    ENNReal.measurable_ofReal.comp (truncDist4 (R : ℝ) a b).continuous.measurable
  calc ∫⁻ η, edist (η a) (η b) ^ (4 : ℝ) ∂(P : Measure (Path d))
      = ∫⁻ η, ⨆ R : ℕ, ENNReal.ofReal (min (R : ℝ) (dist (η a) (η b) ^ 4))
          ∂(P : Measure (Path d)) := by simp_rw [hsup]
    _ = ⨆ R : ℕ, ∫⁻ η, ENNReal.ofReal (min (R : ℝ) (dist (η a) (η b) ^ 4))
          ∂(P : Measure (Path d)) := lintegral_iSup hmeas hmono
    _ ≤ ENNReal.ofReal c := by
        refine iSup_le fun R => ?_
        have hi : Integrable (fun η : Path d => min (R : ℝ) (dist (η a) (η b) ^ 4))
            (P : Measure (Path d)) := by
          refine (integrable_const (R : ℝ)).mono'
            (truncDist4 (R : ℝ) a b).continuous.aestronglyMeasurable
            (Eventually.of_forall fun η => ?_)
          have h0 : 0 ≤ min (R : ℝ) (dist (η a) (η b) ^ 4) :=
            le_min (Nat.cast_nonneg R) (by positivity)
          rw [Real.norm_eq_abs, abs_of_nonneg h0]
          exact min_le_left _ _
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun η =>
          le_min (Nat.cast_nonneg R) (by positivity))]
        exact ENNReal.ofReal_le_ofReal (hR R)

/-- Weak cluster points of Euler laws obey the stopped Kolmogorov bound of the Euler laws. -/
theorem lintegral_edist_stopped_le_of_mapClusterPt {σ : Vec d → Mat d} {β : Vec d → Vec d}
    {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W) (hσ : Measurable σ)
    (hβ : Measurable β) {Mσ Mβ : ℝ} (hσ0 : 0 ≤ Mσ) (hσb : ∀ y i j, |σ y i j| ≤ Mσ)
    (hβb : ∀ y i, |β y i| ≤ Mβ) (x : Vec d) {hs : ℕ → ℝ≥0} (hpos : ∀ n, 0 < hs n)
    {ks : ℕ → ℕ} {P : ProbabilityMeasure (Path d)}
    (hP : MapClusterPt P atTop (fun n => eulerLaw hW hσ hβ (hs n) (ks n) x)) (T a b : ℝ≥0) :
    ∫⁻ η, edist (η (min a T)) (η (min b T)) ^ (4 : ℝ) ∂(P : Measure (Path d)) ≤
      ENNReal.ofReal (d * (8 * eulerMomentConst d Mσ + 8 * Mβ ^ 4 * (T : ℝ) ^ 2) *
        dist a b ^ 2) := by
  have hC : 0 ≤ (d : ℝ) * (8 * eulerMomentConst d Mσ + 8 * Mβ ^ 4 * (T : ℝ) ^ 2) := by
    have := eulerMomentConst_nonneg d Mσ
    positivity
  refine lintegral_edist_le_of_mapClusterPt hP _ _ (mul_nonneg hC (sq_nonneg _)) fun n => ?_
  have hK := (isKolmogorovProcess_stopped_euler hW hσ hβ hσ0 hσb hβb (hpos n) (ks n) x T)
    |>.kolmogorovCondition a b
  have hXm := measurable_eulerPath (h := hs n) hσ hβ (ks n) x
  have hS := (continuous_stopPath (d := d) T).measurable
  have hc : Measurable fun η : Path d => edist (η a) (η b) ^ (4 : ℝ) :=
    ((continuous_eval_const a).edist (continuous_eval_const b)).measurable.pow_const _
  rw [lintegral_map hc hS] at hK
  have hK' : ∫⁻ η, edist (η (min a T)) (η (min b T)) ^ (4 : ℝ)
      ∂(W.map (eulerPath (hs n) σ β (ks n) x)) ≤
      ENNReal.ofReal (d * (8 * eulerMomentConst d Mσ + 8 * Mβ ^ 4 * (T : ℝ) ^ 2)) *
        edist a b ^ (2 : ℝ) := by
    simpa only [stopPath_apply, Real.coe_toNNReal _ hC, ENNReal.ofReal] using hK
  refine hK'.trans (le_of_eq ?_)
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
    ← ENNReal.ofReal_mul hC, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- A family of path laws from a common starting point with uniform stopped fourth-moment
bounds is tight. -/
theorem isTightMeasureSet_of_stopped_bounds {S : Set (Measure (Path d))} (x : Vec d)
    (hstart : ∀ μ ∈ S, μ {η : Path d | η 0 ∉ ({x} : Set (Vec d))} = 0) (C : ℝ≥0 → ℝ)
    (hC0 : ∀ T, 0 ≤ C T)
    (hC : ∀ μ ∈ S, ∀ T a b : ℝ≥0, ∫⁻ η, edist (η (min a T)) (η (min b T)) ^ (4 : ℝ) ∂μ ≤
      ENNReal.ofReal (C T * dist a b ^ 2)) :
    IsTightMeasureSet S := by
  refine MarkovProcess.ContinuousPath.isTightMeasureSet_of_measure_compl_modulusSet_le
    (alpha := Vec d) (K0 := {x}) isCompact_singleton hstart ?_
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

/-- Steps tending to zero with horizons tending to infinity. -/
theorem exists_euler_steps : ∃ (hs : ℕ → ℝ≥0) (ks : ℕ → ℕ), (∀ n, 0 < hs n) ∧
    Tendsto (fun n => (hs n : ℝ)) atTop (𝓝 0) ∧
      ∀ T : ℝ, ∀ᶠ n in atTop, T ≤ (((ks n : ℝ≥0) * hs n : ℝ≥0) : ℝ) := by
  set hs : ℕ → ℝ≥0 := fun n => (1 / ((n : ℝ) + 1)).toNNReal with hhs
  have hcoe : ∀ n, ((hs n : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := fun n =>
    Real.coe_toNNReal _ (by positivity)
  refine ⟨hs, fun n => (n + 1) ^ 2, fun n => ?_, ?_, fun T => ?_⟩
  · rw [hhs, Real.toNNReal_pos]
    positivity
  · simp_rw [hcoe]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · filter_upwards [eventually_ge_atTop ⌈T⌉₊] with n hn
    have hprod : (((((n + 1) ^ 2 : ℕ) : ℝ≥0) * hs n : ℝ≥0) : ℝ) = (n : ℝ) + 1 := by
      rw [NNReal.coe_mul, hcoe, NNReal.coe_natCast]
      push_cast
      field_simp
    rw [hprod]
    have h1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
    have h2 : (⌈T⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith

/-- Existence from a point with stopped fourth-moment bounds depending only on the dimension,
the coefficient bounds and the horizon. -/
theorem exists_solvesMPLaw_dirac_bounds {σ : Vec d → Mat d} {β : Vec d → Vec d}
    (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ} (hσ0 : 0 ≤ Mσ)
    (hσb : ∀ y i j, |σ y i j| ≤ Mσ) (hβb : ∀ y i, |β y i| ≤ Mβ)
    (hσu : ∀ i j, UniformContinuous fun y => (σ y * (σ y).transpose) i j)
    (hβu : ∀ i, UniformContinuous fun y => β y i) (x : Vec d) :
    ∃ P : Measure (Path d), SolvesMPLaw
        (External.Draft.svGenerator (fun y => σ y * (σ y).transpose) β) (Measure.dirac x) P ∧
      ∀ T a b : ℝ≥0, ∫⁻ η, edist (η (min a T)) (η (min b T)) ^ (4 : ℝ) ∂P ≤
        ENNReal.ofReal (d * (8 * eulerMomentConst d Mσ + 8 * Mβ ^ 4 * (T : ℝ) ^ 2) *
          dist a b ^ 2) := by
  have hW := External.DFGW.isBrownianLaw_independentBrownianPaths d
  obtain ⟨hs, ks, hpos, hlim, hcover⟩ := exists_euler_steps
  obtain ⟨P, hP⟩ := exists_mapClusterPt_eulerLaw hW hσ hβ hσ0 hσb hβb x hpos ks
  exact ⟨P, solvesMPLaw_of_mapClusterPt hW hσ hβ hσ0 hσb hβb hσu hβu x hpos hlim hcover hP,
    fun T a b => lintegral_edist_stopped_le_of_mapClusterPt hW hσ hβ hσ0 hσb hβb x hpos hP T a b⟩

end EinsteinFull.StroockVaradhan
