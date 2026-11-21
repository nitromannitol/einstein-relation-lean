import EinsteinFull.StroockVaradhan.EulerMoments
import Mathlib.Probability.Process.Kolmogorov
import MarkovProcess.Continuity.PathTightness
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# The Kolmogorov condition for stopped Euler laws

The fourth moment bound for Euler increments gives
`E ‖X_t - X_s‖⁴ ≤ d (8 K (t - s)² + 8 (M_β (t - s))⁴)` for the supremum norm. For the law of the
Euler path stopped at a horizon `T` this is at most `C_T |t - s|²` with
`C_T = d (8 K + 8 M_β⁴ T²)`, uniformly in the step and the number of steps: the coordinate process
of the stopped law is a Kolmogorov process with exponents `4` and `2`. Since stopping at `T` does
not change the oscillation on `[0, T]`, the quantitative Kolmogorov–Chentsov modulus estimate makes
the Euler laws from a fixed starting point tight (`isTightMeasureSet_euler`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ} {h : ℝ≥0} {σ : Vec d → Mat d} {β : Vec d → Vec d}

theorem norm_pow_four_le_sum (v : Vec d) : ‖v‖ ^ 4 ≤ ∑ i, v i ^ 4 := by
  rcases isEmpty_or_nonempty (Fin d) with hemp | hne
  · have h0 : ‖v‖ ≤ 0 := (pi_norm_le_iff_of_nonneg le_rfl).mpr fun i => IsEmpty.elim hemp i
    have : ‖v‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [this]
    simp
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|)
      Finset.univ_nonempty
    have hle : ‖v‖ ≤ |v i₀| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact hi₀ i (Finset.mem_univ i)
    have h1 : ‖v‖ ^ 4 ≤ |v i₀| ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hle 4
    have h2 : |v i₀| ^ 4 = v i₀ ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [h2] at h1
    exact h1.trans (Finset.single_le_sum (f := fun i => v i ^ 4)
      (fun i _ => by positivity) (Finset.mem_univ i₀))

/-- Coordinates of Euler increments have integrable fourth powers. -/
theorem integrable_eulerPath_increment_pow_four {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ}
    (hσ0 : 0 ≤ Mσ) (hσb : ∀ y i j, |σ y i j| ≤ Mσ) (hβb : ∀ y i, |β y i| ≤ Mβ) (hh : 0 < h)
    (k : ℕ) (x : Vec d) {s t : ℝ≥0} (hst : s ≤ t) (i : Fin d) :
    Integrable (fun γ => ((eulerPath h σ β k x γ t - eulerPath h σ β k x γ s) i) ^ 4) W := by
  have := hW.1
  have hh' : (0 : ℝ) < h := hh
  set N : ℕ := ⌈(t : ℝ) / h⌉₊ with hNdef
  have hN : t ≤ (N : ℝ≥0) * h := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast, ← div_le_iff₀ hh']
    exact Nat.le_ceil _
  obtain ⟨-, hM4, -, -⟩ := stepSum_moments hW (eulerGrid_mono h k s t)
    (fun m => measurable_eulerRow hσ hβ k x s t i m) hσ0
    (fun m γ l => abs_eulerRow_le hσb k x s t i m γ l) N
  have hXm : ∀ r, Measurable fun γ : Path d => eulerPath h σ β k x γ r := fun r =>
    (measurable_eulerPath_apply hσ hβ x k r).mono ((pathFiltration d).le r) le_rfl
  have hmeas : Measurable fun γ : Path d =>
      ((eulerPath h σ β k x γ t - eulerPath h σ β k x γ s) i) ^ 4 :=
    ((measurable_pi_apply i).comp ((hXm t).sub (hXm s))).pow_const 4
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hβ0 : 0 ≤ Mβ := (abs_nonneg _).trans (hβb 0 i)
  refine ((hM4.const_mul 8).add (integrable_const (8 * (Mβ * ((t : ℝ) - s)) ^ 4))).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun γ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [eulerPath_increment_coord hh hst x γ i hN]
  refine (add_pow_four_le _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (by norm_num)))
  have htel := Finset.sum_range_sub (fun m => ((eulerGrid h k s t m : ℝ≥0) : ℝ)) N
  simp only [eulerGrid_eq_of_le hst hN, eulerGrid_zero hh k] at htel
  have hdrift : |∑ m ∈ Finset.range N, (((eulerGrid h k s t (m + 1) : ℝ≥0) : ℝ) -
      eulerGrid h k s t m) * β (eulerNode h σ β (eulerWin h k s m) x γ) i| ≤
      Mβ * ((t : ℝ) - s) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.range N, |(((eulerGrid h k s t (m + 1) : ℝ≥0) : ℝ) -
          eulerGrid h k s t m) * β (eulerNode h σ β (eulerWin h k s m) x γ) i|
        ≤ ∑ m ∈ Finset.range N, (((eulerGrid h k s t (m + 1) : ℝ≥0) : ℝ) -
            eulerGrid h k s t m) * Mβ :=
          Finset.sum_le_sum fun m _ => by
            have hmono : ((eulerGrid h k s t m : ℝ≥0) : ℝ) ≤ eulerGrid h k s t (m + 1) :=
              NNReal.coe_le_coe.mpr (eulerGrid_mono h k s t (Nat.le_succ m))
            rw [abs_mul, abs_of_nonneg (by linarith)]
            exact mul_le_mul_of_nonneg_left (hβb _ _) (by linarith)
      _ = Mβ * ((t : ℝ) - s) := by rw [← Finset.sum_mul, htel, mul_comm]
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul]
  refine pow_le_pow_left₀ (sq_nonneg _) ?_ 2
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hdrift 2

theorem edist_rpow_four_le (a b : Vec d) :
    edist a b ^ (4 : ℝ) ≤ ENNReal.ofReal (∑ i, (b - a) i ^ 4) := by
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, dist_eq_norm, ← norm_neg,
    neg_sub]
  exact norm_pow_four_le_sum (b - a)

/-- The Kolmogorov moment of Euler increments in the supremum norm. -/
theorem lintegral_edist_eulerPath_le {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ}
    (hσ0 : 0 ≤ Mσ) (hσb : ∀ y i j, |σ y i j| ≤ Mσ) (hβb : ∀ y i, |β y i| ≤ Mβ) (hh : 0 < h)
    (k : ℕ) (x : Vec d) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫⁻ γ, edist (eulerPath h σ β k x γ s) (eulerPath h σ β k x γ t) ^ (4 : ℝ) ∂W ≤
      ENNReal.ofReal (d * (8 * max (d ^ 3 * gaussFourth * (d * Mσ ^ 4))
        (3 * (d * (d * Mσ ^ 2)) ^ 2) * ((t : ℝ) - s) ^ 2 + 8 * (Mβ * ((t : ℝ) - s)) ^ 4)) := by
  have hi := fun i => integrable_eulerPath_increment_pow_four hW hσ hβ hσ0 hσb hβb hh k x hst i
  have hsum : Integrable (fun γ => ∑ i, ((eulerPath h σ β k x γ t -
      eulerPath h σ β k x γ s) i) ^ 4) W := integrable_finsetSum _ fun i _ => hi i
  calc ∫⁻ γ, edist (eulerPath h σ β k x γ s) (eulerPath h σ β k x γ t) ^ (4 : ℝ) ∂W
      ≤ ∫⁻ γ, ENNReal.ofReal (∑ i, ((eulerPath h σ β k x γ t -
          eulerPath h σ β k x γ s) i) ^ 4) ∂W :=
        lintegral_mono fun γ => edist_rpow_four_le _ _
    _ = ENNReal.ofReal (∫ γ, ∑ i, ((eulerPath h σ β k x γ t -
          eulerPath h σ β k x γ s) i) ^ 4 ∂W) :=
        (ofReal_integral_eq_lintegral_ofReal hsum
          (Filter.Eventually.of_forall fun γ => Finset.sum_nonneg fun i _ => by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_finsetSum _ fun i _ => hi i]
        calc ∑ i, ∫ γ, ((eulerPath h σ β k x γ t - eulerPath h σ β k x γ s) i) ^ 4 ∂W
            ≤ ∑ _i : Fin d, (8 * max (d ^ 3 * gaussFourth * (d * Mσ ^ 4))
                (3 * (d * (d * Mσ ^ 2)) ^ 2) * ((t : ℝ) - s) ^ 2 + 8 * (Mβ * ((t : ℝ) - s)) ^ 4) :=
              Finset.sum_le_sum fun i _ =>
                integral_eulerPath_increment_pow_four_le hW hσ hβ hσ0 hσb hβb hh k x hst i
          _ = _ := by simp; ring

/-- The path stopped at the horizon `T`. -/
def stopPath (T : ℝ≥0) (η : Path d) : Path d :=
  ⟨fun t => η (min t T), η.continuous.comp (continuous_id.min continuous_const)⟩

@[simp] theorem stopPath_apply (T : ℝ≥0) (η : Path d) (t : ℝ≥0) :
    stopPath T η t = η (min t T) := rfl

theorem continuous_stopPath (T : ℝ≥0) : Continuous (stopPath (d := d) T) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact continuous_eval.comp (continuous_fst.prodMk
    ((continuous_snd.min continuous_const)))

/-- The constant of the fourth moment bound. -/
noncomputable def eulerMomentConst (d : ℕ) (Mσ : ℝ) : ℝ :=
  max (d ^ 3 * gaussFourth * (d * Mσ ^ 4)) (3 * (d * (d * Mσ ^ 2)) ^ 2)

theorem eulerMomentConst_nonneg (d : ℕ) (Mσ : ℝ) : 0 ≤ eulerMomentConst d Mσ :=
  le_max_of_le_right (by positivity)

theorem kolmogorov_real_bound {K Mβ T Δ D : ℝ} (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔD : Δ ≤ D)
    (hΔT : Δ ≤ T) (dd : ℝ) (hd : 0 ≤ dd) :
    dd * (8 * K * Δ ^ 2 + 8 * (Mβ * Δ) ^ 4) ≤ dd * (8 * K + 8 * Mβ ^ 4 * T ^ 2) * D ^ 2 := by
  have hD0 : 0 ≤ D := hΔ0.trans hΔD
  have h2 : Δ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hΔ0 hΔD 2
  have hT2 : Δ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hΔ0 hΔT 2
  have h4 : Δ ^ 4 ≤ T ^ 2 * D ^ 2 := by
    rw [show Δ ^ 4 = Δ ^ 2 * Δ ^ 2 by ring]
    exact mul_le_mul hT2 h2 (sq_nonneg _) (sq_nonneg _)
  have hM4 : 0 ≤ Mβ ^ 4 := by positivity
  have e : (Mβ * Δ) ^ 4 = Mβ ^ 4 * Δ ^ 4 := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left h4 hM4
  have := mul_le_mul_of_nonneg_left h2 hK
  calc dd * (8 * K * Δ ^ 2 + 8 * (Mβ ^ 4 * Δ ^ 4))
      ≤ dd * ((8 * K + 8 * Mβ ^ 4 * T ^ 2) * D ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hd
    _ = dd * (8 * K + 8 * Mβ ^ 4 * T ^ 2) * D ^ 2 := by ring

/-- The coordinate process of the stopped Euler law is a Kolmogorov process with exponents `4`
and `2`, with a constant depending only on the dimension, the coefficient bounds and the
horizon. -/
theorem isKolmogorovProcess_stopped_euler {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ}
    (hσ0 : 0 ≤ Mσ) (hσb : ∀ y i j, |σ y i j| ≤ Mσ) (hβb : ∀ y i, |β y i| ≤ Mβ) (hh : 0 < h)
    (k : ℕ) (x : Vec d) (T : ℝ≥0) :
    IsKolmogorovProcess (fun (t : ℝ≥0) (η : Path d) => η t)
      ((W.map (eulerPath h σ β k x)).map (stopPath T)) 4 2
      (Real.toNNReal (d * (8 * eulerMomentConst d Mσ + 8 * Mβ ^ 4 * (T : ℝ) ^ 2))) where
  measurablePair s t :=
    ((continuous_eval_const s).prodMk (continuous_eval_const t)).borel_measurable
  kolmogorovCondition s t := by
    have := hW.1
    have hXm := measurable_eulerPath (h := h) hσ hβ k x
    have hS := (continuous_stopPath (d := d) T).measurable
    have hcont : ∀ a b : ℝ≥0, Measurable fun η : Path d => edist (η a) (η b) ^ (4 : ℝ) :=
      fun a b => ((continuous_eval_const a).edist (continuous_eval_const b)).measurable.pow_const _
    have hc2 : Measurable fun η : Path d => edist (stopPath T η s) (stopPath T η t) ^ (4 : ℝ) :=
      (hcont s t).comp hS
    rw [lintegral_map (hcont s t) hS, lintegral_map hc2 hXm]
    simp only [stopPath_apply]
    have key : ∀ a b : ℝ≥0, a ≤ b →
        ∫⁻ γ, edist (eulerPath h σ β k x γ (min a T)) (eulerPath h σ β k x γ (min b T)) ^ (4 : ℝ)
          ∂W ≤ (Real.toNNReal (d * (8 * eulerMomentConst d Mσ + 8 * Mβ ^ 4 * (T : ℝ) ^ 2)) :
            ℝ≥0∞) * edist a b ^ (2 : ℝ) := by
      intro a b hab
      have hmin : min a T ≤ min b T := min_le_min_right T hab
      refine (lintegral_edist_eulerPath_le hW hσ hβ hσ0 hσb hβb hh k x hmin).trans ?_
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
        ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by
          have := eulerMomentConst_nonneg d Mσ
          positivity), ← ENNReal.ofReal_mul (by
          have := eulerMomentConst_nonneg d Mσ
          positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
      have hΔ0 : (0 : ℝ) ≤ ((min b T : ℝ≥0) : ℝ) - ((min a T : ℝ≥0) : ℝ) := by
        have : ((min a T : ℝ≥0) : ℝ) ≤ ((min b T : ℝ≥0) : ℝ) := by exact_mod_cast hmin
        linarith
      have hΔD : ((min b T : ℝ≥0) : ℝ) - ((min a T : ℝ≥0) : ℝ) ≤ (b : ℝ) - a := by
        rw [NNReal.coe_min, NNReal.coe_min]
        rcases le_total (b : ℝ) T with hb | hb <;> rcases le_total (a : ℝ) T with ha | ha <;>
          simp only [min_eq_left, min_eq_right, ha, hb] <;> linarith
      have hΔT : ((min b T : ℝ≥0) : ℝ) - ((min a T : ℝ≥0) : ℝ) ≤ T := by
        have h1 : ((min b T : ℝ≥0) : ℝ) ≤ T := by exact_mod_cast min_le_right b T
        have h2 : (0 : ℝ) ≤ ((min a T : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
        linarith
      have hdist : dist a b ^ (2 : ℝ) = ((b : ℝ) - a) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, NNReal.dist_eq,
          abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [hdist]
      exact kolmogorov_real_bound (eulerMomentConst_nonneg d Mσ) hΔ0 hΔD hΔT d (Nat.cast_nonneg d)
    rcases le_total s t with hst | hts
    · exact key s t hst
    · have h1 := key t s hts
      simp_rw [edist_comm (eulerPath h σ β k x _ (min s T))]
      rw [edist_comm s t]
      exact h1
  p_pos := by norm_num
  q_pos := by norm_num

theorem eulerPath_apply_zero (k : ℕ) (x : Vec d) (γ : Path d) : eulerPath h σ β k x γ 0 = x := by
  rw [eulerPath_apply_of_le (Nat.zero_le k) (zero_le : (0 : ℝ≥0) ≤ _) x γ, eulerPath_zero_apply]
  simp

theorem stopPath_preimage_modulusSet (T : ℝ≥0) (δ r : ℝ≥0∞) :
    stopPath (d := d) T ⁻¹' MarkovProcess.ContinuousPath.modulusSet (alpha := Vec d) T δ r =
      MarkovProcess.ContinuousPath.modulusSet (alpha := Vec d) T δ r := by
  ext η
  simp only [Set.mem_preimage, MarkovProcess.ContinuousPath.modulusSet, Set.mem_ofPred_eq]
  constructor
  · intro hη a b ha hb hab
    have h := hη a b ha hb hab
    simpa [stopPath_apply, min_eq_left ha, min_eq_left hb] using h
  · intro hη a b ha hb hab
    simpa [stopPath_apply, min_eq_left ha, min_eq_left hb] using hη a b ha hb hab

/-- The Euler laws from a fixed starting point are tight, uniformly in the step and the number of
steps. -/
theorem isTightMeasureSet_euler {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ} (hσ0 : 0 ≤ Mσ)
    (hσb : ∀ y i j, |σ y i j| ≤ Mσ) (hβb : ∀ y i, |β y i| ≤ Mβ) (x : Vec d) :
    IsTightMeasureSet {μ : Measure (Path d) |
      ∃ h : ℝ≥0, 0 < h ∧ ∃ k : ℕ, μ = W.map (eulerPath h σ β k x)} := by
  refine MarkovProcess.ContinuousPath.isTightMeasureSet_of_measure_compl_modulusSet_le
    (alpha := Vec d) (K0 := {x}) isCompact_singleton ?_ ?_
  · rintro μ ⟨h, hh, k, rfl⟩
    have hm : MeasurableSet {ω : Path d | ω 0 ∉ ({x} : Set (Vec d))} :=
      (measurableSet_singleton x).compl.preimage (continuous_eval_const 0).measurable
    rw [Measure.map_apply (measurable_eulerPath hσ hβ k x) hm]
    have he : eulerPath h σ β k x ⁻¹' {ω : Path d | ω 0 ∉ ({x} : Set (Vec d))} = ∅ := by
      ext γ
      simp [eulerPath_apply_zero]
    rw [he, measure_empty]
  · intro T r hr eps heps
    obtain ⟨δ, hδ, hbound⟩ := MarkovProcess.ContinuousPath.exists_measure_compl_modulusSet_le
      (alpha := Vec d) (p := 4) (q := 2)
      (M := Real.toNNReal (d * (8 * eulerMomentConst d Mσ + 8 * Mβ ^ 4 * (T : ℝ) ^ 2)))
      (gamma := 1 / 8) (by norm_num) (by norm_num) (by norm_num) T hr heps
    refine ⟨δ, hδ, ?_⟩
    rintro μ ⟨h, hh, k, rfl⟩
    have hK := isKolmogorovProcess_stopped_euler hW hσ hβ hσ0 hσb hβb hh k x T
    have hb := hbound _ hK
    rw [Measure.map_apply (continuous_stopPath T).measurable
      (MarkovProcess.ContinuousPath.measurableSet_modulusSet T δ r).compl, Set.preimage_compl,
      stopPath_preimage_modulusSet] at hb
    exact hb

/-- The Euler law as a probability measure. -/
noncomputable def eulerLaw {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    (hσ : Measurable σ) (hβ : Measurable β) (h : ℝ≥0) (k : ℕ) (x : Vec d) :
    ProbabilityMeasure (Path d) :=
  ⟨W.map (eulerPath h σ β k x), ⟨by
    have := hW.1
    rw [Measure.map_apply (measurable_eulerPath hσ hβ k x) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩⟩

/-- Every sequence of Euler laws with positive steps has a cluster point in the weak topology
(Prokhorov's theorem). -/
theorem exists_mapClusterPt_eulerLaw {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ} (hσ0 : 0 ≤ Mσ)
    (hσb : ∀ y i j, |σ y i j| ≤ Mσ) (hβb : ∀ y i, |β y i| ≤ Mβ) (x : Vec d) {hs : ℕ → ℝ≥0}
    (hpos : ∀ n, 0 < hs n) (ks : ℕ → ℕ) :
    ∃ P : ProbabilityMeasure (Path d), MapClusterPt P Filter.atTop
      (fun n => eulerLaw hW hσ hβ (hs n) (ks n) x) := by
  have := hW.1
  set S : Set (ProbabilityMeasure (Path d)) :=
    Set.range fun n => eulerLaw hW hσ hβ (hs n) (ks n) x with hS
  have hT : IsTightMeasureSet {((μ : ProbabilityMeasure (Path d)) : Measure (Path d)) | μ ∈ S} := by
    refine (isTightMeasureSet_euler hW hσ hβ hσ0 hσb hβb x).subset ?_
    rintro _ ⟨μ, ⟨n, rfl⟩, rfl⟩
    exact ⟨hs n, hpos n, ks n, rfl⟩
  obtain ⟨P, -, hP⟩ := (isCompact_closure_of_isTightMeasureSet hT).exists_mapClusterPt
    (f := Filter.atTop) (u := fun n => eulerLaw hW hσ hβ (hs n) (ks n) x)
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.univ_mem' fun n =>
      subset_closure ⟨n, rfl⟩)))
  exact ⟨P, hP⟩

/-- A function whose integral vanishes on every event of a sub-σ-algebra integrates to zero
against every bounded function measurable for that sub-σ-algebra. -/
theorem integral_mul_eq_zero_of_setIntegral_eq_zero {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀) {Ψ H : Ω → ℝ} (hΨ : Integrable Ψ μ)
    (hH : StronglyMeasurable[m] H) {C : ℝ} (hC : ∀ ω, |H ω| ≤ C)
    (h0 : ∀ B, MeasurableSet[m] B → ∫ ω in B, Ψ ω ∂μ = 0) : ∫ ω, H ω * Ψ ω ∂μ = 0 := by
  have hce : (fun _ => (0 : ℝ)) =ᵐ[μ] μ[Ψ | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hΨ (fun s _ _ => integrableOn_zero)
      (fun s hs _ => ?_) aestronglyMeasurable_const
    rw [h0 s hs]
    simp
  have hHm : StronglyMeasurable H := hH.mono hm
  have hHΨ : Integrable (H * Ψ) μ :=
    hΨ.bdd_mul hHm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
  have h1 := condExp_mul_of_stronglyMeasurable_left hH hHΨ hΨ
  have h2 : ∫ ω, H ω * Ψ ω ∂μ = ∫ ω, (μ[H * Ψ | m]) ω ∂μ := (integral_condExp hm).symm
  rw [h2, integral_congr_ae h1]
  refine (integral_congr_ae (hce.mono fun ω hω => ?_)).trans (integral_zero _ _)
  simp only [Pi.mul_apply, ← hω, mul_zero]

/-- The frozen martingale identity of the Euler law against bounded past weights. -/
theorem integral_euler_law_mul {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ} (hσb : ∀ y i j, |σ y i j| ≤ Mσ)
    (hβb : ∀ y i, |β y i| ≤ Mβ) (hh : 0 < h) (k : ℕ) (x : Vec d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) {s t : ℝ≥0} (hst : s ≤ t)
    {H : Path d → ℝ} (hH : StronglyMeasurable[pathFiltration d s] H) {C : ℝ}
    (hC : ∀ η, |H η| ≤ C) :
    ∫ η, H η * (f (η t) - f (η s) - ∫ u in Ioc (s : ℝ) t, frozenGenPath h σ β k f η u)
      ∂(W.map (eulerPath h σ β k x)) = 0 := by
  have := hW.1
  have : IsProbabilityMeasure (W.map (eulerPath h σ β k x)) :=
    ⟨by rw [Measure.map_apply (measurable_eulerPath hσ hβ k x) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  obtain ⟨m, hm⟩ := (allDerivBounded_of_hasCompactSupport hf hc).boundedC2
  set K : ℝ := ((1 / 2) * (d * (d * (d * (Mσ * Mσ)))) + d * Mβ) * m with hK
  have hFm := measurable_frozenGenPath (h := h) hσ hβ k hm
  have hTm : Measurable fun η : Path d => ∫ u in Ioc (s : ℝ) t, frozenGenPath h σ β k f η u :=
    (hFm.stronglyMeasurable.integral_prod_right').measurable
  have hfm : ∀ r : ℝ≥0, Measurable fun η : Path d => f (η r) := fun r =>
    hf.continuous.measurable.comp (continuous_eval_const r).measurable
  have hΨm : Measurable fun η : Path d => f (η t) - f (η s) -
      ∫ u in Ioc (s : ℝ) t, frozenGenPath h σ β k f η u := ((hfm t).sub (hfm s)).sub hTm
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hΨb : ∀ η : Path d, ‖f (η t) - f (η s) -
      ∫ u in Ioc (s : ℝ) t, frozenGenPath h σ β k f η u‖ ≤ m + m + K * ((t : ℝ) - s) := by
    intro η
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (s : ℝ) t)
      (f := fun u => frozenGenPath h σ β k f η u) (C := K) measure_Ioc_lt_top
      (fun u _ => by rw [Real.norm_eq_abs]; exact abs_frozenGen_le hσb hβb hm _ _)
    rw [Real.volume_real_Ioc_of_le hst'] at h1
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ?_ ?_)) h1)
    · rw [Real.norm_eq_abs]; exact hm.abs_le _
    · rw [Real.norm_eq_abs]; exact hm.abs_le _
  have hΨ : Integrable (fun η : Path d => f (η t) - f (η s) -
      ∫ u in Ioc (s : ℝ) t, frozenGenPath h σ β k f η u) (W.map (eulerPath h σ β k x)) :=
    (integrable_const _).mono' hΨm.aestronglyMeasurable (Filter.Eventually.of_forall hΨb)
  exact integral_mul_eq_zero_of_setIntegral_eq_zero ((pathFiltration d).le s) hΨ hH hC
    fun B hB => setIntegral_euler_law hW hσ hβ hσb hβb hh k x hf hc hst hB

end EinsteinFull.StroockVaradhan
