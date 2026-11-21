import EinsteinFull.StroockVaradhan.EulerMoments
import Mathlib.Probability.Process.Kolmogorov

/-!
# The Kolmogorov condition for stopped Euler laws

The fourth moment bound for Euler increments gives
`E ‖X_t - X_s‖⁴ ≤ d (8 K (t - s)² + 8 (M_β (t - s))⁴)` for the supremum norm. For the law of the
Euler path stopped at a horizon `T` this is at most `C_T |t - s|²` with
`C_T = d (8 K + 8 M_β⁴ T²)`, uniformly in the step and the number of steps: the coordinate process
of the stopped law is a Kolmogorov process with exponents `4` and `2`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ} {h : ℝ≥0} {σ : Vec d → Mat d} {β : Vec d → Vec d}

theorem norm_pow_four_le_sum (v : Vec d) : ‖v‖ ^ 4 ≤ ∑ i, v i ^ 4 := by
  rcases isEmpty_or_nonempty (Fin d) with hemp | hne
  · have h0 : ‖v‖ ≤ 0 := (pi_norm_le_iff_of_nonneg le_rfl).mpr fun i => (hemp.false i).elim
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

end EinsteinFull.StroockVaradhan
