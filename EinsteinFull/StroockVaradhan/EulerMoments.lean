import EinsteinFull.StroockVaradhan.EulerFrozenMP
import EinsteinFull.StroockVaradhan.FourthMoment

/-!
# Fourth moments of Euler increments

The interval `[s, t]` is refined by the Euler grid: `pₘ = max s (min t ((j₀ + m) h))` with
`j₀ = i(s)`. On each refined step the Euler path moves with frozen coefficients, so a coordinate
increment `X_t - X_s` is a sum of Gaussian steps with bounded past coefficients plus a drift term
bounded by `M_β (t - s)`. The moment bounds for sums of Gaussian steps give
`E (X_t - X_s)ᵢ⁴ ≤ 8 K (t - s)² + 8 (M_β (t - s))⁴`, uniformly in the step `h` and the horizon.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ} {h : ℝ≥0} {σ : Vec d → Mat d} {β : Vec d → Vec d}

theorem eulerIndex_mul_le (hh : 0 < h) (k : ℕ) (s : ℝ≥0) :
    ((eulerIndex h k s : ℕ) : ℝ≥0) * h ≤ s := by
  have hh' : (0 : ℝ) < h := hh
  have h1 : (eulerIndex h k s : ℝ) ≤ s / h :=
    (Nat.cast_le.mpr (eulerIndex_le_floor h k s)).trans (Nat.floor_le (div_nonneg s.2 hh'.le))
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]
  rwa [le_div_iff₀ hh'] at h1

/-- The refinement of `[s, t]` by the Euler grid. -/
noncomputable def eulerGrid (h : ℝ≥0) (k : ℕ) (s t : ℝ≥0) (m : ℕ) : ℝ≥0 :=
  max s (min t (((eulerIndex h k s + m : ℕ) : ℝ≥0) * h))

theorem eulerGrid_zero (hh : 0 < h) (k : ℕ) {s t : ℝ≥0} : eulerGrid h k s t 0 = s :=
  max_eq_left (min_le_of_right_le (by simpa using eulerIndex_mul_le hh k s))

theorem eulerGrid_mono (h : ℝ≥0) (k : ℕ) (s t : ℝ≥0) : Monotone (eulerGrid h k s t) :=
  fun m n hmn => max_le_max le_rfl (min_le_min le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) h.2))

theorem eulerGrid_eq_of_le {k : ℕ} {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ}
    (hm : t ≤ (m : ℝ≥0) * h) : eulerGrid h k s t m = t := by
  have h1 : t ≤ ((eulerIndex h k s + m : ℕ) : ℝ≥0) * h :=
    hm.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) h.2)
  rw [eulerGrid, min_eq_left h1, max_eq_right hst]

/-- The window index of the `m`-th refined step. -/
noncomputable def eulerWin (h : ℝ≥0) (k : ℕ) (s : ℝ≥0) (m : ℕ) : ℕ :=
  min k (eulerIndex h k s + m)

/-- On a nondegenerate refined step the window conditions hold. -/
theorem eulerGrid_window {k : ℕ} {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ}
    (hlt : eulerGrid h k s t m < eulerGrid h k s t (m + 1)) :
    ((eulerWin h k s m : ℕ) : ℝ≥0) * h ≤ eulerGrid h k s t m ∧
      (eulerWin h k s m < k →
        eulerGrid h k s t (m + 1) ≤ ((eulerWin h k s m + 1 : ℕ) : ℝ≥0) * h) := by
  have hle1 : eulerGrid h k s t (m + 1) ≤ ((eulerIndex h k s + (m + 1) : ℕ) : ℝ≥0) * h := by
    by_contra hc
    rw [not_le] at hc
    have h1 : min t (((eulerIndex h k s + (m + 1) : ℕ) : ℝ≥0) * h) <
        max s (min t (((eulerIndex h k s + (m + 1) : ℕ) : ℝ≥0) * h)) :=
      lt_of_le_of_lt (min_le_right _ _) hc
    have h2 : max s (min t (((eulerIndex h k s + (m + 1) : ℕ) : ℝ≥0) * h)) = s := by
      rcases le_total s (min t (((eulerIndex h k s + (m + 1) : ℕ) : ℝ≥0) * h)) with h3 | h3
      · rw [max_eq_right h3] at h1
        exact absurd h1 (lt_irrefl _)
      · exact max_eq_left h3
    have h4 : eulerGrid h k s t (m + 1) ≤ eulerGrid h k s t m := by
      rw [show eulerGrid h k s t (m + 1) =
        max s (min t (((eulerIndex h k s + (m + 1) : ℕ) : ℝ≥0) * h)) from rfl, h2]
      exact le_max_left _ _
    exact absurd hlt (not_lt.mpr h4)
  have hle0 : ((eulerIndex h k s + m : ℕ) : ℝ≥0) * h ≤ eulerGrid h k s t m := by
    by_contra hc
    rw [not_le] at hc
    rcases le_total t (((eulerIndex h k s + m : ℕ) : ℝ≥0) * h) with ht | ht
    · have h1 : t ≤ eulerGrid h k s t m := by
        rw [show eulerGrid h k s t m =
          max s (min t (((eulerIndex h k s + m : ℕ) : ℝ≥0) * h)) from rfl, min_eq_left ht]
        exact le_max_right _ _
      have hle : eulerGrid h k s t (m + 1) ≤ t := max_le hst (min_le_left _ _)
      exact absurd hlt (not_lt.mpr (hle.trans h1))
    · have h1 : ((eulerIndex h k s + m : ℕ) : ℝ≥0) * h ≤ eulerGrid h k s t m := by
        rw [show eulerGrid h k s t m =
          max s (min t (((eulerIndex h k s + m : ℕ) : ℝ≥0) * h)) from rfl, min_eq_right ht]
        exact le_max_right _ _
      exact absurd hc (not_lt.mpr h1)
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) h.2) hle0,
    fun hwk => ?_⟩
  have hw : eulerWin h k s m = eulerIndex h k s + m := by
    unfold eulerWin at hwk ⊢
    rcases le_total k (eulerIndex h k s + m) with hk | hk
    · rw [min_eq_left hk] at hwk
      exact absurd hwk (lt_irrefl _)
    · exact min_eq_right hk
  rw [hw]
  exact hle1

/-- The increment of the Euler path over a refined step. -/
theorem eulerPath_grid_step {k : ℕ} {s t : ℝ≥0} (hst : s ≤ t) (x : Vec d) (γ : Path d)
    (m : ℕ) :
    eulerPath h σ β k x γ (eulerGrid h k s t (m + 1)) - eulerPath h σ β k x γ (eulerGrid h k s t m) =
      (σ (eulerNode h σ β (eulerWin h k s m) x γ)).mulVec
        (γ (eulerGrid h k s t (m + 1)) - γ (eulerGrid h k s t m)) +
      (((eulerGrid h k s t (m + 1) : ℝ≥0) : ℝ) - eulerGrid h k s t m) •
        β (eulerNode h σ β (eulerWin h k s m) x γ) := by
  rcases (eulerGrid_mono h k s t (Nat.le_succ m)).lt_or_eq with hlt | heq
  · obtain ⟨h1, h2⟩ := eulerGrid_window hst hlt
    rw [eulerPath_window (min_le_left _ _ : eulerWin h k s m ≤ k) h1 hlt.le h2 x γ]
    abel
  · rw [heq]
    simp

/-- The coefficient rows of the Gaussian steps of a coordinate of the Euler path. -/
noncomputable def eulerRow (h : ℝ≥0) (σ : Vec d → Mat d) (β : Vec d → Vec d) (k : ℕ)
    (x : Vec d) (s t : ℝ≥0) (i : Fin d) (m : ℕ) (γ : Path d) : Vec d :=
  if ((eulerWin h k s m : ℕ) : ℝ≥0) * h ≤ eulerGrid h k s t m then
    fun l => σ (eulerNode h σ β (eulerWin h k s m) x γ) i l
  else 0

theorem measurable_eulerRow (hσ : Measurable σ) (hβ : Measurable β) (k : ℕ) (x : Vec d)
    (s t : ℝ≥0) (i : Fin d) (m : ℕ) :
    Measurable[pathFiltration d (eulerGrid h k s t m)] (eulerRow h σ β k x s t i m) := by
  unfold eulerRow
  split_ifs with hc
  · have hξ : Measurable[pathFiltration d (eulerGrid h k s t m)]
        (eulerNode h σ β (eulerWin h k s m) x) :=
      (measurable_eulerNode hσ hβ _ x).mono ((pathFiltration d).mono hc) le_rfl
    let : MeasurableSpace (Path d) := pathFiltration d (eulerGrid h k s t m)
    exact measurable_pi_iff.mpr fun l =>
      (continuous_id.matrix_elem i l).measurable.comp (hσ.comp hξ)
  · exact measurable_const

theorem abs_eulerRow_le {Mσ : ℝ} (hσb : ∀ y i j, |σ y i j| ≤ Mσ) (k : ℕ) (x : Vec d)
    (s t : ℝ≥0) (i : Fin d) (m : ℕ) (γ : Path d) (l : Fin d) :
    |eulerRow h σ β k x s t i m γ l| ≤ Mσ := by
  unfold eulerRow
  split_ifs
  · exact hσb _ _ _
  · simpa using (abs_nonneg _).trans (hσb 0 i l)

/-- A coordinate of a refined Euler step is a Gaussian step plus a drift step. -/
theorem eulerPath_grid_step_coord {k : ℕ} {s t : ℝ≥0} (hst : s ≤ t) (x : Vec d) (γ : Path d)
    (i : Fin d) (m : ℕ) :
    (eulerPath h σ β k x γ (eulerGrid h k s t (m + 1)) -
        eulerPath h σ β k x γ (eulerGrid h k s t m)) i =
      dot (eulerRow h σ β k x s t i m γ)
          (γ (eulerGrid h k s t (m + 1)) - γ (eulerGrid h k s t m)) +
        (((eulerGrid h k s t (m + 1) : ℝ≥0) : ℝ) - eulerGrid h k s t m) *
          β (eulerNode h σ β (eulerWin h k s m) x γ) i := by
  rw [eulerPath_grid_step hst x γ m]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  unfold eulerRow
  split_ifs with hc
  · simp [Matrix.mulVec, dotProduct, dot]
  · have heq : eulerGrid h k s t m = eulerGrid h k s t (m + 1) := by
      rcases (eulerGrid_mono h k s t (Nat.le_succ m)).lt_or_eq with hlt | heq
      · exact absurd (eulerGrid_window hst hlt).1 hc
      · exact heq
    rw [heq]
    simp [dot]

/-- A coordinate of the Euler increment is a sum of Gaussian steps plus a drift sum. -/
theorem eulerPath_increment_coord (hh : 0 < h) {k : ℕ} {s t : ℝ≥0} (hst : s ≤ t) (x : Vec d)
    (γ : Path d) (i : Fin d) {N : ℕ} (hN : t ≤ (N : ℝ≥0) * h) :
    (eulerPath h σ β k x γ t - eulerPath h σ β k x γ s) i =
      stepSum (eulerGrid h k s t) (eulerRow h σ β k x s t i) N γ +
        ∑ m ∈ Finset.range N, (((eulerGrid h k s t (m + 1) : ℝ≥0) : ℝ) - eulerGrid h k s t m) *
          β (eulerNode h σ β (eulerWin h k s m) x γ) i := by
  have h0 : eulerGrid h k s t 0 = s := eulerGrid_zero hh k
  have hNt : eulerGrid h k s t N = t := eulerGrid_eq_of_le hst hN
  have htel := Finset.sum_range_sub (fun m => eulerPath h σ β k x γ (eulerGrid h k s t m)) N
  rw [h0, hNt] at htel
  rw [← htel, Finset.sum_apply]
  simp_rw [eulerPath_grid_step_coord hst x γ i]
  rw [Finset.sum_add_distrib, stepSum]

/-- Fourth moments of coordinates of Euler increments, uniformly in the step and the horizon. -/
theorem integral_eulerPath_increment_pow_four_le {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ}
    (hσ0 : 0 ≤ Mσ) (hσb : ∀ y i j, |σ y i j| ≤ Mσ) (hβb : ∀ y i, |β y i| ≤ Mβ) (hh : 0 < h)
    (k : ℕ) (x : Vec d) {s t : ℝ≥0} (hst : s ≤ t) (i : Fin d) :
    ∫ γ, ((eulerPath h σ β k x γ t - eulerPath h σ β k x γ s) i) ^ 4 ∂W ≤
      8 * max (d ^ 3 * gaussFourth * (d * Mσ ^ 4)) (3 * (d * (d * Mσ ^ 2)) ^ 2) *
          ((t : ℝ) - s) ^ 2 + 8 * (Mβ * ((t : ℝ) - s)) ^ 4 := by
  have := hW.1
  have hh' : (0 : ℝ) < h := hh
  set N : ℕ := ⌈(t : ℝ) / h⌉₊ with hNdef
  have hN : t ≤ (N : ℝ≥0) * h := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast, ← div_le_iff₀ hh']
    exact Nat.le_ceil _
  set p := eulerGrid h k s t with hp
  have hp0 : p 0 = s := eulerGrid_zero hh k
  have hpN : p N = t := eulerGrid_eq_of_le hst hN
  set M := stepSum p (eulerRow h σ β k x s t i) N with hM
  obtain ⟨-, hM4, -, hM4b⟩ := stepSum_moments hW (eulerGrid_mono h k s t)
    (fun m => measurable_eulerRow hσ hβ k x s t i m) hσ0
    (fun m γ l => abs_eulerRow_le hσb k x s t i m γ l) N
  have hM4' : Integrable (fun γ => M γ ^ 4) W := hM4
  have hM4b' : ∫ γ, M γ ^ 4 ∂W ≤ max (d ^ 3 * gaussFourth * (d * Mσ ^ 4))
      (3 * (d * (d * Mσ ^ 2)) ^ 2) * ((t : ℝ) - s) ^ 2 := by
    have h1 := hM4b
    rw [eulerGrid_eq_of_le hst hN, eulerGrid_zero hh k] at h1
    exact h1
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hβ0 : 0 ≤ Mβ := (abs_nonneg _).trans (hβb 0 i)
  have hdrift : ∀ γ : Path d, |∑ m ∈ Finset.range N, (((p (m + 1) : ℝ≥0) : ℝ) - p m) *
      β (eulerNode h σ β (eulerWin h k s m) x γ) i| ≤ Mβ * ((t : ℝ) - s) := fun γ => by
    have htel := Finset.sum_range_sub (fun m => ((p m : ℝ≥0) : ℝ)) N
    simp only [hpN, hp0] at htel
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.range N, |(((p (m + 1) : ℝ≥0) : ℝ) - p m) *
          β (eulerNode h σ β (eulerWin h k s m) x γ) i|
        ≤ ∑ m ∈ Finset.range N, (((p (m + 1) : ℝ≥0) : ℝ) - p m) * Mβ :=
          Finset.sum_le_sum fun m _ => by
            have hmono : ((p m : ℝ≥0) : ℝ) ≤ p (m + 1) :=
              NNReal.coe_le_coe.mpr (eulerGrid_mono h k s t (Nat.le_succ m))
            rw [abs_mul, abs_of_nonneg (by linarith)]
            exact mul_le_mul_of_nonneg_left (hβb _ _) (by linarith)
      _ = Mβ * ((t : ℝ) - s) := by rw [← Finset.sum_mul, htel, mul_comm]
  have hpt : ∀ γ : Path d, ((eulerPath h σ β k x γ t - eulerPath h σ β k x γ s) i) ^ 4 ≤
      8 * M γ ^ 4 + 8 * (Mβ * ((t : ℝ) - s)) ^ 4 := fun γ => by
    rw [eulerPath_increment_coord hh hst x γ i hN]
    refine (add_pow_four_le _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
      (by norm_num)))
    have h1 := hdrift γ
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul]
    refine pow_le_pow_left₀ (sq_nonneg _) ?_ 2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hI : Integrable (fun γ : Path d => 8 * M γ ^ 4 + 8 * (Mβ * ((t : ℝ) - s)) ^ 4) W :=
    (hM4'.const_mul 8).add (integrable_const _)
  calc ∫ γ, ((eulerPath h σ β k x γ t - eulerPath h σ β k x γ s) i) ^ 4 ∂W
      ≤ ∫ γ, (8 * M γ ^ 4 + 8 * (Mβ * ((t : ℝ) - s)) ^ 4) ∂W :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun γ => by positivity) hI
          (Filter.Eventually.of_forall hpt)
    _ = 8 * ∫ γ, M γ ^ 4 ∂W + 8 * (Mβ * ((t : ℝ) - s)) ^ 4 := by
        rw [integral_add (hM4'.const_mul 8) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ 8 * max (d ^ 3 * gaussFourth * (d * Mσ ^ 4)) (3 * (d * (d * Mσ ^ 2)) ^ 2) *
          ((t : ℝ) - s) ^ 2 + 8 * (Mβ * ((t : ℝ) - s)) ^ 4 := by
        have := mul_le_mul_of_nonneg_left hM4b' (by norm_num : (0 : ℝ) ≤ 8)
        linarith

end EinsteinFull.StroockVaradhan
