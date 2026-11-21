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

end EinsteinFull.StroockVaradhan
