import EinsteinFull.StroockVaradhan.EulerMP
import Mathlib.MeasureTheory.Function.Floor

/-!
# The frozen martingale problem of the Euler scheme

Along the `k`-th Euler path the generator at time `u` is frozen at the last grid position
`ξ_{i(u)}`, `i(u) = min k ⌊u / h⌋`. For every `s ≤ t` and every past event `B` at time `s`,
`∫_B (f(X_t) - f(X_s) - ∫ₛᵗ L_{ξ_{i(u)}} f(X_u) du) dW = 0`: on windows inside one step this is the
frozen identity of `EulerMP`, the frozen generator along the path agrees with the one of the
window except at the right end point, and the identity is additive over consecutive windows.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ} {h : ℝ≥0} {σ : Vec d → Mat d} {β : Vec d → Vec d}

/-- The index of the last grid time before `u`, capped at `k`. -/
noncomputable def eulerIndex (h : ℝ≥0) (k : ℕ) (u : ℝ) : ℕ := min k ⌊u / h⌋₊

theorem measurable_eulerIndex (h : ℝ≥0) (k : ℕ) : Measurable (eulerIndex h k) :=
  (measurable_of_countable fun n : ℕ => min k n).comp
    (Nat.measurable_floor.comp (measurable_id.div_const _))

theorem eulerIndex_of_mem (hh : 0 < h) {j k : ℕ} (hjk : j < k) {u : ℝ}
    (h1 : (((j : ℝ≥0) * h : ℝ≥0) : ℝ) ≤ u) (h2 : u < ((((j + 1 : ℕ) : ℝ≥0) * h : ℝ≥0) : ℝ)) :
    eulerIndex h k u = j := by
  have hh' : (0 : ℝ) < h := hh
  have hfl : ⌊u / h⌋₊ = j := by
    push_cast at h1 h2
    rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) h1) hh'.le)]
    constructor
    · rw [le_div_iff₀ hh']
      exact h1
    · rw [div_lt_iff₀ hh']
      exact h2
  rw [eulerIndex, hfl, min_eq_right hjk.le]

theorem eulerIndex_of_ge (hh : 0 < h) {k : ℕ} {u : ℝ} (h1 : (((k : ℝ≥0) * h : ℝ≥0) : ℝ) ≤ u) :
    eulerIndex h k u = k := by
  have hh' : (0 : ℝ) < h := hh
  push_cast at h1
  have hk : k ≤ ⌊u / h⌋₊ := by
    rw [Nat.le_floor_iff (div_nonneg (le_trans (by positivity) h1) hh'.le), le_div_iff₀ hh']
    exact h1
  rw [eulerIndex, min_eq_left hk]

theorem eulerIndex_le_floor (h : ℝ≥0) (k : ℕ) (u : ℝ) : eulerIndex h k u ≤ ⌊u / h⌋₊ :=
  min_le_right _ _

/-- The frozen generator along the Euler path. -/
noncomputable def eulerGenAlong (h : ℝ≥0) (σ : Vec d → Mat d) (β : Vec d → Vec d) (k : ℕ)
    (x : Vec d) (f : Vec d → ℝ) (γ : Path d) (u : ℝ) : ℝ :=
  frozenGen σ β (eulerNode h σ β (eulerIndex h k u) x γ) f (eulerPath h σ β k x γ u.toNNReal)

theorem measurable_eulerGenAlong (hσ : Measurable σ) (hβ : Measurable β) (k : ℕ) (x : Vec d)
    {f : Vec d → ℝ} {m : ℝ} (hf : BoundedC2 m f) :
    Measurable fun p : Path d × ℝ => eulerGenAlong h σ β k x f p.1 p.2 := by
  have hN : Measurable fun q : Path d × ℕ => eulerNode h σ β q.2 x q.1 :=
    measurable_from_prod_countable_left fun j =>
      (measurable_eulerNode hσ hβ j x).mono ((pathFiltration d).le _) le_rfl
  have hXm : Measurable (eulerPath h σ β k x) := measurable_eulerPath hσ hβ k x
  have e : (fun p : Path d × ℝ => eulerGenAlong h σ β k x f p.1 p.2) =
      (fun q : Vec d × Vec d => frozenGen σ β q.1 f q.2) ∘ (fun p : Path d × ℝ =>
        ((fun q : Path d × ℕ => eulerNode h σ β q.2 x q.1) (p.1, eulerIndex h k p.2),
          eulerPath h σ β k x p.1 p.2.toNNReal)) := rfl
  rw [e]
  exact (measurable_frozenGen hσ hβ hf).comp ((hN.comp (measurable_fst.prodMk
    ((measurable_eulerIndex h k).comp measurable_snd))).prodMk
    (continuous_eval.measurable.comp ((hXm.comp measurable_fst).prodMk
      (measurable_real_toNNReal.comp measurable_snd))))

end EinsteinFull.StroockVaradhan
