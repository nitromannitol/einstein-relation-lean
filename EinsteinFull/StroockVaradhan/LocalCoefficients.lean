import EinsteinFull.StroockVaradhan.LinearTransport
import EinsteinFull.StroockVaradhan.Mollifier

/-!
# Localized coefficients

The coordinatewise clamp `π` onto the closed cube of radius `r` around `y₀` is `1`-Lipschitz for
the supremum norm and the identity on the cube. For a continuous diffusion matrix `a`, the
clamped matrix `a ∘ π` agrees with `a` on the cube, is uniformly continuous, and is uniformly
within `ε` of `a(y₀)` when `r` is small.
-/

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The coordinatewise clamp onto the closed cube of radius `r` around `y₀`. -/
def clampCube (y₀ : Vec d) (r : ℝ) (y : Vec d) : Vec d :=
  fun i => max (y₀ i - r) (min (y₀ i + r) (y i))

theorem abs_max_min_sub_le (a b x y : ℝ) :
    |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  have h1 : |min b x - min b y| ≤ |x - y| := abs_min_sub_min_le_max b x b y |>.trans (by simp)
  exact (abs_max_sub_max_le_max a (min b x) a (min b y)).trans (by simpa using h1)

theorem dist_clampCube_le (y₀ : Vec d) (r : ℝ) (y z : Vec d) :
    dist (clampCube y₀ r y) (clampCube y₀ r z) ≤ dist y z := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  rw [Real.dist_eq]
  exact (abs_max_min_sub_le _ _ _ _).trans ((Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist y z i))

theorem lipschitzWith_clampCube (y₀ : Vec d) (r : ℝ) : LipschitzWith 1 (clampCube y₀ r) :=
  LipschitzWith.of_dist_le_mul fun y z => by
    simpa using dist_clampCube_le y₀ r y z

theorem continuous_clampCube (y₀ : Vec d) (r : ℝ) : Continuous (clampCube y₀ r) :=
  (lipschitzWith_clampCube y₀ r).continuous

theorem clampCube_mem_closedBall (y₀ : Vec d) {r : ℝ} (hr : 0 ≤ r) (y : Vec d) :
    clampCube y₀ r y ∈ closedBall y₀ r := by
  rw [mem_closedBall, dist_pi_le_iff hr]
  intro i
  rw [Real.dist_eq, abs_le]
  simp only [clampCube]
  constructor
  · have := le_max_left (y₀ i - r) (min (y₀ i + r) (y i))
    linarith
  · have h1 : max (y₀ i - r) (min (y₀ i + r) (y i)) ≤ y₀ i + r :=
      max_le (by linarith) (min_le_left _ _)
    linarith

theorem clampCube_of_mem {y₀ : Vec d} {r : ℝ} {y : Vec d} (hy : y ∈ closedBall y₀ r) :
    clampCube y₀ r y = y := by
  rw [mem_closedBall, dist_pi_le_iff (dist_nonneg.trans hy)] at hy
  funext i
  have hi := hy i
  rw [Real.dist_eq, abs_le] at hi
  simp only [clampCube]
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The entries of the clamped matrix are uniformly continuous. -/
theorem uniformContinuous_comp_clampCube {a : Vec d → Mat d} (ha : Continuous a) (y₀ : Vec d)
    {r : ℝ} (hr : 0 ≤ r) (i j : Fin d) : UniformContinuous fun y => a (clampCube y₀ r y) i j := by
  have haij : Continuous fun y => a y i j := (continuous_apply j).comp ((continuous_apply i).comp ha)
  have hK : IsCompact (closedBall y₀ r) := isCompact_closedBall y₀ r
  have huc := hK.uniformContinuousOn_of_continuous haij.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨δ, hδ, fun {y z} hyz => ?_⟩
  exact h _ (clampCube_mem_closedBall y₀ hr y) _ (clampCube_mem_closedBall y₀ hr z)
    (lt_of_le_of_lt (dist_clampCube_le y₀ r y z) hyz)

/-- For small radius the clamped matrix is uniformly close to its value at the centre. -/
theorem exists_clamp_close {a : Vec d → Mat d} (ha : Continuous a) (y₀ : Vec d) {ε : ℝ}
    (hε : 0 < ε) : ∃ r > 0, ∀ y i j, |a (clampCube y₀ r y) i j - a y₀ i j| ≤ ε := by
  have hev : ∀ᶠ y in 𝓝 y₀, ∀ i j, |a y i j - a y₀ i j| < ε := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    have haij : Continuous fun y => a y i j :=
      (continuous_apply j).comp ((continuous_apply i).comp ha)
    have ht := haij.tendsto y₀
    have := (Metric.tendsto_nhds.mp ht) ε hε
    filter_upwards [this] with y hy
    rwa [Real.dist_eq] at hy
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ / 2, half_pos hδ, fun y i j => ?_⟩
  have hmem := clampCube_mem_closedBall y₀ (half_pos hδ).le y
  have hlt : dist (clampCube y₀ (δ / 2) y) y₀ < δ :=
    lt_of_le_of_lt (mem_closedBall.mp hmem) (half_lt_self hδ)
  exact (h hlt i j).le

end EinsteinFull.StroockVaradhan
