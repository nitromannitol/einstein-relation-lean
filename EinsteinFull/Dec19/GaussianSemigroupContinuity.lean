import EinsteinFull.Dec19.Definitions
import EinsteinFull.Work.W4.ActualHomogeneousGaussianSemigroupProof

/-!
# The unforced Gaussian semigroup

The Gaussian averages whose covariance is `s` times the homogenized matrix, with the identity
at `s = 0`, form a strongly continuous semigroup of contractions on the complex `L²` space of
the reduced law.
-/

open MeasureTheory EinsteinRelation
open scoped NNReal

namespace EinsteinFull

/-- The Gaussian semigroup coincides with the homogeneous Gaussian evolution in the first
coordinate direction with zero force: for positive times both are the same Bochner integral,
and at time zero both are the identity. -/
theorem gaussianSemigroup_eq_homogeneousGaussianEvolution {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (s : ℝ≥0) (F : Lp ℂ 2 (reducedLaw Q)) :
    Dec19.gaussianSemigroup hd Q s F = homogeneousGaussianEvolution Q ⟨0, by omega⟩ 0 s F := by
  by_cases hs : 0 < (s : ℝ)
  · rw [homogeneousGaussianEvolution_pos Q _ 0 s hs, Dec19.gaussianSemigroup, dif_pos hs]
    rfl
  · have hs₀ : s = 0 := NNReal.coe_eq_zero.mp (le_antisymm (not_lt.mp hs) s.coe_nonneg)
    subst s
    rw [homogeneousGaussianEvolution_zero, Dec19.gaussianSemigroup, dif_neg hs]
    rfl

/-- The Gaussian averages with covariance `s` times the homogenized matrix form a strongly
continuous semigroup of contractions. -/
theorem gaussianSemigroup_add_and_continuous {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (F : Lp ℂ 2 (reducedLaw Q)) :
    (∀ s t : ℝ≥0, Dec19.gaussianSemigroup hd Q (s + t) F =
      Dec19.gaussianSemigroup hd Q s (Dec19.gaussianSemigroup hd Q t F)) ∧
    Continuous (fun s : ℝ≥0 => Dec19.gaussianSemigroup hd Q s F) ∧
    ∀ s : ℝ≥0, ‖Dec19.gaussianSemigroup hd Q s F‖ ≤ ‖F‖ := by
  simp only [gaussianSemigroup_eq_homogeneousGaussianEvolution hd Q]
  refine ⟨fun s t => ?_, continuous_homogeneousGaussianEvolution Q _ 0 F, fun s => ?_⟩
  · rw [homogeneousGaussianEvolution_add, ContinuousLinearMap.comp_apply]
  · simpa only [Complex.ofReal_zero] using
      norm_homogeneousGaussianEvolution_realForce_apply_le Q ⟨0, by omega⟩ 0 s F
