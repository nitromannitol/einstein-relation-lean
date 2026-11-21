import EinsteinFull.StroockVaradhan.SupBound
import EinsteinFull.StroockVaradhan.PerturbationUniqueness

/-!
# The resolvent facts for the Gaussian resolvent

All properties required by the perturbation argument hold for `gaussRes λ`, except the
second-derivative `Lᵖ` bound (the Calderón–Zygmund estimate), which is taken as a hypothesis
here: the supremum bound with `C∞ = supConst`, the gradient bound with `C₁ = gradConst λ`, the
resolvent identity, smoothness, and commutation with mollification.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The resolvent facts for `gaussRes λ`, given the second-derivative bound. -/
theorem gaussRes_resolventFacts {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp : 1 < p)
    (hptop : p ≠ ∞) (hpd : (d : ℝ) < 2 * p.toReal) {C2 : ℝ}
    (hD2 : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ i j,
      MemLp (D2 (gaussRes lam g) i j) p volume ∧
        (eLpNorm (D2 (gaussRes lam g) i j) p volume).toReal ≤ C2 * (eLpNorm g p volume).toReal) :
    ResolventFacts d lam p (gaussRes lam) (supConst d p.toReal lam) (gradConst lam) C2 := by
  have := isFiniteMeasure_resMeasure (d := d) hlam
  refine ⟨fun g hg hgc => boundedC2_gaussRes hlam (allDerivBounded_of_hasCompactSupport hg hgc),
    fun g hg hgc x => gaussRes_lap_eq hlam (allDerivBounded_of_hasCompactSupport hg hgc) x,
    fun g hg hgc x => ?_, fun g hg hgc j => (memLp_D1_gaussRes hlam hp hptop hg hgc j).1,
    fun g hg hgc j => (memLp_D1_gaussRes hlam hp hptop hg hgc j).2,
    fun g hg hgc i j => (hD2 g hg hgc i j).1, fun g hg hgc i j => (hD2 g hg hgc i j).2,
    fun g hg hgc n => ?_, fun g hg hgc n j => D1_gaussRes_mollify hlam hg hgc n j,
    fun g hg hgc n i j => D2_gaussRes_mollify hlam hg hgc n i j⟩
  · obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hgc
    exact abs_gaussRes_le hlam hp hptop hpd hg.continuous.measurable (C := C)
      (fun y => by simpa only [Real.norm_eq_abs] using hC y)
      (hg.continuous.memLp_of_hasCompactSupport hgc) x
  · obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hgc
    exact gaussRes_mollify hlam hg.continuous (C := C)
      (fun y => by simpa only [Real.norm_eq_abs] using hC y) n

end EinsteinFull.StroockVaradhan
