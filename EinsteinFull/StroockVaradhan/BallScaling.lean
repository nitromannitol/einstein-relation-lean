import EinsteinFull.StroockVaradhan.ScaledWeakSolution
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Rescaling integrals over Euclidean balls

`∫_{B(0,r)} G(R y) dy = R^{-d} ∫_{B(0,R r)} G` for `R > 0`, for lower integrals, and the
corresponding identity for `Lᵖ` norms of rescaled functions over Euclidean balls.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem vecNormSq_smul (R : ℝ) (y : Vec d) : PDE.vecNormSq (R • y) = R ^ 2 * PDE.vecNormSq y := by
  unfold PDE.vecNormSq PDE.vecDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem mem_euclideanBall_smul_iff {R r : ℝ} (hR : 0 < R) (y : Vec d) :
    R • y ∈ PDE.euclideanBall (0 : Vec d) (R * r) ↔ y ∈ PDE.euclideanBall (0 : Vec d) r := by
  simp only [PDE.euclideanBall, Set.mem_ofPred_eq, PDE.euclideanSqDist, sub_zero, vecNormSq_smul,
    mul_pow]
  exact mul_lt_mul_iff_right₀ (by positivity)

theorem measurableSet_euclideanBall (x : Vec d) (r : ℝ) :
    MeasurableSet (PDE.euclideanBall x r) :=
  (PDE.isOpen_euclideanBall x r).measurableSet

/-- Rescaling a lower integral over a Euclidean ball. -/
theorem setLIntegral_euclideanBall_comp_smul {R : ℝ} (hR : 0 < R) (r : ℝ) {G : Vec d → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ y in PDE.euclideanBall (0 : Vec d) r, G (R • y) =
      ENNReal.ofReal (|R ^ d|⁻¹) * ∫⁻ x in PDE.euclideanBall (0 : Vec d) (R * r), G x := by
  have hB := measurableSet_euclideanBall (0 : Vec d) (R * r)
  rw [← lintegral_indicator (measurableSet_euclideanBall 0 r), ← lintegral_indicator hB]
  have hind : (PDE.euclideanBall (0 : Vec d) r).indicator (fun y => G (R • y)) =
      fun y => (PDE.euclideanBall (0 : Vec d) (R * r)).indicator G (R • y) := by
    funext y
    by_cases hy : y ∈ PDE.euclideanBall (0 : Vec d) r
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((mem_euclideanBall_smul_iff hR y).mpr hy)]
    · rw [Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (fun h => hy ((mem_euclideanBall_smul_iff hR y).mp h))]
  rw [hind]
  have hmap := MeasureTheory.Measure.map_addHaar_smul (volume : Measure (Vec d)) hR.ne'
  rw [Module.finrank_fin_fun] at hmap
  rw [← lintegral_map (f := (PDE.euclideanBall (0 : Vec d) (R * r)).indicator G)
    (hG.indicator hB) (measurable_const_smul R), hmap, lintegral_smul_measure]
  simp [abs_inv]

/-- Rescaling an `Lᵖ` norm over a Euclidean ball. -/
theorem eLpNorm_euclideanBall_comp_smul {R : ℝ} (hR : 0 < R) (r : ℝ) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hptop : p ≠ ∞) {f : Vec d → ℝ} (hf : Measurable f) :
    eLpNorm (fun y => f (R • y)) p (volume.restrict (PDE.euclideanBall (0 : Vec d) r)) =
      ENNReal.ofReal (|R ^ d|⁻¹) ^ (1 / p.toReal) *
        eLpNorm f p (volume.restrict (PDE.euclideanBall (0 : Vec d) (R * r))) := by
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hfR : Measurable fun y : Vec d => f (R • y) := hf.comp (measurable_const_smul R)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hfR.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hf.aestronglyMeasurable,
    setLIntegral_euclideanBall_comp_smul hR r (G := fun x => ‖f x‖ₑ ^ p.toReal)
      (hf.enorm.pow_const _),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

end EinsteinFull.StroockVaradhan
