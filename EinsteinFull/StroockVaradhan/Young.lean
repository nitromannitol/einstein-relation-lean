import EinsteinFull.StroockVaradhan.BoundedTests
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# An `Lᵖ` bound for averages of translates

For a finite measure `ν` on `Ω`, a measurable `φ : Ω → Vec d` and a measurable `G ≥ 0`,
`∫ (∫ G(x + φ ω) dν(ω))ᵖ dx ≤ ν(Ω)ᵖ ∫ Gᵖ`: Hölder's inequality against `ν` gives
`(∫ G(x + φ) dν)ᵖ ≤ ν(Ω)^{p-1} ∫ G(x + φ)ᵖ dν`, and Tonelli's theorem with translation
invariance of Lebesgue measure integrates the right side.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Jensen's inequality for a power of a lower integral against a finite measure. -/
theorem lintegral_rpow_le {ν : Measure Ω} [IsFiniteMeasure ν] {p : ℝ} (hp : 1 < p)
    {G : Ω → ℝ≥0∞} (hG : AEMeasurable G ν) :
    (∫⁻ ω, G ω ∂ν) ^ p ≤ ν univ ^ (p - 1) * ∫⁻ ω, G ω ^ p ∂ν := by
  set q : ℝ := p / (p - 1) with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hG aemeasurable_const (g := fun _ => 1)
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have hp0 : 0 < p := by linarith
  calc (∫⁻ ω, G ω ∂ν) ^ p ≤ ((∫⁻ ω, G ω ^ p ∂ν) ^ (1 / p) * ν univ ^ (1 / q)) ^ p :=
        ENNReal.rpow_le_rpow h hp0.le
    _ = (∫⁻ ω, G ω ^ p ∂ν) * ν univ ^ (p / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 1
        · rw [one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
        · congr 1
          ring
    _ = ν univ ^ (p - 1) * ∫⁻ ω, G ω ^ p ∂ν := by
        rw [mul_comm]
        congr 2
        rw [hq]
        field_simp

end EinsteinFull.StroockVaradhan
