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

/-- The `Lᵖ` bound for averages of translates, for lower integrals. -/
theorem lintegral_translate_rpow_le {ν : Measure Ω} [IsFiniteMeasure ν] {p : ℝ} (hp : 1 < p)
    {φ : Ω → Vec d} (hφ : Measurable φ) {G : Vec d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, (∫⁻ ω, G (x + φ ω) ∂ν) ^ p ≤ ν univ ^ (p - 1) * ν univ * ∫⁻ y, G y ^ p := by
  have hjoint : Measurable fun q : Vec d × Ω => G (q.1 + φ q.2) :=
    hG.comp (measurable_fst.add (hφ.comp measurable_snd))
  have hjointp : Measurable fun q : Vec d × Ω => G (q.1 + φ q.2) ^ p := hjoint.pow_const p
  calc ∫⁻ x, (∫⁻ ω, G (x + φ ω) ∂ν) ^ p
      ≤ ∫⁻ x, ν univ ^ (p - 1) * ∫⁻ ω, G (x + φ ω) ^ p ∂ν := by
        refine lintegral_mono fun x => lintegral_rpow_le hp ?_
        exact (hG.comp (measurable_const.add hφ)).aemeasurable
    _ = ν univ ^ (p - 1) * ∫⁻ x, ∫⁻ ω, G (x + φ ω) ^ p ∂ν := by
        rw [lintegral_const_mul]
        exact hjointp.lintegral_prod_right'
    _ = ν univ ^ (p - 1) * ∫⁻ ω, (∫⁻ x, G (x + φ ω) ^ p) ∂ν := by
        rw [lintegral_lintegral_swap (hjointp.aemeasurable)]
    _ = ν univ ^ (p - 1) * ∫⁻ ω, (∫⁻ y, G y ^ p) ∂ν := by
        congr 1
        refine lintegral_congr fun ω => ?_
        exact lintegral_add_right_eq_self (fun y => G y ^ p) (φ ω)
    _ = ν univ ^ (p - 1) * ν univ * ∫⁻ y, G y ^ p := by
        rw [lintegral_const, mul_assoc, mul_comm (∫⁻ y, G y ^ p) (ν univ)]

/-- The `Lᵖ` bound for averages of translates of a real function. -/
theorem eLpNorm_translate_le {ν : Measure Ω} [IsFiniteMeasure ν] {p : ℝ≥0∞} (hp : 1 < p)
    (hptop : p ≠ ∞) {φ : Ω → Vec d} (hφ : Measurable φ) {g : Vec d → ℝ} (hg : Measurable g)
    {F : Vec d → ℝ} (hF : AEStronglyMeasurable F volume)
    (hFg : ∀ x, ‖F x‖ₑ ≤ ∫⁻ ω, ‖g (x + φ ω)‖ₑ ∂ν) :
    eLpNorm F p volume ≤ ν univ * eLpNorm g p volume := by
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
  have hpr : 1 < p.toReal := by
    have := ENNReal.toReal_strict_mono hptop hp
    simpa using this
  have hpr0 : 0 < p.toReal := lt_trans zero_lt_one hpr
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hF,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hg.aestronglyMeasurable]
  have hGm : Measurable fun y => ‖g y‖ₑ := hg.enorm
  have h1 : ∫⁻ x, ‖F x‖ₑ ^ p.toReal ≤ ∫⁻ x, (∫⁻ ω, ‖g (x + φ ω)‖ₑ ∂ν) ^ p.toReal :=
    lintegral_mono fun x => ENNReal.rpow_le_rpow (hFg x) hpr0.le
  have h2 := lintegral_translate_rpow_le (ν := ν) hpr hφ hGm
  have h3 := h1.trans h2
  calc (∫⁻ x, ‖F x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
      ≤ (ν univ ^ (p.toReal - 1) * ν univ * ∫⁻ y, ‖g y‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow h3 (by positivity)
    _ = ν univ * (∫⁻ y, ‖g y‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        congr 1
        have hν : ν univ ^ (p.toReal - 1) * ν univ = ν univ ^ p.toReal := by
          by_cases h0 : ν univ = 0
          · rw [h0, ENNReal.zero_rpow_of_pos (by linarith), ENNReal.zero_rpow_of_pos hpr0, zero_mul]
          · conv_rhs => rw [show p.toReal = (p.toReal - 1) + 1 by ring]
            rw [ENNReal.rpow_add _ _ h0 (measure_ne_top ν univ), ENNReal.rpow_one]
        rw [hν, ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]

end EinsteinFull.StroockVaradhan
