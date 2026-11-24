import EinsteinFull.Calculus.AKMStretchedExponentialMoments
import EinsteinRelation.External.AKMCorrectorOscillation

/-! Real moment and L2 consequences of the stretched-exponential bound for almost surely
measurable random variables, the convention of AKM Remark 5.17. The moment bounds use only the
exponential integral; measurability enters through the almost sure version only. -/

open MeasureTheory
namespace EinsteinFull.AKM
open EinsteinRelation.External.AKM

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {s θ : ℝ}

/-- A stochastic bound for a measurable random variable is one for an almost surely
measurable random variable. -/
theorem aeOsBound_of_osBound (h : OsBound P X s θ) : AEOsBound P X s θ :=
  ⟨h.1.aemeasurable, h.2⟩

/-- Positive deterministic scaling preserves the almost surely measurable bound. -/
theorem aeOsBound_const_mul {c : ℝ} (hc : 0 < c) (h : AEOsBound P X s θ) :
    AEOsBound P (fun ω => c * X ω) s (c * θ) := by
  refine ⟨h.1.const_mul c, h.2.1, mul_pos hc h.2.2.1, ?_⟩
  convert h.2.2.2 using 1
  apply lintegral_congr
  intro ω
  have hm : max (c * X ω) 0 = c * max (X ω) 0 := by
    rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
  have he : (c * θ)⁻¹ * max (c * X ω) 0 = θ⁻¹ * max (X ω) 0 := by
    rw [hm, mul_inv_rev]
    calc
      _ = (c⁻¹ * c) * (θ⁻¹ * max (X ω) 0) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hc.ne', one_mul]
  rw [he]

/-- Every positive real moment follows from the almost surely measurable bound. -/
theorem abs_moment_le_of_aeOsBound {p : ℝ}
    (h : AEOsBound P (fun ω => |X ω|) s θ) (hp : 0 < p) :
    (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂P) ≤
      ENNReal.ofReal (2 * θ ^ p * (p / s) ^ (p / s)) := by
  have hθ : 0 < θ := h.2.2.1
  have hs : 0 < s := h.2.1
  have hC : 0 ≤ θ ^ p * (p / s) ^ (p / s) :=
    mul_nonneg (Real.rpow_nonneg hθ.le p) (Real.rpow_nonneg (div_nonneg hp.le hs.le) _)
  have hExp : (∫⁻ ω, ENNReal.ofReal
      (Real.exp ((θ⁻¹ * |X ω|) ^ s)) ∂P) ≤ 2 := by
    simpa only [max_eq_left (abs_nonneg (X _))] using h.2.2.2
  calc (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂P) ≤
      ∫⁻ ω, ENNReal.ofReal ((θ ^ p * (p / s) ^ (p / s)) *
        Real.exp ((θ⁻¹ * |X ω|) ^ s)) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
          (abs_rpow_le_stretched_exp hθ hs hp)
    _ = ENNReal.ofReal (θ ^ p * (p / s) ^ (p / s)) *
        (∫⁻ ω, ENNReal.ofReal (Real.exp ((θ⁻¹ * |X ω|) ^ s)) ∂P) := by
      simp_rw [ENNReal.ofReal_mul hC]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (θ ^ p * (p / s) ^ (p / s)) * 2 := mul_le_mul_right hExp _
    _ = _ := by
      rw [show 2 * θ ^ p * (p / s) ^ (p / s) =
        (θ ^ p * (p / s) ^ (p / s)) * 2 by ring,
        ENNReal.ofReal_mul hC, ENNReal.ofReal_ofNat]

/-- The almost surely measurable bound implies L2 membership. -/
theorem memLp_two_of_aeOsBound
    (h : AEOsBound P (fun ω => |X ω|) s θ) (hX : AEStronglyMeasurable X P) :
    MemLp X 2 P := by
  apply (memLp_two_iff_integrable_sq_norm hX).mpr
  refine ⟨hX.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => sq_nonneg ‖X ω‖)]
  have hm := abs_moment_le_of_aeOsBound h (show (0 : ℝ) < 2 by norm_num)
  simp only [Real.rpow_two, Real.norm_eq_abs] at hm ⊢
  exact lt_of_le_of_lt hm ENNReal.ofReal_lt_top

/-- Quantitative real L2 integral bound, with its exact scale factor. -/
theorem integral_sq_le_of_aeOsBound (h : AEOsBound P (fun ω => |X ω|) s θ) :
    (∫ ω, |X ω| ^ 2 ∂P) ≤ 2 * θ ^ 2 * (2 / s) ^ (2 / s) := by
  have hm := abs_moment_le_of_aeOsBound h (show (0 : ℝ) < 2 by norm_num)
  simp only [Real.rpow_two] at hm
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω => sq_nonneg |X ω|) (h.1.pow_const 2).aestronglyMeasurable]
  have hC : 0 ≤ 2 * θ ^ 2 * (2 / s) ^ (2 / s) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg θ))
      (Real.rpow_nonneg (div_nonneg (by norm_num) h.2.1.le) _)
  simpa only [ENNReal.toReal_ofReal hC]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top hm

/-- The scale of the almost surely measurable bound becomes an explicit linear L2 bound. -/
theorem sqrt_integral_sq_le_of_aeOsBound (h : AEOsBound P (fun ω => |X ω|) s θ) :
    Real.sqrt (∫ ω, |X ω| ^ 2 ∂P) ≤
      Real.sqrt (2 * (2 / s) ^ (2 / s)) * θ := by
  have hC : 0 ≤ 2 * (2 / s) ^ (2 / s) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg (by norm_num) h.2.1.le) _)
  calc Real.sqrt (∫ ω, |X ω| ^ 2 ∂P) ≤
      Real.sqrt (2 * θ ^ 2 * (2 / s) ^ (2 / s)) :=
        Real.sqrt_le_sqrt (integral_sq_le_of_aeOsBound h)
    _ = Real.sqrt (2 * (2 / s) ^ (2 / s)) * θ := by
      rw [show 2 * θ ^ 2 * (2 / s) ^ (2 / s) =
        (2 * (2 / s) ^ (2 / s)) * θ ^ 2 by ring,
        Real.sqrt_mul hC, Real.sqrt_sq_eq_abs, abs_of_pos h.2.2.1]

end EinsteinFull.AKM
