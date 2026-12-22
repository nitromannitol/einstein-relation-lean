import EinsteinFull.Frozen.ClockGaussianProfile
import EinsteinRelation.TimeChange.EuclideanTransport
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Rescaled covariances of finite range

A covariance kernel `c` of finite range, rescaled by a large factor `R`, acts on a bounded
Lipschitz function like the point mass with weight `∫ c`, up to an error of order `1 / R`.
-/

open MeasureTheory EinsteinRelation

namespace EinsteinFull

/-- Change of variables `y = x + R⁻¹ • z` in the rescaled kernel integral. -/
theorem rescaled_inner_eq {d : ℕ} (c G : Vec d → ℂ) {R : ℝ} (hR : 0 < R) (x : Vec d) :
    (R : ℂ) ^ d * ∫ y, c (R • (y - x)) * G y = ∫ z, c z * G (x + R⁻¹ • z) := by
  -- First translate by `x`, then dilate by `R`.
  have h1 : ∫ y, c (R • (y - x)) * G y = ∫ w, c (R • w) * G (x + w) := by
    have := integral_sub_right_eq_self (μ := (volume : Measure (Vec d)))
      (fun w => c (R • w) * G (x + w)) x
    simpa only [add_sub_cancel] using this
  have h3 := Measure.integral_comp_smul (volume : Measure (Vec d))
    (fun z => c z * G (x + R⁻¹ • z)) R
  simp only [smul_smul, inv_mul_cancel₀ hR.ne', one_smul] at h3
  rw [h1, h3, Module.finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos hR d)),
    Complex.real_smul, ← mul_assoc]
  push_cast
  rw [mul_inv_cancel₀ (by exact_mod_cast (pow_pos hR d).ne'), one_mul]

/-- A covariance of finite range `ρ`, rescaled by `R`, acts on a bounded `K`-Lipschitz function
like its integral times a point mass, with an error at most `ρ / R * K` times the masses. -/
theorem norm_rescaled_covariance_sub_le {d : ℕ} {c : Vec d → ℂ} (hc : Integrable c)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsupp : ∀ z, ρ < euclideanNorm z → c z = 0)
    {F G : Vec d → ℂ} (hF : Integrable F) (hGc : Continuous G) {B K : ℝ}
    (hK : 0 ≤ K)
    (hGb : ∀ x, ‖G x‖ ≤ B) (hG : ∀ x y, ‖G x - G y‖ ≤ K * euclideanNorm (x - y))
    {R : ℝ} (hR : 0 < R) :
    ‖((R : ℂ) ^ d * ∫ x, ∫ y, F x * c (R • (y - x)) * G y) - (∫ z, c z) * ∫ x, F x * G x‖ ≤
      ρ / R * K * (∫ z, ‖c z‖) * ∫ x, ‖F x‖ := by
  -- For each `x`, the integrand in `z` is integrable since `G` is bounded and continuous.
  have hGmeas : ∀ x, AEStronglyMeasurable (fun z : Vec d => G (x + R⁻¹ • z)) := fun x =>
    (hGc.comp (continuous_const.add (continuous_const_smul _))).aestronglyMeasurable
  have hint : ∀ x, Integrable (fun z => c z * G (x + R⁻¹ • z)) := fun x =>
    hc.mul_bdd (hGmeas x) (Filter.Eventually.of_forall fun z => hGb _)
  have hdom : ∀ x, ∀ᵐ z, ‖c z * G (x + R⁻¹ • z)‖ ≤ ‖c z‖ * B := fun x =>
    Filter.Eventually.of_forall fun z => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hGb _) (norm_nonneg _)
  -- The averaged function is continuous by dominated convergence, and bounded.
  have hLcont : Continuous fun x => ∫ z, c z * G (x + R⁻¹ • z) := by
    refine continuous_of_dominated (bound := fun z => ‖c z‖ * B)
      (fun x => (hint x).aestronglyMeasurable) hdom (hc.norm.mul_const B) ?_
    exact Filter.Eventually.of_forall fun z =>
      continuous_const.mul (hGc.comp (continuous_id.add continuous_const))
  have hLb : ∀ x, ‖∫ z, c z * G (x + R⁻¹ • z)‖ ≤ (∫ z, ‖c z‖) * B := by
    intro x
    calc ‖∫ z, c z * G (x + R⁻¹ • z)‖ ≤ ∫ z, ‖c z‖ * B :=
          norm_integral_le_of_norm_le (hc.norm.mul_const B) (hdom x)
      _ = (∫ z, ‖c z‖) * B := integral_mul_const _ _
  have hFL : Integrable (fun x => F x * ∫ z, c z * G (x + R⁻¹ • z)) :=
    hF.mul_bdd hLcont.aestronglyMeasurable (Filter.Eventually.of_forall hLb)
  have hFG : Integrable (fun x => F x * ((∫ z, c z) * G x)) :=
    hF.mul_bdd (continuous_const.mul hGc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x =>
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hGb x) (norm_nonneg _)))
  -- Rewrite both terms as integrals against `F`.
  have hlhs : ((R : ℂ) ^ d * ∫ x, ∫ y, F x * c (R • (y - x)) * G y) =
      ∫ x, F x * ∫ z, c z * G (x + R⁻¹ • z) := by
    rw [← integral_const_mul]
    congr 1; ext x
    simp only [mul_assoc]
    rw [integral_const_mul, mul_left_comm ((R : ℂ) ^ d), rescaled_inner_eq c G hR x]
  have hrhs : (∫ z, c z) * ∫ x, F x * G x = ∫ x, F x * ((∫ z, c z) * G x) := by
    rw [← integral_const_mul]; congr 1; ext x; ring
  have hdiff : ∀ x, (∫ z, c z * G (x + R⁻¹ • z)) - (∫ z, c z) * G x =
      ∫ z, c z * (G (x + R⁻¹ • z) - G x) := by
    intro x
    rw [← integral_mul_const, ← integral_sub (hint x) (hc.mul_const _)]
    congr 1; ext z; ring
  -- Pointwise in `x`, the error is controlled by the range of `c` and the Lipschitz constant.
  have hpt : ∀ x, ‖(∫ z, c z * G (x + R⁻¹ • z)) - (∫ z, c z) * G x‖ ≤
      ρ / R * K * ∫ z, ‖c z‖ := by
    intro x
    rw [hdiff x]
    calc _ ≤ ∫ z, ρ / R * K * ‖c z‖ := by
          refine norm_integral_le_of_norm_le (hc.norm.const_mul _)
            (Filter.Eventually.of_forall fun z => ?_)
          by_cases hz : c z = 0
          · simp [hz]
          · have hzρ : euclideanNorm z ≤ ρ := not_lt.mp fun h => hz (hsupp z h)
            rw [norm_mul, mul_comm ‖c z‖]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            calc ‖G (x + R⁻¹ • z) - G x‖ ≤ K * euclideanNorm (x + R⁻¹ • z - x) := hG _ _
              _ = K * (R⁻¹ * euclideanNorm z) := by
                rw [add_sub_cancel_left, TimeChange.euclideanNorm_smul,
                  abs_of_pos (inv_pos.mpr hR)]
              _ ≤ K * (R⁻¹ * ρ) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzρ (inv_pos.mpr hR).le) hK
              _ = ρ / R * K := by ring
      _ = ρ / R * K * ∫ z, ‖c z‖ := integral_const_mul _ _
  rw [hlhs, hrhs, ← integral_sub hFL hFG]
  calc _ ≤ ∫ x, ‖F x‖ * (ρ / R * K * ∫ z, ‖c z‖) := by
        refine norm_integral_le_of_norm_le (hF.norm.mul_const _)
          (Filter.Eventually.of_forall fun x => ?_)
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left (hpt x) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const]; ring

end EinsteinFull
