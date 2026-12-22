import EinsteinFull.Frozen.ClockGaussianProfile
import EinsteinFull.Calculus.S3LocalAvSupport
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Moments of kernels with a Gaussian tail

A kernel on `ℝ^d` that is bounded by `M` everywhere, and by `M` times a Gaussian of variance
`τ` outside the ball of radius `K τ`, has moments of order `m` of size at most `C M τ^(d+m)`.
The ball contributes at most its volume times `(K τ)^m`; outside the ball, half of the
Gaussian absorbs the polynomial weight and the other half is integrated as a product of
one-dimensional Gaussians.
-/

open MeasureTheory EinsteinRelation Set Filter

namespace EinsteinFull

namespace GaussianTailMoment

/-- A polynomial weight against a Gaussian of variance `τ ≥ 1`: for `u ≥ 0` one has
`u^m exp(-c u² / (2τ)) ≤ m! exp(1/(2c)) τ^m`. -/
theorem pow_mul_exp_le {c τ u : ℝ} (hc : 0 < c) (hτ : 1 ≤ τ) (hu : 0 ≤ u) (m : ℕ) :
    u ^ m * Real.exp (-(c * u ^ 2 / (2 * τ))) ≤
      (m.factorial : ℝ) * Real.exp (1 / (2 * c)) * τ ^ m := by
  have hτ0 : 0 < τ := by linarith
  -- The power is dominated by the exponential: `r^m ≤ m! e^r`.
  have h1 : (u / τ) ^ m ≤ (m.factorial : ℝ) * Real.exp (u / τ) := by
    have h := Real.pow_div_factorial_le_exp (u / τ) (div_nonneg hu hτ0.le) m
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    rw [div_le_iff₀ hf] at h
    linarith
  -- Completing the square: `u - c u²/2 ≤ 1/(2c)`.
  have h2 : u / τ - c * u ^ 2 / (2 * τ) ≤ 1 / (2 * c) := by
    have e : u / τ - c * u ^ 2 / (2 * τ) = (u - c * u ^ 2 / 2) / τ := by ring
    have h3 : u - c * u ^ 2 / 2 ≤ 1 / (2 * c) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (c * u - 1)]
    have hp : 0 < 1 / (2 * c) := by positivity
    rw [e, div_le_iff₀ hτ0]
    nlinarith [mul_le_mul_of_nonneg_left hτ hp.le]
  have hτm : τ ^ m ≠ 0 := pow_ne_zero m hτ0.ne'
  calc u ^ m * Real.exp (-(c * u ^ 2 / (2 * τ)))
      = τ ^ m * ((u / τ) ^ m * Real.exp (-(c * u ^ 2 / (2 * τ)))) := by
        rw [div_pow]
        field_simp
    _ ≤ τ ^ m * (((m.factorial : ℝ) * Real.exp (u / τ)) *
          Real.exp (-(c * u ^ 2 / (2 * τ)))) := by
        gcongr
    _ = (m.factorial : ℝ) * τ ^ m * Real.exp (u / τ - c * u ^ 2 / (2 * τ)) := by
        rw [sub_eq_add_neg, Real.exp_add]
        ring
    _ ≤ (m.factorial : ℝ) * τ ^ m * Real.exp (1 / (2 * c)) := by
        gcongr
    _ = (m.factorial : ℝ) * Real.exp (1 / (2 * c)) * τ ^ m := by ring

/-- The Gaussian `exp(-b |x|²)` on `ℝ^d` is integrable with integral `(√(π/b))^d`; it is the
product of one-dimensional Gaussians in the coordinates. -/
theorem integral_exp_neg_mul_euclideanSq (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Vec d => Real.exp (-b * euclideanSq x)) ∧
      ∫ x : Vec d, Real.exp (-b * euclideanSq x) = Real.sqrt (Real.pi / b) ^ d := by
  have hprod : ∀ x : Vec d, Real.exp (-b * euclideanSq x) = ∏ i, Real.exp (-b * x i ^ 2) := by
    intro x
    rw [← Real.exp_sum]
    congr 1
    show -b * ∑ i, x i * x i = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hfun : (fun x : Vec d => Real.exp (-b * euclideanSq x)) =
      fun x => ∏ i, Real.exp (-b * x i ^ 2) := funext hprod
  rw [hfun]
  refine ⟨?_, ?_⟩
  · exact Integrable.fintype_prod (f := fun (_ : Fin d) (t : ℝ) => Real.exp (-b * t ^ 2))
      (μ := fun _ => volume) fun _ => integrable_exp_neg_mul_sq hb
  · rw [integral_fintype_prod_volume_eq_pow fun t : ℝ => Real.exp (-b * t ^ 2),
      integral_gaussian, Fintype.card_fin]

end GaussianTailMoment

open GaussianTailMoment

/-- A kernel bounded by `M`, and by `M` times a Gaussian of variance `τ` outside the ball of
radius `K τ`, has moments of order `m` of size at most `C M τ^(d+m)`, uniformly in `τ ≥ 1`. -/
theorem exists_integral_norm_pow_mul_le_of_gaussian_tail (d m : ℕ) {K c : ℝ} (hK : 0 < K)
    (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ M : ℝ) (k : Vec d → ℂ), 1 ≤ τ → 0 ≤ M →
      AEStronglyMeasurable k volume → (∀ᵐ x, ‖k x‖ ≤ M) →
      (∀ᵐ x, K * τ ≤ euclideanNorm x → ‖k x‖ ≤ M * Real.exp (-(c * euclideanSq x / τ))) →
      Integrable (fun x => (euclideanNorm x ^ m : ℝ) * ‖k x‖) ∧
        ∫ x, (euclideanNorm x ^ m : ℝ) * ‖k x‖ ≤ C * M * τ ^ (d + m) := by
  set C₁ : ℝ := (m.factorial : ℝ) * Real.exp (1 / (2 * c)) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨K ^ m * (2 * K) ^ d + C₁ * Real.sqrt (2 * Real.pi / c) ^ d, by positivity, ?_⟩
  intro τ M k hτ hM hkm hk1 hk2
  have hτ0 : 0 < τ := by linarith
  set b : ℝ := c / (2 * τ) with hb
  have hb0 : 0 < b := by positivity
  have hR : 0 ≤ K * τ := by positivity
  set B : Set (Vec d) := {y : Vec d | euclideanNorm (y - 0) < K * τ} with hB
  obtain ⟨hGi, hGv⟩ := integral_exp_neg_mul_euclideanSq d hb0
  set g : Vec d → ℝ := fun x => M * (B.indicator (fun _ => (K * τ) ^ m) x +
    C₁ * τ ^ m * Real.exp (-b * euclideanSq x)) with hg
  -- The two dominating functions are integrable.
  have hBi : Integrable (B.indicator (fun _ : Vec d => (K * τ) ^ m)) :=
    (integrableOn_const (C := (K * τ) ^ m)
      (S3LocalAv.measure_euclideanBall_ne_top (0 : Vec d) hR)).integrable_indicator
      (S3LocalAv.measurableSet_euclideanBall (0 : Vec d) _)
  have hgi : Integrable g := (hBi.add (hGi.const_mul (C₁ * τ ^ m))).const_mul M
  -- The pointwise bound: inside the ball by the uniform bound, outside by the Gaussian.
  have hpt : ∀ᵐ x, (euclideanNorm x ^ m : ℝ) * ‖k x‖ ≤ g x := by
    filter_upwards [hk1, hk2] with x h1 h2
    simp only [hg]
    have hu0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
    have hu2 : euclideanNorm x ^ 2 = euclideanSq x :=
      Real.sq_sqrt (S3LocalAv.euclideanSq_nonneg' x)
    have hE : 0 ≤ C₁ * τ ^ m * Real.exp (-b * euclideanSq x) := by positivity
    by_cases hx : euclideanNorm x < K * τ
    · have hxB : x ∈ B := by
        show euclideanNorm (x - 0) < K * τ
        rw [sub_zero]
        exact hx
      rw [Set.indicator_of_mem hxB]
      calc euclideanNorm x ^ m * ‖k x‖ ≤ (K * τ) ^ m * M :=
            mul_le_mul (pow_le_pow_left₀ hu0 hx.le m) h1 (norm_nonneg _) (by positivity)
        _ = M * (K * τ) ^ m := mul_comm _ _
        _ ≤ M * ((K * τ) ^ m + C₁ * τ ^ m * Real.exp (-b * euclideanSq x)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE) hM
    · have h3 := h2 (not_lt.mp hx)
      have hind : 0 ≤ B.indicator (fun _ => (K * τ) ^ m) x :=
        Set.indicator_nonneg (fun _ _ => by positivity) x
      have hsplit : Real.exp (-(c * euclideanSq x / τ)) =
          Real.exp (-(c * euclideanNorm x ^ 2 / (2 * τ))) * Real.exp (-b * euclideanSq x) := by
        rw [← Real.exp_add, hu2, hb]
        congr 1
        ring
      have hk := pow_mul_exp_le (u := euclideanNorm x) hc hτ hu0 m
      calc euclideanNorm x ^ m * ‖k x‖
          ≤ euclideanNorm x ^ m * (M * Real.exp (-(c * euclideanSq x / τ))) :=
            mul_le_mul_of_nonneg_left h3 (pow_nonneg hu0 m)
        _ = M * (euclideanNorm x ^ m * Real.exp (-(c * euclideanNorm x ^ 2 / (2 * τ)))) *
              Real.exp (-b * euclideanSq x) := by
            rw [hsplit]
            ring
        _ ≤ M * (C₁ * τ ^ m) * Real.exp (-b * euclideanSq x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hM) (Real.exp_pos _).le
        _ ≤ M * (B.indicator (fun _ => (K * τ) ^ m) x +
              C₁ * τ ^ m * Real.exp (-b * euclideanSq x)) := by
            nlinarith [mul_nonneg hM hind]
  have hmeas : AEStronglyMeasurable (fun x => (euclideanNorm x ^ m : ℝ) * ‖k x‖) volume :=
    ((S3LocalAv.continuous_euclideanNorm'.pow m).aestronglyMeasurable).mul hkm.norm
  have hint : Integrable (fun x => (euclideanNorm x ^ m : ℝ) * ‖k x‖) := by
    refine hgi.mono' hmeas ?_
    filter_upwards [hpt] with x hx
    have hu0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu0 m) (norm_nonneg _))]
    exact hx
  -- The Gaussian factor of variance `τ` has integral at most `(√(2π/c) τ)^d`.
  have hsqrt : Real.sqrt (Real.pi / b) ≤ Real.sqrt (2 * Real.pi / c) * τ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), hb, div_div_eq_mul_div]
    have hττ : τ ≤ τ ^ 2 := by nlinarith
    calc Real.pi * (2 * τ) / c = 2 * Real.pi / c * τ := by ring
      _ ≤ 2 * Real.pi / c * τ ^ 2 := mul_le_mul_of_nonneg_left hττ (by positivity)
  refine ⟨hint, ?_⟩
  calc ∫ x, (euclideanNorm x ^ m : ℝ) * ‖k x‖ ≤ ∫ x, g x := integral_mono_ae hint hgi hpt
    _ = M * ((∫ x, B.indicator (fun _ => (K * τ) ^ m) x) +
          C₁ * τ ^ m * Real.sqrt (Real.pi / b) ^ d) := by
        simp only [hg]
        rw [integral_const_mul, integral_add hBi (hGi.const_mul _), integral_const_mul, hGv]
    _ ≤ M * ((K * τ) ^ m * (2 * (K * τ)) ^ d +
          C₁ * τ ^ m * (Real.sqrt (2 * Real.pi / c) * τ) ^ d) :=
        mul_le_mul_of_nonneg_left
          (add_le_add
            (S3LocalAv.integral_indicator_euclideanBall_le (0 : Vec d) hR ((K * τ) ^ m) (by positivity))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt d)
              (by positivity)))
          hM
    _ = (K ^ m * (2 * K) ^ d + C₁ * Real.sqrt (2 * Real.pi / c) ^ d) * M * τ ^ (d + m) := by
        ring

end EinsteinFull
