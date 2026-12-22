import EinsteinFull.Dec19.SmallBallLocalBound

/-!
# Pointwise bound in a ball without a power of the time

A solution of the forward equation, or of its transpose, in a ball of radius `ρ`
with zero initial data there and `|w| ≤ K` up to time `t`, satisfies in the ball
of radius `ρ/8` around the same point

  `‖w t y‖ ≤ C K exp (C ‖ζ‖² t - c ρ² / t)`,

with `C` and `c` depending only on the dimension and the ellipticity constant.
The weighted energy estimate in the ball gives the Gaussian factor in `L²`, and
the local maximum principle on balls of radius at most `√t` turns it into a
pointwise bound.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace EinsteinFull

open EinsteinRelation

variable {d : ℕ}

private theorem continuous_euclideanNorm_sub (x₀ : Vec d) :
    Continuous fun y : Vec d => euclideanNorm (y - x₀) := by
  simp only [euclideanNorm_eq_norm_toLp]
  exact ((PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const)).norm

private theorem euclideanNorm_sub_le_add (x y z : Vec d) :
    euclideanNorm (x - z) ≤ euclideanNorm (x - y) + euclideanNorm (y - z) := by
  simp only [euclideanNorm_eq_norm_toLp, WithLp.toLp_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- The arithmetic of the pointwise bound: the volume factor of the local maximum
principle on balls of radius `r`, applied to the weighted energy bound, costs
only a multiple of `‖ζ‖² t` and half of the Gaussian. -/
private theorem pointwise_bound_arithmetic (d : ℕ) (hd : 2 ≤ d) (C₁ c₀ z r ρ t K : ℝ)
    (hC₁ : 0 < C₁) (hc₀ : 1 ≤ c₀) (hz : 0 ≤ z) (hr : 0 < r) (hρ : 0 < ρ) (ht : 0 < t)
    (hsr : √t / r ≤ c₀ + √t * z) :
    (r ^ d)⁻¹ * (C₁ * t * ρ ^ (d - 2) * K ^ 2 *
        Real.exp (C₁ * z ^ 2 * t - ρ ^ 2 / (16 * C₁ * t))) ≤
      C₁ * ((c₀ * Real.exp (1 / 4)) ^ d * Real.exp (8 * C₁ * (d : ℝ) ^ 2)) * K ^ 2 *
        Real.exp ((C₁ + d) * z ^ 2 * t - ρ ^ 2 / (32 * C₁ * t)) := by
  set S : ℝ := √t with hS
  have hS0 : 0 < S := Real.sqrt_pos.mpr ht
  have hSt : S ^ 2 = t := Real.sq_sqrt ht.le
  set X : ℝ := ρ / S with hX
  have hX0 : 0 < X := div_pos hρ hS0
  have hX2 : X ^ 2 = ρ ^ 2 / t := by rw [hX, div_pow, hSt]
  have hsplit : (r ^ d)⁻¹ * (t * ρ ^ (d - 2)) = (S / r) ^ d * X ^ (d - 2) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [Nat.add_sub_cancel_left, ← hSt, hX, div_pow, div_pow, pow_add S]
    have hSn : S ^ n ≠ 0 := pow_ne_zero _ hS0.ne'
    have hrn : r ^ (2 + n) ≠ 0 := pow_ne_zero _ hr.ne'
    field_simp
  have h1 : S / r ≤ c₀ * Real.exp ((S * z) ^ 2 + 1 / 4) := by
    have h2 : c₀ + S * z ≤ c₀ * (1 + S * z) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc₀) (mul_nonneg hS0.le hz)]
    have h3 : 1 + S * z ≤ Real.exp ((S * z) ^ 2 + 1 / 4) := by
      have h4 := Real.add_one_le_exp (S * z)
      have h5 : S * z ≤ (S * z) ^ 2 + 1 / 4 := by nlinarith [sq_nonneg (S * z - 1 / 2)]
      have h6 := Real.exp_le_exp.mpr h5
      linarith
    exact hsr.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith)))
  have h7 : (S / r) ^ d ≤ (c₀ * Real.exp (1 / 4)) ^ d * Real.exp ((d : ℝ) * z ^ 2 * t) := by
    refine (pow_le_pow_left₀ (div_nonneg hS0.le hr.le) h1 d).trans (le_of_eq ?_)
    rw [Real.exp_add, mul_comm (Real.exp ((S * z) ^ 2)), ← mul_assoc, mul_pow,
      ← Real.exp_nat_mul ((S * z) ^ 2), mul_pow S z, hSt]
    congr 2
    ring
  have h8 : X ^ (d - 2) ≤
      Real.exp (8 * C₁ * (d : ℝ) ^ 2) * Real.exp (ρ ^ 2 / (32 * C₁ * t)) := by
    have h9 : X ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
    have h10 : X ^ (d - 2) ≤ Real.exp ((d : ℝ) * X) := by
      refine (pow_le_pow_left₀ hX0.le h9 _).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hX0.le)
      exact_mod_cast Nat.sub_le d 2
    refine h10.trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h11 : ρ ^ 2 / (32 * C₁ * t) = X ^ 2 / (32 * C₁) := by
      rw [hX2]
      field_simp
    have h12 : 8 * C₁ * (d : ℝ) ^ 2 + X ^ 2 / (32 * C₁) - (d : ℝ) * X =
        (X - 16 * C₁ * d) ^ 2 / (32 * C₁) := by
      field_simp
      ring
    have h13 : 0 ≤ (X - 16 * C₁ * d) ^ 2 / (32 * C₁) := by positivity
    rw [h11]
    linarith
  have hexp : Real.exp ((d : ℝ) * z ^ 2 * t) * Real.exp (ρ ^ 2 / (32 * C₁ * t)) *
        Real.exp (C₁ * z ^ 2 * t - ρ ^ 2 / (16 * C₁ * t)) =
      Real.exp ((C₁ + d) * z ^ 2 * t - ρ ^ 2 / (32 * C₁ * t)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  calc _ = C₁ * K ^ 2 * ((r ^ d)⁻¹ * (t * ρ ^ (d - 2))) *
        Real.exp (C₁ * z ^ 2 * t - ρ ^ 2 / (16 * C₁ * t)) := by ring
    _ = C₁ * K ^ 2 * ((S / r) ^ d * X ^ (d - 2)) *
        Real.exp (C₁ * z ^ 2 * t - ρ ^ 2 / (16 * C₁ * t)) := by rw [hsplit]
    _ ≤ C₁ * K ^ 2 * (((c₀ * Real.exp (1 / 4)) ^ d * Real.exp ((d : ℝ) * z ^ 2 * t)) *
          (Real.exp (8 * C₁ * (d : ℝ) ^ 2) * Real.exp (ρ ^ 2 / (32 * C₁ * t)))) *
        Real.exp (C₁ * z ^ 2 * t - ρ ^ 2 / (16 * C₁ * t)) := by
      have hc00 : 0 ≤ c₀ := zero_le_one.trans hc₀
      gcongr
    _ = _ := by
      rw [← hexp]
      ring

/-- The pointwise bound follows from the weighted energy estimate in the ball and
the local maximum principle on small balls. -/
private theorem pointwise_of_weighted_and_local (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ1 : 1 ≤ Λ)
    (C₁ C₂ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (ζ : ℂ) (x₀ : Vec d) (ρ t K : ℝ), 0 < ρ → 0 < t → 0 ≤ K →
    ∀ (w : ℝ → Lp ℂ 2 (volume : Measure (Vec d))),
      (∀ s ∈ Ioc 0 t, ∀ q : ℝ, 0 ≤ q →
        (∫ y in {y | euclideanNorm (y - x₀) ≤ ρ / 2},
            Real.exp (-(2 * q * euclideanNorm (y - x₀))) * ‖w s y‖ ^ 2) ≤
          C₁ * s * ρ ^ (d - 2) * K ^ 2 *
            Real.exp (C₁ * (q ^ 2 + ‖ζ‖ ^ 2) * s - q * ρ)) →
      (∀ (y₀ : Vec d) (r N : ℝ), 0 < r → r * ‖ζ‖ ≤ 1 → 4 * Λ * r ^ 2 < t →
        PDE.euclideanBall y₀ r ⊆ {y | euclideanNorm (y - x₀) < ρ} →
        (∀ s ∈ Icc (t - 4 * Λ * r ^ 2) t,
          (∫ y in PDE.euclideanBall y₀ r, ‖w s y‖ ^ 2) ≤ N) →
        ∀ᵐ y ∂volume, y ∈ PDE.euclideanBall y₀ (3 * r / 16) →
          ‖w t y‖ ≤ C₂ * Real.sqrt ((r ^ d)⁻¹ * N)) →
      (∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → ‖w t y‖ ≤ K) →
      ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ / 8 →
        ‖w t y‖ ≤ C * K * Real.exp (C * ‖ζ‖ ^ 2 * t - c * (ρ ^ 2 / t)) := by
  set c₀ : ℝ := 16 + √(8 * Λ) with hc₀
  have hc₀1 : 1 ≤ c₀ := by
    have := Real.sqrt_nonneg (8 * Λ)
    linarith
  set A : ℝ := (c₀ * Real.exp (1 / 4)) ^ d * Real.exp (8 * C₁ * (d : ℝ) ^ 2) with hA
  have hA0 : 0 < A := by
    have : 0 < c₀ := by linarith
    positivity
  set c : ℝ := 1 / (64 * C₁) with hc
  have hc0 : 0 < c := by positivity
  set C : ℝ := C₂ * √(C₁ * A) + (C₁ + d) + Real.exp c with hC
  have hsq : 0 ≤ C₂ * √(C₁ * A) := mul_nonneg hC₂.le (Real.sqrt_nonneg _)
  have hCd : (0 : ℝ) ≤ C₁ + d := by positivity
  have hC0 : 0 < C := by
    have := Real.exp_pos c
    linarith
  refine ⟨C, c, hC0, hc0, ?_⟩
  intro ζ x₀ ρ t K hρ ht hK w hW hL hwK
  have hz : 0 ≤ ‖ζ‖ := norm_nonneg ζ
  have hzt : 0 ≤ ‖ζ‖ ^ 2 * t := by positivity
  by_cases hsmall : ρ ^ 2 ≤ t
  · filter_upwards [hwK] with y hy hy8
    have h1 := hy (by linarith)
    have h2 : c * (ρ ^ 2 / t) ≤ c := by
      have : ρ ^ 2 / t ≤ 1 := (div_le_one ht).mpr hsmall
      nlinarith
    have h3 : 1 ≤ C * Real.exp (C * ‖ζ‖ ^ 2 * t - c * (ρ ^ 2 / t)) := by
      have h4 : Real.exp c ≤ C := by linarith
      have h5 : -c ≤ C * ‖ζ‖ ^ 2 * t - c * (ρ ^ 2 / t) := by
        have : 0 ≤ C * ‖ζ‖ ^ 2 * t := by positivity
        linarith
      calc (1 : ℝ) = Real.exp c * Real.exp (-c) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ C * Real.exp (C * ‖ζ‖ ^ 2 * t - c * (ρ ^ 2 / t)) :=
          mul_le_mul h4 (Real.exp_le_exp.mpr h5) (Real.exp_pos _).le hC0.le
    calc ‖w t y‖ ≤ K * 1 := by rwa [mul_one]
      _ ≤ K * (C * Real.exp (C * ‖ζ‖ ^ 2 * t - c * (ρ ^ 2 / t))) :=
        mul_le_mul_of_nonneg_left h3 hK
      _ = _ := by ring
  · have hρt : t < ρ ^ 2 := not_le.mp hsmall
    have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
    set m : ℝ := min (√(t / (8 * Λ))) (ρ / 16) with hm
    have hm0 : 0 < m := lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity)
    set r : ℝ := m / (1 + m * ‖ζ‖) with hr
    have hden : 0 < 1 + m * ‖ζ‖ := by positivity
    have hr0 : 0 < r := div_pos hm0 hden
    have hrm : r ≤ m := div_le_self hm0.le (by
      have := mul_nonneg hm0.le hz
      linarith)
    have hrζ : r * ‖ζ‖ ≤ 1 := by
      rw [hr, div_mul_eq_mul_div, div_le_one hden]
      linarith
    have hrρ : r ≤ ρ / 16 := hrm.trans (min_le_right _ _)
    have hrt : 4 * Λ * r ^ 2 < t := by
      have h1 : r ^ 2 ≤ t / (8 * Λ) := by
        have h2 := pow_le_pow_left₀ hr0.le (hrm.trans (min_le_left _ _)) 2
        rwa [Real.sq_sqrt (by positivity)] at h2
      have h3 : 4 * Λ * r ^ 2 ≤ 4 * Λ * (t / (8 * Λ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 : 4 * Λ * (t / (8 * Λ)) = t / 2 := by
        field_simp
        ring
      linarith
    have hsr : √t / r ≤ c₀ + √t * ‖ζ‖ := by
      have h1 : √t / r = √t / m + √t * ‖ζ‖ := by
        rw [hr]
        field_simp
      have h2 : √t / m ≤ c₀ := by
        rw [div_le_iff₀ hm0, hm, mul_min_of_nonneg _ _ (zero_le_one.trans hc₀1)]
        refine le_min ?_ ?_
        · have h3 : √t = √(8 * Λ) * √(t / (8 * Λ)) := by
            rw [← Real.sqrt_mul (by positivity)]
            congr 1
            field_simp
          rw [h3]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        · have h3 : √t ≤ ρ := (Real.sqrt_le_left hρ.le).mpr hρt.le
          have h4 : ρ ≤ c₀ * (ρ / 16) := by
            have := mul_nonneg (Real.sqrt_nonneg (8 * Λ)) hρ.le
            rw [hc₀]
            linarith
          exact h3.trans h4
      linarith
    set N : ℝ := C₁ * t * ρ ^ (d - 2) * K ^ 2 *
      Real.exp (C₁ * ‖ζ‖ ^ 2 * t - ρ ^ 2 / (16 * C₁ * t)) with hN
    have hsqint : ∀ s, Integrable (fun y => ‖w s y‖ ^ 2) := fun s =>
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
    set q : ℝ := ρ / (4 * C₁ * t) with hq
    have hq0 : 0 ≤ q := by positivity
    have hS4 : MeasurableSet {y : Vec d | euclideanNorm (y - x₀) ≤ ρ / 4} :=
      (isClosed_le (continuous_euclideanNorm_sub x₀) continuous_const).measurableSet
    have hquarter : ∀ s ∈ Ioc 0 t,
        (∫ y in {y | euclideanNorm (y - x₀) ≤ ρ / 4}, ‖w s y‖ ^ 2) ≤ N := by
      intro s hs
      have hwi : Integrable (fun y =>
          Real.exp (-(2 * q * euclideanNorm (y - x₀))) * ‖w s y‖ ^ 2) := by
        refine (hsqint s).bdd_mul (c := 1) ?_ (Eventually.of_forall fun y => ?_)
        · exact (Real.continuous_exp.comp (continuous_const.mul
            (continuous_euclideanNorm_sub x₀)).neg).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
          exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
      have h1 : (∫ y in {y | euclideanNorm (y - x₀) ≤ ρ / 4}, ‖w s y‖ ^ 2) ≤
          Real.exp (q * ρ / 2) * ∫ y in {y | euclideanNorm (y - x₀) ≤ ρ / 4},
            Real.exp (-(2 * q * euclideanNorm (y - x₀))) * ‖w s y‖ ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hsqint s).integrableOn
          (hwi.const_mul _).integrableOn hS4 fun y hy => ?_
        rw [← mul_assoc, ← Real.exp_add]
        refine le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp ?_)
        have h2 : q * euclideanNorm (y - x₀) ≤ q * (ρ / 4) := mul_le_mul_of_nonneg_left hy hq0
        linarith
      have h3 : (∫ y in {y | euclideanNorm (y - x₀) ≤ ρ / 4},
            Real.exp (-(2 * q * euclideanNorm (y - x₀))) * ‖w s y‖ ^ 2) ≤
          ∫ y in {y | euclideanNorm (y - x₀) ≤ ρ / 2},
            Real.exp (-(2 * q * euclideanNorm (y - x₀))) * ‖w s y‖ ^ 2 := by
        refine setIntegral_mono_set hwi.integrableOn
          (Eventually.of_forall fun y => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
          (Eventually.of_forall fun y hy => ?_)
        change euclideanNorm (y - x₀) ≤ ρ / 2
        change euclideanNorm (y - x₀) ≤ ρ / 4 at hy
        linarith
      have h4 : C₁ * s * ρ ^ (d - 2) * K ^ 2 *
            Real.exp (C₁ * (q ^ 2 + ‖ζ‖ ^ 2) * s - q * ρ) ≤
          C₁ * t * ρ ^ (d - 2) * K ^ 2 *
            Real.exp (C₁ * (q ^ 2 + ‖ζ‖ ^ 2) * t - q * ρ) := by
        have hs0 : 0 ≤ s := hs.1.le
        have hst : s ≤ t := hs.2
        gcongr
      refine h1.trans ((mul_le_mul_of_nonneg_left (h3.trans ((hW s hs q hq0).trans h4))
        (Real.exp_pos _).le).trans (le_of_eq ?_))
      have h5 : Real.exp (q * ρ / 2) * Real.exp (C₁ * (q ^ 2 + ‖ζ‖ ^ 2) * t - q * ρ) =
          Real.exp (C₁ * ‖ζ‖ ^ 2 * t - ρ ^ 2 / (16 * C₁ * t)) := by
        rw [← Real.exp_add]
        congr 1
        rw [hq]
        field_simp
        ring
      rw [hN, ← h5]
      ring
    set B : ℝ := C * K * Real.exp (C * ‖ζ‖ ^ 2 * t - c * (ρ ^ 2 / t)) with hB
    have hfinal : C₂ * √((r ^ d)⁻¹ * N) ≤ B := by
      have h1 := pointwise_bound_arithmetic d hd C₁ c₀ ‖ζ‖ r ρ t K hC₁ hc₀1 hz hr0 hρ ht
        hsr
      set E : ℝ := (C₁ + d) * ‖ζ‖ ^ 2 * t - c * (ρ ^ 2 / t) with hE
      have h2 : Real.exp ((C₁ + d) * ‖ζ‖ ^ 2 * t - ρ ^ 2 / (32 * C₁ * t)) ≤
          Real.exp E ^ 2 := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have h3 : ρ ^ 2 / (32 * C₁ * t) = 2 * (c * (ρ ^ 2 / t)) := by
          rw [hc]
          field_simp
          ring
        have h4 : 0 ≤ (C₁ + d) * ‖ζ‖ ^ 2 * t := by positivity
        rw [h3, hE]
        push_cast
        linarith
      have h5 : (r ^ d)⁻¹ * N ≤ (√(C₁ * A) * K * Real.exp E) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have h6 : √((r ^ d)⁻¹ * N) ≤ √(C₁ * A) * K * Real.exp E :=
        (Real.sqrt_le_left (by positivity)).mpr h5
      have h7 : Real.exp E ≤ Real.exp (C * ‖ζ‖ ^ 2 * t - c * (ρ ^ 2 / t)) := by
        refine Real.exp_le_exp.mpr ?_
        have h8 : C₁ + d ≤ C := by
          have := Real.exp_pos c
          linarith
        have h9 := mul_le_mul_of_nonneg_right h8 hzt
        rw [hE]
        linarith
      have h10 : C₂ * √(C₁ * A) ≤ C := by
        have := Real.exp_pos c
        linarith
      calc C₂ * √((r ^ d)⁻¹ * N) ≤ C₂ * (√(C₁ * A) * K * Real.exp E) :=
            mul_le_mul_of_nonneg_left h6 hC₂.le
        _ = (C₂ * √(C₁ * A)) * K * Real.exp E := by ring
        _ ≤ C * K * Real.exp (C * ‖ζ‖ ^ 2 * t - c * (ρ ^ 2 / t)) := by
          gcongr
    have hloc : ∀ y₀ : Vec d, euclideanNorm (y₀ - x₀) < ρ / 8 →
        ∀ᵐ y ∂volume, y ∈ PDE.euclideanBall y₀ (3 * r / 16) → ‖w t y‖ ≤ B := by
      intro y₀ hy₀
      have hsub4 : PDE.euclideanBall y₀ r ⊆ {y | euclideanNorm (y - x₀) ≤ ρ / 4} := by
        intro y hy
        rw [mem_euclideanBall_iff_euclideanNorm_lt y y₀ hr0] at hy
        have := euclideanNorm_sub_le_add y y₀ x₀
        change euclideanNorm (y - x₀) ≤ ρ / 4
        linarith
      have hsubρ : PDE.euclideanBall y₀ r ⊆ {y | euclideanNorm (y - x₀) < ρ} := by
        intro y hy
        have h1 : euclideanNorm (y - x₀) ≤ ρ / 4 := hsub4 hy
        change euclideanNorm (y - x₀) < ρ
        linarith
      have hNs : ∀ s ∈ Icc (t - 4 * Λ * r ^ 2) t,
          (∫ y in PDE.euclideanBall y₀ r, ‖w s y‖ ^ 2) ≤ N := by
        intro s hs
        have hs' : s ∈ Ioc 0 t := ⟨by linarith [hs.1], hs.2⟩
        refine le_trans ?_ (hquarter s hs')
        exact setIntegral_mono_set (hsqint s).integrableOn
          (Eventually.of_forall fun y => sq_nonneg _) (Eventually.of_forall hsub4)
      filter_upwards [hL y₀ r N hr0 hrζ hrt hsubρ hNs] with y hy hy'
      exact (hy hy').trans hfinal
    rw [ae_iff]
    refine measure_null_of_locally_null _ fun y₀ hy₀ => ?_
    obtain ⟨h8, -⟩ := Classical.not_imp.mp hy₀
    have h316 : 0 < 3 * r / 16 := by positivity
    have hmem : y₀ ∈ PDE.euclideanBall y₀ (3 * r / 16) := by
      rw [mem_euclideanBall_iff_euclideanNorm_lt y₀ y₀ h316, sub_self,
        euclideanNorm_eq_norm_toLp, WithLp.toLp_zero, norm_zero]
      exact h316
    refine ⟨_, inter_mem_nhdsWithin _ ((PDE.isOpen_euclideanBall _ _).mem_nhds hmem), ?_⟩
    refine measure_mono_null (fun y hy => ?_) (ae_iff.mp (hloc y₀ h8))
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨-, hy3⟩ := Classical.not_imp.mp hy1
    exact Classical.not_imp.mpr ⟨hy2, hy3⟩

/-- **Pointwise bound in a ball** for the forward equation: zero data and a bound
`K` in a ball of radius `ρ` give a Gaussian bound at the center, with no power of
the time. -/
theorem pointwise_bound_in_ball (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ1 : 1 ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (a : Vec d → Mat d) (hEll : IsElliptic Λ a)
      (hc : ∀ j k, Continuous (fun x => a x j k)) (i : Fin d) (ζ : ℂ)
      (x₀ : Vec d) (ρ t K : ℝ), 0 < ρ → 0 < t → 0 ≤ K →
    ∀ (w w' : ℝ → Lp ℂ 2 (volume : Measure (Vec d)))
      (G : ℝ → Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      ContinuousOn w (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s) →
      ContinuousOn w' (Ioc 0 t) →
      (∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → w 0 y = 0) →
      (∀ s ∈ Ioo 0 t, IsPhysicalH1Graph volume (Or.inl rfl) (w s) (G s)) →
      (∀ j, ContinuousOn (fun s => G s j) (Ioc 0 t)) →
      (∀ s ∈ Ioo 0 t, ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
          (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
        IsPhysicalH1Graph volume (Or.inl rfl) v J →
        (∀ᵐ y ∂volume, y ∉ {y | euclideanNorm (y - x₀) < ρ} → v y = 0) →
        (∫ y, v y * w' s y) + physicalBilinearForm volume a
            (memLp_complex_elliptic_entry volume a Λ (lt_of_lt_of_le zero_lt_one hΛ1) hEll hc)
            i 0 0 v J (w s) (G s) -
          ζ * (∫ y, v y * (∑ j, (a y j i : ℂ) * G s j y)) = 0) →
      (∀ s ∈ Icc 0 t, ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → ‖w s y‖ ≤ K) →
      ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ / 8 →
        ‖w t y‖ ≤ C * K * Real.exp (C * ‖ζ‖ ^ 2 * t - c * (ρ ^ 2 / t)) := by
  have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  obtain ⟨C₁, hC₁, hW⟩ := weighted_energy_on_ball d hd Λ hΛ hΛ1
  obtain ⟨C₂, hC₂, hL⟩ := local_bound_on_small_ball d Λ hΛ1
  obtain ⟨C, c, hC, hc0, h⟩ := pointwise_of_weighted_and_local d hd Λ hΛ1 C₁ C₂ hC₁ hC₂
  refine ⟨C, c, hC, hc0, ?_⟩
  intro a hEll hc i ζ x₀ ρ t K hρ ht hK w w' G hwc hwd hw' hw0 hgraph hGc hweak hwK
  refine h ζ x₀ ρ t K hρ ht hK w (fun s hs q hq => ?_) (fun y₀ r N hr hrζ hrt hsub hN => ?_)
    (hwK t ⟨ht.le, le_rfl⟩)
  · have hIoo : Ioo (0 : ℝ) s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2
    have hIcc : Icc (0 : ℝ) s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    exact hW a hEll hc i ζ x₀ ρ s q K hρ hs.1.le hq hK w w' G (hwc.mono hIcc)
      (fun σ hσ => hwd σ (hIoo hσ)) hw0 (fun σ hσ => hgraph σ (hIoo hσ))
      (fun σ hσ => hweak σ (hIoo hσ)) (fun σ hσ => hwK σ (hIcc hσ))
  · refine hL a hEll hc i ζ y₀ r t N hr hrζ hrt w w' G hwc hwd hw' hgraph hGc
      (fun σ hσ v J hvJ hv => hweak σ hσ v J hvJ ?_) hN
    filter_upwards [hv] with y hy hyn
    exact hy fun hmem => hyn (hsub hmem)

/-- **Pointwise bound in a ball** for the transpose equation. -/
theorem transpose_pointwise_bound_in_ball (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ1 : 1 ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (a : Vec d → Mat d) (hEll : IsElliptic Λ a)
      (hc : ∀ j k, Continuous (fun x => a x j k)) (i : Fin d) (ζ : ℂ)
      (x₀ : Vec d) (ρ t K : ℝ), 0 < ρ → 0 < t → 0 ≤ K →
    ∀ (w w' : ℝ → Lp ℂ 2 (volume : Measure (Vec d)))
      (G : ℝ → Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      ContinuousOn w (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s) →
      ContinuousOn w' (Ioc 0 t) →
      (∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → w 0 y = 0) →
      (∀ s ∈ Ioo 0 t, IsPhysicalH1Graph volume (Or.inl rfl) (w s) (G s)) →
      (∀ j, ContinuousOn (fun s => G s j) (Ioc 0 t)) →
      (∀ s ∈ Ioo 0 t, ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
          (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
        IsPhysicalH1Graph volume (Or.inl rfl) v J →
        (∀ᵐ y ∂volume, y ∉ {y | euclideanNorm (y - x₀) < ρ} → v y = 0) →
        (∫ y, v y * w' s y) + physicalBilinearForm volume a
            (memLp_complex_elliptic_entry volume a Λ (lt_of_lt_of_le zero_lt_one hΛ1) hEll hc)
            i 0 0 v J (w s) (G s) -
          ζ * (∫ y, w s y * (∑ j, (a y j i : ℂ) * J j y)) = 0) →
      (∀ s ∈ Icc 0 t, ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → ‖w s y‖ ≤ K) →
      ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ / 8 →
        ‖w t y‖ ≤ C * K * Real.exp (C * ‖ζ‖ ^ 2 * t - c * (ρ ^ 2 / t)) := by
  have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  obtain ⟨C₁, hC₁, hW⟩ := transpose_weighted_energy_on_ball d hd Λ hΛ
  obtain ⟨C₂, hC₂, hL⟩ := transpose_local_bound_on_small_ball d Λ hΛ1
  obtain ⟨C, c, hC, hc0, h⟩ := pointwise_of_weighted_and_local d hd Λ hΛ1 C₁ C₂ hC₁ hC₂
  refine ⟨C, c, hC, hc0, ?_⟩
  intro a hEll hc i ζ x₀ ρ t K hρ ht hK w w' G hwc hwd hw' hw0 hgraph hGc hweak hwK
  refine h ζ x₀ ρ t K hρ ht hK w (fun s hs q hq => ?_) (fun y₀ r N hr hrζ hrt hsub hN => ?_)
    (hwK t ⟨ht.le, le_rfl⟩)
  · have hIoo : Ioo (0 : ℝ) s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2
    have hIcc : Icc (0 : ℝ) s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    exact hW a hEll hc i ζ x₀ ρ s q K hρ hs.1.le hq hK w w' G (hwc.mono hIcc)
      (fun σ hσ => hwd σ (hIoo hσ)) hw0 (fun σ hσ => hgraph σ (hIoo hσ))
      (fun σ hσ => hweak σ (hIoo hσ)) (fun σ hσ => hwK σ (hIcc hσ))
  · refine hL a hEll hc i ζ y₀ r t N hr hrζ hrt w w' G hwc hwd hw' hgraph hGc
      (fun σ hσ v J hvJ hv => hweak σ hσ v J hvJ ?_) hN
    filter_upwards [hv] with y hy hyn
    exact hy fun hmem => hyn (hsub hmem)

end EinsteinFull
