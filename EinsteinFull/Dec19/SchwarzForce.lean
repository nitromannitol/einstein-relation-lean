import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.Holder

/-!
# A Schwarz-lemma bound for weakly holomorphic families in `L²`

Let `w ↦ F w` be a family of `n`-tuples of complex `L²` functions, indexed by a complex
parameter, which is holomorphic in the weak sense: every pairing
`w ↦ ∑ j, ∫ F w j * g j` with a fixed tuple `g` of `L²` functions is entire.
If the `ℓ²`-sum of the `L²` norms of `F w` is bounded by `M` on the closed disc of radius `ρ`,
then the distance of `F z` from `F 0` in the same norm is at most `2 M ‖z‖ / ρ`.

The proof views a tuple as a vector of the Hilbert sum of `n` copies of `L²`. Pairing with the
complex conjugate of a tuple is the inner product with that tuple, so the inner product of a
fixed vector with `F w` is an entire scalar function, to which the Schwarz lemma applies.
Choosing the fixed vector equal to `F z - F 0` gives the claim.
-/

open MeasureTheory Metric
open scoped ENNReal

namespace EinsteinFull.Dec19

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integrating `f` against the complex conjugate of `h` gives the `L²` inner product of
`h` and `f`. -/
theorem integral_mul_star_eq_inner (f h : Lp ℂ 2 μ) :
    ∫ x, f x * (star h : Lp ℂ 2 μ) x ∂μ = inner ℂ h f := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star h] with x hx
  rw [hx]
  simp

/-- The norm of a tuple in the Hilbert sum of copies of `L²` is the square root of the sum of
the squared `L²` norms of its entries. -/
theorem norm_toLp_eq (n : ℕ) (v : Fin n → Lp ℂ 2 μ) :
    ‖(WithLp.toLp 2 v : PiLp 2 (fun _ : Fin n => Lp ℂ 2 μ))‖ = Real.sqrt (∑ j, ‖v j‖ ^ 2) := by
  rw [PiLp.norm_eq_of_L2]

/-- The inner product of a vector `U` of the Hilbert sum with a tuple `v` is the sum of the
integrals of the entries of `v` against the complex conjugates of the entries of `U`. -/
theorem inner_toLp_eq_sum (n : ℕ) (U : PiLp 2 (fun _ : Fin n => Lp ℂ 2 μ))
    (v : Fin n → Lp ℂ 2 μ) :
    inner ℂ U (WithLp.toLp 2 v : PiLp 2 (fun _ : Fin n => Lp ℂ 2 μ))
      = ∑ j, ∫ x, v j x * (star (U j) : Lp ℂ 2 μ) x ∂μ := by
  rw [PiLp.inner_apply]
  simp only [integral_mul_star_eq_inner]

/-- Schwarz lemma for the inner product of a fixed vector `H` with the family: inside the disc
of radius `ρ`, the change of this inner product from `0` to `z` is at most
`2 M ‖H‖ ‖z‖ / ρ`. -/
theorem norm_inner_sub_le (μ : Measure Ω) (n : ℕ) (F : ℂ → Fin n → Lp ℂ 2 μ)
    (hF : ∀ g : Fin n → Lp ℂ 2 μ, Differentiable ℂ (fun w => ∑ j, ∫ x, F w j x * g j x ∂μ))
    (ρ M : ℝ) (hρ : 0 < ρ)
    (hM : ∀ w : ℂ, ‖w‖ ≤ ρ → Real.sqrt (∑ j, ‖F w j‖ ^ 2) ≤ M)
    (H : PiLp 2 (fun _ : Fin n => Lp ℂ 2 μ)) (z : ℂ) (hz : ‖z‖ < ρ) :
    ‖inner ℂ H (WithLp.toLp 2 (F z) - WithLp.toLp 2 (F 0) :
      PiLp 2 (fun _ : Fin n => Lp ℂ 2 μ))‖ ≤ 2 * M * ‖H‖ / ρ * ‖z‖ := by
  set V : ℂ → PiLp 2 (fun _ : Fin n => Lp ℂ 2 μ) := fun w => WithLp.toLp 2 (F w) with hV
  set ψ : ℂ → ℂ := fun w => inner ℂ H (V w) with hψ
  -- The scalar function `ψ` is one of the pairings assumed to be entire.
  have hψd : Differentiable ℂ ψ := by
    have h := hF (fun j => star (H j))
    have e : ψ = fun w => ∑ j, ∫ x, F w j x * (star (H j) : Lp ℂ 2 μ) x ∂μ := by
      funext w
      exact inner_toLp_eq_sum n H (F w)
    rw [e]
    exact h
  have hnormV : ∀ w : ℂ, ‖w‖ ≤ ρ → ‖V w‖ ≤ M := fun w hw => by
    show ‖(WithLp.toLp 2 (F w) : PiLp 2 (fun _ : Fin n => Lp ℂ 2 μ))‖ ≤ M
    rw [norm_toLp_eq]
    exact hM w hw
  have hsub : ∀ w : ℂ, ψ w - ψ 0 = inner ℂ H (V w - V 0) := fun w => by
    show inner ℂ H (V w) - inner ℂ H (V 0) = _
    rw [inner_sub_right]
  -- By Cauchy–Schwarz, `ψ` maps the disc into the closed disc of radius `2 M ‖H‖` about `ψ 0`.
  have hmaps : Set.MapsTo ψ (ball 0 ρ) (closedBall (ψ 0) (‖H‖ * (M + M))) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_closedBall, dist_eq_norm, hsub]
    calc ‖inner ℂ H (V w - V 0)‖ ≤ ‖H‖ * ‖V w - V 0‖ := norm_inner_le_norm _ _
      _ ≤ ‖H‖ * (M + M) := by
        gcongr
        exact (norm_sub_le _ _).trans
          (add_le_add (hnormV w hw.le) (hnormV 0 (by simpa using hρ.le)))
  have key := Complex.dist_le_div_mul_dist_of_mapsTo_ball hψd.differentiableOn hmaps
    (mem_ball_zero_iff.mpr hz)
  rw [dist_eq_norm, dist_zero_right, hsub] at key
  calc _ ≤ _ := key
    _ = _ := by ring

/-- **Schwarz bound for a weakly holomorphic family in `L²`.** If every pairing of the family
`F` with a fixed tuple of `L²` functions is entire and the `ℓ²`-sum of the `L²` norms of `F w`
is at most `M` on the closed disc of radius `ρ`, then for `z` in that disc the same norm of
`F z - F 0` is at most `2 M ‖z‖ / ρ`. -/
theorem sqrt_sum_norm_sub_le_of_differentiable_pairing {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (n : ℕ) (F : ℂ → Fin n → Lp ℂ 2 μ)
    (hF : ∀ g : Fin n → Lp ℂ 2 μ, Differentiable ℂ (fun w => ∑ j, ∫ x, F w j x * g j x ∂μ))
    (ρ M : ℝ) (hρ : 0 < ρ)
    (hM : ∀ w : ℂ, ‖w‖ ≤ ρ → Real.sqrt (∑ j, ‖F w j‖ ^ 2) ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ ρ) :
    Real.sqrt (∑ j, ‖F z j - F 0 j‖ ^ 2) ≤ 2 * M * ‖z‖ / ρ := by
  have hHn : ‖(WithLp.toLp 2 (F z) - WithLp.toLp 2 (F 0) :
      PiLp 2 (fun _ : Fin n => Lp ℂ 2 μ))‖ = Real.sqrt (∑ j, ‖F z j - F 0 j‖ ^ 2) := by
    rw [← WithLp.toLp_sub, norm_toLp_eq]
    simp only [Pi.sub_apply]
  rw [← hHn]
  set H : PiLp 2 (fun _ : Fin n => Lp ℂ 2 μ) :=
    WithLp.toLp 2 (F z) - WithLp.toLp 2 (F 0) with hH
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans (hM 0 (by simpa using hρ.le))
  have hnormV : ∀ w : ℂ, ‖w‖ ≤ ρ →
      ‖(WithLp.toLp 2 (F w) : PiLp 2 (fun _ : Fin n => Lp ℂ 2 μ))‖ ≤ M := fun w hw => by
    rw [norm_toLp_eq]
    exact hM w hw
  rcases hz.lt_or_eq with hlt | heq
  · -- Inside the disc, apply the Schwarz bound with the vector `H = F z - F 0` itself.
    have key := norm_inner_sub_le μ n F hF ρ M hρ hM H z hlt
    rw [← hH, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at key
    have e1 : ‖H‖ ^ 2 = ‖H‖ * ‖H‖ := sq _
    have e2 : 2 * M * ‖H‖ / ρ * ‖z‖ = ‖H‖ * (2 * M * ‖z‖ / ρ) := by ring
    rw [e1, e2] at key
    rcases (norm_nonneg H).eq_or_lt with h0 | hpos
    · rw [← h0]
      positivity
    · exact le_of_mul_le_mul_left key hpos
  · -- On the boundary circle, the triangle inequality suffices.
    rw [heq, mul_div_assoc, div_self hρ.ne', mul_one, two_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (hnormV z hz) (hnormV 0 (by simpa using hρ.le)))

end EinsteinFull.Dec19
