import EinsteinFull.Frozen.ClockGaussianProfile
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# A difference bound for holomorphic functions on a disc

A function that is holomorphic in an open disc of radius `ρ` about the origin, continuous up to
the boundary and bounded by `K` on the boundary circle differs from its value at the centre by
at most `2 K |ζ| / ρ` at every point `ζ` of the closed disc. The proof applies the maximum
principle to the difference quotient `(f w - f 0) / w`, which extends holomorphically to the
centre.
-/

namespace EinsteinFull

/-- A function holomorphic in the disc of radius `ρ` and bounded by `K` on its boundary circle
differs from its value at the centre by at most `2 K |ζ| / ρ` on the closed disc. -/
theorem norm_sub_le_of_norm_le_on_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {ρ K : ℝ} (hρ : 0 < ρ)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 ρ)) (hK : ∀ w : ℂ, ‖w‖ = ρ → ‖f w‖ ≤ K)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ ρ) :
    ‖f ζ - f 0‖ ≤ 2 * K * ‖ζ‖ / ρ := by
  have hcl : closure (Metric.ball (0 : ℂ) ρ) = Metric.closedBall 0 ρ :=
    closure_ball 0 hρ.ne'
  have hfr : frontier (Metric.ball (0 : ℂ) ρ) = Metric.sphere 0 ρ :=
    frontier_ball 0 hρ.ne'
  -- The maximum principle bounds the value at the centre by `K`.
  have hf0 : ‖f 0‖ ≤ K := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hf ?_ ?_
    · intro z hz
      rw [hfr, mem_sphere_zero_iff_norm] at hz
      exact hK z hz
    · rw [hcl]
      exact Metric.mem_closedBall_self hρ.le
  -- The difference quotient at the centre is holomorphic in the disc and continuous up to
  -- the boundary.
  set g := dslope f 0 with hg_def
  have hball : Metric.ball (0 : ℂ) ρ ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 hρ
  have hg : DiffContOnCl ℂ g (Metric.ball 0 ρ) := by
    refine ⟨(Complex.differentiableOn_dslope hball).2 hf.differentiableOn, ?_⟩
    rw [hcl]
    refine (continuousOn_dslope (Metric.closedBall_mem_nhds 0 hρ)).2 ⟨?_, ?_⟩
    · rw [← hcl]
      exact hf.continuousOn
    · exact hf.differentiableAt Metric.isOpen_ball (Metric.mem_ball_self hρ)
  -- On the boundary circle the difference quotient is bounded by `2 K / ρ`.
  have hgK : ∀ z ∈ frontier (Metric.ball (0 : ℂ) ρ), ‖g z‖ ≤ 2 * K / ρ := by
    intro z hz
    rw [hfr, mem_sphere_zero_iff_norm] at hz
    have h1 : (z - 0) • g z = f z - f 0 := sub_smul_dslope f 0 z
    have h2 : ‖z‖ * ‖g z‖ = ‖f z - f 0‖ := by
      rw [← h1, sub_zero, norm_smul]
    have h3 : ‖f z - f 0‖ ≤ 2 * K := by
      calc ‖f z - f 0‖ ≤ ‖f z‖ + ‖f 0‖ := norm_sub_le _ _
        _ ≤ 2 * K := by linarith [hK z hz]
    rw [le_div_iff₀ hρ, mul_comm, ← hz, h2]
    exact h3
  have hgζ : ‖g ζ‖ ≤ 2 * K / ρ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hg hgK ?_
    rw [hcl, mem_closedBall_zero_iff]
    exact hζ
  -- Multiplying back by `ζ` gives the bound for the difference.
  have h1 : (ζ - 0) • g ζ = f ζ - f 0 := sub_smul_dslope f 0 ζ
  rw [← h1, sub_zero, norm_smul]
  calc ‖ζ‖ * ‖g ζ‖ ≤ ‖ζ‖ * (2 * K / ρ) :=
        mul_le_mul_of_nonneg_left hgζ (norm_nonneg _)
    _ = 2 * K * ‖ζ‖ / ρ := by ring

end EinsteinFull
