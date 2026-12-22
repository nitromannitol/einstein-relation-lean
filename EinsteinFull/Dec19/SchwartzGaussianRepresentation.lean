import EinsteinFull.Dec19.IteratedDerivativeIntegral
import EinsteinFull.Dec19.GaussianAverageDerivative
import EinsteinFull.Dec19.GaussianAverageLimit

/-!
# Representation of a Schwartz function by Gaussian averages

Fix a symmetric positive definite matrix `A` and let `L G = G - (1/2) ∑ A i j ∂_i ∂_j G` act on
complex Schwartz functions. For `n ≥ 1`, every Schwartz function `F` is recovered from its
`n`-th image `L^n F` by averaging against the Gaussian densities with covariance `v A` and then
against the Gamma weight `v ^ (n - 1) e ^ (-v) / (n - 1)!` in the time `v`.

The proof sets `u k v` equal to the Gaussian average at time `v` of `L^k F` at the point `x`
(and to `(L^k F) x` for `v ≤ 0`). These functions are bounded and continuous on `[0, ∞)`, and the
heat equation for the density gives `(u k)' = u k - u (k + 1)` for positive times. The general
iterated integration by parts then yields the formula.
-/

open MeasureTheory EinsteinRelation Set Filter
open scoped SchwartzMap Topology
open LineDeriv

noncomputable section

namespace EinsteinFull

variable {d : ℕ}

/-- The operator `G ↦ G - (1/2) ∑ A i j ∂_i ∂_j G` on complex Schwartz functions. -/
def gaussianStepOp (A : Mat d) (G : 𝓢(Vec d, ℂ)) : 𝓢(Vec d, ℂ) :=
  G - (1 / 2 : ℂ) • ∑ i, ∑ j, (A i j : ℂ) •
    LineDeriv.lineDerivOp (unitVector i) (LineDeriv.lineDerivOp (unitVector j) G)

/-- The second iterated derivative of a Schwartz function in two directions is the repeated
directional derivative. -/
lemma iteratedFDeriv_two_eq_lineDerivOp' (G : 𝓢(Vec d, ℂ)) (z a b : Vec d) :
    iteratedFDeriv ℝ 2 G z ![a, b] = (∂_{a} (∂_{b} G)) z := by
  rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  rfl

/-- Pointwise value of the operator in terms of the second derivative. -/
lemma gaussianStepOp_apply (A : Mat d) (G : 𝓢(Vec d, ℂ)) (z : Vec d) :
    gaussianStepOp A G z = G z - (1 / 2 : ℂ) * ∑ i, ∑ j, (A i j : ℂ) *
      iteratedFDeriv ℝ 2 G z ![unitVector i, unitVector j] := by
  simp only [gaussianStepOp, sub_apply, smul_apply, sum_apply, smul_eq_mul,
    iteratedFDeriv_two_eq_lineDerivOp']

/-- The product of the density at a positive time with a reflected and translated Schwartz
function is integrable. -/
lemma integrable_anisotropicGaussian_mul_schwartz {A : Mat d} (hA : A.PosDef) {v : ℝ}
    (hv : 0 < v) (G : 𝓢(Vec d, ℂ)) (x : Vec d) :
    Integrable (fun y => (anisotropicGaussian A v y : ℂ) * G (x - y)) :=
  (integrable_anisotropicGaussian A hA v hv).ofReal.mul_bdd (c := SchwartzMap.seminorm ℝ 0 0 G)
    (G.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun y => SchwartzMap.norm_le_seminorm ℝ G (x - y))

/-- The time derivative of the Gaussian average of `G` is the average of `G` minus the average
of its image under the operator. -/
lemma hasDerivAt_gaussian_average_step {A : Mat d} (hA : A.PosDef) (G : 𝓢(Vec d, ℂ))
    (x : Vec d) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun s => ∫ y, (anisotropicGaussian A s y : ℂ) * G (x - y))
      ((∫ y, (anisotropicGaussian A v y : ℂ) * G (x - y)) -
        ∫ y, (anisotropicGaussian A v y : ℂ) * gaussianStepOp A G (x - y)) v := by
  refine (hasDerivAt_integral_anisotropicGaussian_mul hA G x hv).congr_deriv ?_
  rw [← integral_sub (integrable_anisotropicGaussian_mul_schwartz hA hv G x)
    (integrable_anisotropicGaussian_mul_schwartz hA hv _ x)]
  congr 1
  funext y
  rw [gaussianStepOp_apply]
  ring

/-- A complex Schwartz function equals the Gamma-weighted time integral of the Gaussian averages
of its `n`-th image under `G ↦ G - (1/2) ∑ A i j ∂_i ∂_j G`, for every `n ≥ 1`. -/
theorem schwartz_eq_integral_gaussian_iterate {d : ℕ} {A : Mat d} (hA : A.PosDef)
    (F : 𝓢(Vec d, ℂ)) {n : ℕ} (hn : 1 ≤ n) (x : Vec d) :
    F x = ((n - 1).factorial : ℝ)⁻¹ • ∫ v in Ioi (0 : ℝ), (v ^ (n - 1) * Real.exp (-v)) •
      ∫ y, (anisotropicGaussian A v y : ℂ) *
        ((fun G : 𝓢(Vec d, ℂ) => G - (1 / 2 : ℂ) • ∑ i, ∑ j, (A i j : ℂ) •
          LineDeriv.lineDerivOp (unitVector i) (LineDeriv.lineDerivOp (unitVector j) G))^[n] F)
          (x - y) := by
  -- The iterates of the operator, and their Gaussian averages extended by the value at `x`.
  let Fk : ℕ → 𝓢(Vec d, ℂ) := fun k => (gaussianStepOp A)^[k] F
  let u : ℕ → ℝ → ℂ := fun k v =>
    if 0 < v then ∫ y, (anisotropicGaussian A v y : ℂ) * Fk k (x - y) else Fk k x
  let M : ℝ := ∑ k ∈ Finset.range (n + 1), SchwartzMap.seminorm ℝ 0 0 (Fk k)
  have hFb : ∀ k ≤ n, ∀ z, ‖Fk k z‖ ≤ M := fun k hk z =>
    (SchwartzMap.norm_le_seminorm ℝ _ z).trans
      (Finset.single_le_sum (f := fun k => SchwartzMap.seminorm ℝ 0 0 (Fk k))
        (fun i _ => apply_nonneg _ _) (Finset.mem_range.mpr (by omega)))
  have hEq : ∀ k, ∀ v, 0 < v →
      u k v = ∫ y, (anisotropicGaussian A v y : ℂ) * Fk k (x - y) :=
    fun k v hv => if_pos hv
  -- The derivative relation at positive times.
  have hderiv : ∀ k, ∀ v, 0 < v → HasDerivAt (u k) (u k v - u (k + 1) v) v := by
    intro k v hv
    have h := hasDerivAt_gaussian_average_step hA (Fk k) x hv
    have hs : Fk (k + 1) = gaussianStepOp A (Fk k) := Function.iterate_succ_apply' _ _ _
    rw [hEq k v hv, hEq (k + 1) v hv, hs]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hv] with s hs'
    exact hEq k s hs'
  -- Continuity on `[0, ∞)`.
  have hcont : ∀ k, ContinuousOn (u k) (Ici 0) := by
    intro k v hv
    rcases (mem_Ici.mp hv).eq_or_lt with h0 | hpos
    · subst h0
      rw [← continuousWithinAt_Ioi_iff_Ici]
      have hlim := (norm_integral_anisotropicGaussian_mul_le hA (Fk k).continuous
        (fun z => SchwartzMap.norm_le_seminorm ℝ (Fk k) z) x).2
      have hu0 : u k 0 = Fk k x := if_neg (lt_irrefl 0)
      unfold ContinuousWithinAt
      rw [hu0]
      exact hlim.congr' (eventually_mem_nhdsWithin.mono fun v hv => (hEq k v hv).symm)
    · exact (hderiv k v hpos).continuousAt.continuousWithinAt
  -- Uniform bound on `[0, ∞)`.
  have hbound : ∀ k ≤ n, ∀ v, 0 ≤ v → ‖u k v‖ ≤ M := by
    intro k hk v _
    by_cases hpos : 0 < v
    · rw [hEq k v hpos]
      exact (norm_integral_anisotropicGaussian_mul_le hA (Fk k).continuous (hFb k hk) x).1 v hpos
    · have hu : u k v = Fk k x := if_neg hpos
      rw [hu]
      exact hFb k hk x
  have key := eq_integral_of_iterated_derivative hn (fun k _ => hcont k) hbound
    (fun k _ => hderiv k)
  have h00 : u 0 0 = F x := if_neg (lt_irrefl 0)
  rw [h00] at key
  rw [key]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  rw [hEq n v hv]
  rfl

end EinsteinFull
