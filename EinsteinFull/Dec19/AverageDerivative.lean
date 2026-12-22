import EinsteinFull.Blueprint.G3.Proofs.W1SplitTailClosure
import EinsteinFull.Blueprint.G2.Proofs.W4BootstrapPoint
import EinsteinFull.Calculus.C7UnitInitializationSupport
import EinsteinFull.Calculus.S2SmoothingOperator
import EinsteinFull.Work.W4.HomogeneousHorizontalCalculusSupport

/-!
# Gaussian averages of horizontal derivatives in `Lᵖ`

The Gaussian average of a horizontal derivative `∂_k F` equals the first Gaussian derivative
average of `F`. Since derivative averages do not see constants, `F` may be replaced by its
centered version, and half of the Gaussian time is spent on a plain Gaussian average. The
remaining first derivative average is a scalar kernel average whose kernel has `L¹` norm at
most `(sourceReducedBound Λ + 1) (s/2)^{-1/2}`, and such kernel averages act boundedly on `Lᵖ`.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace EinsteinFull
open EinsteinRelation EinsteinFull.Blueprint

/-- The scalar kernel of the first derivative average in direction `k` at time `u`. -/
private noncomputable def firstDerivKernel {d : ℕ} {Λ r : ℝ} (Q : EnvironmentLaw d Λ r)
    (u : ℝ) (k : Fin d) : Vec d → ℂ :=
  fun x => (((homogenizedCoefficient Q)⁻¹.mulVec x k *
    anisotropicGaussian (homogenizedCoefficient Q) u x / u : ℝ) : ℂ)

private theorem firstDerivKernel_continuous {d : ℕ} {Λ r : ℝ} (Q : EnvironmentLaw d Λ r)
    (u : ℝ) (k : Fin d) : Continuous (firstDerivKernel Q u k) :=
  Complex.continuous_ofReal.comp
    (((continuous_mulVec_coord _ k).mul (continuous_anisotropicGaussian' _ _)).div_const u)

private theorem firstDerivKernel_integrable {d : ℕ} {Λ r : ℝ} (Q : EnvironmentLaw d Λ r)
    {u : ℝ} (hu : 0 < u) (k : Fin d) : Integrable (firstDerivKernel Q u k) :=
  ((integrable_mulVec_mul_anisotropicGaussian (homogenizedCoefficient Q)
    (posDef_homogenizedCoefficient Q) (homogenizedCoefficient Q)⁻¹ k u hu).div_const u).ofReal

/-- The kernel has, pointwise, the size of the coordinate derivative of the Gaussian density. -/
private theorem norm_firstDerivKernel {d : ℕ} {Λ r : ℝ} (Q : EnvironmentLaw d Λ r)
    (u : ℝ) (k : Fin d) (x : Vec d) :
    ‖firstDerivKernel Q u k x‖ =
      ‖fderiv ℝ (anisotropicGaussian (homogenizedCoefficient Q) u) x (unitVector k)‖ := by
  rw [fderiv_anisotropicGaussian_coordinate (homogenizedCoefficient Q)
    (homogenizedMatrix_transpose Q)]
  unfold firstDerivKernel
  rw [Complex.norm_real]
  have he : -((homogenizedCoefficient Q)⁻¹.mulVec x) k / u *
      anisotropicGaussian (homogenizedCoefficient Q) u x =
      -((homogenizedCoefficient Q)⁻¹.mulVec x k *
        anisotropicGaussian (homogenizedCoefficient Q) u x / u) := by ring
  rw [he, norm_neg]

/-- The `L¹` norm of the kernel at time `u` is at most `(sourceReducedBound Λ + 1) u^{-1/2}`. -/
private theorem integral_norm_firstDerivKernel_le {d : ℕ} {Λ r : ℝ} (Q : EnvironmentLaw d Λ r)
    {u : ℝ} (hu : 0 < u) (k : Fin d) :
    (∫ x : Vec d, ‖firstDerivKernel Q u k x‖) ≤
      (sourceReducedBound Λ + 1) * u ^ (-(1 : ℝ) / 2) := by
  calc
    (∫ x : Vec d, ‖firstDerivKernel Q u k x‖) =
        ∫ x : Vec d, ‖fderiv ℝ (anisotropicGaussian (homogenizedCoefficient Q) u) x
          (unitVector k)‖ :=
      integral_congr_ae (Eventually.of_forall fun x => norm_firstDerivKernel Q u k x)
    _ ≤ _ := UnitInitialization.integral_norm_homogenizedDensity_derivative_le Q k hu

/-- The Gaussian average of a horizontal derivative `∂_k F` at time `s` is the first derivative
average at time `s / 2` of the Gaussian average at time `s / 2` of the centered field, written
as a kernel average. -/
private theorem gaussianAverage_horizontalDerivative_eq {d : ℕ} (hd : 2 ≤ d) {Λ r : ℝ}
    (Q : EnvironmentLaw d Λ r) (s : ℝ) (hs : 0 < s) (k : Fin d)
    (F g : Lp ℂ 2 (reducedLaw Q))
    (hF : HasComplexHorizontalDerivative (reducedLaw Q) (reducedLaw_stationary Q) k F g) :
    gaussianAverage hd Q s hs g =
      kernelAvg (reducedLaw Q) (reducedLaw_stationary Q) (firstDerivKernel Q (s / 2) k)
        (gaussianAverage hd Q (s / 2) (half_pos hs) (centeredComplexLp Q F)) := by
  have h0 (t : ℝ) (ht : 0 < t) (f : Lp ℂ 2 (reducedLaw Q)) (dirs : Fin 0 → Fin d) :
      gaussianDerivativeAverage hd Q t ht 0 dirs f = gaussianAverage hd Q t ht f := by
    simp only [gaussianDerivativeAverage, iteratedFDeriv_zero_apply, gaussianAverage,
      ← homogenizedGaussianKernel_neg_force, neg_zero]
  have hA := SplitTail.gaussianDerivativeAverage_hasHorizontalDerivative hd Q s hs 0
    (fun _ => k) F
  rw [h0] at hA
  have hB : HasComplexHorizontalDerivative (reducedLaw Q) (reducedLaw_stationary Q) k
      (gaussianAverage hd Q s hs F) (gaussianAverage hd Q s hs g) :=
    hF.homogeneousAverage ⟨0, by omega⟩ s hs 0
  rw [hB.unique hA, ← UnitInitialization.gaussianDerivativeAverage_one_centered hd Q s hs F k,
    SplitTail.gaussianDerivativeAverage_half_split hd Q s hs,
    gaussianDerivativeAverage_eq_kernelAvg hd Q (half_pos hs)]
  rfl

/-- The Gaussian average at time `s` of a horizontal derivative is bounded in `Lᵖ` by
`s ^ (-1/2)` times the Gaussian average at time `s / 2` of the centered field. -/
theorem eLpNorm_gaussianAverage_horizontalDerivative_le {d : ℕ} (hd : 2 ≤ d) {Λ r : ℝ}
    (Q : EnvironmentLaw d Λ r) (p : ℝ) (hp : 2 ≤ p) (s : ℝ) (hs : 0 < s) (k : Fin d)
    (F g : Lp ℂ 2 (reducedLaw Q))
    (hF : HasComplexHorizontalDerivative (reducedLaw Q) (reducedLaw_stationary Q) k F g)
    (hmem : MemLp (gaussianAverage hd Q (s / 2) (half_pos hs) (centeredComplexLp Q F) :
      FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)) :
    MemLp (gaussianAverage hd Q s hs g : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ∧
    (eLpNorm (gaussianAverage hd Q s hs g : FieldPair d → ℂ) (ENNReal.ofReal p)
        (reducedLaw Q)).toReal ≤
      (sourceReducedBound Λ + 1) * (s / 2) ^ (-(1 : ℝ) / 2) *
        (eLpNorm (gaussianAverage hd Q (s / 2) (half_pos hs) (centeredComplexLp Q F) :
          FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal := by
  have hb := bootstrap_point_kernel_Lp Q p hp (firstDerivKernel Q (s / 2) k)
    (firstDerivKernel_continuous Q (s / 2) k) (firstDerivKernel_integrable Q (half_pos hs) k)
    _ hmem
  dsimp only at hb
  rw [gaussianAverage_horizontalDerivative_eq hd Q s hs k F g hF]
  refine ⟨hb.1, hb.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (integral_norm_firstDerivKernel_le Q (half_pos hs) k)
    ENNReal.toReal_nonneg

end EinsteinFull
