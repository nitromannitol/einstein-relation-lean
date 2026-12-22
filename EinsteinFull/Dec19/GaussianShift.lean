import EinsteinFull.Work.W3.GaussianSchwartzBoundsSupport
import EinsteinFull.Work.W3.GaussianProfileScalingSupport
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Gaussian kernels with a complex shift

The kernel of `(1/2) A : D² + ζ (A e_i) · D` for a symmetric elliptic real matrix `A`, with its
entire continuation in `ζ`: the product of the two kernels with opposite shifts, the first two
moments against the kernel at time `1/4`, the Schwartz property with `L¹` bounds for all
derivatives, and the parabolic change of variables. The last section specializes to the
homogenized matrix.
-/

namespace EinsteinFull

open MeasureTheory
open EinsteinRelation
open scoped BigOperators

variable {d : ℕ}

/-- The Gaussian kernel of `(1/2) A : D² + ζ (A e_i) · D` at time `s`, written as in
`homogenizedGaussianKernel` but for an arbitrary matrix `A`. -/
noncomputable def matrixGaussianKernel (A : Mat d) (i : Fin d) (s : ℝ) (ζ : ℂ) (x : Vec d) : ℂ :=
  let v := A.mulVec (unitVector i)
  let w : Fin d → ℂ := fun j => (x j : ℂ) - ζ * (s : ℂ) * (v j : ℂ)
  (((2 * Real.pi * s) ^ (-(d : ℝ) / 2) / Real.sqrt A.det : ℝ) : ℂ) *
    Complex.exp (-(∑ j : Fin d, ∑ k : Fin d,
      w j * ((A⁻¹) j k : ℂ) * w k) / (2 * (s : ℂ)))

theorem homogenizedGaussianKernel_eq_matrixGaussianKernel {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (i : Fin d) (s : ℝ) (hs : 0 < s) (ζ : ℂ) :
    homogenizedGaussianKernel Q i s hs ζ =
      matrixGaussianKernel (homogenizedCoefficient Q) i s ζ := rfl

/-! ## Consequences of ellipticity -/

section Elliptic

variable {A : Mat d} {L : ℝ}

theorem transpose_eq_of_isElliptic_const (hA : IsElliptic L (fun _ : Vec d => A)) :
    A.transpose = A := (hA 0).1

theorem posDef_of_isElliptic_const (hL : 0 < L) (hA : IsElliptic L (fun _ : Vec d => A)) :
    A.PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, fun x hx => ?_⟩
  · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hA 0).1
  · have hsq : 0 < euclideanSq x := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
      have hj' : x j ≠ 0 := hj
      exact (mul_self_pos.mpr hj').trans_le
        (Finset.single_le_sum (fun k _ => mul_self_nonneg (x k)) (Finset.mem_univ j))
    have h := (mul_pos (inv_pos.mpr hL) hsq).trans_le (((hA 0).2 x).1)
    simpa only [star_trivial] using! h

theorem isUnit_det_of_isElliptic_const (hL : 0 < L) (hA : IsElliptic L (fun _ : Vec d => A)) :
    IsUnit A.det :=
  isUnit_iff_ne_zero.mpr (posDef_of_isElliptic_const hL hA).det_pos.ne'

private lemma abs_coord_le_euclideanNorm (x : Vec d) (j : Fin d) : |x j| ≤ euclideanNorm x := by
  have h := norm_le_pi_norm x j
  rw [Real.norm_eq_abs] at h
  exact h.trans (norm_vec_le_euclideanNorm x)

private lemma euclideanNorm_unitVector (i : Fin d) : euclideanNorm (unitVector i) = 1 := by
  simp [unitVector, euclideanNorm, euclideanSq, dot, Pi.single_apply, mul_ite]

theorem abs_entry_le_of_isElliptic_const (hL : 0 < L) (hA : IsElliptic L (fun _ : Vec d => A))
    (j k : Fin d) : |A j k| ≤ L := by
  have h := (abs_coord_le_euclideanNorm (A.mulVec (unitVector k)) j).trans
    (Correctors.isElliptic_mulVec_euclideanNorm_le hL hA (0 : Vec d) (unitVector k))
  rw [euclideanNorm_unitVector, mul_one] at h
  simpa [unitVector, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite] using h

theorem abs_inv_entry_le_of_isElliptic_const (hL : 0 < L)
    (hA : IsElliptic L (fun _ : Vec d => A)) (j k : Fin d) : |(A⁻¹) j k| ≤ L :=
  abs_entry_le_of_isElliptic_const hL (Correctors.isElliptic_inverse hL hA) j k

/-- The inverse quadratic form controls the sup norm. -/
theorem sq_norm_le_inv_quadratic (hL : 0 < L) (hA : IsElliptic L (fun _ : Vec d => A))
    (x : Vec d) : L⁻¹ * ‖x‖ ^ 2 ≤ ∑ j, ∑ k, x j * (A⁻¹) j k * x k := by
  have h := (((Correctors.isElliptic_inverse hL hA) (0 : Vec d)).2 x).1
  have hq : dot x ((A⁻¹).mulVec x) = ∑ j, ∑ k, x j * (A⁻¹) j k * x k := by
    change (∑ j, x j * (A⁻¹).mulVec x j) = _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hsq : 0 ≤ euclideanSq x := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg (fun k _ => mul_self_nonneg (x k))
  have hn : ‖x‖ ^ 2 ≤ euclideanSq x := by
    have h1 := pow_le_pow_left₀ (norm_nonneg x) (norm_vec_le_euclideanNorm x) 2
    rwa [euclideanNorm, Real.sq_sqrt hsq] at h1
  rw [← hq]
  exact (mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hL.le)).trans h

end Elliptic

/-! ## The complex shift as an exponential factor -/

theorem matrixGaussianKernel_zero_eq_ofReal (A : Mat d) (i : Fin d) (s : ℝ) (x : Vec d) :
    matrixGaussianKernel A i s 0 x = (anisotropicGaussian A s x : ℂ) := by
  simp only [matrixGaussianKernel, anisotropicGaussian, zero_mul, sub_zero,
    Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_sum, Complex.ofReal_ofNat]

private lemma shifted_quadratic (A : Mat d) (hA : A.transpose = A) (hdet : IsUnit A.det)
    (i : Fin d) (u : ℂ) (x : Vec d) :
    (∑ j, ∑ k, ((x j : ℂ) - u * (A.mulVec (unitVector i) j : ℂ)) * ((A⁻¹) j k : ℂ) *
      ((x k : ℂ) - u * (A.mulVec (unitVector i) k : ℂ))) =
      ((∑ j, ∑ k, x j * (A⁻¹) j k * x k : ℝ) : ℂ) - 2 * u * (x i : ℂ) +
        u ^ 2 * (A i i : ℂ) := by
  set v := A.mulVec (unitVector i) with hv
  have hB : (A⁻¹).transpose = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hA]
  have hsymm (j k : Fin d) : (A⁻¹) k j = (A⁻¹) j k := congrFun (congrFun hB j) k
  have hBv : (A⁻¹).mulVec v = unitVector i := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  have hright (j : Fin d) : (∑ k, ((A⁻¹) j k : ℂ) * (v k : ℂ)) = (unitVector i j : ℂ) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (congrFun hBv j)
    simpa only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul] using h
  have hxv : (∑ j, ∑ k, (x j : ℂ) * ((A⁻¹) j k : ℂ) * (v k : ℂ)) = (x i : ℂ) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, hright]
    simp [unitVector, Pi.single_apply, apply_ite Complex.ofReal, mul_ite]
  have hvx : (∑ j, ∑ k, (v j : ℂ) * ((A⁻¹) j k : ℂ) * (x k : ℂ)) = (x i : ℂ) := by
    rw [Finset.sum_comm, ← hxv]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [hsymm j k]
    ring
  have hvv : (∑ j, ∑ k, (v j : ℂ) * ((A⁻¹) j k : ℂ) * (v k : ℂ)) = (A i i : ℂ) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, hright]
    simp [hv, unitVector, Pi.single_apply, apply_ite Complex.ofReal, mul_ite]
  calc
    _ = (∑ j, ∑ k, (x j : ℂ) * ((A⁻¹) j k : ℂ) * (x k : ℂ)) -
        u * (∑ j, ∑ k, (x j : ℂ) * ((A⁻¹) j k : ℂ) * (v k : ℂ)) -
        u * (∑ j, ∑ k, (v j : ℂ) * ((A⁻¹) j k : ℂ) * (x k : ℂ)) +
        u ^ 2 * (∑ j, ∑ k, (v j : ℂ) * ((A⁻¹) j k : ℂ) * (v k : ℂ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [hxv, hvx, hvv]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      ring

/-- The shifted kernel is the centered Gaussian times an exponential of an affine function. -/
theorem matrixGaussianKernel_eq_mul_exp (A : Mat d) (hA : A.transpose = A)
    (hdet : IsUnit A.det) (i : Fin d) (s : ℝ) (hs : s ≠ 0) (ζ : ℂ) (x : Vec d) :
    matrixGaussianKernel A i s ζ x = (anisotropicGaussian A s x : ℂ) *
      Complex.exp (ζ * (x i : ℂ) - ζ ^ 2 * (s : ℂ) * (A i i : ℂ) / 2) := by
  unfold matrixGaussianKernel anisotropicGaussian
  dsimp only
  rw [shifted_quadratic A hA hdet i (ζ * (s : ℂ)) x]
  have he (q a b : ℂ) :
      -(q - 2 * (ζ * (s : ℂ)) * a + (ζ * (s : ℂ)) ^ 2 * b) / (2 * (s : ℂ)) =
        -q / (2 * (s : ℂ)) + (ζ * a - ζ ^ 2 * (s : ℂ) * b / 2) := by
    have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    field_simp
    ring
  rw [he, Complex.exp_add]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  ring

/-! ## The product of the kernels with opposite shifts -/

/-- The opposite shifts of the two kernels at time `1/2` cancel in their product. -/
theorem matrixGaussianKernel_neg_mul (A : Mat d) (hA : A.transpose = A)
    (hdet : IsUnit A.det) (i : Fin d) (z : ℂ) (x : Vec d) :
    matrixGaussianKernel A i (1 / 2) (-z) x * matrixGaussianKernel A i (1 / 2) z x =
      (anisotropicGaussian A 1 0 : ℂ) * (anisotropicGaussian A (1 / 4) x : ℂ) *
        Complex.exp (-(A i i : ℂ) * z ^ 2 / 2) := by
  have hg : anisotropicGaussian A (1 / 2) x * anisotropicGaussian A (1 / 2) x =
      anisotropicGaussian A 1 0 * anisotropicGaussian A (1 / 4) x := by
    have h := anisotropicGaussian_mul_complete_square A (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) 0 x
    rw [zero_sub, anisotropicGaussian_neg, smul_zero, sub_zero] at h
    norm_num at h ⊢
    exact h
  have he : Complex.exp (-z * (x i : ℂ) - (-z) ^ 2 * ((1 / 2 : ℝ) : ℂ) * (A i i : ℂ) / 2) *
      Complex.exp (z * (x i : ℂ) - z ^ 2 * ((1 / 2 : ℝ) : ℂ) * (A i i : ℂ) / 2) =
      Complex.exp (-(A i i : ℂ) * z ^ 2 / 2) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [matrixGaussianKernel_eq_mul_exp A hA hdet i (1 / 2) (by norm_num),
    matrixGaussianKernel_eq_mul_exp A hA hdet i (1 / 2) (by norm_num),
    mul_mul_mul_comm, he, ← Complex.ofReal_mul, hg, Complex.ofReal_mul]

/-! ## Derivatives -/

/-- The `j`-th coordinate, with complex values. -/
private noncomputable def complexCoordinate (j : Fin d) : Vec d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)

private noncomputable def coordinateTensor (j k : Fin d) (c : ℂ) :
    Vec d →L[ℝ] (Vec d →L[ℝ] ℂ) :=
  (ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ).smulRight (c • complexCoordinate j)

/-- The linear form `v ↦ (A⁻¹ x) · v` summed against `-1/s`, as a linear map in `x`. -/
private noncomputable def logGradientLinear (B : Mat d) (s : ℝ) :
    Vec d →L[ℝ] (Vec d →L[ℝ] ℂ) :=
  ∑ j, ∑ k, coordinateTensor j k ((-(B j k) / s : ℝ) : ℂ)

private lemma logGradientLinear_apply (B : Mat d) (s : ℝ) (x v : Vec d) :
    logGradientLinear B s x v = ∑ j, ∑ k, (x k : ℂ) * ((-(B j k) / s : ℝ) : ℂ) * (v j : ℂ) := by
  simp only [logGradientLinear, coordinateTensor, complexCoordinate, sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
    Complex.real_smul, smul_eq_mul, mul_assoc]

private lemma norm_double_sum_le {E : Type*} [SeminormedAddCommGroup E]
    (a : Fin d → Fin d → E) (M : ℝ) (ha : ∀ j k, ‖a j k‖ ≤ M) :
    ‖∑ j, ∑ k, a j k‖ ≤ (d : ℝ) ^ 2 * M := by
  refine ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => norm_sum_le _ _)).trans
    ((Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ha j k).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma norm_complexCoordinate_le_one (j : Fin d) : ‖complexCoordinate j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  simpa only [complexCoordinate, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, Complex.norm_real, one_mul]
    using norm_le_pi_norm x j

private lemma norm_coordinateTensor_le (j k : Fin d) (c : ℂ) :
    ‖coordinateTensor j k c‖ ≤ ‖c‖ := by
  unfold coordinateTensor
  have hp : ‖(ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    simpa only [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm x k
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
  calc
    _ ≤ 1 * (‖c‖ * 1) := mul_le_mul hp
      (mul_le_mul_of_nonneg_left (norm_complexCoordinate_le_one j) (norm_nonneg c))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    _ = _ := by ring

private lemma norm_logGradientLinear_le (B : Mat d) (s M : ℝ) (hs : 0 < s)
    (hB : ∀ j k, |B j k| ≤ M) : ‖logGradientLinear B s‖ ≤ (d : ℝ) ^ 2 * (M / s) := by
  have h (j k : Fin d) :
      ‖coordinateTensor j k ((-(B j k) / s : ℝ) : ℂ)‖ ≤ M / s := by
    refine (norm_coordinateTensor_le j k _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hs]
    exact div_le_div_of_nonneg_right (hB j k) hs.le
  exact norm_double_sum_le (fun j k => coordinateTensor j k ((-(B j k) / s : ℝ) : ℂ)) (M / s) h

theorem contDiff_matrixGaussianKernel (A : Mat d) (i : Fin d) (s : ℝ) (ζ : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (matrixGaussianKernel A i s ζ) := by
  have hc (j : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => (x j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j)
  unfold matrixGaussianKernel
  dsimp only
  apply contDiff_const.mul
  apply Complex.contDiff_exp.comp
  apply ContDiff.div_const
  apply ContDiff.neg
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro k _
  exact (((hc j).sub contDiff_const).mul contDiff_const).mul ((hc k).sub contDiff_const)

private lemma fderiv_matrixGaussianKernel_eq (A : Mat d) (hA : A.transpose = A)
    (hdet : IsUnit A.det) (i : Fin d) (s : ℝ) (hs : s ≠ 0) (ζ : ℂ) :
    fderiv ℝ (matrixGaussianKernel A i s ζ) = fun x =>
      matrixGaussianKernel A i s ζ x •
        (ζ • Complex.ofRealCLM.comp (ContinuousLinearMap.proj i) +
          logGradientLinear A⁻¹ s x) := by
  funext x
  have hB : (A⁻¹).transpose = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hA]
  have hsymm (j k : Fin d) : (A⁻¹) k j = (A⁻¹) j k := congrFun (congrFun hB j) k
  have hK : matrixGaussianKernel A i s ζ = fun y =>
      (((2 * Real.pi * s) ^ (-(d : ℝ) / 2) / Real.sqrt A.det : ℝ) : ℂ) *
        Complex.exp ((-1 / (2 * (s : ℂ))) *
            (∑ j, ∑ k, (y j : ℂ) * ((A⁻¹) j k : ℂ) * (y k : ℂ)) +
          (ζ * (y i : ℂ) - ζ ^ 2 * (s : ℂ) * (A i i : ℂ) / 2)) := by
    funext y
    rw [matrixGaussianKernel_eq_mul_exp A hA hdet i s hs]
    unfold anisotropicGaussian
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring_nf
  have hcoord (j : Fin d) : HasFDerivAt (fun y : Vec d => (y j : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)) x :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ)).hasFDerivAt
  have hq : HasFDerivAt
      (fun y : Vec d => ∑ j, ∑ k, (y j : ℂ) * ((A⁻¹) j k : ℂ) * (y k : ℂ))
      (∑ j : Fin d, ∑ k : Fin d,
        (((x j : ℂ) * ((A⁻¹) j k : ℂ)) •
            Complex.ofRealCLM.comp (ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ) +
          (x k : ℂ) • (((A⁻¹) j k : ℂ) •
            Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ)))) x :=
    HasFDerivAt.fun_sum fun j _ => HasFDerivAt.fun_sum fun k _ =>
      ((hcoord j).mul_const ((A⁻¹) j k : ℂ)).mul (hcoord k)
  have h := (((hq.const_mul (-1 / (2 * (s : ℂ)))).add
    (((hcoord i).const_mul ζ).sub_const
      (ζ ^ 2 * (s : ℂ) * (A i i : ℂ) / 2))).cexp).const_mul
      (((2 * Real.pi * s) ^ (-(d : ℝ) / 2) / Real.sqrt A.det : ℝ) : ℂ)
  have hx := congrFun hK x
  rw [hx]
  rw [hK]
  refine h.fderiv.trans ?_
  ext v
  simp only [smul_apply, add_apply,
    sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    Pi.add_apply, logGradientLinear_apply]
  have hsum : (-1 / (2 * (s : ℂ))) * (∑ j, ∑ k,
      ((x j : ℂ) * ((A⁻¹) j k : ℂ) * (v k : ℂ) + (x k : ℂ) * (((A⁻¹) j k : ℂ) * (v j : ℂ)))) =
      ∑ j, ∑ k, (x k : ℂ) * ((-((A⁻¹) j k) / s : ℝ) : ℂ) * (v j : ℂ) := by
    have hfirst : (∑ j, ∑ k, (x j : ℂ) * ((A⁻¹) j k : ℂ) * (v k : ℂ)) =
        ∑ j, ∑ k, (x k : ℂ) * ((A⁻¹) j k : ℂ) * (v j : ℂ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [hsymm j k]
    have hsecond : (∑ j, ∑ k, (x k : ℂ) * (((A⁻¹) j k : ℂ) * (v j : ℂ))) =
        ∑ j, ∑ k, (x k : ℂ) * ((A⁻¹) j k : ℂ) * (v j : ℂ) := by
      simp only [mul_assoc]
    have hrhs : (∑ j, ∑ k, (x k : ℂ) * ((-((A⁻¹) j k) / s : ℝ) : ℂ) * (v j : ℂ)) =
        (-1 / (s : ℂ)) * ∑ j, ∑ k, (x k : ℂ) * ((A⁻¹) j k : ℂ) * (v j : ℂ) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring
    simp_rw [Finset.sum_add_distrib]
    rw [hfirst, hsecond, hrhs]
    have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    field_simp
    ring
  rw [hsum]
  ring

/-- The derivative of the shifted kernel in a coordinate direction. -/
theorem fderiv_matrixGaussianKernel_coordinate (A : Mat d) (hA : A.transpose = A)
    (hdet : IsUnit A.det) (i j : Fin d) (s : ℝ) (hs : s ≠ 0) (ζ : ℂ) (x : Vec d) :
    fderiv ℝ (matrixGaussianKernel A i s ζ) x (unitVector j) =
      (ζ * (unitVector i j : ℂ) - (((A⁻¹).mulVec x j : ℝ) : ℂ) / (s : ℂ)) *
        matrixGaussianKernel A i s ζ x := by
  rw [fderiv_matrixGaussianKernel_eq A hA hdet i s hs ζ]
  have hL : logGradientLinear A⁻¹ s x (unitVector j) =
      -(((A⁻¹).mulVec x j : ℝ) : ℂ) / (s : ℂ) := by
    have hB : (A⁻¹).transpose = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hA]
    have hsymm (j k : Fin d) : (A⁻¹) k j = (A⁻¹) j k := congrFun (congrFun hB j) k
    rw [logGradientLinear_apply]
    rw [Finset.sum_eq_single j]
    · simp only [unitVector, Pi.single_eq_same, Complex.ofReal_one, mul_one, Matrix.mulVec,
        dotProduct, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring
    · intro b _ hb
      simp [unitVector, hb]
    · simp
  have he : (unitVector j i : ℝ) = unitVector i j := by
    simp only [unitVector, Pi.single_apply, eq_comm]
  simp only [smul_apply, add_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
    hL, he]
  ring

/-- With `b_j = (A⁻¹ x)_j + (z/2) δ_{ij}`, the derivative of the kernel with shift `-z`
satisfies `-(1/2) ∂_j q = b_j q`. -/
theorem neg_half_fderiv_matrixGaussianKernel (A : Mat d) (hA : A.transpose = A)
    (hdet : IsUnit A.det) (i j : Fin d) (z : ℂ) (x : Vec d) :
    -(1 / 2 : ℂ) * fderiv ℝ (matrixGaussianKernel A i (1 / 2) (-z)) x (unitVector j) =
      ((((A⁻¹).mulVec x j : ℝ) : ℂ) + z / 2 * (unitVector i j : ℂ)) *
        matrixGaussianKernel A i (1 / 2) (-z) x := by
  rw [fderiv_matrixGaussianKernel_coordinate A hA hdet i j (1 / 2) (by norm_num)]
  push_cast
  ring

/-- The corresponding identity for the kernel with shift `z`:
`-(1/2) ∂_j q + z δ_{ij} q = b_j q`. -/
theorem neg_half_fderiv_matrixGaussianKernel_add (A : Mat d) (hA : A.transpose = A)
    (hdet : IsUnit A.det) (i j : Fin d) (z : ℂ) (x : Vec d) :
    -(1 / 2 : ℂ) * fderiv ℝ (matrixGaussianKernel A i (1 / 2) z) x (unitVector j) +
        z * (unitVector i j : ℂ) * matrixGaussianKernel A i (1 / 2) z x =
      ((((A⁻¹).mulVec x j : ℝ) : ℂ) + z / 2 * (unitVector i j : ℂ)) *
        matrixGaussianKernel A i (1 / 2) z x := by
  rw [fderiv_matrixGaussianKernel_coordinate A hA hdet i j (1 / 2) (by norm_num)]
  push_cast
  ring

/-! ## Gaussian domination -/

/-- A polynomial weight and an exponential tilt are absorbed by doubling the time. -/
theorem pow_mul_exp_mul_anisotropicGaussian_le {A : Mat d} {L : ℝ} (hL : 0 < L)
    (hA : IsElliptic L (fun _ : Vec d => A)) {s a : ℝ} (hs : 0 < s) (n : ℕ) (x : Vec d) :
    (1 + ‖x‖) ^ n * Real.exp (a * ‖x‖) * anisotropicGaussian A s x ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (L * s * ((n : ℝ) + a) ^ 2) *
        anisotropicGaussian A (2 * s) x := by
  set q : ℝ := ∑ j, ∑ k, x j * (A⁻¹) j k * x k with hq
  have hsplit : anisotropicGaussian A s x =
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-q / (4 * s)) * anisotropicGaussian A (2 * s) x := by
    have hp : (2 * Real.pi * s) ^ (-(d : ℝ) / 2) =
        (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * Real.pi * (2 * s)) ^ (-(d : ℝ) / 2) := by
      have h2 : (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_div, add_neg_cancel,
          Real.rpow_zero]
      rw [show 2 * Real.pi * (2 * s) = 2 * (2 * Real.pi * s) by ring,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity), ← mul_assoc, h2, one_mul]
    have he : Real.exp (-q / (2 * s)) =
        Real.exp (-q / (4 * s)) * Real.exp (-q / (2 * (2 * s))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold anisotropicGaussian
    rw [← hq, hp, he]
    ring
  have hg : 0 ≤ anisotropicGaussian A (2 * s) x := by
    unfold anisotropicGaussian
    have := Real.pi_pos
    positivity
  have hpow : (1 + ‖x‖) ^ n ≤ Real.exp ((n : ℝ) * ‖x‖) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ‖x‖]) n
  have hexp : Real.exp ((n : ℝ) * ‖x‖) * Real.exp (a * ‖x‖) * Real.exp (-q / (4 * s)) ≤
      Real.exp (L * s * ((n : ℝ) + a) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlow := sq_norm_le_inv_quadratic hL hA x
    rw [← hq] at hlow
    have h1 : -q / (4 * s) ≤ -(L⁻¹ * ‖x‖ ^ 2) / (4 * s) :=
      div_le_div_of_nonneg_right (neg_le_neg hlow) (by positivity)
    have h2 : ((n : ℝ) + a) * ‖x‖ - L⁻¹ * ‖x‖ ^ 2 / (4 * s) ≤ L * s * ((n : ℝ) + a) ^ 2 := by
      have hid : L * s * ((n : ℝ) + a) ^ 2 -
          (((n : ℝ) + a) * ‖x‖ - L⁻¹ * ‖x‖ ^ 2 / (4 * s)) =
          (‖x‖ - 2 * L * s * ((n : ℝ) + a)) ^ 2 / (4 * L * s) := by
        field_simp
        ring
      have : 0 ≤ (‖x‖ - 2 * L * s * ((n : ℝ) + a)) ^ 2 / (4 * L * s) := by positivity
      linarith
    simp only [neg_div] at h1 ⊢
    linarith
  calc
    _ = ((1 + ‖x‖) ^ n * Real.exp (a * ‖x‖) * Real.exp (-q / (4 * s))) *
        ((2 : ℝ) ^ ((d : ℝ) / 2) * anisotropicGaussian A (2 * s) x) := by
      rw [hsplit]
      ring
    _ ≤ (Real.exp ((n : ℝ) * ‖x‖) * Real.exp (a * ‖x‖) * Real.exp (-q / (4 * s))) *
        ((2 : ℝ) ^ ((d : ℝ) / 2) * anisotropicGaussian A (2 * s) x) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) hg)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ Real.exp (L * s * ((n : ℝ) + a) ^ 2) *
        ((2 : ℝ) ^ ((d : ℝ) / 2) * anisotropicGaussian A (2 * s) x) :=
      mul_le_mul_of_nonneg_right hexp (mul_nonneg (by positivity) hg)
    _ = _ := by ring

private lemma norm_iteratedFDeriv_affine_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (b : F) (x : E) {B : ℝ} (hB : 1 ≤ B)
    (h0 : ‖b + T x‖ ≤ B) (h1 : ‖T‖ ≤ B) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => b + T y) x‖ ≤ B ^ (n + 1) := by
  cases n with
  | zero => simpa only [norm_iteratedFDeriv_zero, Nat.zero_add, pow_one] using h0
  | succ n =>
    have heq : fderiv ℝ (fun y => b + T y) = fun _ => T := by
      ext y
      rw [fderiv_const_add, T.fderiv]
    rw [← norm_iteratedFDeriv_fderiv, heq]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact h1.trans (le_self_pow₀ hB (by omega))
    | succ n =>
      rw [iteratedFDeriv_succ_const]
      simp only [Pi.zero_apply, norm_zero]
      exact pow_nonneg (le_trans (by norm_num) hB) _

/-- Derivative bounds for a function whose logarithmic derivative is affine. -/
private lemma norm_iteratedFDeriv_le_of_affine_log {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℂ) (T : E →L[ℝ] (E →L[ℝ] ℂ)) (b : E →L[ℝ] ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hdf : fderiv ℝ f = fun y => f y • (b + T y))
    (x : E) {B : ℝ} (hB : 1 ≤ B) (h0 : ‖b + T x‖ ≤ B) (h1 : ‖T‖ ≤ B)
    (n : ℕ) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ (2 : ℝ) ^ (n ^ 2) * B ^ n * ‖f x‖ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ n =>
      rw [← norm_iteratedFDeriv_fderiv, hdf]
      have hsum := norm_iteratedFDeriv_smul_le hf
        ((contDiff_const (c := b)).add T.contDiff) x (n := n)
        (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
      apply hsum.trans
      calc
        _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ((2 : ℝ) ^ (n ^ 2) * B ^ i * ‖f x‖) * B ^ (n - i + 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          have hpow : (2 : ℝ) ^ (i ^ 2) ≤ 2 ^ (n ^ 2) :=
            pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hin 2)
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left
              ((ih i (by omega)).trans (by gcongr)) (Nat.cast_nonneg _)
          · exact norm_iteratedFDeriv_affine_le T b x hB h0 h1 _
          · exact norm_nonneg _
          · positivity
        _ = (2 : ℝ) ^ n * (2 ^ (n ^ 2) * B ^ (n + 1) * ‖f x‖) := by
          have hi (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
              (n.choose i : ℝ) * (2 ^ (n ^ 2) * B ^ i * ‖f x‖) * B ^ (n - i + 1) =
                (n.choose i : ℝ) * (2 ^ (n ^ 2) * B ^ (n + 1) * ‖f x‖) := by
            have hie : i + (n - i + 1) = n + 1 := by
              have := Finset.mem_range.mp hi
              omega
            rw [show (n.choose i : ℝ) * (2 ^ (n ^ 2) * B ^ i * ‖f x‖) * B ^ (n - i + 1) =
              (n.choose i : ℝ) * (2 ^ (n ^ 2) * (B ^ i * B ^ (n - i + 1)) * ‖f x‖) by ring,
              ← pow_add, hie]
          rw [Finset.sum_congr rfl hi, ← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_range_choose n
        _ ≤ _ := by
          rw [show (2 : ℝ) ^ n * (2 ^ (n ^ 2) * B ^ (n + 1) * ‖f x‖) =
            2 ^ (n + n ^ 2) * B ^ (n + 1) * ‖f x‖ by rw [pow_add]; ring]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith : 0 ≤ B) _)
          apply pow_le_pow_right₀ (by norm_num)
          nlinarith

/-- Every derivative of the shifted kernel, with every polynomial weight, is bounded by a
Gaussian at the doubled time. -/
theorem weighted_iteratedFDeriv_matrixGaussianKernel_le {A : Mat d} {L : ℝ} (hL : 0 < L)
    (hA : IsElliptic L (fun _ : Vec d => A)) (i : Fin d) {s : ℝ} (hs : 0 < s) (ζ : ℂ)
    (m n : ℕ) (x : Vec d) :
    (1 + ‖x‖) ^ m * ‖iteratedFDeriv ℝ n (matrixGaussianKernel A i s ζ) x‖ ≤
      (2 : ℝ) ^ (n ^ 2) * (1 + (d : ℝ) ^ 2 * L / s) ^ n * (2 : ℝ) ^ ((d : ℝ) / 2) *
        Real.exp ((n : ℝ) ^ 2 / 2 + 2 * L * s * ((n : ℝ) + m) ^ 2) *
        Real.exp ((1 / 2 + 5 * L * s / 2) * ‖ζ‖ ^ 2) * anisotropicGaussian A (2 * s) x := by
  have hsym := transpose_eq_of_isElliptic_const hA
  have hdet := isUnit_det_of_isElliptic_const hL hA
  set F : ℝ := 1 + (d : ℝ) ^ 2 * L / s with hF
  set B : ℝ := F * (1 + ‖ζ‖) * (1 + ‖x‖) with hBdef
  set T := logGradientLinear A⁻¹ s with hTdef
  set b : Vec d →L[ℝ] ℂ := ζ • Complex.ofRealCLM.comp (ContinuousLinearMap.proj i) with hbdef
  have hF1 : 1 ≤ F := by
    have : 0 ≤ (d : ℝ) ^ 2 * L / s := by positivity
    linarith
  have hF0 : 0 ≤ F := le_trans (by norm_num) hF1
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hF1 (by linarith [norm_nonneg ζ]))
    (by linarith [norm_nonneg x])
  have hTF : ‖T‖ ≤ F := by
    have h := norm_logGradientLinear_le A⁻¹ s L hs
      (abs_inv_entry_le_of_isElliptic_const hL hA)
    rw [← hTdef, ← mul_div_assoc] at h
    linarith
  have hb : ‖b‖ ≤ ‖ζ‖ := by
    have h1 : ‖Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro y
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        Complex.ofRealCLM_apply, Complex.norm_real, one_mul] using norm_le_pi_norm y i
    rw [hbdef, norm_smul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (norm_nonneg ζ)
  have h1 : ‖T‖ ≤ B := hTF.trans (by
    calc
      F ≤ F * (1 + ‖ζ‖) := le_mul_of_one_le_right hF0 (by linarith [norm_nonneg ζ])
      _ ≤ B := le_mul_of_one_le_right (mul_nonneg hF0 (by positivity))
        (by linarith [norm_nonneg x]))
  have h0 : ‖b + T x‖ ≤ B := by
    calc
      _ ≤ ‖b‖ + ‖T x‖ := norm_add_le _ _
      _ ≤ ‖ζ‖ + F * ‖x‖ := add_le_add hb
        ((T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hTF (norm_nonneg x)))
      _ ≤ B := by
        rw [hBdef]
        nlinarith [mul_nonneg (sub_nonneg.mpr hF1) (norm_nonneg ζ),
          mul_nonneg hF0 (mul_nonneg (norm_nonneg ζ) (norm_nonneg x))]
  have hderiv := norm_iteratedFDeriv_le_of_affine_log (matrixGaussianKernel A i s ζ) T b
    (contDiff_matrixGaussianKernel A i s ζ)
    (fderiv_matrixGaussianKernel_eq A hsym hdet i s hs.ne' ζ) x hB h0 h1 n
  have hg : 0 ≤ anisotropicGaussian A s x := by
    unfold anisotropicGaussian
    have := Real.pi_pos
    positivity
  have hnorm : ‖matrixGaussianKernel A i s ζ x‖ ≤
      anisotropicGaussian A s x * (Real.exp (‖ζ‖ * ‖x‖) * Real.exp (L * s / 2 * ‖ζ‖ ^ 2)) := by
    rw [matrixGaussianKernel_eq_mul_exp A hsym hdet i s hs.ne', norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hg, Complex.norm_exp, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hg
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (norm_nonneg ζ)
    · have ha : |A i i| ≤ L := abs_entry_le_of_isElliptic_const hL hA i i
      rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      have := mul_le_mul_of_nonneg_left ha (mul_nonneg (sq_nonneg ‖ζ‖) hs.le)
      linarith
  have hdom := pow_mul_exp_mul_anisotropicGaussian_le hL hA (a := ‖ζ‖) hs (n + m) x
  have hzeta : (1 + ‖ζ‖) ^ n ≤ Real.exp ((n : ℝ) * ‖ζ‖) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ‖ζ‖]) n
  have hexp : Real.exp ((n : ℝ) * ‖ζ‖) * Real.exp (L * s / 2 * ‖ζ‖ ^ 2) *
      Real.exp (L * s * (((n + m : ℕ) : ℝ) + ‖ζ‖) ^ 2) ≤
      Real.exp ((n : ℝ) ^ 2 / 2 + 2 * L * s * ((n : ℝ) + m) ^ 2) *
        Real.exp ((1 / 2 + 5 * L * s / 2) * ‖ζ‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [sq_nonneg ((n : ℝ) - ‖ζ‖),
      mul_nonneg (mul_nonneg hL.le hs.le) (sq_nonneg ((n : ℝ) + m - ‖ζ‖))]
  have hK0 : 0 ≤ (2 : ℝ) ^ (n ^ 2) * F ^ n := mul_nonneg (by positivity) (pow_nonneg hF0 _)
  have hg2 : 0 ≤ anisotropicGaussian A (2 * s) x := by
    unfold anisotropicGaussian
    have := Real.pi_pos
    positivity
  calc
    _ ≤ (1 + ‖x‖) ^ m * ((2 : ℝ) ^ (n ^ 2) * B ^ n *
        (anisotropicGaussian A s x *
          (Real.exp (‖ζ‖ * ‖x‖) * Real.exp (L * s / 2 * ‖ζ‖ ^ 2)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hderiv.trans (mul_le_mul_of_nonneg_left hnorm
        (mul_nonneg (by positivity) (pow_nonneg (le_trans (by norm_num) hB) _)))
    _ = ((2 : ℝ) ^ (n ^ 2) * F ^ n) * ((1 + ‖ζ‖) ^ n * Real.exp (L * s / 2 * ‖ζ‖ ^ 2)) *
        ((1 + ‖x‖) ^ (n + m) * Real.exp (‖ζ‖ * ‖x‖) * anisotropicGaussian A s x) := by
      rw [hBdef, mul_pow, mul_pow, pow_add]
      ring
    _ ≤ ((2 : ℝ) ^ (n ^ 2) * F ^ n) *
        (Real.exp ((n : ℝ) * ‖ζ‖) * Real.exp (L * s / 2 * ‖ζ‖ ^ 2)) *
        ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (L * s * (((n + m : ℕ) : ℝ) + ‖ζ‖) ^ 2) *
          anisotropicGaussian A (2 * s) x) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hzeta (Real.exp_pos _).le) hK0
      · exact hdom
      · exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hg
      · exact mul_nonneg hK0 (by positivity)
    _ = ((2 : ℝ) ^ (n ^ 2) * F ^ n * (2 : ℝ) ^ ((d : ℝ) / 2) *
          anisotropicGaussian A (2 * s) x) *
        (Real.exp ((n : ℝ) * ‖ζ‖) * Real.exp (L * s / 2 * ‖ζ‖ ^ 2) *
          Real.exp (L * s * (((n + m : ℕ) : ℝ) + ‖ζ‖) ^ 2)) := by ring
    _ ≤ ((2 : ℝ) ^ (n ^ 2) * F ^ n * (2 : ℝ) ^ ((d : ℝ) / 2) *
          anisotropicGaussian A (2 * s) x) *
        (Real.exp ((n : ℝ) ^ 2 / 2 + 2 * L * s * ((n : ℝ) + m) ^ 2) *
          Real.exp ((1 / 2 + 5 * L * s / 2) * ‖ζ‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg hK0 (by positivity)) hg2)
    _ = _ := by ring

/-! ## Schwartz functions and `L¹` bounds -/

private lemma anisotropicGaussian_le_at_zero {A : Mat d} {L : ℝ} (hL : 0 < L)
    (hA : IsElliptic L (fun _ : Vec d => A)) {s : ℝ} (hs : 0 < s) (x : Vec d) :
    anisotropicGaussian A s x ≤ anisotropicGaussian A s 0 := by
  have hq : 0 ≤ ∑ j, ∑ k, x j * (A⁻¹) j k * x k :=
    le_trans (mul_nonneg (inv_nonneg.mpr hL.le) (sq_nonneg _)) (sq_norm_le_inv_quadratic hL hA x)
  unfold anisotropicGaussian
  simp only [Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, neg_zero, zero_div]
  apply mul_le_mul_of_nonneg_left
  · apply Real.exp_le_exp.mpr
    rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg hq (by positivity))
  · have := Real.pi_pos
    positivity

/-- The shifted kernel is a Schwartz function. -/
theorem exists_schwartz_matrixGaussianKernel {A : Mat d} {L : ℝ} (hL : 0 < L)
    (hA : IsElliptic L (fun _ : Vec d => A)) (i : Fin d) {s : ℝ} (hs : 0 < s) (ζ : ℂ) :
    ∃ F : SchwartzMap (Vec d) ℂ, ∀ x, F x = matrixGaussianKernel A i s ζ x := by
  have hdecay (m n : ℕ) : ∃ C : ℝ, ∀ x : Vec d,
      ‖x‖ ^ m * ‖iteratedFDeriv ℝ n (matrixGaussianKernel A i s ζ) x‖ ≤ C := by
    refine ⟨(2 : ℝ) ^ (n ^ 2) * (1 + (d : ℝ) ^ 2 * L / s) ^ n * (2 : ℝ) ^ ((d : ℝ) / 2) *
        Real.exp ((n : ℝ) ^ 2 / 2 + 2 * L * s * ((n : ℝ) + m) ^ 2) *
        Real.exp ((1 / 2 + 5 * L * s / 2) * ‖ζ‖ ^ 2) * anisotropicGaussian A (2 * s) 0,
      fun x => ?_⟩
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg x) (by linarith : ‖x‖ ≤ 1 + ‖x‖) m) (norm_nonneg _)) ?_
    refine (weighted_iteratedFDeriv_matrixGaussianKernel_le hL hA i hs ζ m n x).trans ?_
    exact mul_le_mul_of_nonneg_left
      (anisotropicGaussian_le_at_zero hL hA (by positivity) x) (by positivity)
  exact ⟨⟨matrixGaussianKernel A i s ζ, contDiff_matrixGaussianKernel A i s ζ, hdecay⟩,
    fun _ => rfl⟩

/-- The first derivatives of the shifted kernel are Schwartz functions. -/
theorem exists_schwartz_fderiv_matrixGaussianKernel {A : Mat d} {L : ℝ} (hL : 0 < L)
    (hA : IsElliptic L (fun _ : Vec d => A)) (i j : Fin d) {s : ℝ} (hs : 0 < s) (ζ : ℂ) :
    ∃ G : SchwartzMap (Vec d) ℂ,
      ∀ x, G x = fderiv ℝ (matrixGaussianKernel A i s ζ) x (unitVector j) := by
  obtain ⟨F, hF⟩ := exists_schwartz_matrixGaussianKernel hL hA i hs ζ
  refine ⟨LineDeriv.lineDerivOp (unitVector j : Vec d) F, fun x => ?_⟩
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, funext hF]

/-- A derivative of `∂_j f` is bounded by the next derivative of `f`. -/
theorem norm_iteratedFDeriv_fderiv_unitVector_le {f : Vec d → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : Fin d) (n : ℕ) (x : Vec d) :
    ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ f y (unitVector j)) x‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  have hdf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left
    (ContinuousLinearMap.apply ℝ ℂ (unitVector j : Vec d)) (x := x) (n := n)
    (hdf.contDiffAt) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  have hn : ‖ContinuousLinearMap.apply ℝ ℂ (unitVector j : Vec d)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro T
    have hu : ‖(unitVector j : Vec d)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
      simp only [unitVector, Pi.single_apply]
      split_ifs <;> simp
    have h' := (T.le_opNorm (unitVector j)).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg T))
    simpa only [ContinuousLinearMap.apply_apply, one_mul, mul_one] using h'
  rw [norm_iteratedFDeriv_fderiv] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (one_mul _).le)

/-- All derivatives up to order `N` of the shifted kernel are integrable, and the sum of their
`L¹` norms grows at most like a Gaussian in the shift. The constant depends only on the
dimension, the order and the ellipticity constant. -/
theorem exists_integral_norm_iteratedFDeriv_matrixGaussianKernel_le (d N : ℕ) (L : ℝ)
    (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Mat d, IsElliptic L (fun _ : Vec d => A) →
      ∀ (i : Fin d) (s : ℝ), 1 / 4 ≤ s → s ≤ 1 → ∀ ζ : ℂ,
        (∀ n, Integrable
          (fun x => iteratedFDeriv ℝ n (matrixGaussianKernel A i s ζ) x)) ∧
        ∑ n ∈ Finset.range (N + 1),
            ∫ x, ‖iteratedFDeriv ℝ n (matrixGaussianKernel A i s ζ) x‖ ≤
          C * Real.exp (C * ‖ζ‖ ^ 2) := by
  set M : ℕ → ℝ := fun n => (2 : ℝ) ^ (n ^ 2) * (1 + 4 * ((d : ℝ) ^ 2 * L)) ^ n *
    (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp ((n : ℝ) ^ 2 / 2 + 2 * L * (n : ℝ) ^ 2) with hM
  set E : ℝ := 1 / 2 + 5 * L / 2 with hE
  have hM0 (n : ℕ) : 0 ≤ M n := by
    simp only [hM]
    positivity
  set C : ℝ := E + ∑ n ∈ Finset.range (N + 1), M n with hC
  have hsum0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), M n := Finset.sum_nonneg fun n _ => hM0 n
  have hE0 : 0 < E := by positivity
  refine ⟨C, by positivity, ?_⟩
  intro A hA i s hs4 hs1 ζ
  have hs : 0 < s := by linarith
  have hposDef := posDef_of_isElliptic_const hL hA
  have hg2 : Integrable (anisotropicGaussian A (2 * s)) :=
    integrable_anisotropicGaussian A hposDef (2 * s) (by positivity)
  have hpoint (n : ℕ) (x : Vec d) :
      ‖iteratedFDeriv ℝ n (matrixGaussianKernel A i s ζ) x‖ ≤
        M n * Real.exp (E * ‖ζ‖ ^ 2) * anisotropicGaussian A (2 * s) x := by
    have h := weighted_iteratedFDeriv_matrixGaussianKernel_le hL hA i hs ζ 0 n x
    simp only [pow_zero, one_mul, Nat.cast_zero, add_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · have hF : 1 + (d : ℝ) ^ 2 * L / s ≤ 1 + 4 * ((d : ℝ) ^ 2 * L) := by
        have h4 : (d : ℝ) ^ 2 * L / s ≤ 4 * ((d : ℝ) ^ 2 * L) := by
          apply (div_le_iff₀ hs).mpr
          have := mul_le_mul_of_nonneg_left hs4 (show 0 ≤ 4 * ((d : ℝ) ^ 2 * L) by positivity)
          linarith
        linarith
      have hLs : L * s ≤ L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 hL.le
      have he1 : (n : ℝ) ^ 2 / 2 + 2 * L * s * (n : ℝ) ^ 2 ≤
          (n : ℝ) ^ 2 / 2 + 2 * L * (n : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hLs (sq_nonneg (n : ℝ))
        linarith
      have he2 : (1 / 2 + 5 * L * s / 2) * ‖ζ‖ ^ 2 ≤ E * ‖ζ‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [hE]
        linarith
      have h0F : 0 ≤ 1 + (d : ℝ) ^ 2 * L / s := by positivity
      simp only [hM]
      gcongr
    · unfold anisotropicGaussian
      have := Real.pi_pos
      positivity
  have hcont (n : ℕ) :
      Continuous (fun x => iteratedFDeriv ℝ n (matrixGaussianKernel A i s ζ) x) :=
    (contDiff_matrixGaussianKernel A i s ζ).continuous_iteratedFDeriv
      (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  have hint (n : ℕ) :
      Integrable (fun x => iteratedFDeriv ℝ n (matrixGaussianKernel A i s ζ) x) :=
    (hg2.const_mul (M n * Real.exp (E * ‖ζ‖ ^ 2))).mono' (hcont n).aestronglyMeasurable
      (Filter.Eventually.of_forall (hpoint n))
  refine ⟨hint, ?_⟩
  have hbound (n : ℕ) : (∫ x, ‖iteratedFDeriv ℝ n (matrixGaussianKernel A i s ζ) x‖) ≤
      M n * Real.exp (E * ‖ζ‖ ^ 2) := by
    refine (integral_mono (hint n).norm (hg2.const_mul _) (hpoint n)).trans_eq ?_
    rw [integral_const_mul, integral_anisotropicGaussian A hposDef (2 * s) (by positivity),
      mul_one]
  calc
    _ ≤ ∑ n ∈ Finset.range (N + 1), M n * Real.exp (E * ‖ζ‖ ^ 2) :=
      Finset.sum_le_sum fun n _ => hbound n
    _ = (∑ n ∈ Finset.range (N + 1), M n) * Real.exp (E * ‖ζ‖ ^ 2) := by rw [Finset.sum_mul]
    _ ≤ C * Real.exp (C * ‖ζ‖ ^ 2) := by
      have h1 : (∑ n ∈ Finset.range (N + 1), M n) ≤ C := by linarith
      have h2 : E ≤ C := by linarith
      exact mul_le_mul h1
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)))
        (Real.exp_pos _).le (by positivity)

/-- The sum over coordinate directions is bounded by the sum of the operator norms. -/
theorem sum_integral_norm_iteratedFDeriv_unitVector_le (f : Vec d → ℂ) (N : ℕ)
    (hf : ∀ n, Integrable (fun x => iteratedFDeriv ℝ n f x)) :
    (∑ k ∈ Finset.range (N + 1), ∑ dirs : Fin k → Fin d,
        ∫ x, ‖iteratedFDeriv ℝ k f x (fun j => unitVector (dirs j))‖) ≤
      ((d : ℝ) + 1) ^ N * ∑ k ∈ Finset.range (N + 1), ∫ x, ‖iteratedFDeriv ℝ k f x‖ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hu (i : Fin d) : ‖(unitVector i : Vec d)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => ?_
    simp only [unitVector, Pi.single_apply]
    split_ifs <;> simp
  have hle (dirs : Fin k → Fin d) (x : Vec d) :
      ‖iteratedFDeriv ℝ k f x (fun j => unitVector (dirs j))‖ ≤ ‖iteratedFDeriv ℝ k f x‖ := by
    refine ((iteratedFDeriv ℝ k f x).le_opNorm _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hu (dirs j)))
  have h1 (dirs : Fin k → Fin d) :
      (∫ x, ‖iteratedFDeriv ℝ k f x (fun j => unitVector (dirs j))‖) ≤
        ∫ x, ‖iteratedFDeriv ℝ k f x‖ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hf k).norm
      (Filter.Eventually.of_forall (hle dirs))
  refine (Finset.sum_le_sum fun dirs _ => h1 dirs).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => norm_nonneg _)
  have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact (pow_le_pow_left₀ (by positivity) (by linarith : (d : ℝ) ≤ d + 1) k).trans
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) hkN)

/-- The `L¹` norms, in the coordinate directions and up to order `N`, of the shifted kernel
and of each of its first derivatives grow at most like a Gaussian in the shift. -/
theorem exists_sum_integral_norm_matrixGaussianKernel_and_fderiv_le (d N : ℕ) (L : ℝ)
    (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Mat d, IsElliptic L (fun _ : Vec d => A) →
      ∀ (i : Fin d) (s : ℝ), 1 / 4 ≤ s → s ≤ 1 → ∀ ζ : ℂ,
        (∑ k ∈ Finset.range (N + 1), ∑ dirs : Fin k → Fin d,
            ∫ x, ‖iteratedFDeriv ℝ k (matrixGaussianKernel A i s ζ) x
              (fun l => unitVector (dirs l))‖) ≤ C * Real.exp (C * ‖ζ‖ ^ 2) ∧
        ∀ j : Fin d,
          (∑ k ∈ Finset.range (N + 1), ∑ dirs : Fin k → Fin d,
              ∫ x, ‖iteratedFDeriv ℝ k
                (fun y => fderiv ℝ (matrixGaussianKernel A i s ζ) y (unitVector j)) x
                (fun l => unitVector (dirs l))‖) ≤ C * Real.exp (C * ‖ζ‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ :=
    exists_integral_norm_iteratedFDeriv_matrixGaussianKernel_le d (N + 1) L hL
  set D : ℝ := ((d : ℝ) + 1) ^ N with hD
  have hD1 : 1 ≤ D := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hD0 : 0 ≤ D := le_trans (by norm_num) hD1
  refine ⟨D * C, mul_pos (lt_of_lt_of_le one_pos hD1) hC, ?_⟩
  intro A hA i s hs4 hs1 ζ
  obtain ⟨hint, hsum⟩ := h A hA i s hs4 hs1 ζ
  set K := matrixGaussianKernel A i s ζ with hK
  have hfinal : D * (C * Real.exp (C * ‖ζ‖ ^ 2)) ≤ D * C * Real.exp (D * C * ‖ζ‖ ^ 2) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hD0 hC.le)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC.le hD1) (sq_nonneg _)
  have hmono : (∑ n ∈ Finset.range (N + 1), ∫ x, ‖iteratedFDeriv ℝ n K x‖) ≤
      ∑ n ∈ Finset.range (N + 1 + 1), ∫ x, ‖iteratedFDeriv ℝ n K x‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => integral_nonneg fun _ => norm_nonneg _)
  refine ⟨?_, fun j => ?_⟩
  · refine (sum_integral_norm_iteratedFDeriv_unitVector_le K N hint).trans ?_
    exact (mul_le_mul_of_nonneg_left (hmono.trans hsum) hD0).trans hfinal
  · have hsmooth : ContDiff ℝ (⊤ : ℕ∞) K := contDiff_matrixGaussianKernel A i s ζ
    set G : Vec d → ℂ := fun y => fderiv ℝ K y (unitVector j) with hG
    have hGsmooth : ContDiff ℝ (⊤ : ℕ∞) G :=
      (hsmooth.fderiv_right (by simp)).clm_apply contDiff_const
    have hle (n : ℕ) (x : Vec d) :
        ‖iteratedFDeriv ℝ n G x‖ ≤ ‖iteratedFDeriv ℝ (n + 1) K x‖ :=
      norm_iteratedFDeriv_fderiv_unitVector_le hsmooth j n x
    have hGint (n : ℕ) : Integrable (fun x => iteratedFDeriv ℝ n G x) :=
      (hint (n + 1)).norm.mono'
        (hGsmooth.continuous_iteratedFDeriv
          (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).aestronglyMeasurable
        (Filter.Eventually.of_forall (hle n))
    have hGsum : (∑ n ∈ Finset.range (N + 1), ∫ x, ‖iteratedFDeriv ℝ n G x‖) ≤
        C * Real.exp (C * ‖ζ‖ ^ 2) := by
      have h1 : (∑ n ∈ Finset.range (N + 1), ∫ x, ‖iteratedFDeriv ℝ n G x‖) ≤
          ∑ n ∈ Finset.range (N + 1), ∫ x, ‖iteratedFDeriv ℝ (n + 1) K x‖ :=
        Finset.sum_le_sum fun n _ => integral_mono (hGint n).norm (hint (n + 1)).norm (hle n)
      refine h1.trans (le_trans ?_ hsum)
      rw [Finset.sum_range_succ' (fun n => ∫ x, ‖iteratedFDeriv ℝ n K x‖) (N + 1)]
      exact le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _)
    refine (sum_integral_norm_iteratedFDeriv_unitVector_le G N hGint).trans ?_
    exact (mul_le_mul_of_nonneg_left hGsum hD0).trans hfinal

/-! ## Moments against the kernel at a given time -/

/-- The coordinate `(A⁻¹ x)_j` as a continuous linear form. -/
private noncomputable def invCoordinate (A : Mat d) (j : Fin d) : Vec d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ).comp (Matrix.mulVecLin A⁻¹).toContinuousLinearMap

private lemma invCoordinate_apply (A : Mat d) (j : Fin d) (x : Vec d) :
    invCoordinate A j x = (A⁻¹).mulVec x j := rfl

section Moments

variable {A : Mat d} {L : ℝ} (hL : 0 < L) (hA : IsElliptic L (fun _ : Vec d => A))
  {s : ℝ} (hs : 0 < s)

include hL hA hs

/-- Polynomially bounded continuous functions are integrable against the Gaussian. -/
theorem integrable_mul_anisotropicGaussian_of_le (f : Vec d → ℝ) (hf : Continuous f)
    (c : ℝ) (n : ℕ) (hfb : ∀ x, |f x| ≤ c * (1 + ‖x‖) ^ n) :
    Integrable (fun x => f x * anisotropicGaussian A s x) := by
  have hposDef := posDef_of_isElliptic_const hL hA
  have hg2 : Integrable (anisotropicGaussian A (2 * s)) :=
    integrable_anisotropicGaussian A hposDef (2 * s) (by positivity)
  have hc : 0 ≤ c := by
    have h := (abs_nonneg _).trans (hfb 0)
    simpa using h
  refine (hg2.const_mul (c * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (L * s * (n : ℝ) ^ 2)))).mono'
    (hf.mul (contDiff_anisotropicGaussian A s).continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hg : 0 ≤ anisotropicGaussian A s x := by
    unfold anisotropicGaussian
    have := Real.pi_pos
    positivity
  have hdom := pow_mul_exp_mul_anisotropicGaussian_le hL hA (a := 0) hs n x
  rw [zero_mul, Real.exp_zero, mul_one, add_zero] at hdom
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hg]
  calc
    _ ≤ c * (1 + ‖x‖) ^ n * anisotropicGaussian A s x := mul_le_mul_of_nonneg_right (hfb x) hg
    _ = c * ((1 + ‖x‖) ^ n * anisotropicGaussian A s x) := by ring
    _ ≤ c * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (L * s * (n : ℝ) ^ 2) *
        anisotropicGaussian A (2 * s) x) := mul_le_mul_of_nonneg_left hdom hc
    _ = _ := by ring

theorem integrable_invCoordinate_mul_anisotropicGaussian (j : Fin d) :
    Integrable (fun x => (A⁻¹).mulVec x j * anisotropicGaussian A s x) := by
  refine integrable_mul_anisotropicGaussian_of_le hL hA hs _
    (invCoordinate A j).continuous ‖invCoordinate A j‖ 1 fun x => ?_
  rw [← Real.norm_eq_abs, pow_one]
  exact ((invCoordinate A j).le_opNorm x).trans
    (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))

theorem integrable_invCoordinate_mul_invCoordinate_mul_anisotropicGaussian (j k : Fin d) :
    Integrable (fun x => (A⁻¹).mulVec x j * (A⁻¹).mulVec x k * anisotropicGaussian A s x) := by
  refine integrable_mul_anisotropicGaussian_of_le hL hA hs _
    ((invCoordinate A j).continuous.mul (invCoordinate A k).continuous)
    (‖invCoordinate A j‖ * ‖invCoordinate A k‖) 2 fun x => ?_
  have h (l : Fin d) : |(A⁻¹).mulVec x l| ≤ ‖invCoordinate A l‖ * (1 + ‖x‖) := by
    rw [← Real.norm_eq_abs]
    exact ((invCoordinate A l).le_opNorm x).trans
      (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  rw [abs_mul]
  refine (mul_le_mul (h j) (h k) (abs_nonneg _)
    (mul_nonneg (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem integral_invCoordinate_mul_anisotropicGaussian (j : Fin d) :
    (∫ x, (A⁻¹).mulVec x j * anisotropicGaussian A s x) = 0 := by
  have hsym := transpose_eq_of_isElliptic_const hA
  have hposDef := posDef_of_isElliptic_const hL hA
  have hd (x : Vec d) : fderiv ℝ (anisotropicGaussian A s) x (unitVector j) =
      (-1 / s) * ((A⁻¹).mulVec x j * anisotropicGaussian A s x) := by
    rw [fderiv_anisotropicGaussian_coordinate A hsym]
    ring
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Vec d))) (f := fun _ : Vec d => (1 : ℝ))
    (g := anisotropicGaussian A s) (v := unitVector j)
    (by simp)
    (by
      simp only [one_mul, hd]
      exact (integrable_invCoordinate_mul_anisotropicGaussian hL hA hs j).const_mul _)
    (by simpa only [one_mul] using integrable_anisotropicGaussian A hposDef s hs)
    (fun _ _ => differentiableAt_const _)
    (fun _ _ => ((contDiff_anisotropicGaussian A s).differentiable (by simp)).differentiableAt)
  simp only [one_mul, hd, fderiv_fun_const, Pi.zero_apply, zero_apply,
    zero_mul, integral_zero, neg_zero, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (div_ne_zero (by norm_num) hs.ne')

theorem integral_invCoordinate_mul_invCoordinate_mul_anisotropicGaussian (j k : Fin d) :
    (∫ x, (A⁻¹).mulVec x j * (A⁻¹).mulVec x k * anisotropicGaussian A s x) =
      s * (A⁻¹) j k := by
  have hsym := transpose_eq_of_isElliptic_const hA
  have hposDef := posDef_of_isElliptic_const hL hA
  have hd (x : Vec d) : fderiv ℝ (anisotropicGaussian A s) x (unitVector k) =
      (-1 / s) * ((A⁻¹).mulVec x k * anisotropicGaussian A s x) := by
    rw [fderiv_anisotropicGaussian_coordinate A hsym]
    ring
  have hℓ (x : Vec d) : fderiv ℝ (invCoordinate A j) x (unitVector k) = (A⁻¹) j k := by
    rw [ContinuousLinearMap.fderiv, invCoordinate_apply]
    simp [unitVector, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
  have hprod (x : Vec d) :
      invCoordinate A j x * ((-1 / s) * ((A⁻¹).mulVec x k * anisotropicGaussian A s x)) =
        (-1 / s) * ((A⁻¹).mulVec x j * (A⁻¹).mulVec x k * anisotropicGaussian A s x) := by
    rw [invCoordinate_apply]
    ring
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Vec d))) (f := invCoordinate A j)
    (g := anisotropicGaussian A s) (v := unitVector k)
    (by
      simp only [hℓ]
      exact (integrable_anisotropicGaussian A hposDef s hs).const_mul _)
    (by
      simp only [hd, hprod]
      exact (integrable_invCoordinate_mul_invCoordinate_mul_anisotropicGaussian
        hL hA hs j k).const_mul _)
    (by
      simpa only [invCoordinate_apply] using
        integrable_invCoordinate_mul_anisotropicGaussian hL hA hs j)
    (fun _ _ => (invCoordinate A j).differentiableAt)
    (fun _ _ => ((contDiff_anisotropicGaussian A s).differentiable (by simp)).differentiableAt)
  simp only [hd, hprod, hℓ, integral_const_mul,
    integral_anisotropicGaussian A hposDef s hs, mul_one] at h
  field_simp at h
  linarith

end Moments

/-- The first moment of `b_j = (A⁻¹ x)_j + (z/2) δ_{ij}` against the kernel at time `1/4`. -/
theorem integral_shiftWeight_mul_anisotropicGaussian {A : Mat d} {L : ℝ} (hL : 0 < L)
    (hA : IsElliptic L (fun _ : Vec d => A)) (i j : Fin d) (z : ℂ) :
    Integrable (fun x => ((((A⁻¹).mulVec x j : ℝ) : ℂ) + z / 2 * (unitVector i j : ℂ)) *
        (anisotropicGaussian A (1 / 4) x : ℂ)) ∧
      (∫ x, ((((A⁻¹).mulVec x j : ℝ) : ℂ) + z / 2 * (unitVector i j : ℂ)) *
        (anisotropicGaussian A (1 / 4) x : ℂ)) = z / 2 * (unitVector i j : ℂ) := by
  have hs : (0 : ℝ) < 1 / 4 := by norm_num
  have hposDef := posDef_of_isElliptic_const hL hA
  have h1 : Integrable (fun x =>
      (((A⁻¹).mulVec x j * anisotropicGaussian A (1 / 4) x : ℝ) : ℂ)) :=
    (integrable_invCoordinate_mul_anisotropicGaussian hL hA hs j).ofReal
  have h0 : Integrable (fun x => (anisotropicGaussian A (1 / 4) x : ℂ)) :=
    (integrable_anisotropicGaussian A hposDef (1 / 4) hs).ofReal
  have he : (fun x => ((((A⁻¹).mulVec x j : ℝ) : ℂ) + z / 2 * (unitVector i j : ℂ)) *
        (anisotropicGaussian A (1 / 4) x : ℂ)) =
      fun x => (((A⁻¹).mulVec x j * anisotropicGaussian A (1 / 4) x : ℝ) : ℂ) +
        (z / 2 * (unitVector i j : ℂ)) * (anisotropicGaussian A (1 / 4) x : ℂ) := by
    funext x
    push_cast
    ring
  rw [he]
  refine ⟨h1.add (h0.const_mul _), ?_⟩
  refine (integral_add h1 (h0.const_mul _)).trans ?_
  rw [integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    integral_invCoordinate_mul_anisotropicGaussian hL hA hs,
    integral_anisotropicGaussian A hposDef (1 / 4) hs]
  push_cast
  ring

/-- The second moment of `b_j b_k` against the kernel at time `1/4`. -/
theorem integral_shiftWeight_mul_shiftWeight_mul_anisotropicGaussian {A : Mat d} {L : ℝ}
    (hL : 0 < L) (hA : IsElliptic L (fun _ : Vec d => A)) (i j k : Fin d) (z : ℂ) :
    Integrable (fun x => ((((A⁻¹).mulVec x j : ℝ) : ℂ) + z / 2 * (unitVector i j : ℂ)) *
        ((((A⁻¹).mulVec x k : ℝ) : ℂ) + z / 2 * (unitVector i k : ℂ)) *
        (anisotropicGaussian A (1 / 4) x : ℂ)) ∧
      (∫ x, ((((A⁻¹).mulVec x j : ℝ) : ℂ) + z / 2 * (unitVector i j : ℂ)) *
          ((((A⁻¹).mulVec x k : ℝ) : ℂ) + z / 2 * (unitVector i k : ℂ)) *
          (anisotropicGaussian A (1 / 4) x : ℂ)) =
        1 / 4 * ((((A⁻¹) j k : ℝ) : ℂ) +
          z ^ 2 * (unitVector i j : ℂ) * (unitVector i k : ℂ)) := by
  have hs : (0 : ℝ) < 1 / 4 := by norm_num
  have hposDef := posDef_of_isElliptic_const hL hA
  have h2 : Integrable (fun x => (((A⁻¹).mulVec x j * (A⁻¹).mulVec x k *
      anisotropicGaussian A (1 / 4) x : ℝ) : ℂ)) :=
    (integrable_invCoordinate_mul_invCoordinate_mul_anisotropicGaussian hL hA hs j k).ofReal
  have hj : Integrable (fun x =>
      (((A⁻¹).mulVec x j * anisotropicGaussian A (1 / 4) x : ℝ) : ℂ)) :=
    (integrable_invCoordinate_mul_anisotropicGaussian hL hA hs j).ofReal
  have hk : Integrable (fun x =>
      (((A⁻¹).mulVec x k * anisotropicGaussian A (1 / 4) x : ℝ) : ℂ)) :=
    (integrable_invCoordinate_mul_anisotropicGaussian hL hA hs k).ofReal
  have h0 : Integrable (fun x => (anisotropicGaussian A (1 / 4) x : ℂ)) :=
    (integrable_anisotropicGaussian A hposDef (1 / 4) hs).ofReal
  set cj : ℂ := z / 2 * (unitVector i j : ℂ) with hcj
  set ck : ℂ := z / 2 * (unitVector i k : ℂ) with hck
  have he : (fun x => ((((A⁻¹).mulVec x j : ℝ) : ℂ) + cj) *
        ((((A⁻¹).mulVec x k : ℝ) : ℂ) + ck) * (anisotropicGaussian A (1 / 4) x : ℂ)) =
      fun x => (((A⁻¹).mulVec x j * (A⁻¹).mulVec x k *
          anisotropicGaussian A (1 / 4) x : ℝ) : ℂ) +
        ck * (((A⁻¹).mulVec x j * anisotropicGaussian A (1 / 4) x : ℝ) : ℂ) +
        cj * (((A⁻¹).mulVec x k * anisotropicGaussian A (1 / 4) x : ℝ) : ℂ) +
        cj * ck * (anisotropicGaussian A (1 / 4) x : ℂ) := by
    funext x
    push_cast
    ring
  rw [he]
  have h12 := h2.add (hj.const_mul ck)
  have h123 := h12.add (hk.const_mul cj)
  refine ⟨h123.add (h0.const_mul _), ?_⟩
  refine (integral_add h123 (h0.const_mul _)).trans ?_
  refine (congrArg₂ (· + ·) ((integral_add h12 (hk.const_mul cj)).trans
    (congrArg₂ (· + ·) (integral_add h2 (hj.const_mul ck)) rfl)) rfl).trans ?_
  simp only [integral_const_mul, integral_complex_ofReal,
    integral_invCoordinate_mul_invCoordinate_mul_anisotropicGaussian hL hA hs,
    integral_invCoordinate_mul_anisotropicGaussian hL hA hs,
    integral_anisotropicGaussian A hposDef (1 / 4) hs]
  rw [hcj, hck]
  push_cast
  ring

/-! ## Parabolic change of variables -/

/-- The kernel at time `t s` at the point `√t y` is the kernel at time `s` at the point `y`
with the shift multiplied by `√t`. -/
theorem matrixGaussianKernel_sqrt_smul (A : Mat d) (hA : A.transpose = A)
    (hdet : IsUnit A.det) (i : Fin d) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (ζ : ℂ) (y : Vec d) :
    matrixGaussianKernel A i (t * s) ζ (Real.sqrt t • y) =
      ((Real.sqrt t ^ (-(d : ℝ)) : ℝ) : ℂ) *
        matrixGaussianKernel A i s (ζ * (Real.sqrt t : ℂ)) y := by
  set R := Real.sqrt t with hRdef
  have hR : 0 < R := Real.sqrt_pos.mpr ht
  have ht2 : t = R ^ 2 := (Real.sq_sqrt ht.le).symm
  have hg : anisotropicGaussian A (t * s) (R • y) =
      R ^ (-(d : ℝ)) * anisotropicGaussian A s y := by
    rw [ht2, anisotropicGaussian_parabolic_scale A R s hR hs, inv_smul_smul₀ hR.ne']
  have he : ζ * (((R • y) i : ℝ) : ℂ) - ζ ^ 2 * ((t * s : ℝ) : ℂ) * (A i i : ℂ) / 2 =
      ζ * (R : ℂ) * (y i : ℂ) - (ζ * (R : ℂ)) ^ 2 * (s : ℂ) * (A i i : ℂ) / 2 := by
    rw [ht2, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [matrixGaussianKernel_eq_mul_exp A hA hdet i (t * s) (mul_pos ht hs).ne',
    matrixGaussianKernel_eq_mul_exp A hA hdet i s hs.ne', hg, he, Complex.ofReal_mul, mul_assoc]

/-- The same change of variables for one derivative, which gains a factor `t^{-1/2}`. -/
theorem fderiv_matrixGaussianKernel_sqrt_smul (A : Mat d) (hA : A.transpose = A)
    (hdet : IsUnit A.det) (i : Fin d) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (ζ : ℂ)
    (y v : Vec d) :
    fderiv ℝ (matrixGaussianKernel A i (t * s) ζ) (Real.sqrt t • y) v =
      ((Real.sqrt t ^ (-(d : ℝ) - 1) : ℝ) : ℂ) *
        fderiv ℝ (matrixGaussianKernel A i s (ζ * (Real.sqrt t : ℂ))) y v := by
  set R := Real.sqrt t with hRdef
  have hR : 0 < R := Real.sqrt_pos.mpr ht
  have hdiff (s' : ℝ) (ζ' : ℂ) : Differentiable ℝ (matrixGaussianKernel A i s' ζ') :=
    (contDiff_matrixGaussianKernel A i s' ζ').differentiable (by simp)
  have hfun : (fun z : Vec d => matrixGaussianKernel A i (t * s) ζ (R • z)) =
      fun z => ((R ^ (-(d : ℝ)) : ℝ) : ℂ) *
        matrixGaussianKernel A i s (ζ * (R : ℂ)) z := by
    funext z
    exact matrixGaussianKernel_sqrt_smul A hA hdet i ht hs ζ z
  have hsm : HasFDerivAt (fun z : Vec d => R • z) (R • ContinuousLinearMap.id ℝ (Vec d)) y :=
    (hasFDerivAt_id y).const_smul R
  have hleft := (hdiff (t * s) ζ (R • y)).hasFDerivAt.comp y hsm
  have hright := ((hdiff s (ζ * (R : ℂ)) y).hasFDerivAt.const_mul
    ((R ^ (-(d : ℝ)) : ℝ) : ℂ))
  change HasFDerivAt (fun z => matrixGaussianKernel A i (t * s) ζ (R • z)) _ y at hleft
  rw [hfun] at hleft
  have h := congrArg (fun T : Vec d →L[ℝ] ℂ => T v) (hleft.unique hright)
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, Complex.real_smul, smul_eq_mul] at h
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hpow : ((R ^ (-(d : ℝ) - 1) : ℝ) : ℂ) = ((R ^ (-(d : ℝ)) : ℝ) : ℂ) / (R : ℂ) := by
    rw [Real.rpow_sub_one hR.ne', Complex.ofReal_div]
  rw [hpow, div_mul_eq_mul_div, eq_div_iff hRc, mul_comm]
  exact h

private lemma integral_eq_pow_mul_integral_comp_smul (g : Vec d → ℂ) {R : ℝ} (hR : 0 < R) :
    (∫ x, g x) = ((R ^ (d : ℝ) : ℝ) : ℂ) * ∫ y, g (R • y) := by
  rw [Measure.integral_comp_smul volume g R, Module.finrank_fin_fun, abs_inv,
    abs_of_pos (pow_pos hR d), Real.rpow_natCast, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero d hR.ne'), Complex.ofReal_one, one_mul]

/-- The change of variables `x = √t y` under the integral against any function. -/
theorem integral_matrixGaussianKernel_mul_eq_rescaled (A : Mat d) (hA : A.transpose = A)
    (hdet : IsUnit A.det) (i : Fin d) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (ζ : ℂ)
    (f : Vec d → ℂ) :
    (∫ x, matrixGaussianKernel A i (t * s) ζ x * f x) =
      ∫ y, matrixGaussianKernel A i s (ζ * (Real.sqrt t : ℂ)) y * f (Real.sqrt t • y) := by
  have hR : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  rw [integral_eq_pow_mul_integral_comp_smul _ hR, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [matrixGaussianKernel_sqrt_smul A hA hdet i ht hs]
  have h1 : ((Real.sqrt t ^ (d : ℝ) : ℝ) : ℂ) * ((Real.sqrt t ^ (-(d : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  linear_combination (matrixGaussianKernel A i s (ζ * (Real.sqrt t : ℂ)) y *
    f (Real.sqrt t • y)) * h1

/-- The change of variables `x = √t y` with one derivative on the kernel. -/
theorem integral_fderiv_matrixGaussianKernel_mul_eq_rescaled (A : Mat d) (hA : A.transpose = A)
    (hdet : IsUnit A.det) (i : Fin d) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (ζ : ℂ)
    (v : Vec d) (f : Vec d → ℂ) :
    (∫ x, fderiv ℝ (matrixGaussianKernel A i (t * s) ζ) x v * f x) =
      (((Real.sqrt t)⁻¹ : ℝ) : ℂ) *
        ∫ y, fderiv ℝ (matrixGaussianKernel A i s (ζ * (Real.sqrt t : ℂ))) y v *
          f (Real.sqrt t • y) := by
  have hR : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  rw [integral_eq_pow_mul_integral_comp_smul _ hR, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [fderiv_matrixGaussianKernel_sqrt_smul A hA hdet i ht hs]
  have h1 : ((Real.sqrt t ^ (d : ℝ) : ℝ) : ℂ) *
      ((Real.sqrt t ^ (-(d : ℝ) - 1) : ℝ) : ℂ) = (((Real.sqrt t)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hR,
      show (d : ℝ) + (-(d : ℝ) - 1) = -1 by ring, Real.rpow_neg_one]
  linear_combination (fderiv ℝ (matrixGaussianKernel A i s (ζ * (Real.sqrt t : ℂ))) y v *
    f (Real.sqrt t • y)) * h1

/-! ## The homogenized matrix -/

section Homogenized

variable {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)

theorem sourceReducedBound_pos_of_one_le {Λ : ℝ} (hΛ : 1 ≤ Λ) : 0 < sourceReducedBound Λ := by
  unfold sourceReducedBound
  exact mul_pos (Real.exp_pos _) (by nlinarith [sq_nonneg Λ])

theorem isElliptic_homogenizedCoefficient :
    IsElliptic (sourceReducedBound Λ₀) (fun _ : Vec d => homogenizedCoefficient Q) :=
  homogenizedMatrix_isElliptic Q

theorem homogenizedGaussianKernel_neg_mul (i : Fin d) (z : ℂ) (x : Vec d) :
    homogenizedGaussianKernel Q i (1 / 2) (by norm_num) (-z) x *
        homogenizedGaussianKernel Q i (1 / 2) (by norm_num) z x =
      homogenizedGaussianKernel Q i 1 (by norm_num) 0 0 *
        homogenizedGaussianKernel Q i (1 / 4) (by norm_num) 0 x *
        Complex.exp (-(homogenizedCoefficient Q i i : ℂ) * z ^ 2 / 2) := by
  have hL := sourceReducedBound_pos_of_one_le Q.ellipticity_parameter
  simp only [homogenizedGaussianKernel_eq_matrixGaussianKernel,
    matrixGaussianKernel_zero_eq_ofReal]
  exact matrixGaussianKernel_neg_mul _
    (transpose_eq_of_isElliptic_const (isElliptic_homogenizedCoefficient Q))
    (isUnit_det_of_isElliptic_const hL (isElliptic_homogenizedCoefficient Q)) i z x

theorem neg_half_fderiv_homogenizedGaussianKernel (i j : Fin d) (z : ℂ) (x : Vec d) :
    -(1 / 2 : ℂ) * fderiv ℝ (homogenizedGaussianKernel Q i (1 / 2) (by norm_num) (-z)) x
        (unitVector j) =
      (((((homogenizedCoefficient Q)⁻¹).mulVec x j : ℝ) : ℂ) + z / 2 * (unitVector i j : ℂ)) *
        homogenizedGaussianKernel Q i (1 / 2) (by norm_num) (-z) x := by
  have hL := sourceReducedBound_pos_of_one_le Q.ellipticity_parameter
  exact neg_half_fderiv_matrixGaussianKernel _
    (transpose_eq_of_isElliptic_const (isElliptic_homogenizedCoefficient Q))
    (isUnit_det_of_isElliptic_const hL (isElliptic_homogenizedCoefficient Q)) i j z x

theorem neg_half_fderiv_homogenizedGaussianKernel_add (i j : Fin d) (z : ℂ) (x : Vec d) :
    -(1 / 2 : ℂ) * fderiv ℝ (homogenizedGaussianKernel Q i (1 / 2) (by norm_num) z) x
          (unitVector j) +
        z * (unitVector i j : ℂ) * homogenizedGaussianKernel Q i (1 / 2) (by norm_num) z x =
      (((((homogenizedCoefficient Q)⁻¹).mulVec x j : ℝ) : ℂ) + z / 2 * (unitVector i j : ℂ)) *
        homogenizedGaussianKernel Q i (1 / 2) (by norm_num) z x := by
  have hL := sourceReducedBound_pos_of_one_le Q.ellipticity_parameter
  exact neg_half_fderiv_matrixGaussianKernel_add _
    (transpose_eq_of_isElliptic_const (isElliptic_homogenizedCoefficient Q))
    (isUnit_det_of_isElliptic_const hL (isElliptic_homogenizedCoefficient Q)) i j z x

theorem integral_shiftWeight_mul_homogenizedGaussianKernel (i j : Fin d) (z : ℂ) :
    Integrable (fun x =>
        (((((homogenizedCoefficient Q)⁻¹).mulVec x j : ℝ) : ℂ) + z / 2 * (unitVector i j : ℂ)) *
          homogenizedGaussianKernel Q i (1 / 4) (by norm_num) 0 x) ∧
      (∫ x,
        (((((homogenizedCoefficient Q)⁻¹).mulVec x j : ℝ) : ℂ) + z / 2 * (unitVector i j : ℂ)) *
          homogenizedGaussianKernel Q i (1 / 4) (by norm_num) 0 x) =
        z / 2 * (unitVector i j : ℂ) := by
  simp only [homogenizedGaussianKernel_eq_matrixGaussianKernel,
    matrixGaussianKernel_zero_eq_ofReal]
  exact integral_shiftWeight_mul_anisotropicGaussian
    (sourceReducedBound_pos_of_one_le Q.ellipticity_parameter)
    (isElliptic_homogenizedCoefficient Q) i j z

theorem integral_shiftWeight_mul_shiftWeight_mul_homogenizedGaussianKernel
    (i j k : Fin d) (z : ℂ) :
    Integrable (fun x =>
        (((((homogenizedCoefficient Q)⁻¹).mulVec x j : ℝ) : ℂ) + z / 2 * (unitVector i j : ℂ)) *
        (((((homogenizedCoefficient Q)⁻¹).mulVec x k : ℝ) : ℂ) + z / 2 * (unitVector i k : ℂ)) *
          homogenizedGaussianKernel Q i (1 / 4) (by norm_num) 0 x) ∧
      (∫ x,
        (((((homogenizedCoefficient Q)⁻¹).mulVec x j : ℝ) : ℂ) + z / 2 * (unitVector i j : ℂ)) *
        (((((homogenizedCoefficient Q)⁻¹).mulVec x k : ℝ) : ℂ) + z / 2 * (unitVector i k : ℂ)) *
          homogenizedGaussianKernel Q i (1 / 4) (by norm_num) 0 x) =
        1 / 4 * (((((homogenizedCoefficient Q)⁻¹) j k : ℝ) : ℂ) +
          z ^ 2 * (unitVector i j : ℂ) * (unitVector i k : ℂ)) := by
  simp only [homogenizedGaussianKernel_eq_matrixGaussianKernel,
    matrixGaussianKernel_zero_eq_ofReal]
  exact integral_shiftWeight_mul_shiftWeight_mul_anisotropicGaussian
    (sourceReducedBound_pos_of_one_le Q.ellipticity_parameter)
    (isElliptic_homogenizedCoefficient Q) i j k z

theorem exists_schwartz_homogenizedGaussianKernel (i : Fin d) (s : ℝ) (hs : 0 < s) (ζ : ℂ) :
    ∃ F : SchwartzMap (Vec d) ℂ, ∀ x, F x = homogenizedGaussianKernel Q i s hs ζ x :=
  exists_schwartz_matrixGaussianKernel
    (sourceReducedBound_pos_of_one_le Q.ellipticity_parameter)
    (isElliptic_homogenizedCoefficient Q) i hs ζ

theorem exists_schwartz_fderiv_homogenizedGaussianKernel (i j : Fin d) (s : ℝ) (hs : 0 < s)
    (ζ : ℂ) :
    ∃ G : SchwartzMap (Vec d) ℂ,
      ∀ x, G x = fderiv ℝ (homogenizedGaussianKernel Q i s hs ζ) x (unitVector j) :=
  exists_schwartz_fderiv_matrixGaussianKernel
    (sourceReducedBound_pos_of_one_le Q.ellipticity_parameter)
    (isElliptic_homogenizedCoefficient Q) i j hs ζ

theorem integral_homogenizedGaussianKernel_mul_eq_rescaled (i : Fin d) {t s : ℝ} (ht : 0 < t)
    (hs : 0 < s) (ζ : ℂ) (f : Vec d → ℂ) :
    (∫ x, homogenizedGaussianKernel Q i (t * s) (mul_pos ht hs) ζ x * f x) =
      ∫ y, homogenizedGaussianKernel Q i s hs (ζ * (Real.sqrt t : ℂ)) y *
        f (Real.sqrt t • y) := by
  have hL := sourceReducedBound_pos_of_one_le Q.ellipticity_parameter
  exact integral_matrixGaussianKernel_mul_eq_rescaled _
    (transpose_eq_of_isElliptic_const (isElliptic_homogenizedCoefficient Q))
    (isUnit_det_of_isElliptic_const hL (isElliptic_homogenizedCoefficient Q)) i ht hs ζ f

theorem integral_fderiv_homogenizedGaussianKernel_mul_eq_rescaled (i : Fin d) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) (ζ : ℂ) (v : Vec d) (f : Vec d → ℂ) :
    (∫ x, fderiv ℝ (homogenizedGaussianKernel Q i (t * s) (mul_pos ht hs) ζ) x v * f x) =
      (((Real.sqrt t)⁻¹ : ℝ) : ℂ) *
        ∫ y, fderiv ℝ (homogenizedGaussianKernel Q i s hs (ζ * (Real.sqrt t : ℂ))) y v *
          f (Real.sqrt t • y) := by
  have hL := sourceReducedBound_pos_of_one_le Q.ellipticity_parameter
  exact integral_fderiv_matrixGaussianKernel_mul_eq_rescaled _
    (transpose_eq_of_isElliptic_const (isElliptic_homogenizedCoefficient Q))
    (isUnit_det_of_isElliptic_const hL (isElliptic_homogenizedCoefficient Q)) i ht hs ζ v f

end Homogenized

/-- The `L¹` bound for the homogenized kernel, with a constant that depends only on the
dimension, the order and the ellipticity of the environment. -/
theorem exists_integral_norm_iteratedFDeriv_homogenizedGaussianKernel_le (d N : ℕ) (Λ₀ : ℝ)
    (hΛ : 1 ≤ Λ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r₀ : ℝ) (Q : EnvironmentLaw d Λ₀ r₀) (i : Fin d) (s : ℝ)
      (hs : 0 < s), 1 / 4 ≤ s → s ≤ 1 → ∀ ζ : ℂ,
        (∀ n, Integrable
          (fun x => iteratedFDeriv ℝ n (homogenizedGaussianKernel Q i s hs ζ) x)) ∧
        ∑ n ∈ Finset.range (N + 1),
            ∫ x, ‖iteratedFDeriv ℝ n (homogenizedGaussianKernel Q i s hs ζ) x‖ ≤
          C * Real.exp (C * ‖ζ‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_integral_norm_iteratedFDeriv_matrixGaussianKernel_le d N
    (sourceReducedBound Λ₀) (sourceReducedBound_pos_of_one_le hΛ)
  exact ⟨C, hC, fun r₀ Q i s _ hs4 hs1 ζ =>
    h _ (isElliptic_homogenizedCoefficient Q) i s hs4 hs1 ζ⟩

/-- The coordinate-direction `L¹` bounds for the homogenized kernel and its first
derivatives. -/
theorem exists_sum_integral_norm_homogenizedGaussianKernel_and_fderiv_le (d N : ℕ) (Λ₀ : ℝ)
    (hΛ : 1 ≤ Λ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r₀ : ℝ) (Q : EnvironmentLaw d Λ₀ r₀) (i : Fin d) (s : ℝ)
      (hs : 0 < s), 1 / 4 ≤ s → s ≤ 1 → ∀ ζ : ℂ,
        (∑ k ∈ Finset.range (N + 1), ∑ dirs : Fin k → Fin d,
            ∫ x, ‖iteratedFDeriv ℝ k (homogenizedGaussianKernel Q i s hs ζ) x
              (fun l => unitVector (dirs l))‖) ≤ C * Real.exp (C * ‖ζ‖ ^ 2) ∧
        ∀ j : Fin d,
          (∑ k ∈ Finset.range (N + 1), ∑ dirs : Fin k → Fin d,
              ∫ x, ‖iteratedFDeriv ℝ k
                (fun y => fderiv ℝ (homogenizedGaussianKernel Q i s hs ζ) y (unitVector j)) x
                (fun l => unitVector (dirs l))‖) ≤ C * Real.exp (C * ‖ζ‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_sum_integral_norm_matrixGaussianKernel_and_fderiv_le d N
    (sourceReducedBound Λ₀) (sourceReducedBound_pos_of_one_le hΛ)
  exact ⟨C, hC, fun r₀ Q i s _ hs4 hs1 ζ =>
    h _ (isElliptic_homogenizedCoefficient Q) i s hs4 hs1 ζ⟩

end EinsteinFull

#print axioms EinsteinFull.matrixGaussianKernel_neg_mul
#print axioms EinsteinFull.neg_half_fderiv_matrixGaussianKernel
#print axioms EinsteinFull.neg_half_fderiv_matrixGaussianKernel_add
#print axioms EinsteinFull.integral_shiftWeight_mul_anisotropicGaussian
#print axioms EinsteinFull.integral_shiftWeight_mul_shiftWeight_mul_anisotropicGaussian
#print axioms EinsteinFull.exists_schwartz_matrixGaussianKernel
#print axioms EinsteinFull.exists_schwartz_fderiv_matrixGaussianKernel
#print axioms EinsteinFull.norm_iteratedFDeriv_fderiv_unitVector_le
#print axioms EinsteinFull.exists_integral_norm_iteratedFDeriv_matrixGaussianKernel_le
#print axioms EinsteinFull.integral_matrixGaussianKernel_mul_eq_rescaled
#print axioms EinsteinFull.integral_fderiv_matrixGaussianKernel_mul_eq_rescaled
#print axioms EinsteinFull.homogenizedGaussianKernel_neg_mul
#print axioms EinsteinFull.neg_half_fderiv_homogenizedGaussianKernel
#print axioms EinsteinFull.neg_half_fderiv_homogenizedGaussianKernel_add
#print axioms EinsteinFull.integral_shiftWeight_mul_homogenizedGaussianKernel
#print axioms EinsteinFull.integral_shiftWeight_mul_shiftWeight_mul_homogenizedGaussianKernel
#print axioms EinsteinFull.exists_schwartz_homogenizedGaussianKernel
#print axioms EinsteinFull.exists_schwartz_fderiv_homogenizedGaussianKernel
#print axioms EinsteinFull.exists_integral_norm_iteratedFDeriv_homogenizedGaussianKernel_le
#print axioms EinsteinFull.sum_integral_norm_iteratedFDeriv_unitVector_le
#print axioms EinsteinFull.exists_sum_integral_norm_matrixGaussianKernel_and_fderiv_le
#print axioms EinsteinFull.exists_sum_integral_norm_homogenizedGaussianKernel_and_fderiv_le
#print axioms EinsteinFull.integral_homogenizedGaussianKernel_mul_eq_rescaled
#print axioms EinsteinFull.integral_fderiv_homogenizedGaussianKernel_mul_eq_rescaled
