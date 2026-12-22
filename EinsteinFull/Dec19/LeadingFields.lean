import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.GaussianShift
import EinsteinFull.Calculus.SpatialPairingSupport

/-!
# The test functions of the leading fields

Three computations with the test functions of the leading fields: their Schwartz and `L¹` bounds,
the parabolic rescaling of the leading fields, and the explicit form of the profiles.
-/

namespace EinsteinFull.Dec19

open MeasureTheory
open EinsteinRelation
open scoped BigOperators

variable {d : ℕ}

/-! ## The components of the test functions -/

/-- The force of the kernel used by the test function with index `ν`. -/
private def forceOf (ν : EndpointIndex d) (z : ℂ) : ℂ :=
  match ν with
  | .inr true => -z
  | _ => z

/-- The direction of the derivative in a component. -/
private def dirOf (hd : 2 ≤ d) (k : JointObservationIndex d) : Fin d :=
  Sum.elim Prod.fst (fun _ => firstDir hd) k

/-- The coefficient of the derivative of the kernel in a component. -/
private noncomputable def derCoeff (hd : 2 ≤ d) (ν : EndpointIndex d)
    (k : JointObservationIndex d) : ℂ :=
  match ν, k with
  | .inr true, .inl (_, l) => if l = firstDir hd then -(1 / 2 : ℂ) else 0
  | .inl i, .inl (_, l) => if l = i then -(1 / 2 : ℂ) else 0
  | _, _ => 0

/-- The coefficient of the kernel in a component. -/
private noncomputable def valCoeff (hd : 2 ≤ d) (ν : EndpointIndex d) (z : ℂ)
    (k : JointObservationIndex d) : ℂ :=
  match ν, k with
  | .inl i, .inl (j, l) => if l = i then (if j = firstDir hd then z else 0) else 0
  | .inr false, .inr _ => z
  | _, _ => 0

private lemma leadingTestFunction_apply (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (ν : EndpointIndex d) (z : ℂ) (x : Vec d)
    (k : JointObservationIndex d) :
    leadingTestFunction hd Q ν z x k =
      derCoeff hd ν k *
          fderiv ℝ (shiftedHalfKernel hd Q (forceOf ν z)) x (unitVector (dirOf hd k)) +
        valCoeff hd ν z k * shiftedHalfKernel hd Q (forceOf ν z) x := by
  rcases ν with i | b
  · rcases k with ⟨j, l⟩ | u
    · simp only [leadingTestFunction, derCoeff, valCoeff, forceOf, dirOf, Sum.elim_inl]
      split_ifs <;> ring
    · simp [leadingTestFunction, derCoeff, valCoeff]
  · cases b
    · rcases k with ⟨j, l⟩ | u
      · simp [leadingTestFunction, derCoeff, valCoeff]
      · simp [leadingTestFunction, derCoeff, valCoeff, forceOf]
    · rcases k with ⟨j, l⟩ | u
      · simp only [leadingTestFunction, derCoeff, valCoeff, forceOf, dirOf, Sum.elim_inl]
        split_ifs <;> ring
      · simp [leadingTestFunction, derCoeff, valCoeff]

private lemma norm_forceOf (ν : EndpointIndex d) (z : ℂ) : ‖forceOf ν z‖ = ‖z‖ := by
  rcases ν with i | b
  · rfl
  · cases b
    · rfl
    · exact norm_neg z

private lemma norm_derCoeff_le (hd : 2 ≤ d) (ν : EndpointIndex d)
    (k : JointObservationIndex d) : ‖derCoeff hd ν k‖ ≤ 1 := by
  rcases ν with i | b
  · rcases k with ⟨j, l⟩ | u
    · simp only [derCoeff]
      split_ifs <;> norm_num
    · simp [derCoeff]
  · cases b
    · rcases k with ⟨j, l⟩ | u <;> simp [derCoeff]
    · rcases k with ⟨j, l⟩ | u
      · simp only [derCoeff]
        split_ifs <;> norm_num
      · simp [derCoeff]

private lemma norm_valCoeff_le (hd : 2 ≤ d) (ν : EndpointIndex d) (z : ℂ)
    (k : JointObservationIndex d) : ‖valCoeff hd ν z k‖ ≤ ‖z‖ := by
  rcases ν with i | b
  · rcases k with ⟨j, l⟩ | u
    · simp only [valCoeff]
      split_ifs <;> simp
    · simp [valCoeff]
  · cases b
    · rcases k with ⟨j, l⟩ | u <;> simp [valCoeff]
    · rcases k with ⟨j, l⟩ | u <;> simp [valCoeff]

/-! ## Schwartz and `L¹` bounds -/

private lemma integrable_norm_iteratedFDeriv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : SchwartzMap (Vec d) E) (k : ℕ) (v : Fin k → Vec d) :
    Integrable (fun x => ‖iteratedFDeriv ℝ k F x v‖) := by
  have h := F.integrable_pow_mul_iteratedFDeriv volume 0 k
  simp only [pow_zero, one_mul] at h
  have hc : Continuous (fun x => iteratedFDeriv ℝ k F x v) :=
    (continuous_eval_const v).comp ((F.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top))
  refine (h.mul_const (∏ i, ‖v i‖)).mono' hc.norm.aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [norm_norm]
  exact (iteratedFDeriv ℝ k F x).le_opNorm v

/-- A function that is a finite sum of linear images of scalar Schwartz functions has
`L¹` derivative norm at most the corresponding sum. -/
private lemma derivativeL1Norm_le_sum {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (H : SchwartzMap (Vec d) E) (G : ι → SchwartzMap (Vec d) ℂ)
    (T : ι → ℂ →L[ℝ] E) (hH : ∀ x, H x = ∑ m, T m (G m x)) (N : ℕ) :
    derivativeL1Norm N H ≤ ∑ m, ‖T m‖ * derivativeL1Norm N (G m) := by
  have key (k : ℕ) (v : Fin k → Vec d) :
      (∫ x, ‖iteratedFDeriv ℝ k H x v‖) ≤
        ∑ m, ‖T m‖ * ∫ x, ‖iteratedFDeriv ℝ k (G m) x v‖ := by
    have hpt (x : Vec d) : ‖iteratedFDeriv ℝ k H x v‖ ≤
        ∑ m, ‖T m‖ * ‖iteratedFDeriv ℝ k (G m) x v‖ := by
      have hfun : (H : Vec d → E) = fun y => ∑ m, (T m ∘ (G m : Vec d → ℂ)) y := funext hH
      have hsm (m : ι) : ContDiffAt ℝ k (T m ∘ (G m : Vec d → ℂ)) x :=
        ((T m).contDiff.comp ((G m).smooth k)).contDiffAt
      rw [hfun, iteratedFDeriv_fun_sum_apply fun m _ => hsm m, sum_apply]
      refine norm_sum_le_of_le _ fun m _ => ?_
      rw [(T m).iteratedFDeriv_comp_left ((G m).smooth k).contDiffAt le_rfl]
      exact (T m).le_opNorm _
    have hint (m : ι) : Integrable (fun x => ‖T m‖ * ‖iteratedFDeriv ℝ k (G m) x v‖) :=
      (integrable_norm_iteratedFDeriv_apply (G m) k v).const_mul _
    refine (integral_mono (integrable_norm_iteratedFDeriv_apply H k v)
      (integrable_finsetSum _ fun m _ => hint m) hpt).trans_eq ?_
    rw [integral_finsetSum _ fun m _ => hint m]
    exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _
  calc
    derivativeL1Norm N H ≤ ∑ k ∈ Finset.range (N + 1), ∑ dirs : Fin k → Fin d,
        ∑ m, ‖T m‖ * ∫ x, ‖iteratedFDeriv ℝ k (G m) x (fun j => unitVector (dirs j))‖ :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun dirs _ => key k _
    _ = ∑ m, ‖T m‖ * derivativeL1Norm N (G m) := by
      simp only [derivativeL1Norm, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm]
      exact Finset.sum_comm

/-- The test functions of the leading fields are Schwartz functions, and the `L¹` norms of their
derivatives up to order `d + 1` grow at most like a Gaussian in the rescaled force. -/
theorem leadingTestFunctionBound : LeadingTestFunctionBoundStatement := by
  intro d hd D
  obtain ⟨C, hC, hbound⟩ := exists_sum_integral_norm_homogenizedGaussianKernel_and_fderiv_le
    d (d + 1) D.ellipticity D.one_le_ellipticity
  set n : ℝ := (Fintype.card (JointObservationIndex d) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨max (2 * n * C + 1) (C + 1),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), fun Q _ ν z => ?_⟩
  set η := forceOf ν z with hη
  have hs : (1 / 4 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hb := hbound D.dependenceRange Q (firstDir hd) (1 / 2) one_half_pos hs.1 hs.2 η
  obtain ⟨F0, hF0⟩ :=
    exists_schwartz_homogenizedGaussianKernel Q (firstDir hd) (1 / 2) one_half_pos η
  choose F1 hF1 using fun j => exists_schwartz_fderiv_homogenizedGaussianKernel Q (firstDir hd) j
    (1 / 2) one_half_pos η
  let G : JointObservationIndex d × Bool → SchwartzMap (Vec d) ℂ :=
    fun m => if m.2 then F0 else F1 (dirOf hd m.1)
  let c : JointObservationIndex d × Bool → ℂ :=
    fun m => if m.2 then valCoeff hd ν z m.1 else derCoeff hd ν m.1
  let T : JointObservationIndex d × Bool → ℂ →L[ℝ] EuclideanSpace ℂ (JointObservationIndex d) :=
    fun m => (ContinuousLinearMap.toSpanSingleton ℂ
      (EuclideanSpace.single m.1 (c m))).restrictScalars ℝ
  let H : SchwartzMap (Vec d) (EuclideanSpace ℂ (JointObservationIndex d)) :=
    ∑ m, (G m).postcompCLM (T m)
  have hH (x : Vec d) : H x = ∑ m, T m (G m x) := by
    simp only [H, sum_apply, SchwartzMap.postcompCLM_apply]
  refine ⟨H, fun x => ?_, ?_⟩
  · rw [hH]
    ext k
    rw [leadingTestFunction_apply]
    have happ (m : JointObservationIndex d × Bool) :
        T m (G m x) k = if k = m.1 then G m x * c m else 0 := by
      simp [T, mul_ite]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, happ]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fintype.sum_bool, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [G, c, ite_true, Bool.false_eq_true, ite_false, hF0, hF1]
    unfold shiftedHalfKernel
    rw [← hη]
    ring
  · have hA : 0 ≤ C * Real.exp (C * ‖z‖ ^ 2) := by positivity
    have hG (m : JointObservationIndex d × Bool) :
        derivativeL1Norm (d + 1) (G m) ≤ C * Real.exp (C * ‖z‖ ^ 2) := by
      have hη' : ‖η‖ = ‖z‖ := norm_forceOf ν z
      rw [hη'] at hb
      rcases m with ⟨k, b⟩
      cases b
      · have hfun : (F1 (dirOf hd k) : Vec d → ℂ) = fun y =>
            fderiv ℝ (homogenizedGaussianKernel Q (firstDir hd) (1 / 2) one_half_pos η) y
              (unitVector (dirOf hd k)) := funext (hF1 _)
        show derivativeL1Norm (d + 1) (F1 (dirOf hd k) : Vec d → ℂ) ≤ _
        rw [hfun]
        exact hb.2 _
      · show derivativeL1Norm (d + 1) (F0 : Vec d → ℂ) ≤ _
        rw [show (F0 : Vec d → ℂ) =
          homogenizedGaussianKernel Q (firstDir hd) (1 / 2) one_half_pos η from funext hF0]
        exact hb.1
    have hT (m : JointObservationIndex d × Bool) : ‖T m‖ = ‖c m‖ := by
      simp [T]
    have hsum : (∑ m, ‖T m‖) ≤ n * (1 + ‖z‖) := by
      rw [Fintype.sum_prod_type]
      have h1 (k : JointObservationIndex d) : (∑ b : Bool, ‖T (k, b)‖) ≤ 1 + ‖z‖ := by
        rw [Fintype.sum_bool, hT, hT, add_comm]
        exact add_le_add (norm_derCoeff_le hd ν k) (norm_valCoeff_le hd ν z k)
      refine (Finset.sum_le_sum fun k _ => h1 k).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hz : 1 + ‖z‖ ≤ 2 * Real.exp (‖z‖ ^ 2) := by
      have h1 := Real.add_one_le_exp (‖z‖ ^ 2)
      nlinarith [sq_nonneg (‖z‖ - 1)]
    calc
      derivativeL1Norm (d + 1) H ≤ ∑ m, ‖T m‖ * derivativeL1Norm (d + 1) (G m) :=
        derivativeL1Norm_le_sum H G T hH _
      _ ≤ ∑ m, ‖T m‖ * (C * Real.exp (C * ‖z‖ ^ 2)) :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hG m) (norm_nonneg _)
      _ = (∑ m, ‖T m‖) * (C * Real.exp (C * ‖z‖ ^ 2)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (n * (2 * Real.exp (‖z‖ ^ 2))) * (C * Real.exp (C * ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right (hsum.trans (mul_le_mul_of_nonneg_left hz hn0)) hA
      _ = (2 * n * C) * Real.exp ((C + 1) * ‖z‖ ^ 2) := by
        rw [add_one_mul, Real.exp_add]
        ring
      _ ≤ max (2 * n * C + 1) (C + 1) *
          Real.exp (max (2 * n * C + 1) (C + 1) * ‖z‖ ^ 2) := by
        refine mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
          (Real.exp_nonneg _) (le_trans (by positivity) (le_max_left _ _))

/-! ## Parabolic rescaling -/

/-- The model endpoint is one integral of translations of the observations. -/
private lemma modelEndpoint_eq_integral (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q)) (ν : EndpointIndex d)
    (T : ℝ) (hT : 0 < T) (ζ : ℂ) :
    modelEndpoint hd Q Z ν T hT ζ =
      ∫ x : Vec d, ∑ a : JointObservationIndex d,
        (derCoeff hd ν a *
              fderiv ℝ (homogenizedGaussianKernel Q (firstDir hd) T hT (forceOf ν ζ)) x
                (unitVector (dirOf hd a)) +
            valCoeff hd ν ζ a *
              homogenizedGaussianKernel Q (firstDir hd) T hT (forceOf ν ζ) x) •
          complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) x (Z a) := by
  have := reducedLaw_probability Q
  set η := forceOf ν ζ with hη
  set K := homogenizedGaussianKernel Q (firstDir hd) T hT η with hK
  set τ := fun (x : Vec d) (a : JointObservationIndex d) =>
    complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) x (Z a) with hτ
  have hInt (f : Vec d → ℂ) (hf : ∃ F : SchwartzMap (Vec d) ℂ, ∀ x, F x = f x)
      (a : JointObservationIndex d) : Integrable (fun x => f x • τ x a) := by
    obtain ⟨F, hF⟩ := hf
    have hfun : (F : Vec d → ℂ) = f := funext hF
    exact integrable_kernel_complexTranslation _ _ f (hfun ▸ F.integrable)
      (hfun ▸ F.continuous) (Z a)
  have hK0 (a : JointObservationIndex d) : Integrable (fun x => K x • τ x a) :=
    hInt K (exists_schwartz_homogenizedGaussianKernel Q _ T hT η) a
  have hK1 (j : Fin d) (a : JointObservationIndex d) :
      Integrable (fun x => fderiv ℝ K x (unitVector j) • τ x a) :=
    hInt _ (exists_schwartz_fderiv_homogenizedGaussianKernel Q _ j T hT η) a
  have hterm (a : JointObservationIndex d) : Integrable (fun x =>
      (derCoeff hd ν a * fderiv ℝ K x (unitVector (dirOf hd a)) +
        valCoeff hd ν ζ a * K x) • τ x a) := by
    simp only [add_smul, mul_smul]
    exact ((hK1 _ a).smul (derCoeff hd ν a)).add ((hK0 a).smul (valCoeff hd ν ζ a))
  have hsplit : (∫ x, ∑ a, (derCoeff hd ν a * fderiv ℝ K x (unitVector (dirOf hd a)) +
        valCoeff hd ν ζ a * K x) • τ x a) =
      ∑ a, (derCoeff hd ν a • (∫ x, fderiv ℝ K x (unitVector (dirOf hd a)) • τ x a) +
        valCoeff hd ν ζ a • ∫ x, K x • τ x a) := by
    rw [integral_finsetSum _ fun a _ => hterm a]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [add_smul, mul_smul]
    rw [integral_add, integral_smul, integral_smul]
    · exact (hK1 _ a).smul (derCoeff hd ν a)
    · exact (hK0 a).smul (valCoeff hd ν ζ a)
  refine Eq.trans ?_ hsplit.symm
  have hA (a : JointObservationIndex d) :
      homogeneousAverage Q (firstDir hd) T hT η (Z a) = ∫ x, K x • τ x a := rfl
  have hD (j : Fin d) (a : JointObservationIndex d) (ζ' : ℂ) (hζ' : ζ' = η) :
      homogeneousDerivativeAverage Q (firstDir hd) T hT ζ' 1 (fun _ => j) (Z a) =
        -∫ x, fderiv ℝ K x (unitVector j) • τ x a := by
    unfold homogeneousDerivativeAverage
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [iteratedFDeriv_one_apply]
    have heven : homogenizedGaussianKernel Q (firstDir hd) T hT (-ζ') =
        fun y => K (-y) := by
      funext y
      rw [hK, hζ']
      simp only [homogenizedGaussianKernel_eq_matrixGaussianKernel]
      have hA' := transpose_eq_of_isElliptic_const (isElliptic_homogenizedCoefficient Q)
      have hdet := isUnit_det_of_isElliptic_const
        (sourceReducedBound_pos_of_one_le Q.ellipticity_parameter)
        (isElliptic_homogenizedCoefficient Q)
      rw [matrixGaussianKernel_eq_mul_exp _ hA' hdet _ _ hT.ne',
        matrixGaussianKernel_eq_mul_exp _ hA' hdet _ _ hT.ne', anisotropicGaussian_neg]
      congr 2
      simp only [Pi.neg_apply, Complex.ofReal_neg]
      ring
    have hder : fderiv ℝ (fun y => K (-y)) (-x) = -fderiv ℝ K x := by
      have hdiff : DifferentiableAt ℝ K (-(-x)) :=
        ((contDiff_matrixGaussianKernel _ _ _ _).differentiable (by simp)).differentiableAt
      have h := (hdiff.hasFDerivAt.comp (-x) (hasFDerivAt_id (𝕜 := ℝ) (-x)).neg).fderiv
      rw [neg_neg] at h
      refine h.trans ?_
      ext v
      simp
    simp only [heven, hder, neg_apply, neg_smul, τ]
  rcases ν with i | b
  · have hf : forceOf (d := d) (.inl i) ζ = ζ := rfl
    rw [hf] at hη
    simp only [modelEndpoint, modelVelocityEndpoint]
    rw [Finset.sum_add_distrib]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, derCoeff, valCoeff, dirOf,
      Sum.elim_inl, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const_zero, add_zero]
    congr 1
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (⟨0, by omega⟩ : Fin d) = firstDir hd from rfl, hD j _ ζ hη.symm]
      module
  · cases b
    · have hf : forceOf (d := d) (.inr false) ζ = ζ := rfl
      rw [hf] at hη
      simp only [modelEndpoint, modelClockEndpoint]
      simp only [Fintype.sum_sum_type, derCoeff, valCoeff, zero_smul, zero_add,
        Finset.sum_const_zero, Fintype.sum_unique]
      rw [show (⟨0, by omega⟩ : Fin d) = firstDir hd from rfl, ← hη, hA]
    · have hf : forceOf (d := d) (.inr true) ζ = -ζ := rfl
      rw [hf] at hη
      simp only [modelEndpoint, modelTransposeEndpoint]
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, derCoeff, valCoeff, dirOf,
        Sum.elim_inl, zero_smul, add_zero, ite_smul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, Finset.sum_const_zero]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (⟨0, by omega⟩ : Fin d) = firstDir hd from rfl, hD j _ (-ζ) hη.symm]
      module

/-- The leading field at time `t / 2` is the pairing of its test function with the field of the
coefficients rescaled by `√t`. -/
theorem leadingFieldRescaling : LeadingFieldRescalingStatement := by
  intro d hd D Q _ Z _ ν ζ t ht F hF
  set R := Real.sqrt t with hRdef
  have hR : 0 < R := Real.sqrt_pos.mpr ht
  rw [modelEndpoint_eq_integral, scaledJointPairing, smul_smul, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  have hA := transpose_eq_of_isElliptic_const (isElliptic_homogenizedCoefficient Q)
  have hdet := isUnit_det_of_isElliptic_const
    (sourceReducedBound_pos_of_one_le Q.ellipticity_parameter)
    (isElliptic_homogenizedCoefficient Q)
  set η := forceOf ν ζ with hη
  have hforce : forceOf ν (ζ * (R : ℂ)) = η * (R : ℂ) := by
    rw [hη]
    rcases ν with i | b
    · rfl
    · cases b
      · rfl
      · exact (neg_mul _ _).symm
  have hval : valCoeff hd ν (ζ * (R : ℂ)) a = valCoeff hd ν ζ a * (R : ℂ) := by
    rcases ν with i | b
    · rcases a with ⟨j, l⟩ | u
      · simp only [valCoeff]
        split_ifs <;> simp
      · simp [valCoeff]
    · cases b
      · rcases a with ⟨j, l⟩ | u <;> simp [valCoeff]
      · rcases a with ⟨j, l⟩ | u <;> simp [valCoeff]
  have hRx : R • (R⁻¹ • x) = x := smul_inv_smul₀ hR.ne' x
  have hts : t / 2 = t * (1 / 2) := by ring
  have h0 : homogenizedGaussianKernel Q (firstDir hd) (t / 2) (half_pos ht) η x =
      ((R ^ (-(d : ℝ)) : ℝ) : ℂ) *
        homogenizedGaussianKernel Q (firstDir hd) (1 / 2) one_half_pos (η * (R : ℂ))
          (R⁻¹ • x) := by
    simp only [homogenizedGaussianKernel_eq_matrixGaussianKernel]
    have h := matrixGaussianKernel_sqrt_smul _ hA hdet (firstDir hd) ht (one_half_pos (α := ℝ))
      η (R⁻¹ • x)
    rwa [← hRdef, hRx, ← hts] at h
  have h1 (v : Vec d) :
      fderiv ℝ (homogenizedGaussianKernel Q (firstDir hd) (t / 2) (half_pos ht) η) x v =
      ((R ^ (-(d : ℝ) - 1) : ℝ) : ℂ) *
        fderiv ℝ (homogenizedGaussianKernel Q (firstDir hd) (1 / 2) one_half_pos (η * (R : ℂ)))
          (R⁻¹ • x) v := by
    simp only [homogenizedGaussianKernel_eq_matrixGaussianKernel]
    have h := fderiv_matrixGaussianKernel_sqrt_smul _ hA hdet (firstDir hd) ht
      (one_half_pos (α := ℝ)) η (R⁻¹ • x) v
    rwa [← hRdef, hRx, ← hts] at h
  rw [hF, leadingTestFunction_apply, hforce, hval, h0, h1]
  unfold shiftedHalfKernel
  have hpow : ((R ^ (-1 - (d : ℝ) / 2) : ℝ) : ℂ) * ((R ^ (-(d : ℝ) / 2) : ℝ) : ℂ) =
      ((R ^ (-(d : ℝ) - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hR]
    ring_nf
  have hpow' : ((R ^ (-(d : ℝ)) : ℝ) : ℂ) = ((R ^ (-(d : ℝ) - 1) : ℝ) : ℂ) * (R : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add_one hR.ne']
    ring_nf
  rw [hpow, hpow']
  ring

/-! ## The explicit form of the profiles -/

/-- The explicit form of the profiles, for every matrix in place of the covariance. -/
theorem leadingProfileForm : LeadingProfileFormStatement := by
  intro d hd D Q _ covariance z
  set e := firstDir hd with he
  set A := homogenizedCoefficient Q with hAdef
  set b : Fin d → Vec d → ℂ := fun j x =>
    (((A⁻¹).mulVec x j : ℝ) : ℂ) + z / 2 * (unitVector e j : ℂ) with hb
  set p1 := homogenizedGaussianKernel Q e 1 one_pos 0 0 with hp1
  set p4 := homogenizedGaussianKernel Q e (1 / 4) (by norm_num) 0 with hp4
  set E := Complex.exp (-(A e e : ℂ) * z ^ 2 / 2) with hE
  set qm := homogenizedGaussianKernel Q e (1 / 2) (by norm_num) (-z) with hqm
  set qp := homogenizedGaussianKernel Q e (1 / 2) (by norm_num) z with hqp
  have hite (j : Fin d) : (unitVector e j : ℂ) = if j = e then 1 else 0 := by
    simp only [unitVector, Pi.single_apply]
    split_ifs <;> simp
  have hbm (j : Fin d) (x : Vec d) :
      -(1 / 2 : ℂ) * fderiv ℝ qm x (unitVector j) = b j x * qm x :=
    neg_half_fderiv_homogenizedGaussianKernel Q e j z x
  have hbp (j : Fin d) (x : Vec d) :
      -(1 / 2 : ℂ) * fderiv ℝ qp x (unitVector j) + (if j = e then z * qp x else 0) =
        b j x * qp x := by
    have h' : (if j = e then z * qp x else 0) = z * (unitVector e j : ℂ) * qp x := by
      rw [hite]
      split_ifs <;> ring
    rw [h']
    exact neg_half_fderiv_homogenizedGaussianKernel_add Q e j z x
  have hstar (x : Vec d) (k : JointObservationIndex d) :
      leadingTestFunction hd Q (.inr true) z x k =
        match k with
        | .inl (j, l) => if l = e then b j x * qm x else 0
        | .inr _ => 0 := by
    rcases k with ⟨j, l⟩ | u
    · change (if l = e then -(1 / 2 : ℂ) * fderiv ℝ qm x (unitVector j) else 0) = _
      rw [hbm]
    · rfl
  have hvel (i : Fin d) (x : Vec d) (k : JointObservationIndex d) :
      leadingTestFunction hd Q (.inl i) z x k =
        match k with
        | .inl (j, l) => if l = i then b j x * qp x else 0
        | .inr _ => 0 := by
    rcases k with ⟨j, l⟩ | u
    · change (if l = i then -(1 / 2 : ℂ) * fderiv ℝ qp x (unitVector j) +
          (if j = e then z * qp x else 0) else 0) = _
      rw [hbp]
    · rfl
  have hclock (x : Vec d) (k : JointObservationIndex d) :
      leadingTestFunction hd Q (.inr false) z x k =
        match k with
        | .inl _ => 0
        | .inr _ => z * qp x := by
    rcases k with ⟨j, l⟩ | u <;> rfl
  have hprod (x : Vec d) : qm x * qp x = p1 * p4 x * E :=
    homogenizedGaussianKernel_neg_mul Q e z x
  have hm1 (j : Fin d) : Integrable (fun x => b j x * p4 x) ∧
      (∫ x, b j x * p4 x) = z / 2 * (unitVector e j : ℂ) :=
    integral_shiftWeight_mul_homogenizedGaussianKernel Q e j z
  have hm2 (j k : Fin d) : Integrable (fun x => b j x * b k x * p4 x) ∧
      (∫ x, b j x * b k x * p4 x) =
        1 / 4 * ((((A⁻¹) j k : ℝ) : ℂ) +
          z ^ 2 * (unitVector e j : ℂ) * (unitVector e k : ℂ)) :=
    integral_shiftWeight_mul_shiftWeight_mul_homogenizedGaussianKernel Q e j k z
  constructor
  · intro i
    have hint : (∫ x : Vec d, ∑ k : JointObservationIndex d, ∑ l : JointObservationIndex d,
          leadingTestFunction hd Q (.inr true) z x k * (covariance k l : ℂ) *
            leadingTestFunction hd Q (.inl i) z x l) =
        ∫ x : Vec d, ∑ j : Fin d, ∑ k : Fin d,
          (p1 * E * (covariance (.inl (j, e)) (.inl (k, i)) : ℂ)) * (b j x * b k x * p4 x) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hstar, hvel, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_mul, mul_ite,
        zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const_zero, add_zero, Finset.sum_ite_irrel]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      linear_combination (b j x * b k x * (covariance (.inl (j, e)) (.inl (k, i)) : ℂ)) * hprod x
    have hI (j k : Fin d) : Integrable (fun x =>
        (p1 * E * (covariance (.inl (j, e)) (.inl (k, i)) : ℂ)) * (b j x * b k x * p4 x)) :=
      (hm2 j k).1.const_mul _
    unfold leadingProfile
    rw [hint, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hI j k]
    have hsum (j : Fin d) : (∫ x, ∑ k : Fin d,
          (p1 * E * (covariance (.inl (j, e)) (.inl (k, i)) : ℂ)) * (b j x * b k x * p4 x)) =
        ∑ k : Fin d, (p1 * E * (covariance (.inl (j, e)) (.inl (k, i)) : ℂ)) *
          (1 / 4 * ((((A⁻¹) j k : ℝ) : ℂ) +
            z ^ 2 * (unitVector e j : ℂ) * (unitVector e k : ℂ))) := by
      rw [integral_finsetSum _ fun k _ => hI j k]
      exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, (hm2 j k).2]
    simp only [hsum]
    have hsplit (j k : Fin d) :
        (p1 * E * (covariance (.inl (j, e)) (.inl (k, i)) : ℂ)) *
            (1 / 4 * ((((A⁻¹) j k : ℝ) : ℂ) +
              z ^ 2 * (unitVector e j : ℂ) * (unitVector e k : ℂ))) =
          1 / 4 * p1 * E * ((((A⁻¹) j k : ℝ) : ℂ) * (covariance (.inl (j, e)) (.inl (k, i)) : ℂ)) +
            if j = e then (if k = e then
              1 / 4 * p1 * E * (z ^ 2 * (covariance (.inl (e, e)) (.inl (e, i)) : ℂ)) else 0)
            else 0 := by
      rw [hite, hite]
      split_ifs with h1 h2
      · subst h1 h2
        ring
      · ring
      · ring
      · ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const_zero, ← Finset.mul_sum]
    ring
  · have hint : (∫ x : Vec d, ∑ k : JointObservationIndex d, ∑ l : JointObservationIndex d,
          leadingTestFunction hd Q (.inr true) z x k * (covariance k l : ℂ) *
            leadingTestFunction hd Q (.inr false) z x l) =
        ∫ x : Vec d, ∑ j : Fin d,
          (p1 * E * z * (covariance (.inl (j, e)) (.inr ()) : ℂ)) * (b j x * p4 x) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hstar, hclock, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_mul,
        zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const_zero, add_zero, zero_add, Fintype.sum_unique]
      refine Finset.sum_congr rfl fun j _ => ?_
      linear_combination (b j x * z * (covariance (.inl (j, e)) (.inr ()) : ℂ)) * hprod x
    have hI (j : Fin d) : Integrable (fun x =>
        (p1 * E * z * (covariance (.inl (j, e)) (.inr ()) : ℂ)) * (b j x * p4 x)) :=
      (hm1 j).1.const_mul _
    unfold leadingProfile
    rw [hint, integral_finsetSum _ fun j _ => hI j]
    have hsum (j : Fin d) : (∫ x,
          (p1 * E * z * (covariance (.inl (j, e)) (.inr ()) : ℂ)) * (b j x * p4 x)) =
        if j = e then 1 / 2 * p1 * (z ^ 2 * (covariance (.inl (e, e)) (.inr ()) : ℂ)) * E
          else 0 := by
      rw [integral_const_mul, (hm1 j).2, hite]
      split_ifs with h1
      · subst h1
        ring
      · ring
    simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end EinsteinFull.Dec19

#print axioms EinsteinFull.Dec19.leadingTestFunctionBound
#print axioms EinsteinFull.Dec19.leadingFieldRescaling
#print axioms EinsteinFull.Dec19.leadingProfileForm
