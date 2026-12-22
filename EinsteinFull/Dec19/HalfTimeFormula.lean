import EinsteinFull.Frozen.IndexedEndpoint
import EinsteinFull.Blueprint.G3.Proofs.W2Queue0430
import EinsteinFull.Calculus.ComplexTransposeSupport
import EinsteinFull.Blueprint.Roots.Proofs.CLTExpansionRoot
import EinsteinFull.Work.W3.AnisotropicGaussianSupport
import EinsteinFull.Calculus.ComplexSemigroupUniquenessSupport

/-!
# The correlations as pairings of two fields at half time

For every complex force and every time, each correlation is the bilinear pairing of the transposed
field at half the time with the velocity or clock field at half the time, and the transposed field
has mean zero.
-/

open MeasureTheory
open scoped NNReal

namespace EinsteinFull

open EinsteinRelation

/-- The half-time formula for the velocity and clock correlations, with no restriction on the
complex force or the time, together with the vanishing mean of the transposed field. -/
theorem correlation_half_time {d : ℕ} (hd : 2 ≤ d) {D : StructuralData d}
    {Q : EnvironmentLaw d D.ellipticity D.dependenceRange} {hQ : HasSmoothBounds D Q}
    {β : Fin d → Lp ℂ 2 (reducedLaw Q)} (hβ : IsReducedDriftObservation Q hQ β)
    (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q)) (μ : Lp ℂ 2 (reducedLaw Q)) (ζ : ℂ)
    {P Pdag : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)}
    (hP : IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ P)
    (hPdag : IsComplexTransposeSemigroup Q P Pdag) (t : ℝ≥0) :
    (∀ i : Fin d, velocityCorrelation Q ⟨0, by omega⟩ i ζ P β a t =
      ∫ ω, indexedEndpoint hd Q (.inr true) ζ P Pdag β a μ (t / 2) ω *
        indexedEndpoint hd Q (.inl i) ζ P Pdag β a μ (t / 2) ω ∂reducedLaw Q) ∧
    clockCorrelation Q ⟨0, by omega⟩ ζ P β μ t =
      (∫ ω, indexedEndpoint hd Q (.inr true) ζ P Pdag β a μ (t / 2) ω *
        indexedEndpoint hd Q (.inr false) ζ P Pdag β a μ (t / 2) ω ∂reducedLaw Q) ∧
    (∫ ω, indexedEndpoint hd Q (.inr true) ζ P Pdag β a μ (t / 2) ω ∂reducedLaw Q) = 0 := by
  have h := Blueprint.w2Pairing_correlations a μ hβ ⟨0, by omega⟩ ζ hP hPdag (t / 2)
  rw [mul_div_cancel₀ t (two_ne_zero)] at h
  exact ⟨h.2.1, h.2.2, h.1⟩

/-- Every family of bounded operators on the complex `L²` space, in particular every forced
semigroup, has a bilinear transpose. -/
theorem exists_complexTransposeSemigroup {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (P : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)) :
    ∃ Pdag : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsComplexTransposeSemigroup Q P Pdag :=
  ⟨fun t => complexL2Transpose (reducedLaw Q) (P t),
    fun t f g => integral_complexL2Transpose (reducedLaw Q) (P t) f g⟩

/-- The drift, coefficient and clock observations and the joint observation of a smooth
environment law exist. -/
theorem exists_reducedObservations {d : ℕ} (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q) :
    ∃ (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)) (Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q)),
      IsReducedDriftObservation Q hQ β ∧ IsReducedCoefficientObservation Q a ∧
        IsReducedClockObservation Q μ ∧ IsJointObservation Q Z :=
  Blueprint.tExpansion_observations D Q hQ

/-- The joint observation of a smooth environment law exists. -/
theorem exists_isJointObservation {d : ℕ} {D : StructuralData d}
    {Q : EnvironmentLaw d D.ellipticity D.dependenceRange} (hQ : HasSmoothBounds D Q) :
    ∃ Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q), IsJointObservation Q Z := by
  obtain ⟨_, _, _, Z, _, _, _, hZ⟩ := exists_reducedObservations D Q hQ
  exact ⟨Z, hZ⟩

/-- Bounds for the homogenized matrix, its inverse and its determinant that depend only on the
dimension and the structural data. -/
theorem exists_homogenizedCoefficient_bounds {d : ℕ} (D : StructuralData d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ Q : EnvironmentLaw d D.ellipticity D.dependenceRange,
        (∀ j k : Fin d, |homogenizedCoefficient Q j k| ≤ C) ∧
        (∀ j k : Fin d, |(homogenizedCoefficient Q)⁻¹ j k| ≤ C) ∧
        c ≤ (homogenizedCoefficient Q).det ∧ (homogenizedCoefficient Q).det ≤ C := by
  set L := sourceReducedBound D.ellipticity with hLdef
  have hL : 0 < L := by
    rw [hLdef]
    unfold sourceReducedBound
    apply mul_pos (Real.exp_pos _)
    nlinarith [D.one_le_ellipticity, sq_nonneg D.ellipticity]
  refine ⟨L⁻¹ ^ d, max L (d.factorial * L ^ d), pow_pos (inv_pos.2 hL) d,
    lt_of_lt_of_le hL (le_max_left _ _), fun Q => ?_⟩
  set A := homogenizedCoefficient Q with hA
  have hpd : A.PosDef := posDef_homogenizedCoefficient Q
  have hlow (x : Vec d) : L⁻¹ * ∑ j, x j * x j ≤ ∑ j, x j * A.mulVec x j :=
    EinsteinRelation.homogenizedMatrix_quadratic_lower Q x
  have hentry (j k : Fin d) : |A j k| ≤ L := by
    have h := EinsteinRelation.homogenizedMatrix_euclideanNorm_mulVec_unitVector_le Q k
    have hcol : A.mulVec (unitVector k) j = A j k := by
      simp [Matrix.mulVec, dotProduct, unitVector, Pi.single_apply]
    refine le_trans ?_ h
    change _ ≤ Real.sqrt (∑ m, A.mulVec (unitVector k) m * A.mulVec (unitVector k) m)
    refine Real.abs_le_sqrt ?_
    rw [← hcol, pow_two]
    exact Finset.single_le_sum (f := fun m => A.mulVec (unitVector k) m * A.mulVec (unitVector k) m)
      (fun m _ => mul_self_nonneg _) (Finset.mem_univ j)
  have hinv (j k : Fin d) : |A⁻¹ j k| ≤ L := by
    set y : Vec d := A⁻¹.mulVec (unitVector k) with hy
    have hyj (m : Fin d) : y m = A⁻¹ m k := by
      simp [hy, unitVector]
    have hAy : A.mulVec y = unitVector k := by
      rw [hy, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hpd.det_pos.ne'), Matrix.one_mulVec]
    have hsum : L⁻¹ * ∑ m, y m * y m ≤ y k := by
      refine (hlow y).trans (le_of_eq ?_)
      simp [hAy, unitVector, Pi.single_apply]
    have hsum' : ∑ m, y m * y m ≤ L * y k := (inv_mul_le_iff₀ hL).1 hsum
    have hone (m : Fin d) : y m * y m ≤ ∑ n, y n * y n :=
      Finset.single_le_sum (f := fun n => y n * y n) (fun n _ => mul_self_nonneg _)
        (Finset.mem_univ m)
    have hk : y k ≤ L := by
      nlinarith [(hone k).trans hsum']
    have hk0 : 0 ≤ y k :=
      le_trans (mul_nonneg (inv_nonneg.2 hL.le)
        (Finset.sum_nonneg fun m _ => mul_self_nonneg _)) hsum
    have hj : y j * y j ≤ L * L :=
      ((hone j).trans hsum').trans (mul_le_mul_of_nonneg_left hk hL.le)
    rw [← hyj]
    exact abs_le_of_sq_le_sq (by rw [pow_two, pow_two]; exact hj) hL.le
  have hdetlow : L⁻¹ ^ d ≤ A.det := by
    have hH : A.IsHermitian := hpd.1
    have heig (m : Fin d) : L⁻¹ ≤ hH.eigenvalues m := by
      set v : Vec d := ⇑(hH.eigenvectorBasis m) with hv
      have hnorm : ∑ j, v j * v j = 1 := by
        have h1 : ‖hH.eigenvectorBasis m‖ ^ 2 = 1 := by
          rw [hH.eigenvectorBasis.orthonormal.1 m, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at h1
        rw [← h1]
        exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs, pow_two]
      have h2 : hH.eigenvalues m = ∑ j, v j * A.mulVec v j := by
        rw [hH.eigenvalues_eq m]
        rfl
      rw [h2]
      simpa only [hnorm, mul_one] using hlow v
    rw [hH.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    calc L⁻¹ ^ d = ∏ _m : Fin d, L⁻¹ := by simp
      _ ≤ ∏ m : Fin d, hH.eigenvalues m :=
        Finset.prod_le_prod₀ (fun _ _ => (inv_pos.2 hL).le) fun m _ => heig m
  have hdetup : A.det ≤ d.factorial * L ^ d := by
    have h := Matrix.det_le (A := A) (abv := AbsoluteValue.abs) (x := L) hentry
    rw [Fintype.card_fin, nsmul_eq_mul] at h
    exact (le_abs_self _).trans h
  exact ⟨fun j k => (hentry j k).trans (le_max_left _ _),
    fun j k => (hinv j k).trans (le_max_left _ _), hdetlow, hdetup.trans (le_max_right _ _)⟩

/-- The value of the homogenized Gaussian kernel at the origin at time one. -/
theorem homogenizedGaussianKernel_one_apply_zero {d : ℕ} {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (i : Fin d) (ζ : ℂ) :
    homogenizedGaussianKernel Q i 1 one_pos ζ 0 =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) / Real.sqrt (homogenizedCoefficient Q).det : ℝ) : ℂ) *
        Complex.exp (-(((homogenizedCoefficient Q) i i : ℂ) / 2) * ζ ^ 2) := by
  have hdet : IsUnit (homogenizedCoefficient Q).det :=
    isUnit_iff_ne_zero.2 (det_homogenizedCoefficient_pos Q).ne'
  have hq := quadratic_gaussianShift (homogenizedCoefficient Q) hdet i (-1)
  simp only [neg_neg, one_smul, neg_one_sq, one_mul] at hq
  set A := homogenizedCoefficient Q with hA
  set v := A.mulVec (unitVector i) with hv
  have hsum : (∑ j : Fin d, ∑ k : Fin d,
      (-(ζ * (v j : ℂ))) * ((A⁻¹) j k : ℂ) * (-(ζ * (v k : ℂ)))) = ζ ^ 2 * (A i i : ℂ) := by
    rw [← hq]
    push_cast
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  unfold homogenizedGaussianKernel
  simp only [← hA, ← hv, Pi.zero_apply, Complex.ofReal_zero, Complex.ofReal_one, mul_one,
    zero_sub]
  rw [hsum]
  congr 2
  ring

/-- Two-sided bounds for the homogenized Gaussian kernel at the origin at time one that depend
only on the dimension and the structural data. -/
theorem exists_homogenizedGaussianKernel_one_apply_zero_bounds {d : ℕ} (D : StructuralData d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (i : Fin d) (ζ : ℂ),
        c * Real.exp (-C * ‖ζ‖ ^ 2) ≤ ‖homogenizedGaussianKernel Q i 1 one_pos ζ 0‖ ∧
          ‖homogenizedGaussianKernel Q i 1 one_pos ζ 0‖ ≤ C * Real.exp (C * ‖ζ‖ ^ 2) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_homogenizedCoefficient_bounds D
  set p : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨p / Real.sqrt C, max (p / Real.sqrt c) C, div_pos hp0 (Real.sqrt_pos.2 hC),
    lt_of_lt_of_le hC (le_max_right _ _), fun Q i ζ => ?_⟩
  obtain ⟨hentry, _, hlow, hup⟩ := h Q
  have hdet : 0 < (homogenizedCoefficient Q).det := det_homogenizedCoefficient_pos Q
  set a : ℝ := homogenizedCoefficient Q i i with ha
  have haC : |a| ≤ C := hentry i i
  have hexp : |(-((a : ℂ) / 2) * ζ ^ 2).re| ≤ C * ‖ζ‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow,
      RCLike.norm_ofNat]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith [abs_nonneg a]
  have hK : ‖homogenizedGaussianKernel Q i 1 one_pos ζ 0‖ =
      p / Real.sqrt (homogenizedCoefficient Q).det *
        Real.exp ((-((a : ℂ) / 2) * ζ ^ 2).re) := by
    rw [homogenizedGaussianKernel_one_apply_zero, norm_mul, Complex.norm_real, Complex.norm_exp,
      Real.norm_eq_abs, abs_of_pos (div_pos hp0 (Real.sqrt_pos.2 hdet))]
  have hCC : C * ‖ζ‖ ^ 2 ≤ max (p / Real.sqrt c) C * ‖ζ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  rw [hK]
  constructor
  · refine mul_le_mul (div_le_div_of_nonneg_left hp0.le (Real.sqrt_pos.2 hdet)
      (Real.sqrt_le_sqrt hup)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (div_nonneg hp0.le (Real.sqrt_nonneg _))
    linarith [neg_le_of_abs_le hexp]
  · refine mul_le_mul ((div_le_div_of_nonneg_left hp0.le (Real.sqrt_pos.2 hc)
      (Real.sqrt_le_sqrt hlow)).trans (le_max_left _ _))
      (Real.exp_le_exp.2 ((le_of_abs_le hexp).trans hCC)) (Real.exp_pos _).le
      (le_trans hC.le (le_max_right _ _))

/-- A crude bound for the correlations at all times and all complex forces, with a constant that
depends only on the dimension and the structural data. -/
theorem exists_correlation_crude_bound {d : ℕ} (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
        (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
        (μ : Lp ℂ 2 (reducedLaw Q)),
        IsReducedDriftObservation Q hQ β → IsReducedCoefficientObservation Q a →
        IsReducedClockObservation Q μ →
        ∀ (ζ : ℂ) (P : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)),
          IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ P → ∀ t : ℝ≥0,
            (∀ i : Fin d, ‖velocityCorrelation Q ⟨0, by omega⟩ i ζ P β a t‖ ≤
              C * (1 + ‖ζ‖) * Real.exp (C * ‖ζ‖ ^ 2 * t)) ∧
            ‖clockCorrelation Q ⟨0, by omega⟩ ζ P β μ t‖ ≤
              C * ‖ζ‖ * Real.exp (C * ‖ζ‖ ^ 2 * t) := by
  obtain ⟨B, hB, hdrift⟩ := Blueprint.response_reduced_drift_exists_uniform_bound d D
  set M := Real.exp (2 * D.ellipticity) * D.ellipticity with hM
  set N := sourceReducedBound D.ellipticity with hN
  set K := M * ((d : ℝ) * M) ^ 2 with hK
  have hM0 : 0 ≤ M :=
    mul_nonneg (Real.exp_pos _).le (zero_le_one.trans D.one_le_ellipticity)
  have hN0 : 0 ≤ N := by
    rw [hN]
    unfold sourceReducedBound
    exact mul_nonneg (Real.exp_pos _).le
      (by nlinarith [D.one_le_ellipticity, sq_nonneg D.ellipticity])
  set C := max (max (B * max B M) (B * N)) (max K 1) with hC
  have hCK : K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC1 : 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, zero_lt_one.trans_le hC1, fun Q hQ β a μ hβ ha hμ ζ P hP t => ?_⟩
  have : IsProbabilityMeasure (reducedLaw Q) := reducedLaw_probability Q
  have hbound (f : Lp ℂ 2 (reducedLaw Q)) {R : ℝ} (hR : 0 ≤ R)
      (h : ∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ R) : ‖f‖ ≤ R := by
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hR h
  have hβn (i : Fin d) : ‖β i‖ ≤ B := by
    obtain ⟨β', hβ', hb⟩ := hdrift Q hQ
    refine hbound _ hB.le ?_
    filter_upwards [hβ i, hβ' i, hb i] with ω h1 h2 h3
    rwa [h1, ← h2]
  have han (j k : Fin d) : ‖a j k‖ ≤ M := by
    refine hbound _ hM0 ?_
    have he : ∀ᵐ ω ∂reducedLaw Q,
        IsElliptic M (fun _ => ω.1 (0 : Vec d)) :=
      EinsteinRelation.Correctors.ae_reducedEnvironmentLaw_origin_elliptic Q
    filter_upwards [ha j k, he] with ω h1 h2
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
    refine abs_entry_le_of_quadratic_bounds hM0 (ω.1 0) (h2 0).1 (fun ξ => ?_)
      (fun ξ => ((h2 0).2 ξ).2) j k
    exact (mul_nonneg (inv_nonneg.mpr hM0) (euclideanSq_nonneg_coords ξ)).trans
      ((h2 0).2 ξ).1
  have hμn : ‖μ‖ ≤ N := by
    refine hbound _ hN0 ?_
    have hc : ∀ᵐ ω ∂reducedLaw Q, |ω.2 (0 : Vec d)| ≤ N := Clock.ae_abs_clockAtOrigin_le Q
    filter_upwards [hμ, hc] with ω h1 h2
    rwa [h1, Complex.norm_real, Real.norm_eq_abs]
  have hpair (i : Fin d) (f : Lp ℂ 2 (reducedLaw Q)) {R : ℝ} (hf : ‖f‖ ≤ R) :
      ‖∫ ω, β i ω * (P t f) ω ∂reducedLaw Q‖ ≤ B * R * Real.exp (C * ‖ζ‖ ^ 2 * t) := by
    have hshift : complexForceShift d D.ellipticity ζ = K * ‖ζ‖ ^ 2 := by
      rw [hK, hM]
      unfold complexForceShift
      ring
    have hop : ‖P t‖ ≤ Real.exp (C * ‖ζ‖ ^ 2 * t) := by
      refine (hP.norm_le t).trans (Real.exp_le_exp.2 ?_)
      rw [hshift]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCK (sq_nonneg _)) t.coe_nonneg
    have h1 : ‖P t f‖ ≤ Real.exp (C * ‖ζ‖ ^ 2 * t) * R :=
      ((P t).le_opNorm f).trans (mul_le_mul hop hf (norm_nonneg _) (Real.exp_pos _).le)
    calc ‖∫ ω, β i ω * (P t f) ω ∂reducedLaw Q‖ ≤ ‖β i‖ * ‖P t f‖ :=
          Blueprint.w2Pairing_cauchy_schwarz Q _ _
      _ ≤ B * (Real.exp (C * ‖ζ‖ ^ 2 * t) * R) :=
          mul_le_mul (hβn i) h1 (norm_nonneg _) hB.le
      _ = B * R * Real.exp (C * ‖ζ‖ ^ 2 * t) := by ring
  refine ⟨fun i => ?_, ?_⟩
  · have hf : ‖β i + ζ • a ⟨0, by omega⟩ i‖ ≤ max B M * (1 + ‖ζ‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, mul_add, mul_one]
      refine add_le_add ((hβn i).trans (le_max_left _ _)) ?_
      rw [mul_comm (max B M)]
      exact mul_le_mul_of_nonneg_left ((han _ _).trans (le_max_right _ _)) (norm_nonneg _)
    refine (hpair _ _ hf).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (by positivity)
  · have hf : ‖ζ • μ‖ ≤ N * ‖ζ‖ := by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right hμn (norm_nonneg _)
    refine (hpair _ _ hf).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      (norm_nonneg _)

end EinsteinFull
