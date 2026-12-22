import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.IteratedDerivativeSupBound
import EinsteinFull.Dec19.RescaledPairingBound
import EinsteinFull.Frozen.CovarianceScaling

/-!
# Covariance of the rescaled fields: assembly

The covariance matrix is the one of the old library, where the test norm is a weighted supremum
norm. It is enough to approximate the covariance of the rescaled fields, with the errors measured
in `L¹` norms of derivatives, by some bilinear form that may depend on a truncation parameter:
letting the scale tend to infinity for one fixed test function shows that this form is close to the
old matrix.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology SchwartzMap ContDiff

noncomputable section

namespace EinsteinFull

open EinsteinRelation EinsteinFull.Dec19

/-! ## Components of vector valued test functions -/

/-- The component of a vector valued Schwartz function. -/
def schwartzComponent {d : ℕ} {ι : Type*} [Fintype ι]
    (F : 𝓢(Vec d, EuclideanSpace ℂ ι)) (a : ι) : 𝓢(Vec d, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℂ) (EuclideanSpace.proj a) F

@[simp] theorem schwartzComponent_apply {d : ℕ} {ι : Type*} [Fintype ι]
    (F : 𝓢(Vec d, EuclideanSpace ℂ ι)) (a : ι) (x : Vec d) :
    schwartzComponent F a x = F x a := rfl

theorem derivativeL1Norm_nonneg' {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (F : Vec d → E) : 0 ≤ derivativeL1Norm N F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => norm_nonneg _

private theorem integrable_norm_iteratedFDeriv_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : 𝓢(Vec d, E)) (k : ℕ) (m : Fin k → Vec d) :
    Integrable (fun x => ‖iteratedFDeriv ℝ k F x m‖) := by
  have h := (F.integrable_pow_mul_iteratedFDeriv volume 0 k).mul_const (∏ i, ‖m i‖)
  simp only [pow_zero, one_mul] at h
  refine h.mono' ?_ (Eventually.of_forall fun x => ?_)
  · have hc : Continuous (fun x => iteratedFDeriv ℝ k F x) :=
      (F.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)
    exact (continuous_eval_const m |>.comp hc).norm.aestronglyMeasurable
  · rw [norm_norm]
    exact (iteratedFDeriv ℝ k F x).le_opNorm m

theorem derivativeL1Norm_component_le {d : ℕ} {ι : Type*} [Fintype ι] (N : ℕ)
    (F : 𝓢(Vec d, EuclideanSpace ℂ ι)) (a : ι) :
    derivativeL1Norm N (schwartzComponent F a : Vec d → ℂ) ≤
      derivativeL1Norm N (F : Vec d → EuclideanSpace ℂ ι) := by
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun dirs _ => ?_
  refine integral_mono (integrable_norm_iteratedFDeriv_apply _ k _)
    (integrable_norm_iteratedFDeriv_apply _ k _) fun x => ?_
  have h := ((EuclideanSpace.proj a : EuclideanSpace ℂ ι →L[ℂ] ℂ).restrictScalars ℝ
    ).iteratedFDeriv_comp_left (x := x) (i := k) (F.smooth ⊤).contDiffAt (mod_cast le_top)
  change ‖iteratedFDeriv ℝ k (⇑((EuclideanSpace.proj a : EuclideanSpace ℂ ι →L[ℂ] ℂ
    ).restrictScalars ℝ) ∘ ⇑F) x _‖ ≤ _
  rw [h]
  exact PiLp.norm_apply_le _ a

private theorem integral_norm_le_derivativeL1Norm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (N : ℕ) (F : Vec d → E) :
    ∫ x, ‖F x‖ ≤ derivativeL1Norm N F := by
  have h0 : ∫ x, ‖F x‖ = ∑ dirs : Fin 0 → Fin d,
      ∫ x : Vec d, ‖iteratedFDeriv ℝ 0 F x (fun j => unitVector (dirs j))‖ := by
    simp
  rw [h0]
  exact Finset.single_le_sum (f := fun k => ∑ dirs : Fin k → Fin d,
    ∫ x : Vec d, ‖iteratedFDeriv ℝ k F x (fun j => unitVector (dirs j))‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
    (Finset.mem_range.mpr N.succ_pos)

theorem integral_norm_component_le {d : ℕ} {ι : Type*} [Fintype ι] (N : ℕ)
    (F : 𝓢(Vec d, EuclideanSpace ℂ ι)) (a : ι) :
    ∫ x, ‖F x a‖ ≤ derivativeL1Norm N (F : Vec d → EuclideanSpace ℂ ι) :=
  (integral_norm_le_derivativeL1Norm N (schwartzComponent F a : Vec d → ℂ)).trans
    (derivativeL1Norm_component_le N F a)

theorem norm_component_le {d : ℕ} {ι : Type*} [Fintype ι]
    (F : 𝓢(Vec d, EuclideanSpace ℂ ι)) (a : ι) (x : Vec d) :
    ‖F x a‖ ≤ derivativeL1Norm (d + 1) (F : Vec d → EuclideanSpace ℂ ι) := by
  have h := norm_iteratedFDeriv_unitVector_le_derivativeL1Norm (d := d) (k := 0) (N := d + 1)
    (by omega) (schwartzComponent F a) Fin.elim0 x
  rw [iteratedFDeriv_zero_apply] at h
  exact h.trans (derivativeL1Norm_component_le (d + 1) F a)

/-- A component of a vector valued Schwartz function is Lipschitz, with a constant given by the
`L¹` norms of the derivatives. -/
theorem norm_component_sub_le {d : ℕ} {ι : Type*} [Fintype ι]
    (F : 𝓢(Vec d, EuclideanSpace ℂ ι)) (a : ι) (x y : Vec d) :
    ‖F x a - F y a‖ ≤
      (d * derivativeL1Norm (d + 1) (F : Vec d → EuclideanSpace ℂ ι)) * ‖x - y‖ := by
  set f := schwartzComponent F a with hf
  change ‖f x - f y‖ ≤ _
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
    (fun z _ => f.differentiableAt) (fun z _ => ?_) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Nat.cast_nonneg d) (derivativeL1Norm_nonneg' _ _)) fun v => ?_
  have hv : fderiv ℝ f z v = ∑ i, v i • fderiv ℝ f z (unitVector i) := by
    conv_lhs => rw [show v = ∑ i, v i • unitVector i by
      ext j
      simp [unitVector, Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hd1 : ∀ i : Fin d, ‖fderiv ℝ f z (unitVector i)‖ ≤
      derivativeL1Norm (d + 1) (F : Vec d → EuclideanSpace ℂ ι) := by
    intro i
    have h := norm_iteratedFDeriv_unitVector_le_derivativeL1Norm (d := d) (k := 1) (N := d + 1)
      (by omega) f (fun _ => i) z
    rw [iteratedFDeriv_one_apply] at h
    exact h.trans (derivativeL1Norm_component_le (d + 1) F a)
  rw [hv]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ : Fin d =>
    ‖v‖ * derivativeL1Norm (d + 1) (F : Vec d → EuclideanSpace ℂ ι)) fun i _ => ?_).trans ?_
  · rw [norm_smul]
    exact mul_le_mul (norm_le_pi_norm v i) (hd1 i) (norm_nonneg _) (norm_nonneg _)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)

/-! ## The bilinear form of a matrix -/

/-- The bilinear form on test functions given by a matrix. -/
def matrixForm {d : ℕ} {ι : Type*} [Fintype ι] (M : ι → ι → ℂ)
    (F G : 𝓢(Vec d, EuclideanSpace ℂ ι)) : ℂ :=
  ∫ x : Vec d, ∑ a, ∑ b, F x a * M a b * G x b

private theorem integrable_component_mul {d : ℕ} {ι : Type*} [Fintype ι]
    (F G : 𝓢(Vec d, EuclideanSpace ℂ ι)) (a b : ι) :
    Integrable (fun x => F x a * G x b) :=
  (schwartzComponent G b).integrable.bdd_mul
    (schwartzComponent F a).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => norm_component_le F a x)

theorem matrixForm_eq_sum {d : ℕ} {ι : Type*} [Fintype ι] (M : ι → ι → ℂ)
    (F G : 𝓢(Vec d, EuclideanSpace ℂ ι)) :
    matrixForm M F G = ∑ a, ∑ b, M a b * ∫ x, F x a * G x b := by
  have hint : ∀ a b : ι, Integrable (fun x => F x a * M a b * G x b) := by
    intro a b
    refine ((integrable_component_mul F G a b).const_mul (M a b)).congr
      (Eventually.of_forall fun x => ?_)
    change M a b * (F x a * G x b) = F x a * M a b * G x b
    ring
  rw [matrixForm, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem norm_matrixForm_le {d : ℕ} {ι : Type*} [Fintype ι] (M : ι → ι → ℂ)
    (F G : 𝓢(Vec d, EuclideanSpace ℂ ι)) :
    ‖matrixForm M F G‖ ≤ (∑ a, ∑ b, ‖M a b‖) *
      derivativeL1Norm (d + 1) (F : Vec d → EuclideanSpace ℂ ι) *
      derivativeL1Norm (d + 1) (G : Vec d → EuclideanSpace ℂ ι) := by
  rw [matrixForm_eq_sum, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_integral_le_of_norm_le ((schwartzComponent G b).integrable.norm.const_mul
    (derivativeL1Norm (d + 1) (F : Vec d → EuclideanSpace ℂ ι)))
    (Eventually.of_forall fun x => ?_)).trans ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_component_le F a x) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_norm_component_le (d + 1) G b)
      (derivativeL1Norm_nonneg' _ _)

private theorem matrixForm_sub {d : ℕ} {ι : Type*} [Fintype ι] (M M' : ι → ι → ℂ)
    (F G : 𝓢(Vec d, EuclideanSpace ℂ ι)) :
    matrixForm M F G - matrixForm M' F G = matrixForm (fun a b => M a b - M' a b) F G := by
  simp only [matrixForm_eq_sum, sub_mul, Finset.sum_sub_distrib]

/-- Test functions with one nonzero component, built from one real bump function. -/
private theorem exists_coordinate_tests (d : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ (g : ι → 𝓢(Vec d, EuclideanSpace ℂ ι)) (I : ℝ), 0 < I ∧
      ∀ (M : ι → ι → ℂ) (a b : ι), matrixForm M (g a) (g b) = M a b * (I : ℂ) := by
  let φ : ContDiffBump (0 : Vec d) := ⟨1, 2, one_pos, one_lt_two⟩
  have hsmooth : ContDiff ℝ ∞ (fun x : Vec d => ((φ x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hcs : HasCompactSupport (fun x : Vec d => ((φ x : ℝ) : ℂ)) :=
    φ.hasCompactSupport.comp_left Complex.ofReal_zero
  let ψ : 𝓢(Vec d, ℂ) := hcs.toSchwartzMap hsmooth
  let g : ι → 𝓢(Vec d, EuclideanSpace ℂ ι) := fun a =>
    SchwartzMap.postcompCLM (𝕜 := ℂ)
      (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single a (1 : ℂ))) ψ
  have hg : ∀ a b x, g a x b = if b = a then ((φ x : ℝ) : ℂ) else 0 := by
    intro a b x
    change (((φ x : ℝ) : ℂ) • EuclideanSpace.single a (1 : ℂ)) b = _
    simp
  refine ⟨g, ∫ x : Vec d, φ x * φ x, ?_, fun M a b => ?_⟩
  · refine (φ.continuous.mul φ.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := 0) (φ.hasCompactSupport.mul_right) (fun x => mul_nonneg φ.nonneg φ.nonneg) ?_
    have h1 : φ (0 : Vec d) = 1 :=
      φ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simp [h1]
  · unfold matrixForm
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hg, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    push_cast
    ring

/-! ## From an approximation of the covariance to the statement -/

/-- It suffices to approximate the covariance of the rescaled fields by a bilinear form, with an
error `τ ^ (-δ) + τ ^ m / R` in the norm of `L¹` derivatives of order at most `d + 1`. -/
theorem covarianceScaling_of_approximation
    (happrox : ∀ (d : ℕ), 2 ≤ d → ∀ D : StructuralData d,
      ∃ (δ m C : ℝ), 0 < δ ∧ 0 ≤ m ∧ 0 < C ∧
      ∀ Q : EnvironmentLaw d D.ellipticity D.dependenceRange, HasSmoothBounds D Q →
      ∀ Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q), IsJointObservation Q Z →
      ∀ τ : ℝ, 1 ≤ τ →
      ∃ M : JointObservationIndex d → JointObservationIndex d → ℂ,
        ∀ (R : ℝ) (hR : 2 ≤ R)
          (F G : 𝓢(Vec d, EuclideanSpace ℂ (JointObservationIndex d))),
          ‖(∫ w, scaledJointPairing Q R (by linarith) Z F w *
              scaledJointPairing Q R (by linarith) Z G w ∂reducedLaw Q) - matrixForm M F G‖ ≤
            C * (τ ^ (-δ) + τ ^ m / R) *
              derivativeL1Norm (d + 1) F * derivativeL1Norm (d + 1) G) :
    CovarianceScalingStatement := by
  intro d hd D
  obtain ⟨δ, m, C, hδ, hm, hC, H⟩ := happrox d hd D
  obtain ⟨ε, C₀, hε, hC₀, Hold⟩ :=
    Frozen.covariance_scaling d hd D (2 * d + 11) (by omega)
  obtain ⟨g, I, hI, hg⟩ := exists_coordinate_tests d (JointObservationIndex d)
  set N : 𝓢(Vec d, EuclideanSpace ℂ (JointObservationIndex d)) → ℝ :=
    fun F => derivativeL1Norm (d + 1) F with hN
  have hN0 : ∀ F, 0 ≤ N F := fun F => derivativeL1Norm_nonneg' _ _
  set B : ℝ := ∑ a, N (g a) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun a _ => hN0 _
  have hgB : ∀ a, N (g a) ≤ B := fun a =>
    Finset.single_le_sum (f := fun a => N (g a)) (fun _ _ => hN0 _) (Finset.mem_univ a)
  set n : ℝ := (Fintype.card (JointObservationIndex d) : ℝ) with hn
  set K : ℝ := n * n * (B * B / I) with hK
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hn0 hn0) (div_nonneg (mul_nonneg hB0 hB0) hI.le)
  have hmd : 0 < m + δ := by linarith
  refine ⟨δ / (m + δ), max C₀ (C * (2 + K)), div_pos hδ hmd, lt_max_of_lt_left hC₀,
    fun Q hQ => ?_⟩
  obtain ⟨Cov, hpsd, hbound, Hcov⟩ := Hold Q hQ
  refine ⟨Cov, hpsd, fun ξ => (hbound ξ).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)), fun Z hZ R hR F G => ?_⟩
  set τ : ℝ := R ^ (1 / (m + δ)) with hτ
  have hR0 : 0 < R := by linarith
  have hτ1 : 1 ≤ τ := Real.one_le_rpow (by linarith) (by positivity)
  obtain ⟨M, hM⟩ := H Q hQ Z hZ τ hτ1
  set Δ : JointObservationIndex d → JointObservationIndex d → ℂ :=
    fun a b => M a b - (Cov a b : ℂ) with hΔ
  -- the form of the approximation is close to the old matrix
  have hentry : ∀ a b, ‖Δ a b‖ ≤ C * τ ^ (-δ) * (B * B / I) := by
    intro a b
    have hlim : Tendsto (fun S : ℝ =>
        C * (τ ^ (-δ) + τ ^ m / S) * N (g a) * N (g b) +
          C₀ * schwartzTestNorm (2 * d + 11) (g a) * schwartzTestNorm (2 * d + 11) (g b) *
            S ^ (-ε)) atTop (𝓝 (C * (τ ^ (-δ) + 0) * N (g a) * N (g b) +
          C₀ * schwartzTestNorm (2 * d + 11) (g a) * schwartzTestNorm (2 * d + 11) (g b) * 0)) :=
      ((((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).const_mul C
        ).mul_const _).mul_const _).add ((tendsto_rpow_neg_atTop hε).const_mul _)
    have hle : ‖matrixForm Δ (g a) (g b)‖ ≤ C * (τ ^ (-δ) + 0) * N (g a) * N (g b) +
        C₀ * schwartzTestNorm (2 * d + 11) (g a) * schwartzTestNorm (2 * d + 11) (g b) * 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with S hS
      rw [hΔ, ← matrixForm_sub]
      refine (norm_sub_le_norm_sub_add_norm_sub _
        (∫ w, scaledJointPairing Q S (by linarith) Z (g a) w *
          scaledJointPairing Q S (by linarith) Z (g b) w ∂reducedLaw Q) _).trans ?_
      rw [norm_sub_rev]
      exact add_le_add (hM S hS (g a) (g b)) (Hcov Z hZ S hS (g a) (g b))
    rw [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hI.le, add_zero, mul_zero,
      add_zero] at hle
    rw [← mul_div_assoc, le_div_iff₀ hI]
    refine hle.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hgB a) (hgB b) (hN0 _) hB0)
      (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _))
  have hsum : (∑ a, ∑ b, ‖Δ a b‖) ≤ C * τ ^ (-δ) * K := by
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hentry a b).trans
      (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hK, hn]
    ring
  have hpow1 : τ ^ (-δ) = R ^ (-(δ / (m + δ))) := by
    rw [hτ, ← Real.rpow_mul hR0.le]
    congr 1
    ring
  have hpow2 : τ ^ m / R = R ^ (-(δ / (m + δ))) := by
    rw [hτ, ← Real.rpow_mul hR0.le, ← Real.rpow_sub_one hR0.ne']
    congr 1
    field_simp
    ring
  have hmain : ‖(∫ w, scaledJointPairing Q R (by linarith) Z F w *
        scaledJointPairing Q R (by linarith) Z G w ∂reducedLaw Q) -
      matrixForm (fun a b => (Cov a b : ℂ)) F G‖ ≤
      C * (2 + K) * R ^ (-(δ / (m + δ))) * N F * N G := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (matrixForm M F G) _).trans ?_
    have h1 := hM R hR F G
    have h2 : ‖matrixForm M F G - matrixForm (fun a b => (Cov a b : ℂ)) F G‖ ≤
        C * τ ^ (-δ) * K * N F * N G := by
      rw [matrixForm_sub]
      exact (norm_matrixForm_le Δ F G).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsum (hN0 _)) (hN0 _))
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    rw [hpow1, hpow2]
    simp only [hN]
    ring
  refine hmain.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hR0.le _)) (hN0 _)) (hN0 _)

end EinsteinFull
