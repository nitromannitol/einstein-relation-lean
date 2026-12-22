import EinsteinFull.Work.W4.HomogeneousGaussianTimeDerivativeSupport
import EinsteinFull.Work.W3.GaussianConvolutionSupport
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Time derivative of a Gaussian average of a Schwartz function

Fix a symmetric positive definite matrix `A` and write `g_s` for the density of the normal law
with mean zero and covariance matrix `s A`. For a complex Schwartz function `F` and a point `x`,
the average
`s ↦ ∫ g_s(y) F(x - y) dy` is differentiable at every positive time `v`, and its derivative is
the average of `(1/2) ∑ A i j ∂_i ∂_j F` against the same density.

The proof differentiates under the integral sign, using a Gaussian envelope of the time
derivative of the density on the window `v/2 ≤ s ≤ 2v`, then writes the time derivative of the
density as `(1/2) ∑ A i j ∂_j ∂_i g_s`, and finally integrates by parts twice.
-/

open MeasureTheory EinsteinRelation Set
open scoped SchwartzMap
open LineDeriv

noncomputable section

namespace EinsteinFull

variable {d : ℕ}

/-- The product of an integrable real function with a reflected and translated Schwartz
function is integrable. -/
private lemma integrable_ofReal_mul_schwartz_sub (φ : Vec d → ℝ) (hφ : Integrable φ)
    (G : 𝓢(Vec d, ℂ)) (x : Vec d) :
    Integrable (fun y => (φ y : ℂ) * G (x - y)) :=
  hφ.ofReal.mul_bdd (c := SchwartzMap.seminorm ℝ 0 0 G)
    (G.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => SchwartzMap.norm_le_seminorm ℝ G (x - y))

/-- Integration by parts in one direction against a reflected Schwartz function: the
derivative falls from the real weight onto the Schwartz function, and the reflection
cancels the sign. -/
private lemma integral_fderiv_mul_schwartz_sub (φ : Vec d → ℝ) (hφd : Differentiable ℝ φ)
    (hφ : Integrable φ) (v : Vec d) (hφ' : Integrable (fun y => fderiv ℝ φ y v))
    (G : 𝓢(Vec d, ℂ)) (x : Vec d) :
    ∫ y, (fderiv ℝ φ y v : ℂ) * G (x - y) = ∫ y, (φ y : ℂ) * (∂_{v} G) (x - y) := by
  have hderiv (y : Vec d) : fderiv ℝ (fun z => G (x - z)) y v = -(∂_{v} G) (x - y) := by
    have hh := (G.differentiableAt (x := x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change (fderiv ℝ (G ∘ (fun z => x - z)) y) v = _
    rw [hh.fderiv]
    simp
  have key := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := φ) (g := fun z => G (x - z)) (v := v) ?_ ?_ ?_ (fun y _ => hφd y)
    (fun y _ => (G.differentiableAt).comp y (differentiableAt_id.const_sub x))
  · simp_rw [hderiv, smul_neg, integral_neg, neg_inj, Complex.real_smul] at key
    exact key.symm
  · simp_rw [Complex.real_smul]
    exact integrable_ofReal_mul_schwartz_sub _ hφ' G x
  · simp_rw [hderiv, smul_neg, Complex.real_smul]
    exact (integrable_ofReal_mul_schwartz_sub _ hφ (∂_{v} G) x).neg
  · simp_rw [Complex.real_smul]
    exact integrable_ofReal_mul_schwartz_sub _ hφ G x

/-- The second iterated derivative of a Schwartz function in two directions is the repeated
directional derivative. -/
private lemma iteratedFDeriv_two_eq_lineDerivOp (G : 𝓢(Vec d, ℂ)) (z a b : Vec d) :
    iteratedFDeriv ℝ 2 G z ![a, b] = (∂_{a} (∂_{b} G)) z := by
  rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  rfl

private lemma transpose_eq_of_posDef {A : Mat d} (hA : A.PosDef) : A.transpose = A := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq

/-- The first coordinate derivatives of the density are smooth functions. -/
private lemma differentiable_fderiv_anisotropicGaussian {A : Mat d} (hA : A.PosDef) (s : ℝ)
    (i : Fin d) :
    Differentiable ℝ (fun y => fderiv ℝ (anisotropicGaussian A s) y (unitVector i)) := by
  have h : (fun y => fderiv ℝ (anisotropicGaussian A s) y (unitVector i)) =
      fun y => -((A⁻¹).mulVec y) i / s * anisotropicGaussian A s y :=
    funext fun y => fderiv_anisotropicGaussian_coordinate A (transpose_eq_of_posDef hA) s y i
  rw [h]
  unfold anisotropicGaussian Matrix.mulVec dotProduct
  fun_prop

/-- The first coordinate derivatives of the density are integrable. -/
private lemma integrable_fderiv_anisotropicGaussian {A : Mat d} (hA : A.PosDef) {s : ℝ}
    (hs : 0 < s) (i : Fin d) :
    Integrable (fun y => fderiv ℝ (anisotropicGaussian A s) y (unitVector i)) := by
  have h : (fun y => fderiv ℝ (anisotropicGaussian A s) y (unitVector i)) =
      fun y => (-1 / s) * ((A⁻¹).mulVec y i * anisotropicGaussian A s y) := by
    funext y
    rw [fderiv_anisotropicGaussian_coordinate A (transpose_eq_of_posDef hA) s y i]
    ring
  rw [h]
  exact (integrable_mulVec_mul_anisotropicGaussian A hA (A⁻¹) i s hs).const_mul _

/-- The second coordinate derivatives of the density are integrable. -/
private lemma integrable_fderiv_fderiv_anisotropicGaussian {A : Mat d} (hA : A.PosDef) {s : ℝ}
    (hs : 0 < s) (i j : Fin d) :
    Integrable (fun y => fderiv ℝ (fun z => fderiv ℝ (anisotropicGaussian A s) z (unitVector i))
      y (unitVector j)) := by
  have h : (fun y => fderiv ℝ (fun z => fderiv ℝ (anisotropicGaussian A s) z (unitVector i))
      y (unitVector j)) =
      fun y => (1 / s ^ 2) * ((A⁻¹).mulVec y i * (A⁻¹).mulVec y j *
        anisotropicGaussian A s y) - ((A⁻¹) i j / s) * anisotropicGaussian A s y := by
    funext y
    rw [fderiv_fderiv_anisotropicGaussian_coordinate A (transpose_eq_of_posDef hA) s y i j]
    ring
  rw [h]
  exact ((integrable_mulVec_mulVec_mul_anisotropicGaussian A hA (A⁻¹) (A⁻¹) i j s hs
    ).const_mul _).sub ((integrable_anisotropicGaussian A hA s hs).const_mul _)

/-- Integrating by parts twice moves a second derivative of the density onto the Schwartz
function. -/
private lemma integral_hessian_anisotropicGaussian_mul {A : Mat d} (hA : A.PosDef) {s : ℝ}
    (hs : 0 < s) (F : 𝓢(Vec d, ℂ)) (x : Vec d) (i j : Fin d) :
    ∫ y, (fderiv ℝ (fun z => fderiv ℝ (anisotropicGaussian A s) z (unitVector i))
        y (unitVector j) : ℂ) * F (x - y) =
      ∫ y, (anisotropicGaussian A s y : ℂ) *
        iteratedFDeriv ℝ 2 F (x - y) ![unitVector i, unitVector j] := by
  calc
    _ = ∫ y, (fderiv ℝ (anisotropicGaussian A s) y (unitVector i) : ℂ) *
        (∂_{unitVector j} F) (x - y) :=
      integral_fderiv_mul_schwartz_sub _ (differentiable_fderiv_anisotropicGaussian hA s i)
        (integrable_fderiv_anisotropicGaussian hA hs i) _
        (integrable_fderiv_fderiv_anisotropicGaussian hA hs i j) F x
    _ = ∫ y, (anisotropicGaussian A s y : ℂ) *
        (∂_{unitVector i} (∂_{unitVector j} F)) (x - y) :=
      integral_fderiv_mul_schwartz_sub _
        ((contDiff_anisotropicGaussian A s).differentiable (by simp))
        (integrable_anisotropicGaussian A hA s hs) _
        (integrable_fderiv_anisotropicGaussian hA hs i) _ x
    _ = _ := by
      congr 1
      funext y
      rw [iteratedFDeriv_two_eq_lineDerivOp]

/-- The time derivative of the density equals one half of the contraction of its Hessian
with the matrix `A`. -/
private lemma anisotropicGaussian_time_eq_spatial {A : Mat d} (hA : A.PosDef) {s : ℝ}
    (hs : 0 < s) (y : Vec d) :
    (-(d : ℝ) / (2 * s) + (∑ j, ∑ k, y j * (A⁻¹) j k * y k) / (2 * s ^ 2)) *
        anisotropicGaussian A s y =
      (1 / 2) * ∑ i, ∑ j, A i j *
        fderiv ℝ (fun z => fderiv ℝ (anisotropicGaussian A s) z (unitVector i))
          y (unitVector j) := by
  have hsym := transpose_eq_of_posDef hA
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hAB := Matrix.mul_nonsing_inv A hdet
  have hB : (A⁻¹).transpose = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym]
  have hrow (i : Fin d) : ∑ j, A i j * (A⁻¹).mulVec y j = y i := by
    change (A.mulVec ((A⁻¹).mulVec y)) i = _
    rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  have htr (i : Fin d) : ∑ j, A i j * (A⁻¹) i j = 1 := by
    have h := congrFun (congrFun hAB i) i
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simpa only [show ∀ k, (A⁻¹) k i = (A⁻¹) i k from
      fun k => congrFun (congrFun hB i) k] using h
  have hq : (∑ j, ∑ k, y j * (A⁻¹) j k * y k) = ∑ i, (A⁻¹).mulVec y i * y i := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [fderiv_fderiv_anisotropicGaussian_coordinate A hsym s y]
  have hinner (i : Fin d) :
      ∑ j, A i j * (((A⁻¹).mulVec y i * (A⁻¹).mulVec y j / s ^ 2 - (A⁻¹) i j / s) *
        anisotropicGaussian A s y) =
      ((A⁻¹).mulVec y i * y i / s ^ 2 - 1 / s) * anisotropicGaussian A s y := by
    calc
      _ = ((A⁻¹).mulVec y i * (∑ j, A i j * (A⁻¹).mulVec y j) / s ^ 2 -
          (∑ j, A i j * (A⁻¹) i j) / s) * anisotropicGaussian A s y := by
        rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
          Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [hrow, htr]
  rw [Finset.sum_congr rfl (fun i _ => hinner i), ← Finset.sum_mul, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- On the window `v/2 ≤ t ≤ 2v`, the time derivative of the density is dominated by a fixed
integrable function: a constant times the density at time `2v`, plus a constant times the
quadratic form times that density. -/
private lemma exists_time_envelope {A : Mat d} (hA : A.PosDef) {v : ℝ} (hv : 0 < v) :
    ∃ B : Vec d → ℝ, Integrable B ∧ ∀ t, v / 2 ≤ t → t ≤ 2 * v → ∀ y : Vec d,
      |(-(d : ℝ) / (2 * t) + (∑ j, ∑ k, y j * (A⁻¹) j k * y k) / (2 * t ^ 2)) *
        anisotropicGaussian A t y| ≤ B y := by
  let P : ℝ → ℝ := fun t => (2 * Real.pi * t) ^ (-(d : ℝ) / 2) / Real.sqrt A.det
  let C0 := P (v / 2) / P (2 * v)
  have hdet : 0 < Real.sqrt A.det := Real.sqrt_pos.mpr hA.det_pos
  have hP (t : ℝ) (ht : 0 < t) : 0 < P t := by
    dsimp only [P]
    positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  let q : Vec d → ℝ := fun y => ∑ j, ∑ k, y j * (A⁻¹) j k * y k
  have hq (y : Vec d) : 0 ≤ q y := by
    have h := hA.inv.posSemidef.dotProduct_mulVec_nonneg y
    simp only [star_trivial] at h
    convert h using 1
    simp only [q, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hqg : Integrable (fun y => q y * anisotropicGaussian A (2 * v) y) := by
    have h := integrable_finset_sum Finset.univ (fun j _ =>
      integrable_mulVec_mulVec_mul_anisotropicGaussian A hA 1 (A⁻¹) j j (2 * v) (by positivity))
    convert h using 1
    funext y
    simp_rw [Matrix.one_mulVec]
    simp only [q, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  refine ⟨fun y => C0 * ((d : ℝ) / v * anisotropicGaussian A (2 * v) y +
    2 / v ^ 2 * (q y * anisotropicGaussian A (2 * v) y)), ?_, ?_⟩
  · exact (((integrable_anisotropicGaussian A hA (2 * v) (by positivity)).const_mul _).add
      (hqg.const_mul _)).const_mul _
  intro t ht1 ht2 y
  have ht : 0 < t := by linarith
  change |(-(d : ℝ) / (2 * t) + q y / (2 * t ^ 2)) * anisotropicGaussian A t y| ≤ _
  have hg0 : 0 ≤ anisotropicGaussian A t y := by
    unfold anisotropicGaussian
    positivity
  have hg : anisotropicGaussian A t y ≤ C0 * anisotropicGaussian A (2 * v) y := by
    have e1 : anisotropicGaussian A t y = P t * Real.exp (-q y / (2 * t)) := rfl
    have e2 : C0 * anisotropicGaussian A (2 * v) y =
        P (v / 2) * Real.exp (-q y / (2 * (2 * v))) := by
      have e3 : anisotropicGaussian A (2 * v) y =
          P (2 * v) * Real.exp (-q y / (2 * (2 * v))) := rfl
      rw [e3]
      dsimp only [C0]
      rw [div_mul_eq_mul_div, mul_left_comm,
        mul_div_cancel_left₀ _ (hP (2 * v) (by positivity)).ne']
    rw [e1, e2]
    apply mul_le_mul _ _ (Real.exp_pos _).le (hP _ (by positivity)).le
    · dsimp only [P]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
        (by linarith)
    · apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (hq y) (by positivity) (by linarith)
  have h1 : |(-(d : ℝ) / (2 * t) + q y / (2 * t ^ 2))| ≤ (d : ℝ) / v + 2 / v ^ 2 * q y := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_neg, Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < 2 * t)]
      exact div_le_div_of_nonneg_left hd0 hv (by linarith)
    · rw [abs_of_nonneg (div_nonneg (hq y) (by positivity)), div_le_iff₀ (by positivity)]
      have h4 : v ^ 2 ≤ 4 * t ^ 2 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 (hq y)
      rw [show 2 / v ^ 2 * q y * (2 * t ^ 2) = q y * (4 * t ^ 2) / v ^ 2 by ring,
        le_div_iff₀ (by positivity)]
      linarith
  rw [abs_mul, abs_of_nonneg hg0]
  calc
    _ ≤ ((d : ℝ) / v + 2 / v ^ 2 * q y) * (C0 * anisotropicGaussian A (2 * v) y) :=
      mul_le_mul h1 hg hg0
        (add_nonneg (div_nonneg hd0 hv.le) (mul_nonneg (by positivity) (hq y)))
    _ = _ := by ring

/-- Differentiation under the integral sign: the derivative of the Gaussian average is the
average against the time derivative of the density. -/
private lemma hasDerivAt_integral_time {A : Mat d} (hA : A.PosDef) (F : 𝓢(Vec d, ℂ))
    (x : Vec d) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun s => ∫ y, (anisotropicGaussian A s y : ℂ) * F (x - y))
      (∫ y, (((-(d : ℝ) / (2 * v) + (∑ j, ∑ k, y j * (A⁻¹) j k * y k) / (2 * v ^ 2)) *
        anisotropicGaussian A v y : ℝ) : ℂ) * F (x - y)) v := by
  obtain ⟨B, hB, hbound⟩ := exists_time_envelope hA hv
  have hball (t : ℝ) (ht : t ∈ Metric.ball v (v / 2)) : v / 2 ≤ t ∧ t ≤ 2 * v ∧ 0 < t := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith, by linarith, by linarith⟩
  have hcont (φ : Vec d → ℝ) (hφ : Continuous φ) :
      Continuous (fun y => (φ y : ℂ) * F (x - y)) :=
    (Complex.continuous_ofReal.comp hφ).mul
      (F.continuous.comp (continuous_const.sub continuous_id))
  have hgc (t : ℝ) : Continuous (anisotropicGaussian A t) :=
    (contDiff_anisotropicGaussian A t).continuous
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (Vec d)))
    (x₀ := v) (F := fun t y => (anisotropicGaussian A t y : ℂ) * F (x - y))
    (F' := fun t y => (((-(d : ℝ) / (2 * t) + (∑ j, ∑ k, y j * (A⁻¹) j k * y k) /
      (2 * t ^ 2)) * anisotropicGaussian A t y : ℝ) : ℂ) * F (x - y))
    (bound := fun y => B y * SchwartzMap.seminorm ℝ 0 0 F)
    (Metric.ball_mem_nhds v (half_pos hv))
    (Filter.Eventually.of_forall fun t => (hcont _ (hgc t)).aestronglyMeasurable)
    (integrable_ofReal_mul_schwartz_sub _ (integrable_anisotropicGaussian A hA v hv) F x)
    (hcont _ (by unfold anisotropicGaussian; fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y t ht => by
      obtain ⟨ht1, ht2, _⟩ := hball t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hbound t ht1 ht2 y) (SchwartzMap.norm_le_seminorm ℝ F (x - y))
        (norm_nonneg _) ((abs_nonneg _).trans (hbound t ht1 ht2 y)))
    (hB.mul_const _)
    (Filter.Eventually.of_forall fun y t ht =>
      ((hasDerivAt_anisotropicGaussian_time A y t (hball t ht).2.2).ofReal_comp).mul_const
        (F (x - y)))
  exact key.2

/-- Integrals of finite double sums of multiples of integrable functions split term by term. -/
private lemma integral_double_sum {f : Fin d → Fin d → Vec d → ℂ}
    (hf : ∀ i j, Integrable (f i j)) (c : Fin d → Fin d → ℂ) :
    ∫ y, ∑ i, ∑ j, c i j * f i j y = ∑ i, ∑ j, c i j * ∫ y, f i j y := by
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _
    (fun j _ => (hf i j).const_mul (c i j)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => (hf i j).const_mul (c i j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_const_mul _ _

/-- The Gaussian average of a Schwartz function is differentiable in time, with derivative the
average of `(1/2) ∑ A i j ∂_i ∂_j F` against the same density. -/
theorem hasDerivAt_integral_anisotropicGaussian_mul {d : ℕ} {A : Mat d} (hA : A.PosDef)
    (F : 𝓢(Vec d, ℂ)) (x : Vec d) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun s => ∫ y, (anisotropicGaussian A s y : ℂ) * F (x - y))
      (∫ y, (anisotropicGaussian A v y : ℂ) *
        ((1 / 2 : ℂ) * ∑ i, ∑ j, (A i j : ℂ) *
          iteratedFDeriv ℝ 2 F (x - y) ![unitVector i, unitVector j])) v := by
  refine (hasDerivAt_integral_time hA F x hv).congr_deriv ?_
  symm
  calc
    (∫ y, (anisotropicGaussian A v y : ℂ) * ((1 / 2 : ℂ) * ∑ i, ∑ j, (A i j : ℂ) *
        iteratedFDeriv ℝ 2 F (x - y) ![unitVector i, unitVector j]))
      = ∫ y, ∑ i, ∑ j, ((1 / 2 : ℂ) * (A i j : ℂ)) * ((anisotropicGaussian A v y : ℂ) *
          iteratedFDeriv ℝ 2 F (x - y) ![unitVector i, unitVector j]) := by
        congr 1
        funext y
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i, ∑ j, ((1 / 2 : ℂ) * (A i j : ℂ)) * ∫ y, (anisotropicGaussian A v y : ℂ) *
          iteratedFDeriv ℝ 2 F (x - y) ![unitVector i, unitVector j] :=
        integral_double_sum (fun i j => by
          simp_rw [iteratedFDeriv_two_eq_lineDerivOp]
          exact integrable_ofReal_mul_schwartz_sub _ (integrable_anisotropicGaussian A hA v hv)
            _ x) _
    _ = ∑ i, ∑ j, ((1 / 2 : ℂ) * (A i j : ℂ)) * ∫ y,
          (fderiv ℝ (fun z => fderiv ℝ (anisotropicGaussian A v) z (unitVector i))
            y (unitVector j) : ℂ) * F (x - y) := by
        simp only [integral_hessian_anisotropicGaussian_mul hA hv F x]
    _ = ∫ y, ∑ i, ∑ j, ((1 / 2 : ℂ) * (A i j : ℂ)) *
          ((fderiv ℝ (fun z => fderiv ℝ (anisotropicGaussian A v) z (unitVector i))
            y (unitVector j) : ℂ) * F (x - y)) :=
        (integral_double_sum (fun i j => integrable_ofReal_mul_schwartz_sub _
          (integrable_fderiv_fderiv_anisotropicGaussian hA hv i j) F x) _).symm
    _ = _ := by
        congr 1
        funext y
        rw [anisotropicGaussian_time_eq_spatial hA hv y]
        push_cast
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring

end EinsteinFull
