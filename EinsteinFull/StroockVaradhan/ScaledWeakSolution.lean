import EinsteinFull.StroockVaradhan.HeatSemigroup
import EinsteinFull.StroockVaradhan.TranslationAverage
import PDEFoundation.Analysis.LocalDivergenceIBP
import PDEFoundation.Sobolev.H1.Smooth
import PDEFoundation.Geometry.ConvexDomain
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Rescaled derivatives of smooth functions as weak solutions

For a smooth `w`, `R > 0` and a coordinate `k`, the function `u(y) = ∂ₖ w(R y)` solves
`-Δ u = div F` weakly on the Euclidean unit ball with `F = -R (Δ w)(R ·) eₖ`, because third
derivatives of `w` are symmetric.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem D2_symm {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin d) (x : Vec d) :
    D2 f i j x = D2 f j i x := by
  rw [D2_eq_fderiv_fderiv hf, D2_eq_fderiv_fderiv hf]
  exact ((hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)) _ _

theorem contDiff_D1 {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (D1 f j) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

theorem contDiff_D2 {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (D2 f i j) :=
  contDiff_D1 (contDiff_D1 hf j) i

/-- Third derivatives commute: `∂ᵢ∂ᵢ∂ₖ w = ∂ₖ∂ᵢ∂ᵢ w`. -/
theorem D1_D2_symm {w : Vec d → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (i k : Fin d) (z : Vec d) :
    D1 (D2 w i k) i z = D1 (D2 w i i) k z := by
  have h2 : ContDiff ℝ 2 w := contDiff_two_of_top hw
  have hfun : D2 w i k = D2 w k i := funext fun y => D2_symm h2 i k y
  rw [hfun]
  change D2 (D1 w i) i k z = D2 (D1 w i) k i z
  exact D2_symm (contDiff_two_of_top (contDiff_D1 hw i)) i k z

/-- The coordinate derivative of a rescaled function. -/
theorem D1_comp_smul {f : Vec d → ℝ} (hf : Differentiable ℝ f) (R : ℝ) (i : Fin d) (y : Vec d) :
    D1 (fun y => f (R • y)) i y = R * D1 f i (R • y) := by
  have h1 : HasFDerivAt (fun y : Vec d => R • y) (R • ContinuousLinearMap.id ℝ (Vec d)) y :=
    (hasFDerivAt_id y).const_smul R
  have h2 := (hf (R • y)).hasFDerivAt.comp y h1
  show fderiv ℝ (fun y => f (R • y)) y (unitVector i) = _
  rw [show (fun y => f (R • y)) = f ∘ (fun y : Vec d => R • y) from rfl, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  rfl

/-- The rescaled coordinate derivative `y ↦ ∂ₖ w(R y)`. -/
noncomputable def scaledD1 (w : Vec d → ℝ) (R : ℝ) (k : Fin d) (y : Vec d) : ℝ :=
  D1 w k (R • y)

/-- The rescaled forcing `-R (Δ w)(R ·) eₖ`. -/
noncomputable def scaledForcing (w : Vec d → ℝ) (R : ℝ) (k : Fin d) (y : Vec d) : Vec d :=
  fun i => if i = k then -(R * lap w (R • y)) else 0

theorem contDiff_lap {w : Vec d → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (lap w) := by
  unfold lap
  exact ContDiff.sum fun i _ => contDiff_D2 hw i i

theorem contDiff_scaledD1 {w : Vec d → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (R : ℝ) (k : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (scaledD1 w R k) :=
  (contDiff_D1 hw k).comp (contDiff_const_smul R)

theorem D1_const_mul {f : Vec d → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (i : Fin d) (x : Vec d) :
    D1 (fun y => c * f y) i x = c * D1 f i x := by
  show fderiv ℝ (fun y => c * f y) x (unitVector i) = c * fderiv ℝ f x (unitVector i)
  rw [fderiv_const_mul (hf x) c]
  rfl

theorem D1_scaledD1 {w : Vec d → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (R : ℝ) (i k : Fin d)
    (y : Vec d) : D1 (scaledD1 w R k) i y = R * D2 w i k (R • y) :=
  D1_comp_smul ((contDiff_D1 hw k).differentiable (by simp)) R i y

theorem div_grad_scaledD1 {w : Vec d → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (R : ℝ) (k : Fin d)
    (x : Vec d) :
    ∑ i, D1 (D1 (scaledD1 w R k) i) i x = R * (R * D1 (lap w) k (R • x)) := by
  have h1 (i : Fin d) : D1 (D1 (scaledD1 w R k) i) i x = R * (R * D1 (D2 w i k) i (R • x)) := by
    have hfun : D1 (scaledD1 w R k) i = fun y => R * D2 w i k (R • y) :=
      funext fun y => D1_scaledD1 hw R i k y
    rw [hfun]
    have hd : Differentiable ℝ fun y : Vec d => D2 w i k (R • y) :=
      ((contDiff_D2 hw i k).differentiable (by simp)).comp (differentiable_id.const_smul R)
    rw [D1_const_mul hd R i x,
      D1_comp_smul ((contDiff_D2 hw i k).differentiable (by simp)) R i x]
  calc ∑ i, D1 (D1 (scaledD1 w R k) i) i x = ∑ i, R * (R * D1 (D2 w i i) k (R • x)) :=
        Finset.sum_congr rfl fun i _ => by rw [h1 i, D1_D2_symm hw i k (R • x)]
    _ = R * (R * ∑ i, D1 (D2 w i i) k (R • x)) := by rw [Finset.mul_sum, Finset.mul_sum]
    _ = R * (R * D1 (lap w) k (R • x)) := by
        congr 2
        show ∑ i, fderiv ℝ (D2 w i i) (R • x) (unitVector k) =
          fderiv ℝ (fun y => ∑ i, D2 w i i y) (R • x) (unitVector k)
        rw [fderiv_fun_sum (fun i _ => ((contDiff_D2 hw i i).differentiable (by simp)) (R • x))]
        simp

theorem div_scaledForcing {w : Vec d → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (R : ℝ) (k : Fin d)
    (x : Vec d) :
    ∑ i, D1 (fun y => scaledForcing w R k y i) i x = -(R * (R * D1 (lap w) k (R • x))) := by
  rw [Finset.sum_eq_single k]
  · have hfun : (fun y => scaledForcing w R k y k) = fun y => (-R) * lap w (R • y) := by
      funext y
      simp [scaledForcing]
    rw [hfun]
    have hd : Differentiable ℝ fun y : Vec d => lap w (R • y) :=
      ((contDiff_lap hw).differentiable (by simp)).comp (differentiable_id.const_smul R)
    rw [D1_const_mul hd (-R) k x, D1_comp_smul ((contDiff_lap hw).differentiable (by simp)) R k x]
    ring
  · intro i _ hik
    have hfun : (fun y => scaledForcing w R k y i) = fun _ => 0 := by
      funext y
      simp [scaledForcing, hik]
    rw [hfun]
    show fderiv ℝ (fun _ : Vec d => (0 : ℝ)) x (unitVector i) = 0
    simp
  · intro hk
    exact absurd (Finset.mem_univ k) hk

theorem contDiff_scaledForcing {w : Vec d → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (R : ℝ) (k i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) fun y => scaledForcing w R k y i := by
  by_cases hik : i = k
  · subst hik
    simp only [scaledForcing, ite_true]
    have h := ((contDiff_lap hw).comp (contDiff_const_smul R)).const_smul (-R)
    convert h using 1
    funext y
    simp [smul_eq_mul]
  · simp only [scaledForcing, hik, ite_false]
    exact contDiff_const

/-- `y ↦ ∂ₖ w(R y)` is a weak solution of `-Δ u = div F` on the unit ball. -/
theorem isWeakSolution_scaledD1 {w : Vec d → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (R : ℝ)
    (k : Fin d) :
    PDE.IsWeakDivergenceFormSolutionOn (fun _ => (1 : Mat d)) (PDE.euclideanBall (0 : Vec d) 1)
      (PDE.H1Function.ofContDiffOnIsOpenBoundedConvexDomain
        (PDE.isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos)
        ((contDiff_scaledD1 hw R k).of_le (by exact_mod_cast le_top)))
      0 (scaledForcing w R k) := by
  intro φ
  have hU : IsOpen (PDE.euclideanBall (0 : Vec d) 1) := PDE.isOpen_euclideanBall 0 1
  simp only [PDE.H1Function.ofContDiffOnIsOpenBoundedConvexDomain_grad]
  have hmat (v : Vec d) : PDE.matVecMul (1 : Mat d) v = v := by
    change (1 : Mat d).mulVec v = v
    exact Matrix.one_mulVec v
  have hJ : ∀ i, ContDiffOn ℝ 1 (fun x => PDE.classicalGradient (scaledD1 w R k) x i)
      (PDE.euclideanBall (0 : Vec d) 1) := fun i =>
    ((contDiff_D1 (contDiff_scaledD1 hw R k) i).of_le (by exact_mod_cast le_top)).contDiffOn
  have hF : ∀ i, ContDiffOn ℝ 1 (fun x => scaledForcing w R k x i)
      (PDE.euclideanBall (0 : Vec d) 1) := fun i =>
    ((contDiff_scaledForcing hw R k i).of_le (by exact_mod_cast le_top)).contDiffOn
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [hmat]
    change IntegrableOn (fun x => ∑ i, PDE.classicalGradient (scaledD1 w R k) x i *
      φ.partialDeriv i x) _
    exact integrable_finsetSum _ fun i _ =>
      φ.integrableOn_mul_partialDeriv_of_continuousOn hU (hJ i).continuousOn i
  · simp
  · change IntegrableOn (fun x => ∑ i, scaledForcing w R k x i * φ.partialDeriv i x) _
    exact integrable_finsetSum _ fun i _ =>
      φ.integrableOn_mul_partialDeriv_of_continuousOn hU (hF i).continuousOn i
  · simp only [hmat]
    rw [PDE.integral_vecDot_weakTestFunction_grad_eq_neg_integral_divergence_mul hU _ hJ φ,
      PDE.integral_vecDot_weakTestFunction_grad_eq_neg_integral_divergence_mul hU _ hF φ]
    simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub, neg_neg]
    rw [← integral_neg]
    refine setIntegral_congr_fun hU.measurableSet fun x _ => ?_
    have h1 : ∑ i, PDE.classicalGradient (fun y => PDE.classicalGradient (scaledD1 w R k) y i) x i =
        R * (R * D1 (lap w) k (R • x)) := div_grad_scaledD1 hw R k x
    have h2 : ∑ i, PDE.classicalGradient (fun y => scaledForcing w R k y i) x i =
        -(R * (R * D1 (lap w) k (R • x))) := div_scaledForcing hw R k x
    rw [h1, h2]
    ring

end EinsteinFull.StroockVaradhan
