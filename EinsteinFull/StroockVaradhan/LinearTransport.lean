import EinsteinFull.StroockVaradhan.MarginalUniqueness
import EinsteinFull.StroockVaradhan.HeatSemigroup

/-!
# Linear changes of variables in the martingale problem

For an invertible matrix `T` with inverse `S`, the image of a solution of the martingale problem
for `(A, b)` under `γ ↦ T γ` solves the martingale problem for `A' = T A(S ·) Tᵀ`,
`b' = T b(S ·)`, with the image initial law: `L_{A,b} (f ∘ T) = (L_{A',b'} f) ∘ T`.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The linear map of a matrix as a continuous linear map. -/
noncomputable def matCLM (T : Mat d) : Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin T)

theorem matCLM_apply (T : Mat d) (y : Vec d) : matCLM T y = T.mulVec y := rfl

theorem mulVec_unitVector (T : Mat d) (j : Fin d) (l : Fin d) :
    T.mulVec (unitVector j) l = T l j := by
  simp [unitVector, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- First derivatives of `f ∘ T`. -/
theorem D1_comp_mulVec {f : Vec d → ℝ} (hf : Differentiable ℝ f) (T : Mat d) (j : Fin d)
    (y : Vec d) :
    D1 (fun z => f (T.mulVec z)) j y = ∑ l, T l j * D1 f l (T.mulVec y) := by
  have h : HasFDerivAt (fun z => f (T.mulVec z)) ((fderiv ℝ f (T.mulVec y)).comp (matCLM T)) y :=
    (hf (T.mulVec y)).hasFDerivAt.comp y (matCLM T).hasFDerivAt
  show fderiv ℝ (fun z => f (T.mulVec z)) y (unitVector j) = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, matCLM_apply, fderiv_apply_eq_sum]
  simp only [mulVec_unitVector]

/-- Second derivatives of `f ∘ T`. -/
theorem D2_comp_mulVec {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) (T : Mat d) (i j : Fin d)
    (y : Vec d) :
    D2 (fun z => f (T.mulVec z)) i j y =
      ∑ l, ∑ m, T l j * (T m i * D2 f m l (T.mulVec y)) := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hD1 : ∀ l, Differentiable ℝ (D1 f l) := fun l =>
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have hfun : D1 (fun z => f (T.mulVec z)) j = fun z => ∑ l, T l j * D1 f l (T.mulVec z) :=
    funext fun z => D1_comp_mulVec hd T j z
  change D1 (D1 (fun z => f (T.mulVec z)) j) i y = _
  rw [hfun]
  have hdl : ∀ l, DifferentiableAt ℝ (fun z => D1 f l (T.mulVec z)) y := fun l =>
    ((hD1 l) (T.mulVec y)).comp y (matCLM T).differentiableAt
  show fderiv ℝ (fun z => ∑ l, T l j * D1 f l (T.mulVec z)) y (unitVector i) = _
  rw [fderiv_fun_sum (fun l _ => (hdl l).const_mul (T l j))]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fderiv_const_mul (hdl l)]
  have h2 := D1_comp_mulVec (hD1 l) T i y
  change T l j * fderiv ℝ (fun z => D1 f l (T.mulVec z)) y (unitVector i) = _
  rw [show fderiv ℝ (fun z => D1 f l (T.mulVec z)) y (unitVector i) =
    D1 (fun z => D1 f l (T.mulVec z)) i y from rfl, h2, Finset.mul_sum]
  rfl

theorem sum_reverse4 (F : Fin d → Fin d → Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, ∑ l, ∑ m, F i j l m = ∑ m, ∑ l, ∑ j, ∑ i, F i j l m := by
  calc ∑ i, ∑ j, ∑ l, ∑ m, F i j l m = ∑ i, ∑ j, ∑ m, ∑ l, F i j l m :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ m, ∑ j, ∑ l, F i j l m := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ m, ∑ i, ∑ j, ∑ l, F i j l m := Finset.sum_comm
    _ = ∑ m, ∑ i, ∑ l, ∑ j, F i j l m :=
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ m, ∑ l, ∑ i, ∑ j, F i j l m := Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ m, ∑ l, ∑ j, ∑ i, F i j l m :=
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm

/-- The generator under a linear change of variables. -/
theorem svGenerator_comp_mulVec (A : Vec d → Mat d) (b : Vec d → Vec d) {T S : Mat d}
    (hST : S * T = 1) {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) (y : Vec d) :
    External.Draft.svGenerator A b (fun z => f (T.mulVec z)) y =
      External.Draft.svGenerator (fun z => T * A (S.mulVec z) * T.transpose)
        (fun z => T.mulVec (b (S.mulVec z))) f (T.mulVec y) := by
  have hSy : S.mulVec (T.mulVec y) = y := by rw [Matrix.mulVec_mulVec, hST, Matrix.one_mulVec]
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  change (1 / 2 : ℝ) * ∑ i, ∑ j, A y i j * D2 (fun z => f (T.mulVec z)) i j y +
      ∑ i, b y i * D1 (fun z => f (T.mulVec z)) i y =
    (1 / 2 : ℝ) * ∑ i, ∑ j, (T * A (S.mulVec (T.mulVec y)) * T.transpose) i j *
      D2 f i j (T.mulVec y) + ∑ i, T.mulVec (b (S.mulVec (T.mulVec y))) i * D1 f i (T.mulVec y)
  rw [hSy]
  simp_rw [D2_comp_mulVec hf T, D1_comp_mulVec hd T]
  congr 1
  · congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [sum_reverse4 (fun i j l m => A y i j * (T l j * (T m i * D2 f m l (T.mulVec y))))]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The path transformed by a matrix. -/
def linPath (T : Mat d) (γ : Path d) : Path d :=
  ⟨fun t => T.mulVec (γ t), (matCLM T).continuous.comp γ.continuous⟩

@[simp] theorem linPath_apply (T : Mat d) (γ : Path d) (t : ℝ≥0) :
    linPath T γ t = T.mulVec (γ t) := rfl

theorem measurable_linPath (T : Mat d) : Measurable (linPath T) :=
  (ContinuousMap.continuous_postcomp
    (⟨fun x => T.mulVec x, (matCLM T).continuous⟩ : C(Vec d, Vec d))).measurable

theorem measurableSet_linPath_preimage (T : Mat d) (S : ℝ≥0) {B : Set (Path d)}
    (hB : MeasurableSet[pathFiltration d S] B) :
    MeasurableSet[pathFiltration d S] (linPath T ⁻¹' B) := by
  have hle : MeasurableSpace.comap (linPath T) (pathFiltration d S) ≤ pathFiltration d S := by
    change MeasurableSpace.comap _ (⨆ j ≤ S, MeasurableSpace.comap (pathPosition j) _) ≤
      ⨆ j ≤ S, MeasurableSpace.comap (pathPosition j) _
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup₂_le fun j hj => le_iSup₂_of_le j hj ?_
    have e : pathPosition j ∘ linPath (d := d) T = (fun x => T.mulVec x) ∘ pathPosition j := rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (matCLM T).continuous.measurable.comap_le
  exact hle _ ⟨B, hB, rfl⟩

/-- The homeomorphism of an invertible matrix. -/
noncomputable def matHomeomorph {T S : Mat d} (hST : S * T = 1) (hTS : T * S = 1) :
    Vec d ≃ₜ Vec d where
  toFun := fun x => T.mulVec x
  invFun := fun x => S.mulVec x
  left_inv := fun x => by simp [Matrix.mulVec_mulVec, hST]
  right_inv := fun x => by simp [Matrix.mulVec_mulVec, hTS]
  continuous_toFun := (matCLM T).continuous
  continuous_invFun := (matCLM S).continuous

/-- A linear change of variables preserves the martingale problem. -/
theorem solvesMPLaw_map_linPath {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}
    (h : BddCoef A b M) {T S : Mat d} (hST : S * T = 1) (hTS : T * S = 1)
    {μ : Measure (Vec d)} {P : Measure (Path d)}
    (hP : SolvesMPLaw (External.Draft.svGenerator A b) μ P) :
    SolvesMPLaw (External.Draft.svGenerator (fun z => T * A (S.mulVec z) * T.transpose)
        (fun z => T.mulVec (b (S.mulVec z)))) (μ.map fun x => T.mulVec x)
      (P.map (linPath T)) := by
  have := hP.1
  refine ⟨⟨by rw [Measure.map_apply (measurable_linPath T) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩, ?_, fun f hf hc s t hst B hB => ?_⟩
  · rw [← hP.2.1, Measure.map_map (measurable_pathPosition 0) (measurable_linPath T),
      Measure.map_map (show Measurable fun x : Vec d => T.mulVec x from
        (matCLM T).continuous.measurable) (measurable_pathPosition 0)]
    rfl
  · set g : Vec d → ℝ := fun z => f (T.mulVec z) with hg
    have hgs : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp (matCLM T).contDiff
    have hgc : HasCompactSupport g := hc.comp_homeomorph (matHomeomorph hST hTS)
    set L := External.Draft.svGenerator A b
    set L' := External.Draft.svGenerator (fun z => T * A (S.mulVec z) * T.transpose)
      (fun z => T.mulVec (b (S.mulVec z)))
    have hf2 : ContDiff ℝ 2 f := contDiff_two_of_top hf
    have hcomp (r : ℝ≥0) (γ : Path d) :
        compensatedTest L' f r (linPath T γ) = compensatedTest L g r γ := by
      unfold compensatedTest
      simp only [linPath_apply]
      congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      exact (svGenerator_comp_mulVec A b hST hf2 (γ u.toNNReal)).symm
    have hL'm : Measurable (L' f) := by
      have hA' : ∀ i j, Measurable fun z => (T * A (S.mulVec z) * T.transpose) i j := by
        intro i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.measurable_sum _ fun l _ => (Finset.measurable_sum _ fun m _ =>
          measurable_const.mul ((h.Am m l).comp (matCLM S).continuous.measurable)).mul
            measurable_const
      have hb' : ∀ i, Measurable fun z => T.mulVec (b (S.mulVec z)) i := by
        intro i
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun l _ =>
          measurable_const.mul ((h.bm l).comp (matCLM S).continuous.measurable)
      unfold L' External.Draft.svGenerator
      refine Measurable.add ?_ ?_
      · refine measurable_const.mul ?_
        refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
        exact (hA' i j).mul (measurable_fderiv_apply_const ℝ
          (fun y => fderiv ℝ f y (unitVector j)) (unitVector i))
      · exact Finset.measurable_sum _ fun i _ =>
          (hb' i).mul (measurable_fderiv_apply_const ℝ f (unitVector i))
    have hadapt := stronglyAdapted_compensatedTest_of_measurable L' f hf.continuous hL'm
    have hmeas (r : ℝ≥0) : Measurable (compensatedTest L' f r) :=
      ((hadapt r).mono ((pathFiltration d).le r)).measurable
    have hBm : MeasurableSet B := (pathFiltration d).le s _ hB
    rw [setIntegral_map (f := fun γ => compensatedTest L' f t γ - compensatedTest L' f s γ) hBm
      ((hmeas t).sub (hmeas s)).aestronglyMeasurable (measurable_linPath T).aemeasurable]
    simp_rw [hcomp]
    exact hP.2.2 g hgs hgc s t hst _ (measurableSet_linPath_preimage T s hB)

end EinsteinFull.StroockVaradhan
