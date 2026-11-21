import EinsteinFull.StroockVaradhan.HeatSemigroup

/-!
# Increments of Brownian motion

For a Brownian law `W` with identity covariance, the finite-dimensional characteristic functions
extend to arbitrary finite index types. Consequently `γ r` has the law of `√r Z` for a standard
Gaussian vector `Z`, and for `s ≤ u` and finitely many times in `[0, s]` the positions at those
times together with `γ s` are independent of the increment `γ u - γ s`, whose law is that of
`γ (u - s)`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem dot_comm_vec (x y : Vec d) : dot x y = dot y x := by
  simp only [dot, mul_comm]

theorem dot_sub_left_vec (x y z : Vec d) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dot_sub_right_vec (x y z : Vec d) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- A continuous linear functional on `Vec d` is a dot product. -/
theorem strongDual_vec_apply (L : StrongDual ℝ (Vec d)) (w : Vec d) :
    L w = dot (fun j => L (Pi.single j 1)) w := by
  conv_lhs => rw [eq_sum_smul_unitVector w]
  simp only [map_sum, map_smul, smul_eq_mul, dot, unitVector]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- A continuous linear functional on finitely many copies of `Vec d` is a sum of dot
products. -/
theorem strongDual_pi_vec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : StrongDual ℝ (ι → Vec d)) (y : ι → Vec d) :
    L y = ∑ a, dot (fun j => L (Pi.single a (Pi.single j 1))) (y a) := by
  have hy : y = ∑ a, (Pi.single a (y a) : ι → Vec d) := (Finset.univ_sum_single y).symm
  conv_lhs => rw [hy]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := strongDual_vec_apply (L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => Vec d) a))
    (y a)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply] using h

/-- The finite-dimensional characteristic functions of a Brownian law, for any finite index
type. -/
theorem integral_exp_brownian_fintype {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) {ι : Type*} [Fintype ι] (T : ι → ℝ≥0) (c : ι → Vec d) :
    (∫ γ, Complex.exp (Complex.I * ((∑ a, dot (c a) (γ (T a))) : ℂ)) ∂W) =
      Complex.exp (((-(1 / 2 : ℝ)) * ∑ a, ∑ b, (min (T a) (T b) : ℝ) * dot (c a) (c b)) : ℂ) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have h := hW.2.2.2.2 (Fintype.card ι) (fun k => T (e k)) (fun k => c (e k))
  simp only [Matrix.one_mulVec] at h
  simp_rw [← Equiv.sum_comp e]
  exact h

/-- The one-dimensional characteristic function of a Brownian law. -/
theorem integral_exp_brownian_one {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    (r : ℝ≥0) (η : Vec d) :
    (∫ γ, Complex.exp ((dot η (γ r) : ℂ) * Complex.I) ∂W) =
      Complex.exp ((-(1 / 2) * ((r : ℝ) * dot η η) : ℝ) : ℂ) := by
  have h := integral_exp_brownian_fintype hW (ι := Unit) (fun _ => r) (fun _ => η)
  simp only [Finset.univ_unique, Finset.sum_singleton, min_self] at h
  have e1 : ∀ γ : Path d, Complex.exp ((dot η (γ r) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((dot η (γ r) : ℝ) : ℂ)) := fun γ => by rw [mul_comm]
  simp_rw [e1]
  rw [h]
  congr 1
  push_cast
  ring

/-- The characteristic function of the scaled standard Gaussian law. -/
theorem charFunDual_scaled_stdGauss (r : ℝ≥0) (L : StrongDual ℝ (Vec d)) :
    charFunDual ((stdGauss d).map fun z => Real.sqrt r • z) L =
      Complex.exp ((-(1 / 2) * ((r : ℝ) * dot (fun j => L (Pi.single j 1))
        (fun j => L (Pi.single j 1))) : ℝ) : ℂ) := by
  set η : Vec d := fun j => L (Pi.single j 1) with hη
  have hm : Measurable fun z : Vec d => Real.sqrt r • z := measurable_const_smul _
  have hc : Continuous fun v : Vec d => Complex.exp ((L v : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul
      continuous_const)
  rw [charFunDual_apply, integral_map hm.aemeasurable hc.aestronglyMeasurable]
  have hprod (z : Vec d) : Complex.exp ((L (Real.sqrt r • z) : ℂ) * Complex.I) =
      ∏ j, Complex.exp (((Real.sqrt r * η j : ℝ) : ℂ) * (z j : ℂ) * Complex.I) := by
    rw [← Complex.exp_sum, strongDual_vec_apply L, ← hη]
    congr 1
    simp only [dot, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hprod]
  unfold stdGauss
  rw [integral_fintype_prod_eq_prod (fun j (x : ℝ) =>
    Complex.exp (((Real.sqrt r * η j : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
  have hg (j : Fin d) : (∫ x, Complex.exp (((Real.sqrt r * η j : ℝ) : ℂ) * (x : ℂ) * Complex.I)
      ∂gaussianReal 0 1) = Complex.exp ((-(1 / 2) * ((r : ℝ) * (η j * η j)) : ℝ) : ℂ) := by
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1
    have hs : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt r.2
    have hs' : ((Real.sqrt r : ℂ)) * (Real.sqrt r : ℂ) = ((r : ℝ) : ℂ) := by
      exact_mod_cast hs
    push_cast at hs' ⊢
    linear_combination (-(1 / 2 : ℂ) * ((η j : ℂ) * (η j : ℂ))) * hs'
  simp_rw [hg]
  rw [← Complex.exp_sum, ← Complex.ofReal_sum]
  congr 2
  simp only [dot, Finset.mul_sum]

/-- The position of a Brownian law at time `r` has the law of `√r Z`. -/
theorem map_pathPosition_brownian {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    (r : ℝ≥0) :
    W.map (pathPosition r) = (stdGauss d).map fun z => Real.sqrt r • z := by
  have := hW.1
  have hm : Measurable fun z : Vec d => Real.sqrt r • z := measurable_const_smul _
  have : IsProbabilityMeasure ((stdGauss d).map fun z => Real.sqrt r • z) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hc : Continuous fun v : Vec d => Complex.exp ((L v : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul
      continuous_const)
  rw [charFunDual_scaled_stdGauss, charFunDual_apply,
    integral_map (measurable_pathPosition r).aemeasurable hc.aestronglyMeasurable]
  simp_rw [show ∀ γ : Path d, L (pathPosition r γ) = dot (fun j => L (Pi.single j 1)) (γ r) from
    fun γ => strongDual_vec_apply L _]
  exact integral_exp_brownian_one hW r _

end EinsteinFull.StroockVaradhan
