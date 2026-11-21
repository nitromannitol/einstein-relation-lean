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

/-- The characteristic functions of a Brownian law, with a real exponent. -/
theorem integral_exp_brownian_fintype' {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) {ι : Type*} [Fintype ι] (T : ι → ℝ≥0) (c : ι → Vec d) :
    (∫ γ, Complex.exp (((∑ a, dot (c a) (γ (T a)) : ℝ) : ℂ) * Complex.I) ∂W) =
      Complex.exp ((-(1 / 2) * ∑ a, ∑ b, (min (T a) (T b) : ℝ) * dot (c a) (c b) : ℝ) : ℂ) := by
  have h := integral_exp_brownian_fintype hW T c
  have e1 : ∀ γ : Path d, Complex.exp (((∑ a, dot (c a) (γ (T a)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((∑ a, dot (c a) (γ (T a))) : ℂ)) := fun γ => by
    rw [mul_comm, Complex.ofReal_sum]
  simp_rw [e1]
  rw [h]
  congr 1
  push_cast
  ring

theorem continuous_exp_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) : Continuous fun v : E => Complex.exp ((L v : ℂ) * Complex.I) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul
    continuous_const)

/-- Past positions and the position at `s` are independent of the increment on `[s, u]`, whose
law is the law of the position at `u - s`. -/
theorem map_past_increment_brownian {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ≥0) {s u : ℝ≥0} (hv : ∀ a, v a ≤ s)
    (hsu : s ≤ u) :
    W.map (fun γ => (((fun a => γ (v a)), γ s), γ u - γ s)) =
      (W.map fun γ => ((fun a => γ (v a)), γ s)).prod (W.map (pathPosition (u - s))) := by
  have := hW.1
  have hX : Measurable fun γ : Path d => ((fun a => γ (v a)), γ s) :=
    (measurable_pi_iff.mpr fun a => measurable_pathPosition (v a)).prodMk
      (measurable_pathPosition s)
  have hZ : Measurable fun γ : Path d => γ u - γ s :=
    (measurable_pathPosition u).sub (measurable_pathPosition s)
  refine (charFunDual_eq_prod_iff).mp fun L => ?_
  set L₁ : StrongDual ℝ (ι → Vec d) := L.comp ((ContinuousLinearMap.inl ℝ
    ((ι → Vec d) × Vec d) (Vec d)).comp (ContinuousLinearMap.inl ℝ (ι → Vec d) (Vec d)))
    with hL₁
  set L₂ : StrongDual ℝ (Vec d) := L.comp ((ContinuousLinearMap.inl ℝ
    ((ι → Vec d) × Vec d) (Vec d)).comp (ContinuousLinearMap.inr ℝ (ι → Vec d) (Vec d)))
    with hL₂
  set L₃ : StrongDual ℝ (Vec d) := L.comp (ContinuousLinearMap.inr ℝ
    ((ι → Vec d) × Vec d) (Vec d)) with hL₃
  set ξ : ι → Vec d := fun a j => L₁ (Pi.single a (Pi.single j 1)) with hξ
  set ζ : Vec d := fun j => L₂ (Pi.single j 1) with hζ
  set η : Vec d := fun j => L₃ (Pi.single j 1) with hη
  have hdec : ∀ (y : ι → Vec d) (w z : Vec d),
      L ((y, w), z) = ∑ a, dot (ξ a) (y a) + dot ζ w + dot η z := by
    intro y w z
    have e1 : L₁ y = ∑ a, dot (ξ a) (y a) := strongDual_pi_vec_apply L₁ y
    have e2 : L₂ w = dot ζ w := strongDual_vec_apply L₂ w
    have e3 : L₃ z = dot η z := strongDual_vec_apply L₃ z
    have e4 : L ((y, w), z) = L₁ y + L₂ w + L₃ z := by
      simp only [hL₁, hL₂, hL₃, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, ← map_add]
      congr 1
      simp
    rw [e4, e1, e2, e3]
  have hdot0 : ∀ x : Vec d, dot x 0 = 0 := fun x => by simp [dot]
  -- the joint exponent
  let T : Option (Option ι) → ℝ≥0 := fun o => Option.elim o u fun o' => Option.elim o' s v
  let c : Option (Option ι) → Vec d := fun o => Option.elim o η fun o' => Option.elim o' (ζ - η) ξ
  let T' : Option ι → ℝ≥0 := fun o => Option.elim o s v
  let c' : Option ι → Vec d := fun o => Option.elim o ζ ξ
  have hsum : ∀ γ : Path d, L (((fun a => γ (v a)), γ s), γ u - γ s) =
      ∑ o, dot (c o) (γ (T o)) := by
    intro γ
    rw [hdec]
    simp only [Fintype.sum_option, T, c, Option.elim, dot_sub_left_vec, dot_sub_right_vec]
    ring
  have hsum' : ∀ γ : Path d,
      (L.comp (ContinuousLinearMap.inl ℝ ((ι → Vec d) × Vec d) (Vec d)))
        ((fun a => γ (v a)), γ s) = ∑ o, dot (c' o) (γ (T' o)) := by
    intro γ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hdec, hdot0]
    simp only [Fintype.sum_option, T', c', Option.elim]
    ring
  rw [charFunDual_apply, integral_map (hX.prodMk hZ).aemeasurable
      (continuous_exp_dual L).aestronglyMeasurable, charFunDual_apply,
    integral_map hX.aemeasurable (continuous_exp_dual _).aestronglyMeasurable, charFunDual_apply,
    integral_map (measurable_pathPosition _).aemeasurable
      (continuous_exp_dual _).aestronglyMeasurable]
  simp_rw [hsum]
  simp_rw [hsum', show ∀ z, L₃ z = dot η z from fun z => strongDual_vec_apply L₃ z]
  have h3 : (∫ γ, Complex.exp ((dot η (pathPosition (u - s) γ) : ℂ) * Complex.I) ∂W) =
      Complex.exp ((-(1 / 2) * (((u - s : ℝ≥0) : ℝ) * dot η η) : ℝ) : ℂ) :=
    integral_exp_brownian_one hW (u - s) η
  rw [integral_exp_brownian_fintype' hW T c, integral_exp_brownian_fintype' hW T' c', h3,
    ← Complex.exp_add, ← Complex.ofReal_add]
  congr 2
  have hv' : ∀ a, (v a : ℝ) ≤ s := fun a => by exact_mod_cast hv a
  have hsu' : (s : ℝ) ≤ u := by exact_mod_cast hsu
  have m1 : ∀ a, min (v a : ℝ) s = v a := fun a => min_eq_left (hv' a)
  have m2 : ∀ a, min (s : ℝ) (v a) = v a := fun a => min_eq_right (hv' a)
  have m3 : ∀ a, min (v a : ℝ) u = v a := fun a => min_eq_left ((hv' a).trans hsu')
  have m4 : ∀ a, min (u : ℝ) (v a) = v a := fun a => min_eq_right ((hv' a).trans hsu')
  have m5 : min (s : ℝ) u = s := min_eq_left hsu'
  have m6 : min (u : ℝ) s = s := min_eq_right hsu'
  have n1 : ∀ a, min (v a) s = v a := fun a => min_eq_left (hv a)
  have n2 : ∀ a, min s (v a) = v a := fun a => min_eq_right (hv a)
  have n3 : ∀ a, min (v a) u = v a := fun a => min_eq_left ((hv a).trans hsu)
  have n4 : ∀ a, min u (v a) = v a := fun a => min_eq_right ((hv a).trans hsu)
  have n5 : min s u = s := min_eq_left hsu
  have n6 : min u s = s := min_eq_right hsu
  simp only [Fintype.sum_option, T, c, T', c', Option.elim, m1, m2, m3, m4, m5, m6, n1, n2, n3,
    n4, n5, n6, min_self, NNReal.coe_sub hsu, dot_sub_left_vec, dot_sub_right_vec, mul_sub,
    sub_mul, mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end EinsteinFull.StroockVaradhan
