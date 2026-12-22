import EinsteinFull.Dec19.Definitions
import EinsteinFull.Calculus.U3RealForceQuenchedAction
import EinsteinFull.Closures.RootClosuresS3

/-!
# The semigroup with a complex force as an expectation over paths

For every complex `ζ` the semigroup of the environment seen from the particle with force `ζ`
applied to `f` is the expectation, over the time-changed diffusion without force, of `f` along the
path times `exp(ζ N_t - ζ² / 2 ⟨N⟩_t)`.

Both sides are entire in `ζ` after integration against the indicator of a set of environments, and
they agree for real `ζ` by the change of measure. The exponential moments of `N_t` which make the
right side entire follow from the fact that the real weights have total mass one.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull.Blueprint

/-! ## Integrals of complex exponential weights -/

/-- The modulus of a complex exponential weight whose quadratic variation is bounded. -/
theorem norm_cexp_force_weight_le {ζ : ℂ} {n v c : ℝ} (hv : |v| ≤ c) :
    ‖Complex.exp (ζ * (n : ℂ) - ζ ^ 2 / 2 * (v : ℂ))‖ ≤
      Real.exp (‖ζ‖ * |n| + ‖ζ‖ ^ 2 * c / 2) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_))
  rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have h : ‖ζ‖ ^ 2 / 2 * |v| ≤ ‖ζ‖ ^ 2 / 2 * c := by gcongr
  linarith

/-- The integral of an exponential weight is an entire function of the force, as soon as the data
are integrable against every exponential of the martingale part. -/
theorem differentiable_integral_force_weight {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℂ} {N V : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hw : AEStronglyMeasurable w μ)
    (hN : Measurable N) (hV : Measurable V) (hVc : ∀ᵐ z ∂μ, |V z| ≤ c)
    (hint : ∀ R : ℝ, 0 ≤ R → Integrable (fun z => ‖w z‖ * Real.exp (R * |N z|)) μ) :
    Differentiable ℂ (fun ζ : ℂ =>
      ∫ z, w z * Complex.exp (ζ * (N z : ℂ) - ζ ^ 2 / 2 * (V z : ℂ)) ∂μ) := by
  intro ζ₀
  set R : ℝ := ‖ζ₀‖ + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hmeas : ∀ ζ : ℂ, AEStronglyMeasurable
      (fun z => w z * Complex.exp (ζ * (N z : ℂ) - ζ ^ 2 / 2 * (V z : ℂ))) μ := by
    intro ζ
    exact hw.mul (Measurable.aestronglyMeasurable (by fun_prop))
  have hnorm : ∀ ζ : ℂ, ‖ζ‖ ≤ R → ∀ z, |V z| ≤ c →
      ‖Complex.exp (ζ * (N z : ℂ) - ζ ^ 2 / 2 * (V z : ℂ))‖ ≤
        Real.exp (R * |N z|) * Real.exp (R ^ 2 * c / 2) := by
    intro ζ hζ z hz
    refine (norm_cexp_force_weight_le hz).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    gcongr
  have hbase : Integrable
      (fun z => w z * Complex.exp (ζ₀ * (N z : ℂ) - ζ₀ ^ 2 / 2 * (V z : ℂ))) μ := by
    refine ((hint R hR0).mul_const (Real.exp (R ^ 2 * c / 2))).mono' (hmeas ζ₀) ?_
    filter_upwards [hVc] with z hz
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hnorm ζ₀ (by linarith) z hz) (norm_nonneg _)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := ζ₀) (s := Metric.ball ζ₀ 1)
    (F := fun ζ z => w z * Complex.exp (ζ * (N z : ℂ) - ζ ^ 2 / 2 * (V z : ℂ)))
    (F' := fun ζ z => w z * (Complex.exp (ζ * (N z : ℂ) - ζ ^ 2 / 2 * (V z : ℂ)) *
      ((N z : ℂ) - ζ * (V z : ℂ))))
    (bound := fun z => (1 + R * c) * Real.exp (R ^ 2 * c / 2) *
      (‖w z‖ * Real.exp ((R + 1) * |N z|)))
    (Metric.ball_mem_nhds ζ₀ one_pos) (Eventually.of_forall hmeas) hbase
    (hw.mul (Measurable.aestronglyMeasurable (by fun_prop))) ?_
    ((hint (R + 1) (by linarith)).const_mul _) ?_
  · exact key.2.differentiableAt
  · filter_upwards [hVc] with z hz ζ hζ
    have hζR : ‖ζ‖ ≤ R := by
      have h1 : ‖ζ - ζ₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hζ
      have h2 := norm_le_norm_add_norm_sub' ζ ζ₀
      linarith
    have hfac : ‖(N z : ℂ) - ζ * (V z : ℂ)‖ ≤ (1 + R * c) * Real.exp |N z| := by
      have h1 : ‖(N z : ℂ) - ζ * (V z : ℂ)‖ ≤ |N z| + R * c := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
      have h2 : |N z| ≤ Real.exp |N z| := by
        linarith [Real.add_one_le_exp |N z|]
      have h3 : (1 : ℝ) ≤ Real.exp |N z| := Real.one_le_exp (abs_nonneg _)
      have h4 : R * c * 1 ≤ R * c * Real.exp |N z| :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hR0 hc)
      nlinarith
    rw [norm_mul, norm_mul]
    calc ‖w z‖ * (‖Complex.exp (ζ * (N z : ℂ) - ζ ^ 2 / 2 * (V z : ℂ))‖ *
          ‖(N z : ℂ) - ζ * (V z : ℂ)‖)
        ≤ ‖w z‖ * ((Real.exp (R * |N z|) * Real.exp (R ^ 2 * c / 2)) *
            ((1 + R * c) * Real.exp |N z|)) := by
          gcongr
          exact hnorm ζ hζR z hz
      _ = (1 + R * c) * Real.exp (R ^ 2 * c / 2) *
            (‖w z‖ * Real.exp ((R + 1) * |N z|)) := by
          rw [show (R + 1) * |N z| = R * |N z| + |N z| by ring, Real.exp_add]
          ring
  · refine Eventually.of_forall fun z ζ _ => ?_
    have h1 : HasDerivAt (fun ζ : ℂ => ζ * (N z : ℂ) - ζ ^ 2 / 2 * (V z : ℂ))
        ((N z : ℂ) - ζ * (V z : ℂ)) ζ := by
      have ha := (hasDerivAt_id ζ).mul_const (N z : ℂ)
      have hb := (((hasDerivAt_id ζ).pow 2).div_const 2).mul_const (V z : ℂ)
      refine (ha.sub hb).congr_deriv ?_
      simp only [id_eq]
      push_cast
      ring
    exact h1.cexp.const_mul (w z)

/-- Exponential moments of the martingale part, when the two real weights of opposite forces have
total mass one. -/
theorem lintegral_exp_mul_abs_le_of_mass_one {α : Type*} [MeasurableSpace α] {κ : Measure α}
    {N V : α → ℝ} {c R : ℝ} (hN : Measurable N) (hV : Measurable V) (hVc : ∀ z, V z ≤ c)
    (hplus : ∫⁻ z, ENNReal.ofReal (Real.exp (R * N z - R ^ 2 / 2 * V z)) ∂κ = 1)
    (hminus : ∫⁻ z, ENNReal.ofReal (Real.exp (-R * N z - (-R) ^ 2 / 2 * V z)) ∂κ = 1) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (R * |N z|)) ∂κ ≤
      ENNReal.ofReal (2 * Real.exp (R ^ 2 * c / 2)) := by
  have hpt : ∀ z, ENNReal.ofReal (Real.exp (R * |N z|)) ≤
      ENNReal.ofReal (Real.exp (R ^ 2 * c / 2)) *
        (ENNReal.ofReal (Real.exp (R * N z - R ^ 2 / 2 * V z)) +
          ENNReal.ofReal (Real.exp (-R * N z - (-R) ^ 2 / 2 * V z))) := by
    intro z
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hV' : R ^ 2 / 2 * V z ≤ R ^ 2 * c / 2 := by
      have := mul_le_mul_of_nonneg_left (hVc z) (show 0 ≤ R ^ 2 / 2 by positivity)
      linarith
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    rcases abs_cases (N z) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      linarith
    · rw [h]
      refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
      rw [neg_sq]
      linarith
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop), hplus, hminus,
    show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by
      rw [ENNReal.ofReal_ofNat, one_add_one_eq_two],
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-! ## The martingale part along the paths -/

section Paths

variable {d : ℕ}

private theorem measurable_coefficient_along (j k : Fin d) :
    Measurable fun p : (FieldPair d × Path d) × ℝ =>
      reducedCoefficient p.1.1 (p.1.2 p.2.toNNReal) j k := by
  have hpos : Continuous fun p : (FieldPair d × Path d) × ℝ => p.1.2 p.2.toNNReal :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_real_toNNReal.comp continuous_snd))
  have h : Continuous fun p : (FieldPair d × Path d) × ℝ =>
      reducedCoefficient p.1.1 (p.1.2 p.2.toNNReal) :=
    (continuous_reducedCoefficient_joint d).comp
      ((continuous_fst.comp continuous_fst).prodMk hpos)
  exact ((continuous_apply k).comp ((continuous_apply j).comp h)).measurable

private theorem measurable_coefficient_derivative_along (j k : Fin d) :
    Measurable fun p : (FieldPair d × Path d) × ℝ =>
      coordinateDerivative j (fun x => reducedCoefficient p.1.1 x j k)
        (p.1.2 p.2.toNNReal) := by
  have hc : Continuous fun q : FieldPair d × Vec d => reducedCoefficient q.1 q.2 j k :=
    (continuous_apply k).comp
      ((continuous_apply j).comp (continuous_reducedCoefficient_joint d))
  have h := measurable_fderiv_apply_const_with_param ℝ
    (f := fun (ω : FieldPair d) (x : Vec d) => reducedCoefficient ω x j k) hc (unitVector j)
  have hpos : Continuous fun p : (FieldPair d × Path d) × ℝ => p.1.2 p.2.toNNReal :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_real_toNNReal.comp continuous_snd))
  exact h.comp ((measurable_fst.comp measurable_fst).prodMk hpos.measurable)

private theorem measurable_intervalIntegral_along {g : (FieldPair d × Path d) × ℝ → ℝ}
    (hg : Measurable g) (t : ℝ≥0) :
    Measurable fun z : FieldPair d × Path d => ∫ s in (0 : ℝ)..(t : ℝ), g (z, s) := by
  simp only [intervalIntegral.integral_of_le t.coe_nonneg]
  exact (hg.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) t))).measurable

/-- The martingale part is jointly measurable in the environment and the path. -/
theorem measurable_firstMartingale_joint (hd : 2 ≤ d) (t : ℝ≥0) :
    Measurable fun z : FieldPair d × Path d =>
      firstMartingale hd (reducedCoefficient z.1) t z.2 := by
  have hpos : ∀ s : ℝ≥0, Measurable fun z : FieldPair d × Path d => z.2 s (firstDir hd) :=
    fun s => by
      have h : Continuous fun z : FieldPair d × Path d => z.2 s :=
        (continuous_eval_const s).comp continuous_snd
      exact ((continuous_apply (firstDir hd)).comp h).measurable
  unfold firstMartingale
  refine ((hpos t).sub (hpos 0)).sub (measurable_intervalIntegral_along
    (g := fun p => (1 / 2 : ℝ) * ∑ j, coordinateDerivative j
      (fun x => reducedCoefficient p.1.1 x j (firstDir hd)) (p.1.2 p.2.toNNReal)) ?_ t)
  exact (Finset.measurable_sum _ fun j _ =>
    measurable_coefficient_derivative_along j (firstDir hd)).const_mul _

/-- The quadratic variation is jointly measurable in the environment and the path. -/
theorem measurable_firstQuadraticVariation_joint (hd : 2 ≤ d) (t : ℝ≥0) :
    Measurable fun z : FieldPair d × Path d =>
      firstQuadraticVariation hd (reducedCoefficient z.1) t z.2 :=
  measurable_intervalIntegral_along
    (g := fun p => reducedCoefficient p.1.1 (p.1.2 p.2.toNNReal) (firstDir hd) (firstDir hd))
    (measurable_coefficient_along _ _) t

/-- The quadratic variation grows at most linearly in a regular environment. -/
theorem abs_firstQuadraticVariation_le (hd : 2 ≤ d) {Λ₀ : ℝ} (hΛ : 0 < Λ₀) {ω : FieldPair d}
    (hω : IsRegular Λ₀ ω) (t : ℝ≥0) (γ : Path d) :
    |firstQuadraticVariation hd (reducedCoefficient ω) t γ| ≤
      Real.exp (2 * Λ₀) * Λ₀ * t := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
    (C := Real.exp (2 * Λ₀) * Λ₀)
    (f := fun s => reducedCoefficient ω (γ s.toNNReal) (firstDir hd) (firstDir hd))
    (fun s _ => by
      rw [Real.norm_eq_abs]
      exact abs_reducedCoefficient_le hΛ hω _ _ _)
  rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] at h

/-- For a path from the origin the density of the change of measure with a real force is the
exponential weight. -/
private theorem tilt_exponent_eq (hd : 2 ≤ d) {Λ₀ : ℝ} (hΛ : 0 < Λ₀) {ω : FieldPair d}
    (hω : IsRegular Λ₀ ω) (lam : ℝ) (t : ℝ≥0) (γ : Path d) (h0 : γ 0 = 0) :
    lam * ((γ t) (firstDir hd) - (0 : Vec d) (firstDir hd)) -
        ∫ u in Ioc (0 : ℝ) (t : ℝ),
          (lam * forcedDrift (reducedCoefficient ω) (firstDir hd) 0 (γ u.toNNReal)
              (firstDir hd) +
            (lam ^ 2 / 2) *
              reducedCoefficient ω (γ u.toNNReal) (firstDir hd) (firstDir hd)) =
      lam * firstMartingale hd (reducedCoefficient ω) t γ -
        lam ^ 2 / 2 * firstQuadraticVariation hd (reducedCoefficient ω) t γ := by
  set i := firstDir hd with hi
  have hpos : Measurable fun u : ℝ => γ u.toNNReal :=
    (γ.continuous.comp continuous_real_toNNReal).measurable
  obtain ⟨_, _, _, _, hmeas, M, hM⟩ := reduced_svHypotheses hΛ hω i 0
  have h1 : IntegrableOn (fun u : ℝ =>
      forcedDrift (reducedCoefficient ω) i 0 (γ u.toNNReal) i) (Ioc (0 : ℝ) t) := by
    refine Integrable.of_bound
      (((measurable_pi_apply i).comp (hmeas.comp hpos)).aestronglyMeasurable) M
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs]
    exact hM _ _
  have h2 : IntegrableOn (fun u : ℝ => reducedCoefficient ω (γ u.toNNReal) i i)
      (Ioc (0 : ℝ) t) := by
    have hc : Continuous fun u : ℝ => reducedCoefficient ω (γ u.toNNReal) i i :=
      (continuous_apply i).comp ((continuous_apply i).comp
        ((continuous_reducedCoefficient ω).comp
          (γ.continuous.comp continuous_real_toNNReal)))
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hdrift : ∀ y : Vec d, forcedDrift (reducedCoefficient ω) i 0 y i =
      (1 / 2 : ℝ) * ∑ j, coordinateDerivative j (fun x => reducedCoefficient ω x j i) y := by
    intro y
    simp [forcedDrift, matrixDivDrift]
  rw [integral_add (h1.const_mul lam) (h2.const_mul (lam ^ 2 / 2)), integral_const_mul,
    integral_const_mul]
  unfold firstMartingale firstQuadraticVariation
  rw [intervalIntegral.integral_of_le t.coe_nonneg,
    intervalIntegral.integral_of_le t.coe_nonneg, ← hi]
  simp only [hdrift, h0, Pi.zero_apply]
  ring

/-- The law with a real force is, up to time `t`, the law without force weighted by the
exponential weight. -/
theorem trim_forced_law_eq_withDensity (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (hpath : PathwiseAt Q) (lam : ℝ) (Y₀ Y : QuenchedPathLaws d)
    (hY₀ : ∀ᵐ ω ∂Q.measure,
      SolvesMartingaleProblem (reducedGenerator (firstDir hd) ω 0) 0 (Y₀ (0, ω)))
    (hY : ∀ᵐ ω ∂Q.measure,
      SolvesMartingaleProblem (reducedGenerator (firstDir hd) ω lam) 0 (Y (0, ω)))
    (t : ℝ≥0) :
    ∀ᵐ ω ∂Q.measure,
      (Y (0, ω)).trim ((pathFiltration d).le t) =
        ((Y₀ (0, ω)).withDensity fun γ => ENNReal.ofReal (Real.exp
          (lam * firstMartingale hd (reducedCoefficient ω) t γ -
            lam ^ 2 / 2 * firstQuadraticVariation hd (reducedCoefficient ω) t γ))).trim
          ((pathFiltration d).le t) := by
  have hΛ : 0 < Λ₀ := lt_of_lt_of_le zero_lt_one Q.ellipticity_parameter
  have htilt := u3_supplied_reduced_force_finite_horizon_of_pathwise hd Q hpath (firstDir hd)
    lam Y₀ Y hY₀ hY t
  filter_upwards [htilt, hY₀, Q.regular] with ω h h₀ hω
  refine @Measure.ext _ ((pathFiltration d) t) _ _ fun A hA => ?_
  have hA' : MeasurableSet A := (pathFiltration d).le t A hA
  rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA, withDensity_apply _ hA', h A hA]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h₀.2.1] with γ hγ
  rw [tilt_exponent_eq hd hΛ hω lam t γ hγ]

end Paths

/-! ## The path formula -/

/-- For every complex force the semigroup is the expectation, over the time-changed diffusion
without force from the origin, of the observation along the path times the exponential weight. -/
theorem semigroup_eq_integral_exponentialWeight
    (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (Y : QuenchedPathLaws d)
    (hY : ∀ᵐ ω ∂Q.measure,
      SolvesMartingaleProblem (reducedGenerator (firstDir hd) ω 0) 0 (Y (0, ω)))
    (P : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (hP : IsForcedSemigroupFamily hd Q P)
    (ζ : ℂ) (t : ℝ≥0) (f : Lp ℂ 2 (reducedLaw Q)) :
    ∀ᵐ ω ∂Q.measure,
      Integrable (fun γ : Path d => f (translate (γ t) (reduce ω)) *
        exponentialWeight hd (reducedCoefficient ω) ζ t γ) (Y (0, ω)) ∧
      P ζ t f (reduce ω) = ∫ γ : Path d, f (translate (γ t) (reduce ω)) *
        exponentialWeight hd (reducedCoefficient ω) ζ t γ ∂Y (0, ω) := by
  have : IsProbabilityMeasure Q.measure := Q.probability
  have hΛ : 0 < D.ellipticity := lt_of_lt_of_le zero_lt_one Q.ellipticity_parameter
  have hpath : PathwiseAt Q := fun i lam =>
    cls3_cl_node_eq_u2E_reduced_u2D_generator_u23_pathwise d hd D Q hQ i lam
  have hunforced : UnforcedAt hd Q :=
    cls3_cl_node_stationary_u2D_environment_u23_unforced_u2D_process d hd D Q hQ
  -- a Markov version of the law without force
  obtain ⟨Y₀, hY₀markov, hY₀⟩ := foundation_reduced_actual_kernel hd hΛ (firstDir hd) 0
  set K : Kernel (FieldPair d) (Path d) :=
    Y₀.comap (fun ω => ((0 : Vec d), ω)) measurable_prodMk_left with hKdef
  have : IsMarkovKernel K := by rw [hKdef]; infer_instance
  have hY₀ae : ∀ᵐ ω ∂Q.measure,
      SolvesMartingaleProblem (reducedGenerator (firstDir hd) ω 0) 0 (Y₀ (0, ω)) :=
    Q.regular.mono fun ω h => hY₀ ω h
  have hK : ∀ᵐ ω ∂Q.measure,
      SolvesMartingaleProblem (reducedGenerator (firstDir hd) ω 0) 0 (K ω) := hY₀ae
  have hYK : ∀ᵐ ω ∂Q.measure, Y (0, ω) = K ω :=
    reducedOriginLaw_ae_unique_of_pathwise (hpath := hpath) Q (firstDir hd) 0 Y Y₀ hY hY₀ae
  set μ : Measure (FieldPair d × Path d) := Q.measure ⊗ₘ K with hμ
  set N : FieldPair d × Path d → ℝ :=
    fun z => firstMartingale hd (reducedCoefficient z.1) t z.2 with hNdef
  set V : FieldPair d × Path d → ℝ :=
    fun z => firstQuadraticVariation hd (reducedCoefficient z.1) t z.2 with hVdef
  have hNm : Measurable N := measurable_firstMartingale_joint hd t
  have hVm : Measurable V := measurable_firstQuadraticVariation_joint hd t
  set c : ℝ := Real.exp (2 * D.ellipticity) * D.ellipticity * t with hcdef
  have hc : 0 ≤ c := by
    have := hΛ.le
    positivity
  have hVc : ∀ᵐ z ∂μ, |V z| ≤ c := by
    have h1 : ∀ᵐ z ∂μ, IsRegular D.ellipticity z.1 := by
      have h2 : ∀ᵐ ω ∂μ.fst, IsRegular D.ellipticity ω := by
        rw [hμ, Measure.fst_compProd]
        exact Q.regular
      exact ae_of_ae_map measurable_fst.aemeasurable h2
    filter_upwards [h1] with z hz
    exact abs_firstQuadraticVariation_le hd hΛ hz t z.2
  -- the endpoint of the environment has the reduced law
  set E : FieldPair d × Path d → FieldPair d := fun z => translate (z.2 t) (reduce z.1) with hEdef
  have hEm : Measurable E := (Probability.continuous_translate.comp
    ((continuous_eval.comp (continuous_snd.prodMk continuous_const)).prodMk
      (Probability.continuous_reduce.comp continuous_fst))).measurable
  have hmarg : Measure.map E μ = reducedLaw Q :=
    u3_unforced_annealed_marginal_of_deps (hunforced := hunforced) (hpath := hpath) hd Q K hK t
  set w : FieldPair d × Path d → ℂ := fun z => f (E z) with hwdef
  have hw : MemLp w 2 μ := (Lp.memLp f).comp_measurePreserving ⟨hEm, hmarg⟩
  have hwm : StronglyMeasurable w := (Lp.stronglyMeasurable f).comp_measurable hEm
  -- total mass of the real weights
  have hmass : ∀ lam : ℝ, ∀ᵐ ω ∂Q.measure,
      ∫⁻ γ, ENNReal.ofReal (Real.exp (lam * N (ω, γ) - lam ^ 2 / 2 * V (ω, γ))) ∂K ω = 1 := by
    intro lam
    obtain ⟨Z, _, hZ⟩ := foundation_reduced_actual_kernel hd hΛ (firstDir hd) lam
    have hZae : ∀ᵐ ω ∂Q.measure,
        SolvesMartingaleProblem (reducedGenerator (firstDir hd) ω lam) 0 (Z (0, ω)) :=
      Q.regular.mono fun ω h => hZ ω h
    filter_upwards [trim_forced_law_eq_withDensity hd Q hpath lam Y₀ Z hY₀ae hZae t, hZae]
      with ω h hω
    have : IsProbabilityMeasure (Z (0, ω)) := hω.1
    have h1 := congrArg (fun m : @Measure (Path d) ((pathFiltration d) t) => m univ) h
    rw [trim_measurableSet_eq _ MeasurableSet.univ, trim_measurableSet_eq _ MeasurableSet.univ,
      measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1.symm
  -- exponential moments of the martingale part
  have hexpint : ∀ R : ℝ, Integrable (fun z => Real.exp (R * |N z|)) μ := by
    intro R
    refine ⟨(Measurable.aestronglyMeasurable (by fun_prop)), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => (Real.exp_pos _).le)]
    have hm : Measurable fun z => ENNReal.ofReal (Real.exp (R * |N z|)) := by fun_prop
    rw [hμ, Measure.lintegral_compProd hm]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ =>
      ENNReal.ofReal (2 * Real.exp (R ^ 2 * c / 2))) ?_) ?_
    · filter_upwards [hmass R, hmass (-R), Q.regular] with ω h1 h2 hω
      exact lintegral_exp_mul_abs_le_of_mass_one (N := fun γ => N (ω, γ))
        (V := fun γ => V (ω, γ)) (hNm.comp measurable_prodMk_left)
        (hVm.comp measurable_prodMk_left)
        (fun γ => (le_abs_self _).trans (abs_firstQuadraticVariation_le hd hΛ hω t γ)) h1 h2
    · rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
  have hwexp : ∀ R : ℝ, Integrable (fun z => ‖w z‖ * Real.exp (R * |N z|)) μ := by
    intro R
    have h2 : MemLp (fun z => Real.exp (R * |N z|)) 2 μ := by
      rw [memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))]
      refine (hexpint (2 * R)).congr (Eventually.of_forall fun z => ?_)
      simp only
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    exact hw.norm.integrable_mul h2
  -- the two sides, integrated over a set of environments
  set F := forcedComplexEvolution Q (firstDir hd) with hFdef
  have hPF : ∀ z : ℂ, P z = F z := fun z => (hP z).eq_forcedComplexEvolution
  have hred : MeasurePreserving reduce Q.measure (reducedLaw Q) :=
    ⟨Probability.continuous_reduce.measurable, rfl⟩
  set G : ℂ → FieldPair d × Path d → ℂ := fun z p =>
    w p * Complex.exp (z * (N p : ℂ) - z ^ 2 / 2 * (V p : ℂ)) with hGdef
  have hGm : ∀ z, AEStronglyMeasurable (G z) μ := fun z =>
    hwm.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
  have hGint : ∀ z, Integrable (G z) μ := by
    intro z
    refine ((hwexp ‖z‖).mul_const (Real.exp (‖z‖ ^ 2 * c / 2))).mono' (hGm z) ?_
    filter_upwards [hVc] with p hp
    rw [hGdef]
    simp only
    rw [norm_mul, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (norm_cexp_force_weight_le hp) (norm_nonneg _)
  have hFint : ∀ z, Integrable (fun ω => F z t f (reduce ω)) Q.measure := fun z =>
    ((Lp.memLp (F z t f)).comp_measurePreserving hred).integrable one_le_two
  have hRint : ∀ z, Integrable (fun ω => ∫ γ, G z (ω, γ) ∂K ω) Q.measure := fun z =>
    (hGint z).integral_compProd
  have hset : ∀ S : Set (FieldPair d), MeasurableSet S →
      ∫ ω in S, F ζ t f (reduce ω) ∂Q.measure =
        ∫ ω in S, (∫ γ, G ζ (ω, γ) ∂K ω) ∂Q.measure := by
    intro S hS
    have hGS : ∀ z, ∫ ω in S, (∫ γ, G z (ω, γ) ∂K ω) ∂Q.measure =
        ∫ p, (Prod.fst ⁻¹' S).indicator w p *
          Complex.exp (z * (N p : ℂ) - z ^ 2 / 2 * (V p : ℂ)) ∂μ := by
      intro z
      have h1 : (fun p => (Prod.fst ⁻¹' S).indicator w p *
          Complex.exp (z * (N p : ℂ) - z ^ 2 / 2 * (V p : ℂ))) =
            (S ×ˢ (univ : Set (Path d))).indicator (G z) := by
        funext p
        by_cases hp : p.1 ∈ S <;> simp [indicator, hp, hGdef]
      rw [h1, integral_indicator (hS.prod MeasurableSet.univ), hμ,
        Measure.setIntegral_compProd hS MeasurableSet.univ (hGint z).integrableOn]
      simp only [Measure.restrict_univ]
    have hright : Differentiable ℂ
        (fun z => ∫ ω in S, (∫ γ, G z (ω, γ) ∂K ω) ∂Q.measure) := by
      rw [show (fun z => ∫ ω in S, (∫ γ, G z (ω, γ) ∂K ω) ∂Q.measure) = _ from funext hGS]
      refine differentiable_integral_force_weight hc
        (hwm.aestronglyMeasurable.indicator (measurable_fst hS)) hNm hVm hVc fun R _ => ?_
      refine (hwexp R).mono' (((hwm.aestronglyMeasurable.indicator
        (measurable_fst hS)).norm).mul (Measurable.aestronglyMeasurable (by fun_prop)))
        (Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (norm_indicator_le_norm_self _ _) (Real.exp_pos _).le
    have hleft : Differentiable ℂ (fun z => ∫ ω in S, F z t f (reduce ω) ∂Q.measure) := by
      set L : Lp ℂ 2 (reducedLaw Q) →L[ℂ] ℂ :=
        (innerSL ℂ (indicatorConstLp 2 hS (measure_ne_top Q.measure S) (1 : ℂ))).comp
          (Lp.compMeasurePreservingₗᵢ ℂ reduce hred).toContinuousLinearMap with hLdef
      have hL : (fun z => ∫ ω in S, F z t f (reduce ω) ∂Q.measure) =
          fun z => L (F z t f) := by
        funext z
        rw [hLdef]
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          LinearIsometry.coe_toContinuousLinearMap, L2.inner_indicatorConstLp_one]
        refine setIntegral_congr_ae hS ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving (F z t f) hred] with ω h _
        exact h.symm
      rw [hL]
      intro z
      have han : AnalyticAt ℂ (fun z => F z t) z :=
        (((cls3_cl_node_stationary_u2D_analytic_u2D_semigroup d hd D).1 Q hQ).2.1 t z).1
      have h2 : DifferentiableAt ℂ (fun z => F z t f) z :=
        han.differentiableAt.clm_apply (differentiableAt_const f)
      exact L.differentiableAt.comp z h2
    -- the two sides agree for real forces
    have hreal : ∀ lam : ℝ, ∫ ω in S, F (lam : ℂ) t f (reduce ω) ∂Q.measure =
        ∫ ω in S, (∫ γ, G (lam : ℂ) (ω, γ) ∂K ω) ∂Q.measure := by
      intro lam
      obtain ⟨Z, _, hZ⟩ := foundation_reduced_actual_kernel hd hΛ (firstDir hd) lam
      have hZae : ∀ᵐ ω ∂Q.measure,
          SolvesMartingaleProblem (reducedGenerator (firstDir hd) ω lam) 0 (Z (0, ω)) :=
        Q.regular.mono fun ω h => hZ ω h
      have haction := (cls3_cl_node_e_u3A_generators_u23_real_u2D_semigroup d hd D Q hQ
        lam).2.2.2.2 Z hZae t f
      refine setIntegral_congr_ae hS ?_
      filter_upwards [haction, trim_forced_law_eq_withDensity hd Q hpath lam Y₀ Z hY₀ae hZae t]
        with ω h htrim _
      set g : Path d → ℂ := fun γ => f (translate (γ t) (reduce ω)) with hgdef
      have hg : StronglyMeasurable[(pathFiltration d) t] g := by
        have h1 : StronglyMeasurable fun x : Vec d => f (translate x (reduce ω)) :=
          (Lp.stronglyMeasurable f).comp_measurable
            (Probability.continuous_translate.comp
              (continuous_id.prodMk continuous_const)).measurable
        exact h1.comp_measurable
          (Filtration.stronglyAdapted_natural
            (fun s => (measurable_pathPosition s).stronglyMeasurable) t).measurable
      set ρ : Path d → ℝ := fun γ => Real.exp
        (lam * N (ω, γ) - lam ^ 2 / 2 * V (ω, γ)) with hρ
      have hρm : Measurable ρ := by
        have h1 : Measurable fun γ => N (ω, γ) := hNm.comp measurable_prodMk_left
        have h2 : Measurable fun γ => V (ω, γ) := hVm.comp measurable_prodMk_left
        fun_prop
      refine h.2.trans ?_
      change ∫ γ, g γ ∂Z (0, ω) = ∫ γ, G (lam : ℂ) (ω, γ) ∂K ω
      rw [integral_trim ((pathFiltration d).le t) hg, htrim,
        ← integral_trim ((pathFiltration d).le t) hg]
      change ∫ γ, g γ ∂((K ω).withDensity fun γ => ENNReal.ofReal (ρ γ)) = _
      rw [integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun γ => ?_)
      simp only [ENNReal.toReal_ofReal (show 0 ≤ ρ γ from (Real.exp_pos _).le),
        Complex.real_smul]
      rw [hGdef, hρ]
      simp only [Complex.ofReal_exp]
      rw [mul_comm]
      congr 2
      push_cast
      ring
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), (∫ ω in S, F z t f (reduce ω) ∂Q.measure) =
        ∫ ω in S, (∫ γ, G z (ω, γ) ∂K ω) ∂Q.measure := by
      have hcast : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
            nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall fun x hx => by simpa using hx
      exact hcast.frequently (Eventually.of_forall hreal).frequently
    have heq := AnalyticOnNhd.eq_of_frequently_eq
      (fun z _ => hleft.analyticAt z) (fun z _ => hright.analyticAt z) hfreq
    exact congrFun heq ζ
  have hae : (fun ω => F ζ t f (reduce ω)) =ᵐ[Q.measure]
      fun ω => ∫ γ, G ζ (ω, γ) ∂K ω :=
    (hFint ζ).ae_eq_of_forall_setIntegral_eq _ _ (hRint ζ) fun S hS _ => hset S hS
  have hsec : ∀ᵐ ω ∂Q.measure, Integrable (fun γ => G ζ (ω, γ)) (K ω) := by
    have h := hGint ζ
    rw [hμ, Measure.integrable_compProd_iff (hGm ζ)] at h
    exact h.1
  filter_upwards [hae, hsec, hYK] with ω h1 h2 h3
  rw [h3, hPF ζ]
  exact ⟨h2, h1⟩

end EinsteinFull.Dec19
