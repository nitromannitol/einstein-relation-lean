import EinsteinFull.StroockVaradhan.KrylovEstimate
import EinsteinFull.StroockVaradhan.ClusterKolmogorov

/-!
# Occupation functionals at weak cluster points

For a bounded continuous `F`, the discounted occupation `γ ↦ ∫₀^∞ e^{-λt} F(γ_t) dt` is a bounded
continuous function on paths and `occ P λ F` is its integral. Hence bounds on occupation
functionals, such as the Krylov estimate, pass to weak cluster points of probability laws.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The discounted occupation of a path. -/
noncomputable def occFun (lam : ℝ) (F : Vec d → ℝ) (γ : Path d) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * F (γ t.toNNReal)

theorem continuous_occFun {lam : ℝ} (hlam : 0 < lam) {F : Vec d → ℝ} (hF : Continuous F) {C : ℝ}
    (hC : ∀ y, |F y| ≤ C) : Continuous (occFun lam F) := by
  have hint : IntegrableOn (fun t : ℝ => C * Real.exp (-lam * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hlam).const_mul C
  refine continuous_of_dominated (bound := fun t => C * Real.exp (-lam * t))
    (fun γ => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hF.comp (γ.continuous.comp continuous_real_toNNReal))).aestronglyMeasurable)
    (fun γ => Eventually.of_forall fun t => ?_) hint (Eventually.of_forall fun t => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (Real.exp_pos _).le
  · exact continuous_const.mul (hF.comp (continuous_eval_const _))

theorem abs_occFun_le {lam : ℝ} (hlam : 0 < lam) {F : Vec d → ℝ} {C : ℝ} (hC : ∀ y, |F y| ≤ C)
    (γ : Path d) : |occFun lam F γ| ≤ C / lam := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  unfold occFun
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := fun t => C * Real.exp (-lam * t))
    ((exp_neg_integrableOn_Ioi 0 hlam).const_mul C)
    (Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (Real.exp_pos _).le
  · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
    simp
    field_simp

/-- The occupation functional is the integral of the discounted occupation. -/
theorem occ_eq_integral_occFun {lam : ℝ} (hlam : 0 < lam) {F : Vec d → ℝ} (hF : Continuous F)
    {C : ℝ} (hC : ∀ y, |F y| ≤ C) (P : Measure (Path d)) [IsFiniteMeasure P] :
    occ P lam F = ∫ γ, occFun lam F γ ∂P := by
  have hm : Measurable fun q : ℝ × Path d => Real.exp (-lam * q.1) * F (q.2 q.1.toNNReal) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul (hF.comp
      (continuous_eval.comp (continuous_snd.prodMk
        (continuous_real_toNNReal.comp continuous_fst))))).measurable
  have hint : Integrable (fun q : ℝ × Path d => Real.exp (-lam * q.1) * F (q.2 q.1.toNNReal))
      ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
    refine (((exp_neg_integrableOn_Ioi 0 hlam).const_mul C).comp_fst P).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (Real.exp_pos _).le
  unfold occ occFun
  simp_rw [← integral_const_mul]
  exact integral_integral_swap
    (f := fun (t : ℝ) (γ : Path d) => Real.exp (-lam * t) * F (γ t.toNNReal)) hint

/-- Bounds on occupation functionals pass to weak cluster points. -/
theorem abs_occ_le_of_mapClusterPt {lam : ℝ} (hlam : 0 < lam) {F : Vec d → ℝ}
    (hF : Continuous F) {C : ℝ} (hC : ∀ y, |F y| ≤ C) {P : ProbabilityMeasure (Path d)}
    {Pn : ℕ → ProbabilityMeasure (Path d)} (hP : MapClusterPt P atTop Pn) {c : ℝ}
    (hn : ∀ n, |occ (Pn n : Measure (Path d)) lam F| ≤ c) :
    |occ (P : Measure (Path d)) lam F| ≤ c := by
  let Φ : Path d →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨occFun lam F, continuous_occFun hlam hF hC⟩ (2 * (C / lam)) (fun γ ζ => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 := abs_occFun_le hlam hC γ
      have h2 := abs_occFun_le hlam hC ζ
      exact (abs_sub _ _).trans (by linarith))
  have hΦ : ∀ γ, Φ γ = occFun lam F γ := fun γ => rfl
  have hS : IsClosed {μ : ProbabilityMeasure (Path d) | |∫ γ, Φ γ ∂(μ : Measure (Path d))| ≤ c} :=
    isClosed_le ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction Φ).abs)
      continuous_const
  have hmem : ∀ n, Pn n ∈ {μ : ProbabilityMeasure (Path d) |
      |∫ γ, Φ γ ∂(μ : Measure (Path d))| ≤ c} := fun n => by
    show |∫ γ, Φ γ ∂(Pn n : Measure (Path d))| ≤ c
    simp_rw [hΦ]
    rw [← occ_eq_integral_occFun hlam hF hC]
    exact hn n
  have h := mem_of_mapClusterPt_of_isClosed hS hP hmem
  simp only [Set.mem_ofPred_eq, hΦ] at h
  rw [occ_eq_integral_occFun hlam hF hC]
  exact h

/-- The discounted occupation measure of a path law. -/
noncomputable def occMeasure (P : Measure (Path d)) (lam : ℝ) : Measure (Vec d) :=
  ((expTime lam).prod P).map fun q : ℝ × Path d => q.2 q.1.toNNReal

theorem measurable_eval_toNNReal : Measurable fun q : ℝ × Path d => q.2 q.1.toNNReal :=
  (continuous_eval.comp (continuous_snd.prodMk
    (continuous_real_toNNReal.comp continuous_fst))).measurable

theorem isFiniteMeasure_occMeasure {lam : ℝ} (hlam : 0 < lam) (P : Measure (Path d))
    [IsFiniteMeasure P] : IsFiniteMeasure (occMeasure P lam) := by
  have := isFiniteMeasure_expTime hlam
  unfold occMeasure
  infer_instance

/-- The occupation functional is the integral against the occupation measure. -/
theorem occ_eq_integral_occMeasure {lam : ℝ} (hlam : 0 < lam) {F : Vec d → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ y, |F y| ≤ C) (P : Measure (Path d))
    [IsFiniteMeasure P] : occ P lam F = ∫ y, F y ∂occMeasure P lam := by
  have := isFiniteMeasure_expTime hlam
  rw [occMeasure, integral_map measurable_eval_toNNReal.aemeasurable hF.aestronglyMeasurable]
  have hint : Integrable (fun q : ℝ × Path d => F (q.2 q.1.toNNReal)) ((expTime lam).prod P) :=
    Integrable.of_bound (hF.comp measurable_eval_toNNReal).aestronglyMeasurable C
      (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hC _)
  rw [integral_prod _ hint, expTime, integral_withDensity_eq_integral_smul
    (measurable_expDensity lam), occ]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [expDensity, NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, smul_eq_mul]

end EinsteinFull.StroockVaradhan
