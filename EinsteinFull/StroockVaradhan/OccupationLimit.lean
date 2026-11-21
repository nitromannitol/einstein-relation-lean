import EinsteinFull.StroockVaradhan.KrylovEstimate
import EinsteinFull.StroockVaradhan.ClusterKolmogorov

/-!
# Occupation functionals at weak cluster points

For a bounded continuous `F`, the discounted occupation `γ ↦ ∫₀^∞ e^{-λt} F(γ_t) dt` is a bounded
continuous function on paths and `occ P λ F` is its integral. Hence bounds on occupation
functionals, such as the Krylov estimate, pass to weak cluster points of probability laws. The
occupation functional is the integral against the discounted occupation measure, and an `Lᵖ`
bound for continuous compactly supported functions extends by density to `Lᵖ` functions of the
sum of Lebesgue measure and the occupation measure.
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

/-- An `Lᵖ` bound for integrals of continuous compactly supported functions against a finite
measure extends to all functions in `Lᵖ` of the sum of Lebesgue measure and that measure. -/
theorem abs_integral_le_of_continuous_bound {ν : Measure (Vec d)} [IsFiniteMeasure ν]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ F : Vec d → ℝ, Continuous F → HasCompactSupport F →
      |∫ y, F y ∂ν| ≤ C * (eLpNorm F p volume).toReal)
    {F : Vec d → ℝ} (hF : MemLp F p (volume + ν)) :
    |∫ y, F y ∂ν| ≤ C * (eLpNorm F p volume).toReal := by
  have : IsFiniteMeasureOnCompacts (volume + ν) := ⟨fun K hK => by
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, measure_lt_top ν K⟩⟩
  have hFv : MemLp F p volume := hF.mono_measure (Measure.le_add_right le_rfl)
  have hFn : MemLp F p ν := hF.mono_measure (Measure.le_add_left le_rfl)
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  set M : ℝ := (ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set η : ℝ := δ / (C + M + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨g, hgc, hgε, hgcont, hgmem⟩ := hF.exists_hasCompactSupport_eLpNorm_sub_le hptop
    (ε := ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη0).ne'
  have hFg : MemLp (F - g) p (volume + ν) := hF.sub hgmem
  have e1 : eLpNorm (F - g) p volume ≤ ENNReal.ofReal η :=
    (eLpNorm_mono_measure _ (Measure.le_add_right le_rfl)).trans hgε
  have e2 : eLpNorm (F - g) p ν ≤ ENNReal.ofReal η :=
    (eLpNorm_mono_measure _ (Measure.le_add_left le_rfl)).trans hgε
  have hgv : MemLp g p volume := hgmem.mono_measure (Measure.le_add_right le_rfl)
  have hgn : MemLp g p ν := hgmem.mono_measure (Measure.le_add_left le_rfl)
  have hFgn : MemLp (F - g) p ν := hFn.sub hgn
  -- the integral of the difference
  have hdiff : |∫ y, (F - g) y ∂ν| ≤ M * η := by
    have h1 : |∫ y, (F - g) y ∂ν| ≤ ∫ y, ‖(F - g) y‖ ∂ν := by
      rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    have h2 : ∫ y, ‖(F - g) y‖ ∂ν = (eLpNorm (F - g) 1 ν).toReal := by
      rw [integral_norm_eq_lintegral_enorm hFgn.aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_enorm]
      exact hFgn.aestronglyMeasurable
    have h3 : eLpNorm (F - g) 1 ν ≤ eLpNorm (F - g) p ν *
        ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hFgn.aestronglyMeasurable
    have hfin : ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ∞ := by
      refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top ν univ)
      have : 1 / p.toReal ≤ 1 := by
        rw [div_le_one (ENNReal.toReal_pos hp0 hptop)]
        have := ENNReal.toReal_mono hptop hp1
        rwa [ENNReal.toReal_one] at this
      simp only [ENNReal.toReal_one, div_one]
      linarith
    have h4 : (eLpNorm (F - g) 1 ν).toReal ≤ η * M := by
      have h5 : eLpNorm (F - g) 1 ν ≤ ENNReal.ofReal η *
          ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
        h3.trans (by gcongr)
      have h6 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h5
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη0.le] at h6
    rw [h2] at h1
    linarith
  -- the continuous approximation
  have hg := h g hgcont hgc
  have hgnorm : (eLpNorm g p volume).toReal ≤ (eLpNorm F p volume).toReal + η := by
    have h1 : eLpNorm g p volume ≤ eLpNorm F p volume + eLpNorm (F - g) p volume := by
      have := eLpNorm_sub_le (f := F) (g := F - g) (μ := volume) hp1
      simpa using this
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFv.eLpNorm_ne_top,
      (hFv.sub hgv).eLpNorm_ne_top⟩) h1
    rw [ENNReal.toReal_add hFv.eLpNorm_ne_top (hFv.sub hgv).eLpNorm_ne_top] at h2
    have h3 : (eLpNorm (F - g) p volume).toReal ≤ η := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top e1
      rwa [ENNReal.toReal_ofReal hη0.le] at this
    linarith
  have hsplit : ∫ y, F y ∂ν = ∫ y, g y ∂ν + ∫ y, (F - g) y ∂ν := by
    rw [← integral_add (hgn.integrable hp1) (hFgn.integrable hp1)]
    congr 1
    funext y
    simp
  rw [hsplit]
  calc |∫ y, g y ∂ν + ∫ y, (F - g) y ∂ν| ≤ |∫ y, g y ∂ν| + |∫ y, (F - g) y ∂ν| := abs_add_le _ _
    _ ≤ C * ((eLpNorm F p volume).toReal + η) + M * η :=
        add_le_add (hg.trans (mul_le_mul_of_nonneg_left hgnorm hC)) hdiff
    _ = C * (eLpNorm F p volume).toReal + (C + M) * η := by ring
    _ ≤ C * (eLpNorm F p volume).toReal + δ := by
        have : (C + M) * η ≤ δ := by
          rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        linarith

/-- An `Lᵖ` bound on occupation functionals of continuous compactly supported functions extends
to bounded measurable functions with compact support. -/
theorem abs_occ_le_of_continuous_bound {lam : ℝ} (hlam : 0 < lam) (P : Measure (Path d))
    [IsFiniteMeasure P] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ F : Vec d → ℝ, Continuous F → HasCompactSupport F →
      |occ P lam F| ≤ C * (eLpNorm F p volume).toReal)
    {F : Vec d → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (hFc : HasCompactSupport F) :
    |occ P lam F| ≤ C * (eLpNorm F p volume).toReal := by
  have := isFiniteMeasure_occMeasure hlam P
  have hcont : ∀ G : Vec d → ℝ, Continuous G → HasCompactSupport G →
      |∫ y, G y ∂occMeasure P lam| ≤ C * (eLpNorm G p volume).toReal := by
    intro G hG hGc
    obtain ⟨BG, hBG⟩ := hG.bounded_above_of_compact_support hGc
    rw [← occ_eq_integral_occMeasure hlam hG.measurable
      (fun y => by simpa only [Real.norm_eq_abs] using hBG y) P]
    exact h G hG hGc
  have : IsFiniteMeasureOnCompacts (volume + occMeasure P lam) := ⟨fun K hK => by
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, measure_lt_top _ K⟩⟩
  have hmem : MemLp F p (volume + occMeasure P lam) := by
    set μ := volume + occMeasure P lam
    have hK : MeasurableSet (tsupport F) := (isClosed_tsupport F).measurableSet
    have : Fact (μ (tsupport F) < ∞) := ⟨hFc.isCompact.measure_lt_top⟩
    have : IsFiniteMeasure (μ.restrict (tsupport F)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hFc.isCompact.measure_lt_top⟩
    have hr : MemLp F p (μ.restrict (tsupport F)) :=
      MemLp.of_bound hF.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)
    have hi := (memLp_indicator_iff_restrict hK).mpr hr
    rwa [Set.indicator_eq_self.mpr (subset_tsupport F)] at hi
  rw [occ_eq_integral_occMeasure hlam hF hB P]
  exact abs_integral_le_of_continuous_bound hp1 hptop hC hcont hmem

end EinsteinFull.StroockVaradhan
