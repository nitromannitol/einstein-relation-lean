import EinsteinFull.StroockVaradhan.BrownianIncrements

/-!
# The Markov property of Brownian motion

For a Brownian law `W` with identity covariance, `s ≤ u`, an event `B` of the path filtration at
time `s` and a bounded measurable `g`,
`∫_B g(γ u) dW = ∫_B (heat (u - s) g)(γ s) dW`. On cylinder events this is the independence of
the increment `γ u - γ s` from the past positions; the cylinder events at times in `[0, s]` form a
π-system generating the filtration at time `s`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem measurable_heat {g : Vec d → ℝ} (hg : Measurable g) (r : ℝ) : Measurable (heat r g) := by
  have h : Measurable fun p : Vec d × Vec d => g (p.1 + Real.sqrt r • p.2) :=
    hg.comp (by fun_prop)
  unfold heat
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- Adding a constant commutes with the heat semigroup. -/
theorem heat_add_const {g : Vec d → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C)
    (r : ℝ) (c : ℝ) (x : Vec d) : heat r (fun y => g y + c) x = heat r g x + c := by
  unfold heat
  have hint : Integrable (fun z => g (x + Real.sqrt r • z)) (stdGauss d) :=
    (integrable_const C).mono' (hg.comp (measurable_const_add x |>.comp
      (measurable_const_smul _))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC _)
  rw [integral_add hint (integrable_const c), integral_const, probReal_univ, one_smul]

/-- The Markov property on cylinder events. -/
theorem setIntegral_cylinder_brownian {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ≥0) {s u : ℝ≥0} (hv : ∀ a, v a ≤ s)
    (hsu : s ≤ u) {D : Set (ι → Vec d)} (hD : MeasurableSet D) {g : Vec d → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    ∫ γ in (fun γ : Path d => fun a => γ (v a)) ⁻¹' D, g (γ u) ∂W =
      ∫ γ in (fun γ : Path d => fun a => γ (v a)) ⁻¹' D,
        heat ((u - s : ℝ≥0) : ℝ) g (γ s) ∂W := by
  have := hW.1
  have hY : Measurable fun γ : Path d => fun a => γ (v a) :=
    measurable_pi_iff.mpr fun a => measurable_pathPosition (v a)
  have hX : Measurable fun γ : Path d => ((fun a => γ (v a)), γ s) :=
    hY.prodMk (measurable_pathPosition s)
  have hZ : Measurable fun γ : Path d => γ u - γ s :=
    (measurable_pathPosition u).sub (measurable_pathPosition s)
  have hI : Measurable (D.indicator fun _ : ι → Vec d => (1 : ℝ)) :=
    measurable_const.indicator hD
  have hind : ∀ y : ι → Vec d, |D.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := fun y => by
    by_cases hy : y ∈ D <;> simp [hy]
  have hset : ∀ (h : Vec d → ℝ) (w : Path d → Vec d),
      ∫ γ in (fun γ : Path d => fun a => γ (v a)) ⁻¹' D, h (w γ) ∂W =
        ∫ γ, D.indicator (fun _ => (1 : ℝ)) (fun a => γ (v a)) * h (w γ) ∂W := by
    intro h w
    rw [← integral_indicator (hY hD)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
    by_cases hγ : (fun a => γ (v a)) ∈ D
    · simp [Set.indicator_of_mem (show γ ∈ (fun γ : Path d => fun a => γ (v a)) ⁻¹' D from hγ),
        Set.indicator_of_mem hγ]
    · simp [Set.indicator_of_notMem (show γ ∉ (fun γ : Path d => fun a => γ (v a)) ⁻¹' D from hγ),
        Set.indicator_of_notMem hγ]
  rw [hset g (fun γ => γ u), hset (heat ((u - s : ℝ≥0) : ℝ) g) (fun γ => γ s)]
  set F : ((ι → Vec d) × Vec d) × Vec d → ℝ :=
    fun p => D.indicator (fun _ => (1 : ℝ)) p.1.1 * g (p.1.2 + p.2) with hFdef
  have hF : Measurable F :=
    (hI.comp (measurable_fst.comp measurable_fst)).mul
      (hg.comp ((measurable_snd.comp measurable_fst).add measurable_snd))
  have hFb : ∀ p, ‖F p‖ ≤ C := fun p => by
    rw [Real.norm_eq_abs, hFdef, abs_mul]
    calc |D.indicator (fun _ => (1 : ℝ)) p.1.1| * |g (p.1.2 + p.2)| ≤ 1 * C :=
          mul_le_mul (hind _) (hC _) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have hlaw := map_past_increment_brownian hW v hv hsu
  set ν := W.map (fun γ : Path d => ((fun a => γ (v a)), γ s)) with hν
  set κ := W.map (pathPosition (d := d) (u - s)) with hκ
  have : IsProbabilityMeasure ν :=
    ⟨by rw [hν, Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure κ :=
    ⟨by rw [hκ, Measure.map_apply (measurable_pathPosition _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hFint : Integrable F (ν.prod κ) :=
    (integrable_const C).mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall hFb)
  have step1 : ∫ γ, D.indicator (fun _ => (1 : ℝ)) (fun a => γ (v a)) * g (γ u) ∂W =
      ∫ p, F p ∂(ν.prod κ) := by
    rw [← hlaw, integral_map (hX.prodMk hZ).aemeasurable hF.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
    simp only [hFdef, add_sub_cancel]
  have step2 : ∫ p, F p ∂(ν.prod κ) =
      ∫ x, D.indicator (fun _ => (1 : ℝ)) x.1 * heat ((u - s : ℝ≥0) : ℝ) g x.2 ∂ν := by
    rw [integral_prod F hFint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hFdef]
    rw [integral_const_mul, hκ, map_pathPosition_brownian hW,
      integral_map (f := fun y => g (x.2 + y)) (measurable_const_smul _).aemeasurable
        (hg.comp (measurable_const_add x.2)).aestronglyMeasurable]
    rfl
  have step3 : ∫ x, D.indicator (fun _ => (1 : ℝ)) x.1 * heat ((u - s : ℝ≥0) : ℝ) g x.2 ∂ν =
      ∫ γ, D.indicator (fun _ => (1 : ℝ)) (fun a => γ (v a)) *
        heat ((u - s : ℝ≥0) : ℝ) g (γ s) ∂W := by
    rw [hν, integral_map (f := fun x : (ι → Vec d) × Vec d =>
        D.indicator (fun _ => (1 : ℝ)) x.1 * heat ((u - s : ℝ≥0) : ℝ) g x.2) hX.aemeasurable
      ((hI.comp measurable_fst).mul ((measurable_heat hg _).comp measurable_snd)).aestronglyMeasurable]
  rw [step1, step2, step3]

/-- Cylinder events at times in `[0, s]`. -/
def pastCylinders (d : ℕ) (s : ℝ≥0) : Set (Set (Path d)) :=
  {B | ∃ (n : ℕ) (v : Fin n → ℝ≥0) (D : Set (Fin n → Vec d)), (∀ k, v k ≤ s) ∧
    MeasurableSet D ∧ B = (fun γ : Path d => fun k => γ (v k)) ⁻¹' D}

theorem isPiSystem_pastCylinders (s : ℝ≥0) : IsPiSystem (pastCylinders d s) := by
  rintro _ ⟨n₁, v₁, D₁, hv₁, hD₁, rfl⟩ _ ⟨n₂, v₂, D₂, hv₂, hD₂, rfl⟩ _
  refine ⟨n₁ + n₂, Fin.append v₁ v₂, {y | (fun k => y (Fin.castAdd n₂ k)) ∈ D₁ ∧
    (fun k => y (Fin.natAdd n₁ k)) ∈ D₂}, ?_, ?_, ?_⟩
  · intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [Fin.append_left]
      exact hv₁ i
    · rw [Fin.append_right]
      exact hv₂ j
  · have h1 : Measurable fun y : Fin (n₁ + n₂) → Vec d => fun k => y (Fin.castAdd n₂ k) :=
      measurable_pi_iff.mpr fun k => measurable_pi_apply (Fin.castAdd n₂ k)
    have h2 : Measurable fun y : Fin (n₁ + n₂) → Vec d => fun k => y (Fin.natAdd n₁ k) :=
      measurable_pi_iff.mpr fun k => measurable_pi_apply (Fin.natAdd n₁ k)
    exact (h1 hD₁).inter (h2 hD₂)
  · ext γ
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Fin.append_left, Fin.append_right]

theorem measurable_pathPosition_pathFiltration {j s : ℝ≥0} (hj : j ≤ s) :
    Measurable[pathFiltration d s] (pathPosition (d := d) j) := by
  refine measurable_iff_comap_le.mpr ?_
  change _ ≤ ⨆ i ≤ s, MeasurableSpace.comap (pathPosition i) _
  exact le_iSup₂_of_le j hj le_rfl

theorem pathFiltration_eq_generateFrom (s : ℝ≥0) :
    pathFiltration d s = MeasurableSpace.generateFrom (pastCylinders d s) := by
  apply le_antisymm
  · change (⨆ j ≤ s, MeasurableSpace.comap (pathPosition j) _) ≤ _
    refine iSup₂_le fun j hj => ?_
    rintro _ ⟨D, hD, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨1, fun _ => j, {y | y 0 ∈ D}, fun _ => hj, measurable_pi_apply 0 hD, ?_⟩
    ext γ
    rfl
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, v, D, hv, hD, rfl⟩
    have hm : Measurable[pathFiltration d s] fun γ : Path d => fun k => γ (v k) := by
      let : MeasurableSpace (Path d) := pathFiltration d s
      exact measurable_pi_iff.mpr fun k => measurable_pathPosition_pathFiltration (hv k)
    exact hm hD

/-- The Markov property of Brownian motion for nonnegative bounded measurable functions. -/
theorem setIntegral_brownian_markov_of_nonneg {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) {s u : ℝ≥0} (hsu : s ≤ u) {B : Set (Path d)}
    (hB : MeasurableSet[pathFiltration d s] B) {g : Vec d → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) (hg0 : ∀ y, 0 ≤ g y) :
    ∫ γ in B, g (γ u) ∂W = ∫ γ in B, heat ((u - s : ℝ≥0) : ℝ) g (γ s) ∂W := by
  have := hW.1
  set r : ℝ := ((u - s : ℝ≥0) : ℝ)
  have hh0 : ∀ x, 0 ≤ heat r g x := fun x => integral_nonneg fun z => hg0 _
  have hhC : ∀ x, |heat r g x| ≤ C := fun x => abs_heat_le hC r x
  have hm1 : Measurable fun γ : Path d => g (γ u) := hg.comp (measurable_pathPosition u)
  have hm2 : Measurable fun γ : Path d => heat r g (γ s) :=
    (measurable_heat hg r).comp (measurable_pathPosition s)
  have hi1 : Integrable (fun γ : Path d => g (γ u)) W :=
    (integrable_const C).mono' hm1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact hC _)
  have hi2 : Integrable (fun γ : Path d => heat r g (γ s)) W :=
    (integrable_const C).mono' hm2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact hhC _)
  have : IsFiniteMeasure (W.withDensity fun γ => ENNReal.ofReal (g (γ u))) :=
    isFiniteMeasure_withDensity_ofReal hi1.2
  have key : ∀ E : Set (Path d), MeasurableSet E →
      (W.withDensity fun γ => ENNReal.ofReal (g (γ u))) E =
        ENNReal.ofReal (∫ γ in E, g (γ u) ∂W) ∧
      (W.withDensity fun γ => ENNReal.ofReal (heat r g (γ s))) E =
        ENNReal.ofReal (∫ γ in E, heat r g (γ s) ∂W) := by
    intro E hE
    rw [withDensity_apply _ hE, withDensity_apply _ hE,
      ofReal_integral_eq_lintegral_ofReal hi1.integrableOn
        (Filter.Eventually.of_forall fun γ => hg0 _),
      ofReal_integral_eq_lintegral_ofReal hi2.integrableOn
        (Filter.Eventually.of_forall fun γ => hh0 _)]
    exact ⟨rfl, rfl⟩
  have hcyl : ∀ E ∈ pastCylinders d s,
      (W.withDensity fun γ => ENNReal.ofReal (g (γ u))) E =
        (W.withDensity fun γ => ENNReal.ofReal (heat r g (γ s))) E := by
    rintro _ ⟨n, v, D, hv, hD, rfl⟩
    have hE : MeasurableSet ((fun γ : Path d => fun k => γ (v k)) ⁻¹' D) :=
      (measurable_pi_iff.mpr fun k => measurable_pathPosition (v k)) hD
    rw [(key _ hE).1, (key _ hE).2, setIntegral_cylinder_brownian hW v hv hsu hD hg hC]
  have huniv : univ ∈ pastCylinders d s :=
    ⟨0, Fin.elim0, univ, fun k => k.elim0, MeasurableSet.univ, by simp⟩
  have hBm : MeasurableSet B := (pathFiltration d).le s _ hB
  have h := ext_on_measurableSpace_of_generate_finite _ (pastCylinders d s) hcyl
    ((pathFiltration d).le s) (pathFiltration_eq_generateFrom s) (isPiSystem_pastCylinders s)
    (hcyl univ huniv) hB
  rw [(key _ hBm).1, (key _ hBm).2] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg hBm fun γ _ => hg0 _)
    (setIntegral_nonneg hBm fun γ _ => hh0 _)).mp h

/-- The Markov property of Brownian motion. -/
theorem setIntegral_brownian_markov {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    {s u : ℝ≥0} (hsu : s ≤ u) {B : Set (Path d)} (hB : MeasurableSet[pathFiltration d s] B)
    {g : Vec d → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    ∫ γ in B, g (γ u) ∂W = ∫ γ in B, heat ((u - s : ℝ≥0) : ℝ) g (γ s) ∂W := by
  have := hW.1
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set r : ℝ := ((u - s : ℝ≥0) : ℝ)
  have hg' : Measurable fun y => g y + C := hg.add_const C
  have hC' : ∀ y, |g y + C| ≤ C + C := fun y =>
    (abs_add_le _ _).trans (by rw [abs_of_nonneg hC0]; linarith [hC y])
  have hg0 : ∀ y, 0 ≤ g y + C := fun y => by linarith [neg_abs_le (g y), hC y]
  have h := setIntegral_brownian_markov_of_nonneg hW hsu hB hg' hC' hg0
  have hBm : MeasurableSet B := (pathFiltration d).le s _ hB
  have hm1 : Measurable fun γ : Path d => g (γ u) := hg.comp (measurable_pathPosition u)
  have hm2 : Measurable fun γ : Path d => heat r g (γ s) :=
    (measurable_heat hg r).comp (measurable_pathPosition s)
  have hi1 : IntegrableOn (fun γ : Path d => g (γ u)) B W :=
    ((integrable_const C).mono' hm1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact hC _)).integrableOn
  have hi2 : IntegrableOn (fun γ : Path d => heat r g (γ s)) B W :=
    ((integrable_const C).mono' hm2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun γ => by
        rw [Real.norm_eq_abs]; exact abs_heat_le hC r _)).integrableOn
  simp_rw [heat_add_const hg hC] at h
  rw [integral_add hi1 (integrable_const C), integral_add hi2 (integrable_const C)] at h
  linarith

end EinsteinFull.StroockVaradhan
