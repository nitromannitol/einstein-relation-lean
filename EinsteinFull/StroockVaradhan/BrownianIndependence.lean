import EinsteinFull.StroockVaradhan.BrownianMarkov

/-!
# Brownian increments are independent of the past

For a Brownian law `W` with identity covariance and `s ≤ u`, the increment `γ u - γ s` is
independent of the path filtration at time `s` and has the law of `γ (u - s)`. Consequently, for
a past-measurable variable `V` and a bounded measurable `F`,
`∫ F (V γ, γ u - γ s) dW = ∫ (∫ F (V γ, z) d(law of γ (u - s))(z)) dW(γ)`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem measurable_increment (s u : ℝ≥0) : Measurable fun γ : Path d => γ u - γ s :=
  (measurable_pathPosition u).sub (measurable_pathPosition s)

/-- The increment on `[s, u]` has the law of the position at `u - s`. -/
theorem map_increment_brownian {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    {s u : ℝ≥0} (hsu : s ≤ u) :
    W.map (fun γ : Path d => γ u - γ s) = W.map (pathPosition (u - s)) := by
  have := hW.1
  have hlaw := map_past_increment_brownian hW (ι := Fin 0) Fin.elim0 (fun a => a.elim0) hsu
  have hX : Measurable fun γ : Path d => ((fun a : Fin 0 => γ (Fin.elim0 a)), γ s) :=
    (measurable_pi_iff.mpr fun a => a.elim0).prodMk (measurable_pathPosition s)
  have h : (W.map fun γ : Path d => (((fun a : Fin 0 => γ (Fin.elim0 a)), γ s), γ u - γ s)).map
      Prod.snd = ((W.map fun γ : Path d => ((fun a : Fin 0 => γ (Fin.elim0 a)), γ s)).prod
        (W.map (pathPosition (u - s)))).map Prod.snd := by rw [hlaw]
  rw [Measure.map_map measurable_snd (hX.prodMk (measurable_increment s u)), Measure.map_snd_prod,
    Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ, one_smul] at h
  exact h

/-- The increment on `[s, u]` is independent of the path filtration at time `s`. -/
theorem indep_pathFiltration_increment {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    {s u : ℝ≥0} (hsu : s ≤ u) :
    Indep (pathFiltration d s)
      (MeasurableSpace.comap (fun γ : Path d => γ u - γ s) inferInstance) W := by
  have := hW.1
  have hZ := measurable_increment (d := d) s u
  refine IndepSets.indep ((pathFiltration d).le s) hZ.comap_le (isPiSystem_pastCylinders s)
    (@MeasurableSpace.isPiSystem_measurableSet _ (MeasurableSpace.comap (fun γ : Path d => γ u - γ s)
      inferInstance)) (pathFiltration_eq_generateFrom s)
    (@MeasurableSpace.generateFrom_measurableSet _
      (MeasurableSpace.comap (fun γ : Path d => γ u - γ s) inferInstance)).symm ?_
  refine (IndepSets_iff _ _ _).mpr ?_
  rintro _ _ ⟨n, v, D₁, hv, hD₁, rfl⟩ ⟨D₂, hD₂, rfl⟩
  have hlaw := map_past_increment_brownian hW v hv hsu
  have hX : Measurable fun γ : Path d => ((fun a => γ (v a)), γ s) :=
    (measurable_pi_iff.mpr fun a => measurable_pathPosition (v a)).prodMk
      (measurable_pathPosition s)
  have hm := hX.prodMk hZ
  have e1 : (W.map fun γ : Path d => (((fun a => γ (v a)), γ s), γ u - γ s))
      ((D₁ ×ˢ univ) ×ˢ D₂) = ((W.map fun γ : Path d => ((fun a => γ (v a)), γ s)).prod
        (W.map (pathPosition (u - s)))) ((D₁ ×ˢ univ) ×ˢ D₂) := by rw [hlaw]
  rw [Measure.map_apply hm ((hD₁.prod MeasurableSet.univ).prod hD₂), Measure.prod_prod,
    Measure.map_apply hX (hD₁.prod MeasurableSet.univ)] at e1
  have p1 : (fun γ : Path d => (((fun a => γ (v a)), γ s), γ u - γ s)) ⁻¹' ((D₁ ×ˢ univ) ×ˢ D₂) =
      (fun γ : Path d => fun k => γ (v k)) ⁻¹' D₁ ∩ (fun γ : Path d => γ u - γ s) ⁻¹' D₂ := by
    ext γ
    simp
  have p3 : (fun γ : Path d => ((fun a => γ (v a)), γ s)) ⁻¹' (D₁ ×ˢ univ) =
      (fun γ : Path d => fun k => γ (v k)) ⁻¹' D₁ := by
    ext γ
    simp
  rw [p1, p3] at e1
  rw [e1, ← map_increment_brownian hW hsu, Measure.map_apply hZ hD₂]

/-- Integrals of a function of a past variable and an increment factor through the law of the
increment. -/
theorem integral_past_increment_brownian {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) {s u : ℝ≥0} (hsu : s ≤ u) {E : Type*}
    [MeasurableSpace E] {V : Path d → E} (hV : Measurable[pathFiltration d s] V)
    {F : E × Vec d → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C) :
    ∫ γ, F (V γ, γ u - γ s) ∂W =
      ∫ γ, (∫ z, F (V γ, z) ∂(W.map (pathPosition (u - s)))) ∂W := by
  have := hW.1
  have hZ := measurable_increment (d := d) s u
  have hV' : Measurable V := hV.mono ((pathFiltration d).le s) le_rfl
  have hind : IndepFun V (fun γ : Path d => γ u - γ s) W :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_left (indep_pathFiltration_increment hW hsu) hV.comap_le)
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hV'.aemeasurable hZ.aemeasurable).mp hind
  rw [map_increment_brownian hW hsu] at hlaw
  have : IsProbabilityMeasure (W.map V) :=
    ⟨by rw [Measure.map_apply hV' MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (W.map (pathPosition (d := d) (u - s))) :=
    ⟨by rw [Measure.map_apply (measurable_pathPosition _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hFi : Integrable F ((W.map V).prod (W.map (pathPosition (u - s)))) :=
    (integrable_const C).mono' hF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hC p)
  have hG : StronglyMeasurable fun e : E => ∫ z, F (e, z) ∂(W.map (pathPosition (u - s))) :=
    hF.stronglyMeasurable.integral_prod_right'
  rw [← integral_map (f := F) (hV'.prodMk hZ).aemeasurable hF.aestronglyMeasurable, hlaw,
    integral_prod F hFi, integral_map hV'.aemeasurable hG.aestronglyMeasurable]

/-- The law of a past variable and an increment is the product of the laws. -/
theorem map_past_increment_prod {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    {s u : ℝ≥0} (hsu : s ≤ u) {E : Type*} [MeasurableSpace E] {V : Path d → E}
    (hV : Measurable[pathFiltration d s] V) :
    W.map (fun γ : Path d => (V γ, γ u - γ s)) =
      (W.map V).prod (W.map (pathPosition (u - s))) := by
  have := hW.1
  have hZ := measurable_increment (d := d) s u
  have hV' : Measurable V := hV.mono ((pathFiltration d).le s) le_rfl
  have hind : IndepFun V (fun γ : Path d => γ u - γ s) W :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_left (indep_pathFiltration_increment hW hsu) hV.comap_le)
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hV'.aemeasurable hZ.aemeasurable).mp hind
  rwa [map_increment_brownian hW hsu] at hlaw

/-- The conditioning identity of `integral_past_increment_brownian` for integrable functions. -/
theorem integral_past_increment_brownian_of_integrable {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) {s u : ℝ≥0} (hsu : s ≤ u) {E : Type*}
    [MeasurableSpace E] {V : Path d → E} (hV : Measurable[pathFiltration d s] V)
    {F : E × Vec d → ℝ} (hF : Measurable F)
    (hFi : Integrable F ((W.map V).prod (W.map (pathPosition (u - s))))) :
    ∫ γ, F (V γ, γ u - γ s) ∂W =
      ∫ γ, (∫ z, F (V γ, z) ∂(W.map (pathPosition (u - s)))) ∂W := by
  have := hW.1
  have hZ := measurable_increment (d := d) s u
  have hV' : Measurable V := hV.mono ((pathFiltration d).le s) le_rfl
  have hlaw := map_past_increment_prod hW hsu hV
  have hG : StronglyMeasurable fun e : E => ∫ z, F (e, z) ∂(W.map (pathPosition (u - s))) :=
    hF.stronglyMeasurable.integral_prod_right'
  rw [← integral_map (f := F) (hV'.prodMk hZ).aemeasurable hF.aestronglyMeasurable, hlaw,
    integral_prod F hFi, integral_map hV'.aemeasurable hG.aestronglyMeasurable]

end EinsteinFull.StroockVaradhan
