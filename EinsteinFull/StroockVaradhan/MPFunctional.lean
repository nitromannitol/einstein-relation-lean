import EinsteinFull.StroockVaradhan.EulerKolmogorov

/-!
# Continuity of the martingale functional on path space

For a continuous bounded generator value `g`, the map
`η ↦ f(η t) - f(η s) - ∫ₛᵗ g(η u) du` is continuous on the path space with the compact-open
topology, so its products with bounded continuous weights are bounded continuous functions; their
integrals are continuous for the weak topology of probability measures. At a cluster point of a
sequence of laws, an integral that tends to zero along the sequence vanishes.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem continuous_timeIntegral_path {g : Vec d → ℝ} (hg : Continuous g) (a b : ℝ) :
    Continuous fun η : Path d => ∫ u in a..b, g (η u.toNNReal) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ a b
  exact hg.comp (continuous_eval.comp (continuous_fst.prodMk
    (continuous_real_toNNReal.comp continuous_snd)))

/-- The martingale functional along a path. -/
noncomputable def mpFunctional (f g : Vec d → ℝ) (s t : ℝ≥0) (η : Path d) : ℝ :=
  f (η t) - f (η s) - ∫ u in (s : ℝ)..(t : ℝ), g (η u.toNNReal)

theorem continuous_mpFunctional {f g : Vec d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (s t : ℝ≥0) : Continuous (mpFunctional f g s t) :=
  ((hf.comp (continuous_eval_const t)).sub (hf.comp (continuous_eval_const s))).sub
    (continuous_timeIntegral_path hg s t)

theorem abs_mpFunctional_le {f g : Vec d → ℝ} {Cf Cg : ℝ} (hCf : ∀ y, |f y| ≤ Cf)
    (hCg : ∀ y, |g y| ≤ Cg) {s t : ℝ≥0} (hst : s ≤ t) (η : Path d) :
    |mpFunctional f g s t η| ≤ Cf + Cf + Cg * ((t : ℝ) - s) := by
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have h1 : ‖∫ u in (s : ℝ)..(t : ℝ), g (η u.toNNReal)‖ ≤ Cg * |(t : ℝ) - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => by
      rw [Real.norm_eq_abs]; exact hCg _
  rw [abs_of_nonneg (by linarith)] at h1
  rw [← Real.norm_eq_abs]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) h1)
  · rw [Real.norm_eq_abs]; exact hCf _
  · rw [Real.norm_eq_abs]; exact hCf _

/-- The martingale functional weighted by a bounded continuous function, as a bounded continuous
function on paths. -/
noncomputable def mpWeighted {f g : Vec d → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Cf Cg : ℝ} (hCf : ∀ y, |f y| ≤ Cf) (hCg : ∀ y, |g y| ≤ Cg) {s t : ℝ≥0} (hst : s ≤ t)
    (H : Path d →ᵇ ℝ) : Path d →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun η => H η * mpFunctional f g s t η, H.continuous.mul (continuous_mpFunctional hf hg s t)⟩
    (2 * (‖H‖ * (Cf + Cf + Cg * ((t : ℝ) - s)))) fun η ζ => by
      have hb : ∀ ξ : Path d, |H ξ * mpFunctional f g s t ξ| ≤ ‖H‖ * (Cf + Cf + Cg * ((t : ℝ) - s)) :=
        fun ξ => by
          rw [abs_mul]
          exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact H.norm_coe_le_norm ξ)
            (abs_mpFunctional_le hCf hCg hst ξ) (abs_nonneg _) (norm_nonneg _)
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      calc |H η * mpFunctional f g s t η - H ζ * mpFunctional f g s t ζ|
          ≤ |H η * mpFunctional f g s t η| + |H ζ * mpFunctional f g s t ζ| := abs_sub _ _
        _ ≤ _ := by linarith [hb η, hb ζ]

@[simp] theorem mpWeighted_apply {f g : Vec d → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Cf Cg : ℝ} (hCf : ∀ y, |f y| ≤ Cf) (hCg : ∀ y, |g y| ≤ Cg) {s t : ℝ≥0} (hst : s ≤ t)
    (H : Path d →ᵇ ℝ) (η : Path d) :
    mpWeighted hf hg hCf hCg hst H η = H η * mpFunctional f g s t η := rfl

/-- At a cluster point of a sequence of probability measures, the integral of a bounded
continuous function is a cluster value of the integrals; if these tend to zero, it vanishes. -/
theorem integral_eq_zero_of_mapClusterPt {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {P : ProbabilityMeasure X} {Pn : ℕ → ProbabilityMeasure X}
    (hP : MapClusterPt P atTop Pn) (Φ : X →ᵇ ℝ)
    (hlim : Tendsto (fun n => ∫ x, Φ x ∂(Pn n : Measure X)) atTop (𝓝 0)) :
    ∫ x, Φ x ∂(P : Measure X) = 0 := by
  have hc : Continuous fun μ : ProbabilityMeasure X => ∫ x, Φ x ∂(μ : Measure X) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction Φ
  have h1 : MapClusterPt (∫ x, Φ x ∂(P : Measure X)) atTop
      (fun n => ∫ x, Φ x ∂(Pn n : Measure X)) :=
    hP.continuousAt_comp hc.continuousAt
  have h2 : (𝓝 (∫ x, Φ x ∂(P : Measure X)) ⊓
      map (fun n => ∫ x, Φ x ∂(Pn n : Measure X)) atTop).NeBot := h1
  exact eq_of_nhds_neBot (Filter.NeBot.mono h2 (inf_le_inf_left _ hlim))

end EinsteinFull.StroockVaradhan
