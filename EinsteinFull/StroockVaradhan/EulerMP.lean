import EinsteinFull.StroockVaradhan.EulerScheme
import EinsteinFull.StroockVaradhan.BrownianIndependence

/-!
# The frozen martingale identity for the Euler scheme

On a window `[s, t]` inside one step of the Euler scheme, the Euler path moves as
`X_s + σ(ξⱼ)(γ_u - γ_s) + (u - s) β(ξⱼ)` with `ξⱼ` the position at the last grid time, which is a
past variable. Conditioning on the past through the independence of the increment from the path
filtration and using the time derivative of `gaff`, the compensated increment
`f(X_t) - f(X_s) - ∫ₛᵗ L_{ξⱼ} f(X_u) du` has zero integral over every past event, where `L_ξ` is
the generator with the coefficients `(σ(ξ) σ(ξ)ᵀ, β(ξ))` frozen at `ξ`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The Markov property for a function of a past variable and an increment. -/
theorem setIntegral_param_markov {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    {s u : ℝ≥0} (hsu : s ≤ u) {B : Set (Path d)} (hB : MeasurableSet[pathFiltration d s] B)
    {E : Type*} [MeasurableSpace E] {V : Path d → E} (hV : Measurable[pathFiltration d s] V)
    {Ψ : E × Vec d → ℝ} (hΨ : Measurable Ψ) {C : ℝ} (hC : ∀ p, |Ψ p| ≤ C) :
    ∫ γ in B, Ψ (V γ, γ u - γ s) ∂W =
      ∫ γ in B, (∫ z, Ψ (V γ, Real.sqrt ((u - s : ℝ≥0) : ℝ) • z) ∂stdGauss d) ∂W := by
  have := hW.1
  have hBm : MeasurableSet B := (pathFiltration d).le s _ hB
  have hI : Measurable[pathFiltration d s] (B.indicator fun _ : Path d => (1 : ℝ)) :=
    measurable_const.indicator hB
  have hV' : Measurable[pathFiltration d s] fun γ : Path d => (B.indicator (fun _ => (1 : ℝ)) γ,
      V γ) := by
    let : MeasurableSpace (Path d) := pathFiltration d s
    exact hI.prodMk hV
  set F : (ℝ × E) × Vec d → ℝ := fun q => max (-1) (min 1 q.1.1) * Ψ (q.1.2, q.2) with hFdef
  have hFm : Measurable F :=
    (measurable_const.max (measurable_const.min (measurable_fst.comp measurable_fst))).mul
      (hΨ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hFb : ∀ q, |F q| ≤ C := fun q => by
    rw [hFdef, abs_mul]
    have h1 : |max (-1) (min 1 q.1.1)| ≤ 1 := by
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    calc |max (-1) (min 1 q.1.1)| * |Ψ (q.1.2, q.2)| ≤ 1 * C :=
          mul_le_mul h1 (hC _) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have hind : ∀ γ : Path d, max (-1) (min 1 (B.indicator (fun _ => (1 : ℝ)) γ)) =
      B.indicator (fun _ => (1 : ℝ)) γ := fun γ => by
    by_cases hγ : γ ∈ B <;> simp [hγ]
  have hkey := integral_past_increment_brownian hW hsu hV' hFm hFb
  rw [← integral_indicator hBm, ← integral_indicator hBm]
  have e1 : (B.indicator fun γ => Ψ (V γ, γ u - γ s)) =
      fun γ => F ((B.indicator (fun _ => (1 : ℝ)) γ, V γ), γ u - γ s) := by
    funext γ
    rw [hFdef]
    simp only
    rw [hind]
    by_cases hγ : γ ∈ B <;> simp [hγ]
  rw [e1, hkey, map_pathPosition_brownian hW]
  refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
  dsimp only
  rw [integral_map (f := fun z => F ((B.indicator (fun _ => (1 : ℝ)) γ, V γ), z))
    (measurable_const_smul _).aemeasurable
    (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
  simp only [hFdef]
  rw [hind, integral_const_mul]
  by_cases hγ : γ ∈ B <;> simp [hγ]

end EinsteinFull.StroockVaradhan
