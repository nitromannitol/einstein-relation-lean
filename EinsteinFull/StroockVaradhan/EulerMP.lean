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

/-- The generator with the coefficients `(σ(ξ) σ(ξ)ᵀ, β(ξ))` frozen at `ξ`. -/
noncomputable def frozenGen (σ : Vec d → Mat d) (β : Vec d → Vec d) (ξ : Vec d) (f : Vec d → ℝ)
    (y : Vec d) : ℝ :=
  External.Draft.svGenerator (fun _ => σ ξ * (σ ξ).transpose) (fun _ => β ξ) f y

theorem measurable_frozenGen {σ : Vec d → Mat d} {β : Vec d → Vec d} (hσ : Measurable σ)
    (hβ : Measurable β) {f : Vec d → ℝ} {m : ℝ} (hf : BoundedC2 m f) :
    Measurable fun q : Vec d × Vec d => frozenGen σ β q.1 f q.2 := by
  have e : (fun q : Vec d × Vec d => frozenGen σ β q.1 f q.2) = fun q =>
      (1 / 2 : ℝ) * ∑ i, ∑ j, (∑ l, σ q.1 i l * σ q.1 j l) * D2 f i j q.2 +
        ∑ i, β q.1 i * D1 f i q.2 :=
    funext fun q => svGenerator_const_apply (σ q.1) (β q.1) f q.2
  have hσe : ∀ i l, Measurable fun q : Vec d × Vec d => σ q.1 i l := fun i l =>
    (continuous_id.matrix_elem i l).measurable.comp (hσ.comp measurable_fst)
  have hβe : ∀ i, Measurable fun q : Vec d × Vec d => β q.1 i := fun i =>
    (measurable_pi_apply i).comp (hβ.comp measurable_fst)
  rw [e]
  refine (measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _
    fun j _ => (Finset.measurable_sum _ fun l _ => (hσe i l).mul (hσe j l)).mul
      ((hf.continuous_D2' i j).measurable.comp measurable_snd))).add
    (Finset.measurable_sum _ fun i _ => (hβe i).mul
      ((hf.continuous_D1 i).measurable.comp measurable_snd))

theorem abs_frozenGen_le {σ : Vec d → Mat d} {β : Vec d → Vec d} {Mσ Mβ : ℝ}
    (hσb : ∀ y i j, |σ y i j| ≤ Mσ) (hβb : ∀ y i, |β y i| ≤ Mβ) {f : Vec d → ℝ} {m : ℝ}
    (hf : BoundedC2 m f) (ξ y : Vec d) :
    |frozenGen σ β ξ f y| ≤ ((1 / 2) * (d * (d * (d * (Mσ * Mσ)))) + d * Mβ) * m := by
  have hm := hf.nonneg
  have h1 := abs_svGenerator_const_le (σ ξ) (β ξ) hf y
  refine h1.trans ?_
  have hS : ∀ i j : Fin d, |∑ l, σ ξ i l * σ ξ j l| ≤ d * (Mσ * Mσ) := fun i j => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l, |σ ξ i l * σ ξ j l| ≤ ∑ _l : Fin d, Mσ * Mσ := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]
          exact mul_le_mul (hσb _ _ _) (hσb _ _ _) (abs_nonneg _)
            ((abs_nonneg _).trans (hσb ξ i l))
      _ = d * (Mσ * Mσ) := by simp
  have h2 : ∑ i : Fin d, ∑ j : Fin d, |∑ l, σ ξ i l * σ ξ j l| * m ≤
      d * (d * (d * (Mσ * Mσ))) * m := by
    calc ∑ i : Fin d, ∑ j : Fin d, |∑ l, σ ξ i l * σ ξ j l| * m ≤
          ∑ _i : Fin d, ∑ _j : Fin d, d * (Mσ * Mσ) * m :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hS i j) hm
      _ = d * (d * (d * (Mσ * Mσ))) * m := by simp; ring
  have h3 : ∑ i, |β ξ i| * m ≤ d * Mβ * m := by
    calc ∑ i, |β ξ i| * m ≤ ∑ _i : Fin d, Mβ * m :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hβb _ _) hm
      _ = d * Mβ * m := by simp; ring
  nlinarith

variable {h : ℝ≥0} {σ : Vec d → Mat d} {β : Vec d → Vec d}

/-- The Markov property of the Euler path on a window inside one step. -/
theorem setIntegral_euler_window_markov {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    (hσ : Measurable σ) (hβ : Measurable β) {j k : ℕ} (hjk : j ≤ k) (x : Vec d) {s r : ℝ≥0}
    (hjs : (j : ℝ≥0) * h ≤ s) (hsr : s ≤ r) (hr : j < k → r ≤ ((j + 1 : ℕ) : ℝ≥0) * h)
    {B : Set (Path d)} (hB : MeasurableSet[pathFiltration d s] B) {g : Vec d × Vec d → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ q, |g q| ≤ C) :
    ∫ γ in B, g (eulerNode h σ β j x γ, eulerPath h σ β k x γ r) ∂W =
      ∫ γ in B, gaff (σ (eulerNode h σ β j x γ)) (β (eulerNode h σ β j x γ)) ((r : ℝ) - s)
        (fun y => g (eulerNode h σ β j x γ, y)) (eulerPath h σ β k x γ s) ∂W := by
  have hmv : Measurable fun p : Mat d × Vec d => p.1.mulVec p.2 :=
    (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable
  have hξ : Measurable[pathFiltration d s] fun γ : Path d => eulerNode h σ β j x γ :=
    (measurable_eulerNode hσ hβ j x).mono ((pathFiltration d).mono hjs) le_rfl
  have hY : Measurable[pathFiltration d s] fun γ : Path d => eulerPath h σ β k x γ s :=
    measurable_eulerPath_apply hσ hβ x k s
  have hV : Measurable[pathFiltration d s] fun γ : Path d =>
      (eulerNode h σ β j x γ, eulerPath h σ β k x γ s) := by
    let : MeasurableSpace (Path d) := pathFiltration d s
    exact hξ.prodMk hY
  set Ψ : (Vec d × Vec d) × Vec d → ℝ := fun q =>
    g (q.1.1, q.1.2 + (σ q.1.1).mulVec q.2 + ((r : ℝ) - s) • β q.1.1) with hΨdef
  have hΨ : Measurable Ψ :=
    hg.comp ((measurable_fst.comp measurable_fst).prodMk (((measurable_snd.comp measurable_fst).add
      (hmv.comp ((hσ.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))).add
      (Measurable.smul (f := fun _ => ((r : ℝ) - s)) measurable_const
        (hβ.comp (measurable_fst.comp measurable_fst)))))
  have hmk := setIntegral_param_markov hW hsr hB hV hΨ (fun q => hC _)
  have hBm : MeasurableSet B := (pathFiltration d).le s _ hB
  have e1 : ∫ γ in B, g (eulerNode h σ β j x γ, eulerPath h σ β k x γ r) ∂W =
      ∫ γ in B, Ψ ((eulerNode h σ β j x γ, eulerPath h σ β k x γ s), γ r - γ s) ∂W := by
    refine setIntegral_congr_fun hBm fun γ _ => ?_
    rw [hΨdef]
    simp only
    rw [eulerPath_window hjk hjs hsr hr x γ]
  rw [e1, hmk]
  refine setIntegral_congr_fun hBm fun γ _ => ?_
  unfold gaff
  rw [hΨdef, NNReal.coe_sub hsr]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  congr 2
  ext i
  simp only [Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end EinsteinFull.StroockVaradhan
