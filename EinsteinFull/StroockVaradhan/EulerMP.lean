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

theorem measurable_gaff_param (hσ : Measurable σ) (hβ : Measurable β) {g : Vec d × Vec d → ℝ}
    (hg : Measurable g) :
    Measurable fun p : ℝ × (Vec d × Vec d) =>
      gaff (σ p.2.1) (β p.2.1) p.1 (fun y => g (p.2.1, y)) p.2.2 := by
  have hmv : Measurable fun p : Mat d × Vec d => p.1.mulVec p.2 :=
    (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable
  have h1 : Measurable fun q : (ℝ × (Vec d × Vec d)) × Vec d => g (q.1.2.1,
      q.1.2.2 + q.1.1 • β q.1.2.1 + Real.sqrt q.1.1 • (σ q.1.2.1).mulVec q.2) := by
    have hξ : Measurable fun q : (ℝ × (Vec d × Vec d)) × Vec d => q.1.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_fst)
    have hy : Measurable fun q : (ℝ × (Vec d × Vec d)) × Vec d => q.1.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_fst)
    have hr : Measurable fun q : (ℝ × (Vec d × Vec d)) × Vec d => q.1.1 :=
      measurable_fst.comp measurable_fst
    exact hg.comp (hξ.prodMk ((hy.add (hr.smul (hβ.comp hξ))).add
      ((Real.continuous_sqrt.measurable.comp hr).smul
        (hmv.comp ((hσ.comp hξ).prodMk measurable_snd)))))
  unfold gaff
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

/-- The frozen martingale identity of the Euler scheme on a window inside one step. -/
theorem setIntegral_euler_window {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ} (hσb : ∀ y i j, |σ y i j| ≤ Mσ)
    (hβb : ∀ y i, |β y i| ≤ Mβ) {j k : ℕ} (hjk : j ≤ k) (x : Vec d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) {s t : ℝ≥0}
    (hjs : (j : ℝ≥0) * h ≤ s) (hst : s ≤ t) (ht : j < k → t ≤ ((j + 1 : ℕ) : ℝ≥0) * h)
    {B : Set (Path d)} (hB : MeasurableSet[pathFiltration d s] B) :
    ∫ γ in B, (f (eulerPath h σ β k x γ t) - f (eulerPath h σ β k x γ s) -
      ∫ u in Ioc (s : ℝ) t, frozenGen σ β (eulerNode h σ β j x γ) f
        (eulerPath h σ β k x γ u.toNNReal)) ∂W = 0 := by
  have := hW.1
  obtain ⟨m, hm⟩ := (allDerivBounded_of_hasCompactSupport hf hc).boundedC2
  set K : ℝ := ((1 / 2) * (d * (d * (d * (Mσ * Mσ)))) + d * Mβ) * m with hK
  have hLb : ∀ ξ y, |frozenGen σ β ξ f y| ≤ K := fun ξ y => abs_frozenGen_le hσb hβb hm ξ y
  have hLm := measurable_frozenGen hσ hβ hm
  have hBm : MeasurableSet B := (pathFiltration d).le s _ hB
  have hfb : ∀ y, |f y| ≤ m := hm.abs_le
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hXm : Measurable (eulerPath h σ β k x) := measurable_eulerPath hσ hβ k x
  have hξm : Measurable (eulerNode h σ β j x) :=
    (measurable_eulerNode hσ hβ j x).mono ((pathFiltration d).le _) le_rfl
  have hfm : ∀ r : ℝ≥0, Measurable fun γ : Path d => f (eulerPath h σ β k x γ r) := fun r =>
    hf.continuous.measurable.comp ((continuous_eval_const r).measurable.comp hXm)
  have hfi : ∀ r : ℝ≥0, IntegrableOn (fun γ : Path d => f (eulerPath h σ β k x γ r)) B W :=
    fun r => ((integrable_const m).mono' (hfm r).aestronglyMeasurable
      (Filter.Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact hfb _)).integrableOn
  have hYm : Measurable fun γ : Path d => eulerPath h σ β k x γ s :=
    (continuous_eval_const s).measurable.comp hXm
  have hgf : Measurable fun q : Vec d × Vec d => f q.2 := hf.continuous.measurable.comp measurable_snd
  have hhm : Measurable fun γ : Path d => gaff (σ (eulerNode h σ β j x γ))
      (β (eulerNode h σ β j x γ)) ((t : ℝ) - s) (fun y => f y) (eulerPath h σ β k x γ s) :=
    (measurable_gaff_param hσ hβ hgf).comp (measurable_const.prodMk (hξm.prodMk hYm))
  have hhi : IntegrableOn (fun γ : Path d => gaff (σ (eulerNode h σ β j x γ))
      (β (eulerNode h σ β j x γ)) ((t : ℝ) - s) (fun y => f y) (eulerPath h σ β k x γ s)) B W :=
    ((integrable_const m).mono' hhm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun γ => by
        rw [Real.norm_eq_abs]; exact abs_gaff_le _ _ hfb _ _)).integrableOn
  obtain ⟨G, hGdef⟩ : ∃ G : Path d × ℝ → ℝ, G = (fun q : Vec d × Vec d => frozenGen σ β q.1 f q.2) ∘
      (fun p : Path d × ℝ => (eulerNode h σ β j x p.1, eulerPath h σ β k x p.1 p.2.toNNReal)) :=
    ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hGdef]
    refine hLm.comp ((hξm.comp measurable_fst).prodMk ?_)
    exact continuous_eval.measurable.comp ((hXm.comp measurable_fst).prodMk
      (measurable_real_toNNReal.comp measurable_snd))
  have hGb : ∀ q, ‖G q‖ ≤ K := fun q => by
    rw [hGdef, Function.comp_apply, Real.norm_eq_abs]
    exact hLb _ _
  obtain ⟨H, hHdef⟩ : ∃ H : Path d × ℝ → ℝ, H = (fun p : ℝ × (Vec d × Vec d) =>
      gaff (σ p.2.1) (β p.2.1) p.1 (fun y => frozenGen σ β p.2.1 f y) p.2.2) ∘
      (fun q : Path d × ℝ => (q.2 - (s : ℝ), (eulerNode h σ β j x q.1,
        eulerPath h σ β k x q.1 s))) := ⟨_, rfl⟩
  have hHm : Measurable H := by
    rw [hHdef]
    exact (measurable_gaff_param hσ hβ hLm).comp ((measurable_snd.sub measurable_const).prodMk
      ((hξm.comp measurable_fst).prodMk (hYm.comp measurable_fst)))
  have hHb : ∀ q, ‖H q‖ ≤ K := fun q => by
    rw [hHdef, Function.comp_apply, Real.norm_eq_abs]
    exact abs_gaff_le _ _ (hLb _) _ _
  have hGi : Integrable G ((W.restrict B).prod (volume.restrict (Ioc (s : ℝ) t))) :=
    (integrable_const _).mono' hGm.aestronglyMeasurable (Filter.Eventually.of_forall hGb)
  have hHi : Integrable H ((W.restrict B).prod (volume.restrict (Ioc (s : ℝ) t))) :=
    (integrable_const _).mono' hHm.aestronglyMeasurable (Filter.Eventually.of_forall hHb)
  have hIi : IntegrableOn (fun γ : Path d => ∫ u in Ioc (s : ℝ) t, frozenGen σ β
      (eulerNode h σ β j x γ) f (eulerPath h σ β k x γ u.toNNReal)) B W := by
    have h1 := hGi.integral_prod_left
    rw [hGdef] at h1
    exact h1
  have hswap : ∫ γ in B, (∫ u in Ioc (s : ℝ) t, frozenGen σ β (eulerNode h σ β j x γ) f
        (eulerPath h σ β k x γ u.toNNReal)) ∂W =
      ∫ γ in B, (gaff (σ (eulerNode h σ β j x γ)) (β (eulerNode h σ β j x γ)) ((t : ℝ) - s)
        (fun y => f y) (eulerPath h σ β k x γ s) - f (eulerPath h σ β k x γ s)) ∂W := by
    have e1 := integral_integral_swap (f := fun γ u => G (γ, u)) hGi
    have e2 := integral_integral_swap (f := fun γ u => H (γ, u)) hHi
    simp only [hGdef, hHdef, Function.comp_apply] at e1 e2
    rw [e1]
    have e3 : ∫ u in Ioc (s : ℝ) t, ∫ γ in B, frozenGen σ β (eulerNode h σ β j x γ) f
          (eulerPath h σ β k x γ u.toNNReal) ∂W =
        ∫ u in Ioc (s : ℝ) t, ∫ γ in B, gaff (σ (eulerNode h σ β j x γ))
          (β (eulerNode h σ β j x γ)) (u - s) (fun y => frozenGen σ β (eulerNode h σ β j x γ) f y)
            (eulerPath h σ β k x γ s) ∂W := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hu0 : (0 : ℝ) ≤ u := (NNReal.coe_nonneg s).trans hu.1.le
      have hsu : s ≤ u.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu0]
        exact hu.1.le
      have hut : u.toNNReal ≤ t := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu0]
        exact hu.2
      have hmk := setIntegral_euler_window_markov hW hσ hβ hjk x hjs hsu
        (fun hlt => hut.trans (ht hlt)) hB hLm (fun q => hLb q.1 q.2)
      rw [hmk, Real.coe_toNNReal u hu0]
    rw [e3, ← e2]
    refine setIntegral_congr_fun hBm fun γ _ => ?_
    have hT : (0 : ℝ) ≤ (t : ℝ) - s := by linarith
    rw [← intervalIntegral.integral_of_le hst',
      intervalIntegral.integral_comp_sub_right (fun r => gaff (σ (eulerNode h σ β j x γ))
        (β (eulerNode h σ β j x γ)) r (fun y => frozenGen σ β (eulerNode h σ β j x γ) f y)
          (eulerPath h σ β k x γ s)), sub_self]
    exact integral_gaff_gen (σ (eulerNode h σ β j x γ)) (β (eulerNode h σ β j x γ)) hm _ hT
  have hmarkov : ∫ γ in B, f (eulerPath h σ β k x γ t) ∂W =
      ∫ γ in B, gaff (σ (eulerNode h σ β j x γ)) (β (eulerNode h σ β j x γ)) ((t : ℝ) - s)
        (fun y => f y) (eulerPath h σ β k x γ s) ∂W :=
    setIntegral_euler_window_markov hW hσ hβ hjk x hjs hst ht hB hgf (fun q => hfb q.2)
  have h12 : IntegrableOn (fun γ : Path d => f (eulerPath h σ β k x γ t) -
      f (eulerPath h σ β k x γ s)) B W := (hfi t).sub (hfi s)
  rw [integral_sub h12 hIi, integral_sub (hfi t) (hfi s), hswap,
    integral_sub hhi (hfi s), hmarkov]
  ring

end EinsteinFull.StroockVaradhan
