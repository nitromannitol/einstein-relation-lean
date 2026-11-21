import EinsteinFull.StroockVaradhan.MPFunctional

/-!
# The error of freezing the coefficients

For uniformly continuous coefficients `a = σ σᵀ` and `β`, the generator frozen at `ξ` differs from
the generator at `y` by at most `ε` once `ξ` is `δ`-close to `y`. Along an Euler path the frozen
position `ξ` is the position at the last grid time, which by the fourth moment bound is `δ`-close
to the current position outside an event of probability `O(h² / δ⁴)`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Uniformity BoundedContinuousFunction

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ} {σ : Vec d → Mat d} {β : Vec d → Vec d}

/-- The frozen generator is uniformly close to the true generator for nearby freezing points. -/
theorem exists_frozenGen_close (hσu : ∀ i j, UniformContinuous fun y => (σ y * (σ y).transpose) i j)
    (hβu : ∀ i, UniformContinuous fun y => β y i) {f : Vec d → ℝ} {m : ℝ} (hf : BoundedC2 m f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ξ y : Vec d, dist ξ y < δ → |frozenGen σ β ξ f y - frozenGen σ β y f y| ≤ ε := by
  have hm := hf.nonneg
  set c : ℝ := (1 / 2) * (d * (d * m)) + d * m + 1 with hc
  have hc0 : 0 < c := by positivity
  set ε' : ℝ := ε / c with hε'
  have hε'0 : 0 < ε' := div_pos hε hc0
  have hA : ∀ᶠ p in 𝓤 (Vec d), ∀ i j, |(σ p.1 * (σ p.1).transpose) i j -
      (σ p.2 * (σ p.2).transpose) i j| < ε' := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    have h := Metric.uniformContinuous_iff.mp (hσu i j) ε' hε'0
    obtain ⟨δ, hδ, hδ'⟩ := h
    filter_upwards [Metric.dist_mem_uniformity hδ] with p hp
    have := hδ' hp
    rwa [Real.dist_eq] at this
  have hB : ∀ᶠ p in 𝓤 (Vec d), ∀ i, |β p.1 i - β p.2 i| < ε' := by
    refine Filter.eventually_all.mpr fun i => ?_
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.mp (hβu i) ε' hε'0
    filter_upwards [Metric.dist_mem_uniformity hδ] with p hp
    have := hδ' hp
    rwa [Real.dist_eq] at this
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_uniformity_dist.mp (hA.and hB)
  refine ⟨δ, hδ, fun ξ y hξy => ?_⟩
  obtain ⟨hAξ, hBξ⟩ := hδU hξy
  unfold frozenGen
  rw [svGenerator_const_apply, svGenerator_const_apply]
  have e : ∀ (S : Mat d) (i j : Fin d), ∑ l, S i l * S j l = (S * S.transpose) i j := by
    intro S i j
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [e]
  have h1 : |(1 / 2 : ℝ) * ∑ i, ∑ j, (σ ξ * (σ ξ).transpose) i j * D2 f i j y -
      (1 / 2 : ℝ) * ∑ i, ∑ j, (σ y * (σ y).transpose) i j * D2 f i j y| ≤
      (1 / 2) * (d * (d * (ε' * m))) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j, (σ ξ * (σ ξ).transpose) i j * D2 f i j y -
          ∑ j, (σ y * (σ y).transpose) i j * D2 f i j y|
        ≤ ∑ _i : Fin d, (d * (ε' * m)) := Finset.sum_le_sum fun i _ => by
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j, |(σ ξ * (σ ξ).transpose) i j * D2 f i j y -
                (σ y * (σ y).transpose) i j * D2 f i j y|
              ≤ ∑ _j : Fin d, ε' * m := Finset.sum_le_sum fun j _ => by
                rw [← sub_mul, abs_mul]
                exact mul_le_mul (hAξ i j).le (hf.abs_D2_le i j y) (abs_nonneg _) hε'0.le
            _ = d * (ε' * m) := by simp
      _ = d * (d * (ε' * m)) := by simp
  have h2 : |∑ i, β ξ i * D1 f i y - ∑ i, β y i * D1 f i y| ≤ d * (ε' * m) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |β ξ i * D1 f i y - β y i * D1 f i y| ≤ ∑ _i : Fin d, ε' * m :=
          Finset.sum_le_sum fun i _ => by
            rw [← sub_mul, abs_mul]
            exact mul_le_mul (hBξ i).le (hf.abs_D1_le i y) (abs_nonneg _) hε'0.le
      _ = d * (ε' * m) := by simp
  have h3 : (1 / 2) * (d * (d * (ε' * m))) + d * (ε' * m) ≤ ε := by
    have : ε' * c = ε := by rw [hε']; field_simp
    nlinarith [mul_nonneg hε'0.le hm]
  calc |(1 / 2 : ℝ) * ∑ i, ∑ j, (σ ξ * (σ ξ).transpose) i j * D2 f i j y +
        ∑ i, β ξ i * D1 f i y - ((1 / 2 : ℝ) * ∑ i, ∑ j, (σ y * (σ y).transpose) i j *
          D2 f i j y + ∑ i, β y i * D1 f i y)|
      ≤ |(1 / 2 : ℝ) * ∑ i, ∑ j, (σ ξ * (σ ξ).transpose) i j * D2 f i j y -
          (1 / 2 : ℝ) * ∑ i, ∑ j, (σ y * (σ y).transpose) i j * D2 f i j y| +
        |∑ i, β ξ i * D1 f i y - ∑ i, β y i * D1 f i y| := by
        rw [show (1 / 2 : ℝ) * ∑ i, ∑ j, (σ ξ * (σ ξ).transpose) i j * D2 f i j y +
          ∑ i, β ξ i * D1 f i y - ((1 / 2 : ℝ) * ∑ i, ∑ j, (σ y * (σ y).transpose) i j *
            D2 f i j y + ∑ i, β y i * D1 f i y) =
          ((1 / 2 : ℝ) * ∑ i, ∑ j, (σ ξ * (σ ξ).transpose) i j * D2 f i j y -
            (1 / 2 : ℝ) * ∑ i, ∑ j, (σ y * (σ y).transpose) i j * D2 f i j y) +
          (∑ i, β ξ i * D1 f i y - ∑ i, β y i * D1 f i y) by ring]
        exact abs_add_le _ _
    _ ≤ (1 / 2) * (d * (d * (ε' * m))) + d * (ε' * m) := add_le_add h1 h2
    _ ≤ ε := h3

variable {h : ℝ≥0}

/-- Chebyshev's inequality for Euler increments. -/
theorem measureReal_dist_ge_euler_le {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ} (hσ0 : 0 ≤ Mσ)
    (hσb : ∀ y i j, |σ y i j| ≤ Mσ) (hβb : ∀ y i, |β y i| ≤ Mβ) (hh : 0 < h) (k : ℕ)
    (x : Vec d) {r u : ℝ≥0} (hru : r ≤ u) {δ : ℝ} (hδ : 0 < δ) :
    W.real {γ | δ ≤ dist (eulerPath h σ β k x γ r) (eulerPath h σ β k x γ u)} ≤
      d * (8 * eulerMomentConst d Mσ * ((u : ℝ) - r) ^ 2 + 8 * (Mβ * ((u : ℝ) - r)) ^ 4) /
        δ ^ 4 := by
  have := hW.1
  set B : ℝ := d * (8 * eulerMomentConst d Mσ * ((u : ℝ) - r) ^ 2 +
    8 * (Mβ * ((u : ℝ) - r)) ^ 4) with hB
  have hB0 : 0 ≤ B := by
    have := eulerMomentConst_nonneg d Mσ
    positivity
  have hXm : ∀ q, Measurable fun γ : Path d => eulerPath h σ β k x γ q := fun q =>
    (measurable_eulerPath_apply hσ hβ x k q).mono ((pathFiltration d).le q) le_rfl
  have hfm : Measurable fun γ : Path d =>
      edist (eulerPath h σ β k x γ r) (eulerPath h σ β k x γ u) ^ (4 : ℝ) :=
    ((hXm r).edist (hXm u)).pow_const _
  have hsub : {γ | δ ≤ dist (eulerPath h σ β k x γ r) (eulerPath h σ β k x γ u)} ⊆
      {γ | ENNReal.ofReal (δ ^ 4) ≤
        edist (eulerPath h σ β k x γ r) (eulerPath h σ β k x γ u) ^ (4 : ℝ)} := by
    intro γ hγ
    simp only [Set.mem_ofPred_eq] at hγ ⊢
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ hδ.le hγ 4
  have hε : ENNReal.ofReal (δ ^ 4) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have h1 := meas_ge_le_lintegral_div (μ := W) hfm.aemeasurable hε ENNReal.ofReal_ne_top
  have h2 := lintegral_edist_eulerPath_le hW hσ hβ hσ0 hσb hβb hh k x hru
  have h3 : W {γ | δ ≤ dist (eulerPath h σ β k x γ r) (eulerPath h σ β k x γ u)} ≤
      ENNReal.ofReal (B / δ ^ 4) := by
    refine (measure_mono hsub).trans (h1.trans ?_)
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.div_le_div_right h2 _
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hB0 (by positivity)) h3

/-- The distance between the current time and the last grid time. -/
theorem sub_eulerIndex_mul_le (hh : 0 < h) {k : ℕ} {u : ℝ} (hu0 : 0 ≤ u)
    (huk : u ≤ (((k : ℝ≥0) * h : ℝ≥0) : ℝ)) :
    u - (((eulerIndex h k u : ℝ≥0) * h : ℝ≥0) : ℝ) ≤ h ∧
      (((eulerIndex h k u : ℝ≥0) * h : ℝ≥0) : ℝ) ≤ u := by
  have hh' : (0 : ℝ) < h := hh
  have hfl : ⌊u / h⌋₊ ≤ k := by
    refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ hh']
    push_cast at huk
    linarith
  have hidx : eulerIndex h k u = ⌊u / h⌋₊ := min_eq_right hfl
  rw [hidx]
  push_cast
  have h1 := Nat.floor_le (div_nonneg hu0 hh'.le)
  have h2 := Nat.lt_floor_add_one (u / h)
  rw [le_div_iff₀ hh'] at h1
  rw [div_lt_iff₀ hh'] at h2
  constructor <;> nlinarith

/-- The mean error of the frozen generator along the Euler path at a time covered by the grid. -/
theorem integral_abs_frozen_error_le {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ} (hσ0 : 0 ≤ Mσ)
    (hσb : ∀ y i j, |σ y i j| ≤ Mσ) (hβb : ∀ y i, |β y i| ≤ Mβ) (hh : 0 < h) (k : ℕ)
    (x : Vec d) {f : Vec d → ℝ} {m : ℝ} (hf : BoundedC2 m f) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hclose : ∀ ξ y : Vec d, dist ξ y < δ → |frozenGen σ β ξ f y - frozenGen σ β y f y| ≤ ε)
    {u : ℝ} (hu0 : 0 ≤ u) (huk : u ≤ (((k : ℝ≥0) * h : ℝ≥0) : ℝ)) :
    ∫ γ, |frozenGenPath h σ β k f (eulerPath h σ β k x γ) u -
        frozenGen σ β (eulerPath h σ β k x γ u.toNNReal) f (eulerPath h σ β k x γ u.toNNReal)| ∂W ≤
      ε + 2 * (((1 / 2) * (d * (d * (d * (Mσ * Mσ)))) + d * Mβ) * m) *
        (d * (8 * eulerMomentConst d Mσ * (h : ℝ) ^ 2 + 8 * (Mβ * h) ^ 4) / δ ^ 4) := by
  have := hW.1
  set K : ℝ := ((1 / 2) * (d * (d * (d * (Mσ * Mσ)))) + d * Mβ) * m with hK
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (abs_frozenGen_le hσb hβb hf 0 0)
  obtain ⟨hgap, hle⟩ := sub_eulerIndex_mul_le hh hu0 huk
  set r : ℝ≥0 := ((eulerIndex h k u : ℝ≥0) * h) with hr
  have hu' : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu0
  have hru : r ≤ u.toNNReal := by
    rw [← NNReal.coe_le_coe, hu']
    exact hle
  have hXm : ∀ q, Measurable fun γ : Path d => eulerPath h σ β k x γ q := fun q =>
    (measurable_eulerPath_apply hσ hβ x k q).mono ((pathFiltration d).le q) le_rfl
  set A : Set (Path d) := {γ | δ ≤ dist (eulerPath h σ β k x γ r)
    (eulerPath h σ β k x γ u.toNNReal)} with hA
  have hAm : MeasurableSet A :=
    measurableSet_le measurable_const ((hXm r).dist (hXm u.toNNReal))
  have hpt : ∀ γ : Path d, |frozenGenPath h σ β k f (eulerPath h σ β k x γ) u -
      frozenGen σ β (eulerPath h σ β k x γ u.toNNReal) f (eulerPath h σ β k x γ u.toNNReal)| ≤
      ε + 2 * K * A.indicator (fun _ => (1 : ℝ)) γ := by
    intro γ
    show |frozenGen σ β (eulerPath h σ β k x γ r) f (eulerPath h σ β k x γ u.toNNReal) -
      frozenGen σ β (eulerPath h σ β k x γ u.toNNReal) f (eulerPath h σ β k x γ u.toNNReal)| ≤ _
    by_cases hγ : γ ∈ A
    · rw [Set.indicator_of_mem hγ, mul_one]
      refine (abs_sub _ _).trans ?_
      have h1 := abs_frozenGen_le hσb hβb hf (eulerPath h σ β k x γ r)
        (eulerPath h σ β k x γ u.toNNReal)
      have h2 := abs_frozenGen_le hσb hβb hf (eulerPath h σ β k x γ u.toNNReal)
        (eulerPath h σ β k x γ u.toNNReal)
      linarith
    · rw [Set.indicator_of_notMem hγ, mul_zero, add_zero]
      simp only [hA, Set.mem_ofPred_eq, not_le] at hγ
      exact hclose _ _ hγ
  have hI : Integrable (fun γ : Path d => ε + 2 * K * A.indicator (fun _ => (1 : ℝ)) γ) W :=
    (integrable_const ε).add (((integrable_const (1 : ℝ)).indicator hAm).const_mul _)
  have hcheb := measureReal_dist_ge_euler_le hW hσ hβ hσ0 hσb hβb hh k x hru hδ
  have hmono : d * (8 * eulerMomentConst d Mσ * (((u.toNNReal : ℝ≥0) : ℝ) - r) ^ 2 +
      8 * (Mβ * (((u.toNNReal : ℝ≥0) : ℝ) - r)) ^ 4) / δ ^ 4 ≤
      d * (8 * eulerMomentConst d Mσ * (h : ℝ) ^ 2 + 8 * (Mβ * h) ^ 4) / δ ^ 4 := by
    rw [hu']
    have hΔ0 : 0 ≤ u - (r : ℝ) := by linarith
    have hΔ : u - (r : ℝ) ≤ h := hgap
    have hK' := eulerMomentConst_nonneg d Mσ
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
    have h2 : (u - (r : ℝ)) ^ 2 ≤ (h : ℝ) ^ 2 := pow_le_pow_left₀ hΔ0 hΔ 2
    have h4 : (Mβ * (u - (r : ℝ))) ^ 4 ≤ (Mβ * h) ^ 4 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔ0 hΔ 4) (by positivity)
    nlinarith
  calc ∫ γ, |frozenGenPath h σ β k f (eulerPath h σ β k x γ) u -
          frozenGen σ β (eulerPath h σ β k x γ u.toNNReal) f
            (eulerPath h σ β k x γ u.toNNReal)| ∂W
      ≤ ∫ γ, (ε + 2 * K * A.indicator (fun _ => (1 : ℝ)) γ) ∂W :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun γ => abs_nonneg _) hI
          (Filter.Eventually.of_forall hpt)
    _ = ε + 2 * K * W.real A := by
        rw [integral_add (integrable_const ε) (((integrable_const (1 : ℝ)).indicator hAm).const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
        congr 2
        exact integral_indicator_one hAm
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (hcheb.trans hmono) (by positivity : (0 : ℝ) ≤ 2 * K)
        linarith

/-- The martingale functional of the true generator under an Euler law is small against bounded
past weights. -/
theorem abs_integral_mpFunctional_euler_le {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ}
    (hσ0 : 0 ≤ Mσ) (hσb : ∀ y i j, |σ y i j| ≤ Mσ) (hβb : ∀ y i, |β y i| ≤ Mβ) (hh : 0 < h)
    (k : ℕ) (x : Vec d) {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    {m : ℝ} (hm : BoundedC2 m f) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hclose : ∀ ξ y : Vec d, dist ξ y < δ → |frozenGen σ β ξ f y - frozenGen σ β y f y| ≤ ε)
    {s t : ℝ≥0} (hst : s ≤ t) (htk : (t : ℝ) ≤ (((k : ℝ≥0) * h : ℝ≥0) : ℝ))
    {H : Path d → ℝ} (hH : StronglyMeasurable[pathFiltration d s] H) {CH : ℝ}
    (hCH : ∀ η, |H η| ≤ CH) :
    |∫ η, H η * mpFunctional f (fun y => frozenGen σ β y f y) s t η
        ∂(W.map (eulerPath h σ β k x))| ≤
      CH * ((t : ℝ) - s) * (ε + 2 * (((1 / 2) * (d * (d * (d * (Mσ * Mσ)))) + d * Mβ) * m) *
        (d * (8 * eulerMomentConst d Mσ * (h : ℝ) ^ 2 + 8 * (Mβ * h) ^ 4) / δ ^ 4)) := by
  have := hW.1
  set P := W.map (eulerPath h σ β k x) with hP
  have hXm : Measurable (eulerPath h σ β k x) := measurable_eulerPath hσ hβ k x
  have : IsProbabilityMeasure P :=
    ⟨by rw [hP, Measure.map_apply hXm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  set K : ℝ := ((1 / 2) * (d * (d * (d * (Mσ * Mσ)))) + d * Mβ) * m with hK
  set Bd : ℝ := ε + 2 * K * (d * (8 * eulerMomentConst d Mσ * (h : ℝ) ^ 2 + 8 * (Mβ * h) ^ 4) /
    δ ^ 4) with hBd
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hCH0 : 0 ≤ CH := (abs_nonneg _).trans (hCH 0)
  have hHm : StronglyMeasurable H := hH.mono ((pathFiltration d).le s)
  -- the error integrand
  have hGm := measurable_frozenGenPath (h := h) hσ hβ k hm
  have hgm : Measurable fun q : Path d × ℝ => frozenGen σ β (q.1 q.2.toNNReal) f (q.1 q.2.toNNReal) := by
    have he : Measurable fun q : Path d × ℝ => q.1 q.2.toNNReal :=
      continuous_eval.measurable.comp (measurable_fst.prodMk
        (measurable_real_toNNReal.comp measurable_snd))
    have e : (fun q : Path d × ℝ => frozenGen σ β (q.1 q.2.toNNReal) f (q.1 q.2.toNNReal)) =
        (fun q : Vec d × Vec d => frozenGen σ β q.1 f q.2) ∘
          (fun q : Path d × ℝ => (q.1 q.2.toNNReal, q.1 q.2.toNNReal)) := rfl
    rw [e]
    exact (measurable_frozenGen hσ hβ hm).comp (he.prodMk he)
  obtain ⟨E, hEdef⟩ : ∃ E : Path d × ℝ → ℝ, E = fun q => frozenGenPath h σ β k f q.1 q.2 -
      frozenGen σ β (q.1 q.2.toNNReal) f (q.1 q.2.toNNReal) := ⟨_, rfl⟩
  have hEm : Measurable E := by rw [hEdef]; exact hGm.sub hgm
  have hLb : ∀ ξ y, |frozenGen σ β ξ f y| ≤ K := fun ξ y => abs_frozenGen_le hσb hβb hm ξ y
  have hEb : ∀ q, |E q| ≤ 2 * K := fun q => by
    rw [hEdef]
    refine (abs_sub _ _).trans ?_
    have h1 := hLb (q.1 (((eulerIndex h k q.2 : ℝ≥0)) * h)) (q.1 q.2.toNNReal)
    have h2 := hLb (q.1 q.2.toNNReal) (q.1 q.2.toNNReal)
    show |frozenGen σ β (q.1 (((eulerIndex h k q.2 : ℝ≥0)) * h)) f (q.1 q.2.toNNReal)| +
      |frozenGen σ β (q.1 q.2.toNNReal) f (q.1 q.2.toNNReal)| ≤ 2 * K
    linarith
  have hsec : ∀ (η : Path d) (F : Path d × ℝ → ℝ), Measurable F →
      Measurable fun u : ℝ => F (η, u) := fun η F hF => hF.comp (measurable_const.prodMk measurable_id)
  have hGsec : ∀ η : Path d, IntegrableOn (fun u => frozenGenPath h σ β k f η u) (Ioc (s : ℝ) t) :=
    fun η => (integrable_const K).mono' (hsec η _ hGm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; exact abs_frozenGen_le hσb hβb hm _ _)
  have hgsec : ∀ η : Path d, IntegrableOn
      (fun u : ℝ => frozenGen σ β (η u.toNNReal) f (η u.toNNReal)) (Ioc (s : ℝ) t) :=
    fun η => (integrable_const K).mono' (hsec η _ hgm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hLb _ _)
  -- decomposition of the functional
  have hdec : ∀ η : Path d, mpFunctional f (fun y => frozenGen σ β y f y) s t η =
      (f (η t) - f (η s) - ∫ u in Ioc (s : ℝ) t, frozenGenPath h σ β k f η u) +
        ∫ u in Ioc (s : ℝ) t, E (η, u) := by
    intro η
    rw [mpFunctional, intervalIntegral.integral_of_le hst', hEdef]
    simp only
    rw [integral_sub (hGsec η) (hgsec η)]
    ring
  have hTm : Measurable fun η : Path d => ∫ u in Ioc (s : ℝ) t, E (η, u) :=
    hEm.stronglyMeasurable.integral_prod_right'.measurable
  have hTb : ∀ η : Path d, |∫ u in Ioc (s : ℝ) t, E (η, u)| ≤ 2 * K * ((t : ℝ) - s) := by
    intro η
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (s : ℝ) t)
      (f := fun u => E (η, u)) (C := 2 * K) measure_Ioc_lt_top
      (fun u _ => by rw [Real.norm_eq_abs]; exact hEb _)
    rwa [Real.volume_real_Ioc_of_le hst', Real.norm_eq_abs] at h1
  have hHT : Integrable (fun η : Path d => H η * ∫ u in Ioc (s : ℝ) t, E (η, u)) P :=
    ((integrable_const (2 * K * ((t : ℝ) - s))).mono' hTm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun η => by rw [Real.norm_eq_abs]; exact hTb η)).bdd_mul
      hHm.aestronglyMeasurable (Filter.Eventually.of_forall fun η => by
        rw [Real.norm_eq_abs]; exact hCH η)
  have hfm : ∀ r : ℝ≥0, Measurable fun η : Path d => f (η r) := fun r =>
    hf.continuous.measurable.comp (continuous_eval_const r).measurable
  have hGTm : Measurable fun η : Path d => ∫ u in Ioc (s : ℝ) t, frozenGenPath h σ β k f η u :=
    hGm.stronglyMeasurable.integral_prod_right'.measurable
  have hEF : Integrable (fun η : Path d => H η * (f (η t) - f (η s) -
      ∫ u in Ioc (s : ℝ) t, frozenGenPath h σ β k f η u)) P := by
    refine ((integrable_const (m + m + K * ((t : ℝ) - s))).mono'
      (((hfm t).sub (hfm s)).sub hGTm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η => ?_)).bdd_mul hHm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun η => by rw [Real.norm_eq_abs]; exact hCH η)
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (s : ℝ) t)
      (f := fun u => frozenGenPath h σ β k f η u) (C := K) measure_Ioc_lt_top
      (fun u _ => by rw [Real.norm_eq_abs]; exact abs_frozenGen_le hσb hβb hm _ _)
    rw [Real.volume_real_Ioc_of_le hst'] at h1
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) h1)
    · rw [Real.norm_eq_abs]; exact hm.abs_le _
    · rw [Real.norm_eq_abs]; exact hm.abs_le _
  have hzero := integral_euler_law_mul hW hσ hβ hσb hβb hh k x hf hc hst hH hCH
  have hsplit : ∫ η, H η * mpFunctional f (fun y => frozenGen σ β y f y) s t η ∂P =
      ∫ η, H η * (∫ u in Ioc (s : ℝ) t, E (η, u)) ∂P := by
    simp_rw [hdec, mul_add]
    rw [integral_add hEF hHT, hzero, zero_add]
  rw [hsplit]
  -- the bound
  have hEP : Integrable E (P.prod (volume.restrict (Ioc (s : ℝ) t))) :=
    (integrable_const (2 * K)).mono' hEm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hEb q)
  have habsE : Integrable (fun q => |E q|) (P.prod (volume.restrict (Ioc (s : ℝ) t))) := hEP.abs
  calc |∫ η, H η * (∫ u in Ioc (s : ℝ) t, E (η, u)) ∂P|
      ≤ ∫ η, |H η * ∫ u in Ioc (s : ℝ) t, E (η, u)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ η, CH * (∫ u in Ioc (s : ℝ) t, |E (η, u)|) ∂P := by
        refine integral_mono hHT.abs (habsE.integral_prod_left.const_mul CH) fun η => ?_
        rw [abs_mul]
        exact mul_le_mul (hCH η) (abs_integral_le_integral_abs) (abs_nonneg _) hCH0
    _ = CH * ∫ u in Ioc (s : ℝ) t, ∫ η, |E (η, u)| ∂P := by
        rw [integral_const_mul, integral_integral_swap (f := fun η u => |E (η, u)|) habsE]
    _ ≤ CH * ∫ u in Ioc (s : ℝ) t, Bd := by
        have hc : IntegrableOn (fun _ : ℝ => Bd) (Ioc (s : ℝ) t) :=
          (integrable_const Bd : Integrable (fun _ : ℝ => Bd) (volume.restrict (Ioc (s : ℝ) t)))
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_ hc
          measurableSet_Ioc fun u hu => ?_) hCH0
        · exact habsE.integral_prod_right
        · have hu0 : (0 : ℝ) ≤ u := (NNReal.coe_nonneg s).trans hu.1.le
          have huk : u ≤ (((k : ℝ≥0) * h : ℝ≥0) : ℝ) := hu.2.trans htk
          have hmu : Measurable fun η : Path d => |E (η, u)| :=
            continuous_abs.measurable.comp (hEm.comp
              (measurable_id.prodMk measurable_const : Measurable fun η : Path d => (η, u)))
          rw [hP, integral_map (f := fun η : Path d => |E (η, u)|) hXm.aemeasurable
            hmu.aestronglyMeasurable]
          rw [hEdef]
          exact integral_abs_frozen_error_le hW hσ hβ hσ0 hσb hβb hh k x hm hε hδ hclose hu0 huk
    _ = CH * ((t : ℝ) - s) * Bd := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hst', smul_eq_mul]
        ring

/-- Along Euler laws with steps tending to zero whose grids cover `[0, t]`, the martingale
functional of the true generator integrates to zero in the limit against bounded past weights. -/
theorem tendsto_integral_mpFunctional_euler {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ}
    (hσ0 : 0 ≤ Mσ) (hσb : ∀ y i j, |σ y i j| ≤ Mσ) (hβb : ∀ y i, |β y i| ≤ Mβ)
    (hσu : ∀ i j, UniformContinuous fun y => (σ y * (σ y).transpose) i j)
    (hβu : ∀ i, UniformContinuous fun y => β y i) (x : Vec d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) {s t : ℝ≥0} (hst : s ≤ t)
    {hs : ℕ → ℝ≥0} (hpos : ∀ n, 0 < hs n) (hlim : Tendsto (fun n => (hs n : ℝ)) atTop (𝓝 0))
    {ks : ℕ → ℕ} (hcover : ∀ᶠ n in atTop, (t : ℝ) ≤ (((ks n : ℝ≥0) * hs n : ℝ≥0) : ℝ))
    {H : Path d → ℝ} (hH : StronglyMeasurable[pathFiltration d s] H) {CH : ℝ}
    (hCH : ∀ η, |H η| ≤ CH) :
    Tendsto (fun n => ∫ η, H η * mpFunctional f (fun y => frozenGen σ β y f y) s t η
      ∂(W.map (eulerPath (hs n) σ β (ks n) x))) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := (allDerivBounded_of_hasCompactSupport hf hc).boundedC2
  have hCH0 : 0 ≤ CH := (abs_nonneg _).trans (hCH 0)
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  set K : ℝ := ((1 / 2) * (d * (d * (d * (Mσ * Mσ)))) + d * Mβ) * m with hK
  set c : ℝ := CH * ((t : ℝ) - s) with hcdef
  have hc0 : 0 ≤ c := mul_nonneg hCH0 (by linarith)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  set ε₁ : ℝ := ε / (2 * (c + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hcε : c * ε₁ < ε := by
    rw [hε₁, mul_div_assoc']
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨δ, hδ, hclose⟩ := exists_frozenGen_close hσu hβu hm hε₁0
  have hBc : Continuous fun r : ℝ => c * (ε₁ + 2 * K *
      (d * (8 * eulerMomentConst d Mσ * r ^ 2 + 8 * (Mβ * r) ^ 4) / δ ^ 4)) := by
    fun_prop
  have hBt : Tendsto (fun n => c * (ε₁ + 2 * K *
      (d * (8 * eulerMomentConst d Mσ * (hs n : ℝ) ^ 2 + 8 * (Mβ * hs n) ^ 4) / δ ^ 4)))
      atTop (𝓝 (c * ε₁)) := by
    have h0 : Tendsto (fun n => c * (ε₁ + 2 * K *
        (d * (8 * eulerMomentConst d Mσ * (hs n : ℝ) ^ 2 + 8 * (Mβ * hs n) ^ 4) / δ ^ 4)))
        atTop (𝓝 (c * (ε₁ + 2 * K *
          (d * (8 * eulerMomentConst d Mσ * (0 : ℝ) ^ 2 + 8 * (Mβ * 0) ^ 4) / δ ^ 4)))) :=
      (hBc.tendsto 0).comp hlim
    have e0 : c * (ε₁ + 2 * K *
        (d * (8 * eulerMomentConst d Mσ * (0 : ℝ) ^ 2 + 8 * (Mβ * 0) ^ 4) / δ ^ 4)) = c * ε₁ := by
      simp
    rwa [e0] at h0
  filter_upwards [hBt.eventually (gt_mem_nhds hcε), hcover] with n hn hcn
  rw [Real.dist_eq, sub_zero]
  have hb := abs_integral_mpFunctional_euler_le hW hσ hβ hσ0 hσb hβb (hpos n) (ks n) x hf hc hm
    hε₁0.le hδ hclose hst hcn hH hCH
  exact lt_of_le_of_lt hb hn

theorem continuous_frozenGen_diag {σ : Vec d → Mat d} {β : Vec d → Vec d}
    (hσu : ∀ i j, UniformContinuous fun y => (σ y * (σ y).transpose) i j)
    (hβu : ∀ i, UniformContinuous fun y => β y i) {f : Vec d → ℝ} {m : ℝ} (hf : BoundedC2 m f) :
    Continuous fun y => frozenGen σ β y f y := by
  have e : (fun y => frozenGen σ β y f y) = fun y =>
      (1 / 2 : ℝ) * ∑ i, ∑ j, (σ y * (σ y).transpose) i j * D2 f i j y +
        ∑ i, β y i * D1 f i y := by
    funext y
    unfold frozenGen
    rw [svGenerator_const_apply]
    congr 2
  rw [e]
  exact (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hσu i j).continuous.mul (hf.continuous_D2' i j))).add
    (continuous_finsetSum _ fun i _ => (hβu i).continuous.mul (hf.continuous_D1 i))

/-- At a weak cluster point of Euler laws with steps tending to zero and horizons tending to
infinity, the martingale functional of the true generator integrates to zero against bounded
continuous past weights. -/
theorem integral_mpFunctional_eq_zero_of_mapClusterPt {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ}
    (hσ0 : 0 ≤ Mσ) (hσb : ∀ y i j, |σ y i j| ≤ Mσ) (hβb : ∀ y i, |β y i| ≤ Mβ)
    (hσu : ∀ i j, UniformContinuous fun y => (σ y * (σ y).transpose) i j)
    (hβu : ∀ i, UniformContinuous fun y => β y i) (x : Vec d) {hs : ℕ → ℝ≥0}
    (hpos : ∀ n, 0 < hs n) (hlim : Tendsto (fun n => (hs n : ℝ)) atTop (𝓝 0)) {ks : ℕ → ℕ}
    (hcover : ∀ T : ℝ, ∀ᶠ n in atTop, T ≤ (((ks n : ℝ≥0) * hs n : ℝ≥0) : ℝ))
    {P : ProbabilityMeasure (Path d)}
    (hP : MapClusterPt P atTop (fun n => eulerLaw hW hσ hβ (hs n) (ks n) x)) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) {s t : ℝ≥0} (hst : s ≤ t)
    (H : Path d →ᵇ ℝ) (hH : StronglyMeasurable[pathFiltration d s] H) :
    ∫ η, H η * mpFunctional f (fun y => frozenGen σ β y f y) s t η ∂(P : Measure (Path d)) =
      0 := by
  obtain ⟨m, hm⟩ := (allDerivBounded_of_hasCompactSupport hf hc).boundedC2
  have hgc := continuous_frozenGen_diag hσu hβu hm
  have hgb : ∀ y, |frozenGen σ β y f y| ≤ ((1 / 2) * (d * (d * (d * (Mσ * Mσ)))) + d * Mβ) * m :=
    fun y => abs_frozenGen_le hσb hβb hm y y
  have hCH : ∀ η, |H η| ≤ ‖H‖ := fun η => by rw [← Real.norm_eq_abs]; exact H.norm_coe_le_norm η
  have h := integral_eq_zero_of_mapClusterPt hP
    (mpWeighted hf.continuous hgc (fun y => hm.abs_le y) hgb hst H)
    (tendsto_integral_mpFunctional_euler hW hσ hβ hσ0 hσb hβb hσu hβu x hf hc hst hpos hlim
      (hcover t) hH hCH)
  simpa only [mpWeighted_apply] using h

end EinsteinFull.StroockVaradhan
