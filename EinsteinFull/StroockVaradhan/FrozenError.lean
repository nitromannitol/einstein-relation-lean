import EinsteinFull.StroockVaradhan.MPFunctional

/-!
# The error of freezing the coefficients

For uniformly continuous coefficients `a = σ σᵀ` and `β`, the generator frozen at `ξ` differs from
the generator at `y` by at most `ε` once `ξ` is `δ`-close to `y`. Along an Euler path the frozen
position `ξ` is the position at the last grid time, which by the fourth moment bound is `δ`-close
to the current position outside an event of probability `O(h² / δ⁴)`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Uniformity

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

end EinsteinFull.StroockVaradhan
