import EinsteinFull.StroockVaradhan.BrownianIndependence
import EinsteinFull.StroockVaradhan.GaussMoments
import EinsteinFull.StroockVaradhan.LocalCoefficients

/-!
# Fourth moments of Gaussian steps

For a real past variable `m` and a bounded past vector `a`, the step `m + a · (γ_u - γ_s)` of a
Brownian law satisfies `E (m + a · Δ)⁴ ≤ E m⁴ + 6 r d² A² E m² + r² d⁴ c₄ A⁴` and
`E (m + a · Δ)² ≤ E m² + r d² A²` with `r = u - s` and `|aₗ| ≤ A`: conditionally on the past the
step is Gaussian, its odd moments vanish, and its even moments are bounded by `GaussMoments`.
By induction, sums of such steps along increasing times `p₀ ≤ p₁ ≤ …` satisfy
`E M² ≤ c₂ (pₙ - p₀)` and `E M⁴ ≤ K (pₙ - p₀)²` (`stepSum_moments`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem dot_smul_right_vec (a z : Vec d) (c : ℝ) : dot a (c • z) = c * dot a z := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The fourth moment of a Gaussian step from a fixed point. -/
theorem integral_step_pow_four (m : ℝ) (a : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    ∫ z, (m + dot a (Real.sqrt r • z)) ^ 4 ∂stdGauss d =
      m ^ 4 + 6 * m ^ 2 * r * ∫ z, dot a z ^ 2 ∂stdGauss d +
        r ^ 2 * ∫ z, dot a z ^ 4 ∂stdGauss d := by
  set q := Real.sqrt r with hq
  have hs2 : q ^ 2 = r := by rw [hq, Real.sq_sqrt hr]
  have hw : ∀ z : Vec d, (m + dot a (q • z)) ^ 4 = m ^ 4 + (4 * m ^ 3 * q) * dot a z +
      (6 * m ^ 2 * r) * dot a z ^ 2 + (4 * m * r * q) * dot a z ^ 3 + r ^ 2 * dot a z ^ 4 := by
    intro z
    rw [dot_smul_right_vec]
    linear_combination (6 * m ^ 2 * dot a z ^ 2 + 4 * m * dot a z ^ 3 * q +
      dot a z ^ 4 * (q ^ 2 + r)) * hs2
  simp_rw [hw]
  have i0 : Integrable (fun _ : Vec d => m ^ 4) (stdGauss d) := integrable_const _
  have i1 := (integrable_dot_pow_stdGauss a 1).const_mul (4 * m ^ 3 * q)
  have i2 := (integrable_dot_pow_stdGauss a 2).const_mul (6 * m ^ 2 * r)
  have i3 := (integrable_dot_pow_stdGauss a 3).const_mul (4 * m * r * q)
  have i4 := (integrable_dot_pow_stdGauss a 4).const_mul (r ^ 2)
  simp only [pow_one] at i1
  have j1 : Integrable (fun z : Vec d => m ^ 4 + 4 * m ^ 3 * q * dot a z) (stdGauss d) :=
    i0.add i1
  have j2 : Integrable (fun z : Vec d => m ^ 4 + 4 * m ^ 3 * q * dot a z +
      6 * m ^ 2 * r * dot a z ^ 2) (stdGauss d) := j1.add i2
  have j3 : Integrable (fun z : Vec d => m ^ 4 + 4 * m ^ 3 * q * dot a z +
      6 * m ^ 2 * r * dot a z ^ 2 + 4 * m * r * q * dot a z ^ 3) (stdGauss d) := j2.add i3
  rw [integral_add j3 i4, integral_add j2 i3, integral_add j1 i2, integral_add i0 i1,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_dot_stdGauss, integral_dot_pow_three_stdGauss, probReal_univ,
    one_smul]
  ring

/-- The second moment of a Gaussian step from a fixed point. -/
theorem integral_step_sq (m : ℝ) (a : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    ∫ z, (m + dot a (Real.sqrt r • z)) ^ 2 ∂stdGauss d =
      m ^ 2 + r * ∫ z, dot a z ^ 2 ∂stdGauss d := by
  set q := Real.sqrt r with hq
  have hs2 : q ^ 2 = r := by rw [hq, Real.sq_sqrt hr]
  have hw : ∀ z : Vec d, (m + dot a (q • z)) ^ 2 =
      m ^ 2 + (2 * m * q) * dot a z + r * dot a z ^ 2 := by
    intro z
    rw [dot_smul_right_vec]
    linear_combination dot a z ^ 2 * hs2
  simp_rw [hw]
  have i0 : Integrable (fun _ : Vec d => m ^ 2) (stdGauss d) := integrable_const _
  have i1 := (integrable_dot_pow_stdGauss a 1).const_mul (2 * m * q)
  have i2 := (integrable_dot_pow_stdGauss a 2).const_mul r
  simp only [pow_one] at i1
  have j1 : Integrable (fun z : Vec d => m ^ 2 + 2 * m * q * dot a z) (stdGauss d) := i0.add i1
  rw [integral_add j1 i2, integral_add i0 i1, integral_const, integral_const_mul,
    integral_const_mul, integral_dot_stdGauss, probReal_univ, one_smul]
  ring

theorem measurable_dot_uncurry : Measurable fun p : Vec d × Vec d => dot p.1 p.2 := by
  unfold dot
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)

theorem abs_clampCube_zero_le {A : ℝ} (hA : 0 ≤ A) (a : Vec d) (l : Fin d) :
    |clampCube 0 A a l| ≤ A := by
  have h := clampCube_mem_closedBall (0 : Vec d) hA a
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact ((norm_le_pi_norm (clampCube 0 A a) l).trans h).trans' (by rw [Real.norm_eq_abs])

theorem clampCube_zero_of_abs_le {A : ℝ} {a : Vec d} (ha : ∀ l, |a l| ≤ A) (hA : 0 ≤ A) :
    clampCube 0 A a = a := by
  refine clampCube_of_mem ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hA).mpr fun l => by rw [Real.norm_eq_abs]; exact ha l

theorem abs_dot_le_sum (a z : Vec d) {A : ℝ} (ha : ∀ l, |a l| ≤ A) :
    |dot a z| ≤ ∑ l, A * |z l| := by
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (ha l) (abs_nonneg _)

theorem sum_pow_four_le (A : ℝ) (z : Vec d) :
    (∑ l, A * |z l|) ^ 4 ≤ (d : ℝ) ^ 3 * ∑ l, A ^ 4 * z l ^ 4 := by
  have h1 : (∑ l, A * |z l|) ^ 2 ≤ (d : ℝ) * ∑ l, (A * |z l|) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l => A * |z l|)
  have h2 : (∑ l, (A * |z l|) ^ 2) ^ 2 ≤ (d : ℝ) * ∑ l, ((A * |z l|) ^ 2) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l => (A * |z l|) ^ 2)
  have h0 : 0 ≤ (∑ l, A * |z l|) ^ 2 := sq_nonneg _
  calc (∑ l, A * |z l|) ^ 4 = ((∑ l, A * |z l|) ^ 2) ^ 2 := by ring
    _ ≤ ((d : ℝ) * ∑ l, (A * |z l|) ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (d : ℝ) ^ 2 * (∑ l, (A * |z l|) ^ 2) ^ 2 := by ring
    _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) * ∑ l, ((A * |z l|) ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (d : ℝ) ^ 3 * ∑ l, A ^ 4 * z l ^ 4 := by
        rw [← mul_assoc, ← pow_succ]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_pow, mul_pow, sq_abs]
        ring

theorem sum_sq_le_of_abs_le {a : Vec d} {A : ℝ} (ha : ∀ l, |a l| ≤ A) :
    ∑ l, a l ^ 2 ≤ d * A ^ 2 := by
  calc ∑ l, a l ^ 2 ≤ ∑ _l : Fin d, A ^ 2 := Finset.sum_le_sum fun l _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (ha l) 2
    _ = d * A ^ 2 := by simp

theorem sum_pow_four_le_of_abs_le {a : Vec d} {A : ℝ} (ha : ∀ l, |a l| ≤ A) :
    ∑ l, a l ^ 4 ≤ d * A ^ 4 := by
  calc ∑ l, a l ^ 4 ≤ ∑ _l : Fin d, A ^ 4 := Finset.sum_le_sum fun l _ => by
        have h : a l ^ 4 = |a l| ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        rw [h]
        exact pow_le_pow_left₀ (abs_nonneg _) (ha l) 4
    _ = d * A ^ 4 := by simp

theorem gaussFourth_nonneg : 0 ≤ gaussFourth :=
  integral_nonneg fun x => by positivity

theorem add_pow_four_le (x y : ℝ) : (x + y) ^ 4 ≤ 8 * x ^ 4 + 8 * y ^ 4 := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have h2 : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 4 * (x ^ 2 + y ^ 2) ^ 2 := by ring
    _ ≤ 4 * (2 * (x ^ 4 + y ^ 4)) := by linarith
    _ = 8 * x ^ 4 + 8 * y ^ 4 := by ring

theorem integrable_coord_pow_stdGauss (l : Fin d) (n : ℕ) :
    Integrable (fun z : Vec d => z l ^ n) (stdGauss d) := by
  have h := integrable_dot_pow_stdGauss (Pi.single l 1 : Vec d) n
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp [dot, Pi.single_apply]

/-- The fourth moment of a Brownian step from a past position. -/
theorem integral_brownian_step_pow_four_le {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) {s u : ℝ≥0} (hsu : s ≤ u) {m : Path d → ℝ}
    {a : Path d → Vec d} (hm : Measurable[pathFiltration d s] m)
    (ha : Measurable[pathFiltration d s] a) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ γ l, |a γ l| ≤ A)
    (hm4 : Integrable (fun γ => m γ ^ 4) W) (hm2 : Integrable (fun γ => m γ ^ 2) W) :
    ∫ γ, (m γ + dot (a γ) (γ u - γ s)) ^ 4 ∂W ≤
      ∫ γ, m γ ^ 4 ∂W + 6 * ((u - s : ℝ≥0) : ℝ) * (d * (d * A ^ 2)) * ∫ γ, m γ ^ 2 ∂W +
        ((u - s : ℝ≥0) : ℝ) ^ 2 * (d ^ 3 * gaussFourth * (d * A ^ 4)) := by
  have := hW.1
  set r : ℝ := ((u - s : ℝ≥0) : ℝ) with hr
  have hr0 : 0 ≤ r := NNReal.coe_nonneg _
  have hV : Measurable[pathFiltration d s] fun γ : Path d => (m γ, a γ) := by
    let : MeasurableSpace (Path d) := pathFiltration d s
    exact hm.prodMk ha
  have hV' : Measurable fun γ : Path d => (m γ, a γ) := hV.mono ((pathFiltration d).le s) le_rfl
  have hcl : Measurable fun v : Vec d => clampCube 0 A v := (continuous_clampCube 0 A).measurable
  obtain ⟨F, hFdef⟩ : ∃ F : (ℝ × Vec d) × Vec d → ℝ,
      F = fun q => (q.1.1 + dot (clampCube 0 A q.1.2) q.2) ^ 4 := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hFdef]
    exact ((measurable_fst.comp measurable_fst).add (measurable_dot_uncurry.comp
      ((hcl.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))).pow_const 4
  have hκeq : W.map (pathPosition (d := d) (u - s)) = (stdGauss d).map fun z => Real.sqrt r • z :=
    map_pathPosition_brownian hW (u - s)
  have : IsProbabilityMeasure (W.map (pathPosition (d := d) (u - s))) :=
    ⟨by rw [Measure.map_apply (measurable_pathPosition _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have : IsProbabilityMeasure (W.map fun γ : Path d => (m γ, a γ)) :=
    ⟨by rw [Measure.map_apply hV' MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  -- integrability of `F` on the product law
  have hz4 : Integrable (fun z : Vec d => (d : ℝ) ^ 3 * ∑ l, A ^ 4 * z l ^ 4)
      (W.map (pathPosition (u - s))) := by
    rw [hκeq]
    refine (integrable_map_measure (g := fun z : Vec d => (d : ℝ) ^ 3 * ∑ l, A ^ 4 * z l ^ 4) ?_
      (measurable_const_smul _).aemeasurable).mpr ?_
    · exact (measurable_const.mul (Finset.measurable_sum _ fun l _ =>
        measurable_const.mul ((measurable_pi_apply l).pow_const 4))).aestronglyMeasurable
    refine (integrable_finsetSum _ fun l _ => ?_).const_mul _
    have h := (integrable_coord_pow_stdGauss l 4).const_mul (A ^ 4 * Real.sqrt r ^ 4)
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hm4' : Integrable (fun v : ℝ × Vec d => v.1 ^ 4) (W.map fun γ : Path d => (m γ, a γ)) := by
    refine (integrable_map_measure (g := fun v : ℝ × Vec d => v.1 ^ 4)
      (measurable_fst.pow_const 4).aestronglyMeasurable hV'.aemeasurable).mpr ?_
    exact hm4
  have hFi : Integrable F ((W.map fun γ : Path d => (m γ, a γ)).prod
      (W.map (pathPosition (u - s)))) := by
    refine ((hm4'.comp_fst _).const_mul 8 |>.add ((hz4.comp_snd _).const_mul 8)).mono'
      hFm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    rw [hFdef, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (add_pow_four_le _ _).trans (add_le_add le_rfl ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hy := abs_dot_le_sum (clampCube 0 A q.1.2) q.2 (abs_clampCube_zero_le hA0 _)
    have h4 : dot (clampCube 0 A q.1.2) q.2 ^ 4 ≤ (∑ l, A * |q.2 l|) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _)
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2) 2
    exact h4.trans (sum_pow_four_le A q.2)
  -- the conditioning identity
  have e1 : ∫ γ, (m γ + dot (a γ) (γ u - γ s)) ^ 4 ∂W =
      ∫ γ, F ((m γ, a γ), γ u - γ s) ∂W := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
    rw [hFdef]
    simp only
    rw [clampCube_zero_of_abs_le (hA γ) hA0]
  rw [e1, integral_past_increment_brownian_of_integrable hW hsu hV hFm hFi]
  have e2 : ∀ γ : Path d, ∫ z, F ((m γ, a γ), z) ∂(W.map (pathPosition (u - s))) =
      m γ ^ 4 + 6 * m γ ^ 2 * r * ∫ z, dot (a γ) z ^ 2 ∂stdGauss d +
        r ^ 2 * ∫ z, dot (a γ) z ^ 4 ∂stdGauss d := fun γ => by
    rw [hκeq, integral_map (f := fun z => F ((m γ, a γ), z)) (measurable_const_smul _).aemeasurable
      (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
    rw [hFdef]
    simp only
    rw [clampCube_zero_of_abs_le (hA γ) hA0]
    exact integral_step_pow_four (m γ) (a γ) hr0
  simp_rw [e2]
  have hb2 : ∀ γ, ∫ z, dot (a γ) z ^ 2 ∂stdGauss d ≤ d * (d * A ^ 2) := fun γ =>
    (integral_dot_sq_le_stdGauss (a γ)).trans
      (mul_le_mul_of_nonneg_left (sum_sq_le_of_abs_le (hA γ)) (Nat.cast_nonneg d))
  have hb4 : ∀ γ, ∫ z, dot (a γ) z ^ 4 ∂stdGauss d ≤ d ^ 3 * gaussFourth * (d * A ^ 4) :=
    fun γ => (integral_dot_pow_four_le_stdGauss (a γ)).trans
      (mul_le_mul_of_nonneg_left (sum_pow_four_le_of_abs_le (hA γ))
        (mul_nonneg (by positivity) gaussFourth_nonneg))
  have hpt : ∀ γ, m γ ^ 4 + 6 * m γ ^ 2 * r * ∫ z, dot (a γ) z ^ 2 ∂stdGauss d +
      r ^ 2 * ∫ z, dot (a γ) z ^ 4 ∂stdGauss d ≤
      m γ ^ 4 + 6 * r * (d * (d * A ^ 2)) * m γ ^ 2 + r ^ 2 * (d ^ 3 * gaussFourth * (d * A ^ 4)) :=
    fun γ => by
      have h1 := mul_le_mul_of_nonneg_left (hb2 γ)
        (by positivity : (0 : ℝ) ≤ 6 * m γ ^ 2 * r)
      have h2 := mul_le_mul_of_nonneg_left (hb4 γ) (by positivity : (0 : ℝ) ≤ r ^ 2)
      nlinarith
  have hI2 : Integrable (fun γ : Path d => m γ ^ 4 + 6 * r * (d * (d * A ^ 2)) * m γ ^ 2 +
      r ^ 2 * (d ^ 3 * gaussFourth * (d * A ^ 4))) W :=
    (hm4.add (hm2.const_mul _)).add (integrable_const _)
  have hI1 : Integrable (fun γ : Path d => m γ ^ 4 + 6 * m γ ^ 2 * r *
      ∫ z, dot (a γ) z ^ 2 ∂stdGauss d + r ^ 2 * ∫ z, dot (a γ) z ^ 4 ∂stdGauss d) W := by
    have hmeas : Measurable fun γ : Path d => m γ ^ 4 + 6 * m γ ^ 2 * r *
        ∫ z, dot (a γ) z ^ 2 ∂stdGauss d + r ^ 2 * ∫ z, dot (a γ) z ^ 4 ∂stdGauss d := by
      have hm' : Measurable m := hm.mono ((pathFiltration d).le s) le_rfl
      have ha' : Measurable a := ha.mono ((pathFiltration d).le s) le_rfl
      have hI2m : Measurable fun γ : Path d => ∫ z, dot (a γ) z ^ 2 ∂stdGauss d :=
        ((measurable_dot_uncurry.pow_const 2).stronglyMeasurable.integral_prod_right'
          (ν := stdGauss d)).measurable.comp ha'
      have hI4m : Measurable fun γ : Path d => ∫ z, dot (a γ) z ^ 4 ∂stdGauss d :=
        ((measurable_dot_uncurry.pow_const 4).stronglyMeasurable.integral_prod_right'
          (ν := stdGauss d)).measurable.comp ha'
      exact ((hm'.pow_const 4).add (((hm'.pow_const 2).const_mul 6).mul_const r |>.mul hI2m)).add
        (measurable_const.mul hI4m)
    refine hI2.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun γ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      have := integral_nonneg (μ := stdGauss d) (f := fun z => dot (a γ) z ^ 2)
        fun z => sq_nonneg _
      have h4 := integral_nonneg (μ := stdGauss d) (f := fun z => dot (a γ) z ^ 4)
        fun z => by positivity
      positivity)]
    exact hpt γ
  calc ∫ γ, (m γ ^ 4 + 6 * m γ ^ 2 * r * ∫ z, dot (a γ) z ^ 2 ∂stdGauss d +
        r ^ 2 * ∫ z, dot (a γ) z ^ 4 ∂stdGauss d) ∂W ≤
        ∫ γ, (m γ ^ 4 + 6 * r * (d * (d * A ^ 2)) * m γ ^ 2 +
          r ^ 2 * (d ^ 3 * gaussFourth * (d * A ^ 4))) ∂W := integral_mono hI1 hI2 hpt
    _ = ∫ γ, m γ ^ 4 ∂W + 6 * r * (d * (d * A ^ 2)) * ∫ γ, m γ ^ 2 ∂W +
          r ^ 2 * (d ^ 3 * gaussFourth * (d * A ^ 4)) := by
        have k1 : Integrable (fun γ : Path d => m γ ^ 4 + 6 * r * (d * (d * A ^ 2)) * m γ ^ 2)
            W := hm4.add (hm2.const_mul _)
        rw [integral_add k1 (integrable_const _), integral_add hm4 (hm2.const_mul _),
          integral_const_mul, integral_const, probReal_univ, one_smul]

/-- The second moment of a Brownian step from a past position. -/
theorem integral_brownian_step_sq_le {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) {s u : ℝ≥0} (hsu : s ≤ u) {m : Path d → ℝ}
    {a : Path d → Vec d} (hm : Measurable[pathFiltration d s] m)
    (ha : Measurable[pathFiltration d s] a) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ γ l, |a γ l| ≤ A)
    (hm2 : Integrable (fun γ => m γ ^ 2) W) :
    ∫ γ, (m γ + dot (a γ) (γ u - γ s)) ^ 2 ∂W ≤
      ∫ γ, m γ ^ 2 ∂W + ((u - s : ℝ≥0) : ℝ) * (d * (d * A ^ 2)) := by
  have := hW.1
  set r : ℝ := ((u - s : ℝ≥0) : ℝ) with hr
  have hr0 : 0 ≤ r := NNReal.coe_nonneg _
  have hV : Measurable[pathFiltration d s] fun γ : Path d => (m γ, a γ) := by
    let : MeasurableSpace (Path d) := pathFiltration d s
    exact hm.prodMk ha
  have hV' : Measurable fun γ : Path d => (m γ, a γ) := hV.mono ((pathFiltration d).le s) le_rfl
  have hcl : Measurable fun v : Vec d => clampCube 0 A v := (continuous_clampCube 0 A).measurable
  obtain ⟨F, hFdef⟩ : ∃ F : (ℝ × Vec d) × Vec d → ℝ,
      F = fun q => (q.1.1 + dot (clampCube 0 A q.1.2) q.2) ^ 2 := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hFdef]
    exact ((measurable_fst.comp measurable_fst).add (measurable_dot_uncurry.comp
      ((hcl.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))).pow_const 2
  have hκeq : W.map (pathPosition (d := d) (u - s)) = (stdGauss d).map fun z => Real.sqrt r • z :=
    map_pathPosition_brownian hW (u - s)
  have : IsProbabilityMeasure (W.map (pathPosition (d := d) (u - s))) :=
    ⟨by rw [Measure.map_apply (measurable_pathPosition _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have : IsProbabilityMeasure (W.map fun γ : Path d => (m γ, a γ)) :=
    ⟨by rw [Measure.map_apply hV' MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hz2 : Integrable (fun z : Vec d => (d : ℝ) * ∑ l, A ^ 2 * z l ^ 2)
      (W.map (pathPosition (u - s))) := by
    rw [hκeq]
    refine (integrable_map_measure (g := fun z : Vec d => (d : ℝ) * ∑ l, A ^ 2 * z l ^ 2) ?_
      (measurable_const_smul _).aemeasurable).mpr ?_
    · exact (measurable_const.mul (Finset.measurable_sum _ fun l _ =>
        measurable_const.mul ((measurable_pi_apply l).pow_const 2))).aestronglyMeasurable
    refine (integrable_finsetSum _ fun l _ => ?_).const_mul _
    have h := (integrable_coord_pow_stdGauss l 2).const_mul (A ^ 2 * Real.sqrt r ^ 2)
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hm2' : Integrable (fun v : ℝ × Vec d => v.1 ^ 2) (W.map fun γ : Path d => (m γ, a γ)) := by
    refine (integrable_map_measure (g := fun v : ℝ × Vec d => v.1 ^ 2)
      (measurable_fst.pow_const 2).aestronglyMeasurable hV'.aemeasurable).mpr ?_
    exact hm2
  have hFi : Integrable F ((W.map fun γ : Path d => (m γ, a γ)).prod
      (W.map (pathPosition (u - s)))) := by
    refine ((hm2'.comp_fst _).const_mul 2 |>.add ((hz2.comp_snd _).const_mul 2)).mono'
      hFm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    rw [hFdef, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hy := abs_dot_le_sum (clampCube 0 A q.1.2) q.2 (abs_clampCube_zero_le hA0 _)
    have h2 : dot (clampCube 0 A q.1.2) q.2 ^ 2 ≤ (d : ℝ) * ∑ l, A ^ 2 * q.2 l ^ 2 := by
      have hcs : (∑ l, A * |q.2 l|) ^ 2 ≤ (d : ℝ) * ∑ l, (A * |q.2 l|) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l => A * |q.2 l|)
      calc dot (clampCube 0 A q.1.2) q.2 ^ 2 ≤ (∑ l, A * |q.2 l|) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hy 2
        _ ≤ (d : ℝ) * ∑ l, (A * |q.2 l|) ^ 2 := hcs
        _ = (d : ℝ) * ∑ l, A ^ 2 * q.2 l ^ 2 := by
            congr 1
            exact Finset.sum_congr rfl fun l _ => by rw [mul_pow, sq_abs]
    have hxy : (q.1.1 + dot (clampCube 0 A q.1.2) q.2) ^ 2 ≤
        2 * q.1.1 ^ 2 + 2 * dot (clampCube 0 A q.1.2) q.2 ^ 2 := by
      nlinarith [sq_nonneg (q.1.1 - dot (clampCube 0 A q.1.2) q.2)]
    show (q.1.1 + dot (clampCube 0 A q.1.2) q.2) ^ 2 ≤
      2 * q.1.1 ^ 2 + 2 * ((d : ℝ) * ∑ l, A ^ 2 * q.2 l ^ 2)
    linarith
  have e1 : ∫ γ, (m γ + dot (a γ) (γ u - γ s)) ^ 2 ∂W =
      ∫ γ, F ((m γ, a γ), γ u - γ s) ∂W := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
    rw [hFdef]
    simp only
    rw [clampCube_zero_of_abs_le (hA γ) hA0]
  rw [e1, integral_past_increment_brownian_of_integrable hW hsu hV hFm hFi]
  have e2 : ∀ γ : Path d, ∫ z, F ((m γ, a γ), z) ∂(W.map (pathPosition (u - s))) =
      m γ ^ 2 + r * ∫ z, dot (a γ) z ^ 2 ∂stdGauss d := fun γ => by
    rw [hκeq, integral_map (f := fun z => F ((m γ, a γ), z)) (measurable_const_smul _).aemeasurable
      (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
    rw [hFdef]
    simp only
    rw [clampCube_zero_of_abs_le (hA γ) hA0]
    exact integral_step_sq (m γ) (a γ) hr0
  simp_rw [e2]
  have hb2 : ∀ γ, ∫ z, dot (a γ) z ^ 2 ∂stdGauss d ≤ d * (d * A ^ 2) := fun γ =>
    (integral_dot_sq_le_stdGauss (a γ)).trans
      (mul_le_mul_of_nonneg_left (sum_sq_le_of_abs_le (hA γ)) (Nat.cast_nonneg d))
  have hpt : ∀ γ, m γ ^ 2 + r * ∫ z, dot (a γ) z ^ 2 ∂stdGauss d ≤
      m γ ^ 2 + r * (d * (d * A ^ 2)) := fun γ => by
    have := mul_le_mul_of_nonneg_left (hb2 γ) hr0
    linarith
  have hI2 : Integrable (fun γ : Path d => m γ ^ 2 + r * (d * (d * A ^ 2))) W :=
    hm2.add (integrable_const _)
  have hI1 : Integrable (fun γ : Path d => m γ ^ 2 + r * ∫ z, dot (a γ) z ^ 2 ∂stdGauss d) W := by
    have ha' : Measurable a := ha.mono ((pathFiltration d).le s) le_rfl
    have hm' : Measurable m := hm.mono ((pathFiltration d).le s) le_rfl
    have hI2m : Measurable fun γ : Path d => ∫ z, dot (a γ) z ^ 2 ∂stdGauss d :=
      ((measurable_dot_uncurry.pow_const 2).stronglyMeasurable.integral_prod_right'
        (ν := stdGauss d)).measurable.comp ha'
    refine hI2.mono' ((hm'.pow_const 2).add (measurable_const.mul hI2m)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun γ => ?_)
    have h0 := integral_nonneg (μ := stdGauss d) (f := fun z => dot (a γ) z ^ 2)
      fun z => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt γ
  calc ∫ γ, (m γ ^ 2 + r * ∫ z, dot (a γ) z ^ 2 ∂stdGauss d) ∂W ≤
        ∫ γ, (m γ ^ 2 + r * (d * (d * A ^ 2))) ∂W := integral_mono hI1 hI2 hpt
    _ = ∫ γ, m γ ^ 2 ∂W + r * (d * (d * A ^ 2)) := by
        rw [integral_add hm2 (integrable_const _), integral_const, probReal_univ, one_smul]

/-- Coordinates of Brownian increments have finite moments of all orders. -/
theorem integrable_increment_pow {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    {s u : ℝ≥0} (hsu : s ≤ u) (l : Fin d) (n : ℕ) :
    Integrable (fun γ : Path d => (γ u - γ s) l ^ n) W := by
  have hZ := measurable_increment (d := d) s u
  have hg : Measurable fun z : Vec d => z l ^ n := (measurable_pi_apply l).pow_const n
  refine (integrable_map_measure (g := fun z : Vec d => z l ^ n) hg.aestronglyMeasurable
    hZ.aemeasurable).mp ?_
  rw [map_increment_brownian hW hsu, map_pathPosition_brownian hW]
  refine (integrable_map_measure (g := fun z : Vec d => z l ^ n) hg.aestronglyMeasurable
    (measurable_const_smul _).aemeasurable).mpr ?_
  have h := (integrable_coord_pow_stdGauss l n).const_mul (Real.sqrt ((u - s : ℝ≥0) : ℝ) ^ n)
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Steps of a Brownian law from an integrable past position have integrable fourth powers. -/
theorem integrable_brownian_step_pow_four {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) {s u : ℝ≥0} (hsu : s ≤ u) {m : Path d → ℝ}
    {a : Path d → Vec d} (hm : Measurable m) (ha : Measurable a) {A : ℝ}
    (hA : ∀ γ l, |a γ l| ≤ A) (hm4 : Integrable (fun γ => m γ ^ 4) W) :
    Integrable (fun γ => (m γ + dot (a γ) (γ u - γ s)) ^ 4) W := by
  have hZ := measurable_increment (d := d) s u
  have hmeas : Measurable fun γ : Path d => (m γ + dot (a γ) (γ u - γ s)) ^ 4 :=
    (hm.add (measurable_dot_uncurry.comp (ha.prodMk hZ))).pow_const 4
  have hb : Integrable (fun γ : Path d => 8 * m γ ^ 4 +
      8 * ((d : ℝ) ^ 3 * ∑ l, A ^ 4 * (γ u - γ s) l ^ 4)) W :=
    (hm4.const_mul 8).add ((integrable_finsetSum _ fun l _ =>
      (integrable_increment_pow hW hsu l 4).const_mul _).const_mul _ |>.const_mul 8)
  refine hb.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun γ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (add_pow_four_le _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (by norm_num)))
  have hy := abs_dot_le_sum (a γ) (γ u - γ s) (hA γ)
  have h4 : dot (a γ) (γ u - γ s) ^ 4 ≤ (∑ l, A * |(γ u - γ s) l|) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _)
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2) 2
  exact h4.trans (sum_pow_four_le A _)

/-- Steps of a Brownian law from a square integrable past position are square integrable. -/
theorem integrable_brownian_step_sq {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) {s u : ℝ≥0} (hsu : s ≤ u) {m : Path d → ℝ}
    {a : Path d → Vec d} (hm : Measurable m) (ha : Measurable a) {A : ℝ}
    (hA : ∀ γ l, |a γ l| ≤ A) (hm2 : Integrable (fun γ => m γ ^ 2) W) :
    Integrable (fun γ => (m γ + dot (a γ) (γ u - γ s)) ^ 2) W := by
  have hZ := measurable_increment (d := d) s u
  have hmeas : Measurable fun γ : Path d => (m γ + dot (a γ) (γ u - γ s)) ^ 2 :=
    (hm.add (measurable_dot_uncurry.comp (ha.prodMk hZ))).pow_const 2
  have hb : Integrable (fun γ : Path d => 2 * m γ ^ 2 +
      2 * ((d : ℝ) * ∑ l, A ^ 2 * (γ u - γ s) l ^ 2)) W :=
    (hm2.const_mul 2).add ((integrable_finsetSum _ fun l _ =>
      (integrable_increment_pow hW hsu l 2).const_mul _).const_mul _ |>.const_mul 2)
  refine hb.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun γ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hy := abs_dot_le_sum (a γ) (γ u - γ s) (hA γ)
  have hcs : (∑ l, A * |(γ u - γ s) l|) ^ 2 ≤ (d : ℝ) * ∑ l, (A * |(γ u - γ s) l|) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun l => A * |(γ u - γ s) l|)
  have h2 : dot (a γ) (γ u - γ s) ^ 2 ≤ (d : ℝ) * ∑ l, A ^ 2 * (γ u - γ s) l ^ 2 := by
    calc dot (a γ) (γ u - γ s) ^ 2 ≤ (∑ l, A * |(γ u - γ s) l|) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      _ ≤ (d : ℝ) * ∑ l, (A * |(γ u - γ s) l|) ^ 2 := hcs
      _ = (d : ℝ) * ∑ l, A ^ 2 * (γ u - γ s) l ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl fun l _ => by rw [mul_pow, sq_abs]
  have hxy : (m γ + dot (a γ) (γ u - γ s)) ^ 2 ≤ 2 * m γ ^ 2 + 2 * dot (a γ) (γ u - γ s) ^ 2 := by
    nlinarith [sq_nonneg (m γ - dot (a γ) (γ u - γ s))]
  linarith

/-- The sum of Gaussian steps with past coefficients along the times `p`. -/
noncomputable def stepSum (p : ℕ → ℝ≥0) (a : ℕ → Path d → Vec d) (n : ℕ) (γ : Path d) : ℝ :=
  ∑ k ∈ Finset.range n, dot (a k γ) (γ (p (k + 1)) - γ (p k))

theorem stepSum_succ (p : ℕ → ℝ≥0) (a : ℕ → Path d → Vec d) (n : ℕ) (γ : Path d) :
    stepSum p a (n + 1) γ = stepSum p a n γ + dot (a n γ) (γ (p (n + 1)) - γ (p n)) := by
  rw [stepSum, Finset.sum_range_succ, ← stepSum]

theorem measurable_stepSum {p : ℕ → ℝ≥0} (hp : Monotone p) {a : ℕ → Path d → Vec d}
    (ha : ∀ k, Measurable[pathFiltration d (p k)] (a k)) (n : ℕ) :
    Measurable[pathFiltration d (p n)] (stepSum p a n) := by
  induction n with
  | zero =>
    have e : stepSum p a 0 = fun _ => 0 := funext fun γ => by simp [stepSum]
    rw [e]
    exact measurable_const
  | succ n ih =>
    have e : stepSum p a (n + 1) = fun γ => stepSum p a n γ +
        dot (a n γ) (γ (p (n + 1)) - γ (p n)) := funext fun γ => stepSum_succ p a n γ
    rw [e]
    have hle : pathFiltration d (p n) ≤ pathFiltration d (p (n + 1)) :=
      (pathFiltration d).mono (hp (Nat.le_succ n))
    have h1 : Measurable[pathFiltration d (p (n + 1))] (stepSum p a n) := ih.mono hle le_rfl
    have h2 : Measurable[pathFiltration d (p (n + 1))] (a n) := (ha n).mono hle le_rfl
    let : MeasurableSpace (Path d) := pathFiltration d (p (n + 1))
    have h3 : Measurable fun γ : Path d => γ (p (n + 1)) :=
      measurable_pathPosition_pathFiltration le_rfl
    have h4 : Measurable fun γ : Path d => γ (p n) :=
      measurable_pathPosition_pathFiltration (hp (Nat.le_succ n))
    exact h1.add (measurable_dot_uncurry.comp (h2.prodMk (h3.sub h4)))

/-- Second and fourth moment bounds for sums of Gaussian steps with bounded past coefficients:
`E M² ≤ c₂ (pₙ - p₀)` and `E M⁴ ≤ K (pₙ - p₀)²`. -/
theorem stepSum_moments {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    {p : ℕ → ℝ≥0} (hp : Monotone p) {a : ℕ → Path d → Vec d}
    (ha : ∀ k, Measurable[pathFiltration d (p k)] (a k)) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ k γ l, |a k γ l| ≤ A) (n : ℕ) :
    Integrable (fun γ => stepSum p a n γ ^ 2) W ∧ Integrable (fun γ => stepSum p a n γ ^ 4) W ∧
      ∫ γ, stepSum p a n γ ^ 2 ∂W ≤ (d * (d * A ^ 2)) * ((p n : ℝ) - p 0) ∧
      ∫ γ, stepSum p a n γ ^ 4 ∂W ≤
        max (d ^ 3 * gaussFourth * (d * A ^ 4)) (3 * (d * (d * A ^ 2)) ^ 2) *
          ((p n : ℝ) - p 0) ^ 2 := by
  have := hW.1
  set c2 : ℝ := d * (d * A ^ 2) with hc2
  set c4 : ℝ := d ^ 3 * gaussFourth * (d * A ^ 4) with hc4
  set K : ℝ := max c4 (3 * c2 ^ 2) with hK
  have hc20 : 0 ≤ c2 := by positivity
  have hc40 : 0 ≤ c4 := mul_nonneg (mul_nonneg (by positivity) gaussFourth_nonneg) (by positivity)
  have hK4 : c4 ≤ K := le_max_left _ _
  have hK2 : 3 * c2 ^ 2 ≤ K := le_max_right _ _
  induction n with
  | zero =>
    have e : stepSum p a 0 = fun _ => 0 := funext fun γ => by simp [stepSum]
    simp [e]
  | succ n ih =>
    obtain ⟨i2, i4, b2, b4⟩ := ih
    have hmn := measurable_stepSum hp ha n
    have hm' : Measurable (stepSum p a n) := hmn.mono ((pathFiltration d).le _) le_rfl
    have ha' : Measurable (a n) := (ha n).mono ((pathFiltration d).le _) le_rfl
    have hpn : p n ≤ p (n + 1) := hp (Nat.le_succ n)
    have hr : (((p (n + 1) - p n : ℝ≥0)) : ℝ) = (p (n + 1) : ℝ) - p n := NNReal.coe_sub hpn
    have hD : (0 : ℝ) ≤ (p n : ℝ) - p 0 := by
      have := hp (Nat.zero_le n)
      have : (p 0 : ℝ) ≤ p n := by exact_mod_cast this
      linarith
    have hr0 : (0 : ℝ) ≤ (p (n + 1) : ℝ) - p n := by
      have : (p n : ℝ) ≤ p (n + 1) := by exact_mod_cast hpn
      linarith
    have e : (fun γ => stepSum p a (n + 1) γ) = fun γ => stepSum p a n γ +
        dot (a n γ) (γ (p (n + 1)) - γ (p n)) := funext fun γ => stepSum_succ p a n γ
    have s2 := integral_brownian_step_sq_le hW hpn hmn (ha n) hA0 (hA n) i2
    have s4 := integral_brownian_step_pow_four_le hW hpn hmn (ha n) hA0 (hA n) i4 i2
    rw [hr] at s2 s4
    simp only [e]
    refine ⟨integrable_brownian_step_sq hW hpn hm' ha' (hA n) i2,
      integrable_brownian_step_pow_four hW hpn hm' ha' (hA n) i4, ?_, ?_⟩
    · calc ∫ γ, (stepSum p a n γ + dot (a n γ) (γ (p (n + 1)) - γ (p n))) ^ 2 ∂W
          ≤ ∫ γ, stepSum p a n γ ^ 2 ∂W + ((p (n + 1) : ℝ) - p n) * c2 := s2
        _ ≤ c2 * ((p n : ℝ) - p 0) + ((p (n + 1) : ℝ) - p n) * c2 := by linarith
        _ = c2 * ((p (n + 1) : ℝ) - p 0) := by ring
    · set D : ℝ := (p n : ℝ) - p 0 with hDdef
      set r : ℝ := (p (n + 1) : ℝ) - p n with hrdef
      have hsum : (p (n + 1) : ℝ) - p 0 = D + r := by rw [hDdef, hrdef]; ring
      rw [hsum]
      have hm2b : ∫ γ, stepSum p a n γ ^ 2 ∂W ≤ c2 * D := b2
      have h6 : 6 * r * c2 * ∫ γ, stepSum p a n γ ^ 2 ∂W ≤ 6 * r * c2 * (c2 * D) :=
        mul_le_mul_of_nonneg_left hm2b (by positivity)
      have hr2 : r ^ 2 * c4 ≤ r ^ 2 * K := mul_le_mul_of_nonneg_left hK4 (sq_nonneg r)
      have hcross : 6 * r * c2 * (c2 * D) ≤ 2 * K * r * D := by
        have : 6 * c2 ^ 2 ≤ 2 * K := by linarith
        nlinarith [mul_nonneg hr0 hD]
      calc ∫ γ, (stepSum p a n γ + dot (a n γ) (γ (p (n + 1)) - γ (p n))) ^ 4 ∂W
          ≤ ∫ γ, stepSum p a n γ ^ 4 ∂W + 6 * r * c2 * ∫ γ, stepSum p a n γ ^ 2 ∂W +
              r ^ 2 * c4 := s4
        _ ≤ K * D ^ 2 + 2 * K * r * D + K * r ^ 2 := by nlinarith
        _ = K * (D + r) ^ 2 := by ring

end EinsteinFull.StroockVaradhan
