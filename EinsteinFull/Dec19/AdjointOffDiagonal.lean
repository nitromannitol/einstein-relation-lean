import EinsteinFull.Dec19.AdjointForwardSup
import EinsteinRelation.TimeChange.EuclideanTransport

/-! Off-diagonal `L²` estimates for both physical evolutions of one fixed
elliptic field, between a ball and data supported away from it. -/

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace EinsteinFull
open EinsteinRelation

variable {d : ℕ}

theorem adj_dist_lipschitz (x a b : Vec d) :
    |euclideanNorm (a - x) - euclideanNorm (b - x)| ≤ euclideanNorm (a - b) := by
  have h1 := TimeChange.euclideanNorm_add_le (a - b) (b - x)
  have h2 := TimeChange.euclideanNorm_add_le (b - a) (a - x)
  rw [sub_add_sub_cancel] at h1 h2
  have h3 : euclideanNorm (b - a) = euclideanNorm (a - b) := by
    rw [← neg_sub a b]
    unfold euclideanNorm euclideanSq dot
    simp only [Pi.neg_apply, neg_mul_neg]
  rw [h3] at h2
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

theorem adj_dist_continuous (x : Vec d) : Continuous fun y : Vec d => euclideanNorm (y - x) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- A weight which is bounded by `c` on the support of `f`. -/
theorem adj_weight_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ)
    (w : α → ℝ) (hw : Measurable w) (hw0 : ∀ y, 0 ≤ w y) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ᵐ y ∂μ, f y ≠ 0 → w y ≤ c) :
    MemLp (fun y => (w y : ℂ) * f y) 2 μ ∧
      (eLpNorm (fun y => (w y : ℂ) * f y) 2 μ).toReal ≤ c * ‖f‖ := by
  have hle : ∀ᵐ y ∂μ, ‖(w y : ℂ) * f y‖ ≤ c * ‖f y‖ := by
    filter_upwards [h] with y hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 y)]
    by_cases h0 : f y = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (hy h0) (norm_nonneg _)
  have hm : AEStronglyMeasurable (fun y => (w y : ℂ) * f y) μ :=
    (Complex.measurable_ofReal.comp hw).aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable
  refine ⟨(Lp.memLp f).of_le_mul hm hle, ?_⟩
  have h' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hle 2)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← Lp.norm_def] at h'

/-- The transpose evolution of data supported away from a ball, on the ball. -/
theorem adj_offdiag_transpose {a : Vec d → Mat d} {Λ : ℝ}
    (hell : ∀ x, S5Elliptic (fun j k => a x j k) Λ)
    (hmeas : ∀ j k, Measurable fun x => a x j k) (i : Fin d) (ζ : ℂ)
    {P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Vec d))}
    (hP : IsPhysicalComplexTransposeSemigroup a i ζ P Pdag) (x : Vec d) (s : ℝ≥0)
    (q R ρ : ℝ) (hq : 0 ≤ q) (f : Lp ℂ 2 (volume : Measure (Vec d)))
    (hf : ∀ᵐ y ∂volume, euclideanNorm (y - x) < ρ → f y = 0) :
    (∫ y in {y | euclideanNorm (y - x) < R}, ‖(Pdag s f) y‖ ^ 2) ≤
      (Real.exp (q * R) * Real.exp (5 * Λ ^ 3 * (‖ζ‖ ^ 2 + q ^ 2) * (s : ℝ)) *
        Real.exp (-q * ρ) * ‖f‖) ^ 2 := by
  set ψ : Vec d → ℝ := fun y => euclideanNorm (y - x) with hψdef
  have hψc : Continuous ψ := adj_dist_continuous x
  have hw := adj_weight_bound f (fun y => Real.exp (-q * ψ y))
    (Real.continuous_exp.comp (hψc.const_mul (-q))).measurable
    (fun y => (Real.exp_pos _).le) (Real.exp (-q * ρ)) (Real.exp_pos _).le (by
      filter_upwards [hf] with y hy h0
      refine Real.exp_le_exp.mpr ?_
      have h1 : ρ ≤ ψ y := not_lt.mp fun h => h0 (hy h)
      nlinarith [mul_le_mul_of_nonneg_left h1 hq])
  obtain ⟨hm, hn⟩ := s5_weighted_transpose hell hmeas i ζ hP s (-q) (adj_dist_lipschitz x) f hw.1
  rw [neg_sq] at hn
  set g : Vec d → ℂ := fun y => ((Real.exp (-q * ψ y) : ℝ) : ℂ) * (Pdag s f) y with hgdef
  have hgn : (eLpNorm g 2 volume).toReal ≤
      Real.exp (5 * Λ ^ 3 * (‖ζ‖ ^ 2 + q ^ 2) * (s : ℝ)) * (Real.exp (-q * ρ) * ‖f‖) :=
    hn.trans (mul_le_mul_of_nonneg_left hw.2 (Real.exp_pos _).le)
  have hg2 : (∫ y, ‖g y‖ ^ 2) = (eLpNorm g 2 volume).toReal ^ 2 := by
    have h := adj_norm_sq_eq_integral (hm.toLp g)
    rw [Lp.norm_toLp] at h
    rw [h]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with y hy
    rw [hy]
  have hEm : MeasurableSet {y | ψ y < R} := measurableSet_lt hψc.measurable measurable_const
  have h1 : (∫ y in {y | ψ y < R}, ‖(Pdag s f) y‖ ^ 2) ≤
      Real.exp (q * R) ^ 2 * ∫ y, ‖g y‖ ^ 2 := by
    have hgi : Integrable (fun y => Real.exp (q * R) ^ 2 * ‖g y‖ ^ 2) volume :=
      hm.norm.integrable_sq.const_mul _
    rw [← integral_const_mul]
    refine le_trans ?_ (setIntegral_le_integral (s := {y | ψ y < R}) hgi
      (Filter.Eventually.of_forall fun y => by positivity))
    refine setIntegral_mono_on
      ((Lp.memLp (Pdag s f)).norm.integrable_sq.integrableOn) hgi.integrableOn hEm ?_
    intro y hy
    change ψ y < R at hy
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hgdef]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
    nlinarith [mul_le_mul_of_nonneg_left hy.le hq]
  refine h1.trans ?_
  rw [hg2, ← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) ?_ 2
  refine (mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le).trans_eq ?_
  ring

/-- The forward evolution of data supported away from a ball, on the ball, by
duality with the weighted transpose estimate. -/
theorem adj_offdiag_forward {a : Vec d → Mat d} {Λ : ℝ}
    (hell : ∀ x, S5Elliptic (fun j k => a x j k) Λ)
    (hmeas : ∀ j k, Measurable fun x => a x j k) (i : Fin d) (ζ : ℂ)
    {P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Vec d))}
    (hP : IsPhysicalComplexTransposeSemigroup a i ζ P Pdag) (x : Vec d) (s : ℝ≥0)
    (q R ρ : ℝ) (hq : 0 ≤ q) (f : Lp ℂ 2 (volume : Measure (Vec d)))
    (hf : ∀ᵐ y ∂volume, euclideanNorm (y - x) < ρ → f y = 0) :
    (∫ y in {y | euclideanNorm (y - x) < R}, ‖(P s f) y‖ ^ 2) ≤
      (Real.exp (q * R) * Real.exp (5 * Λ ^ 3 * (‖ζ‖ ^ 2 + q ^ 2) * (s : ℝ)) *
        Real.exp (-q * ρ) * ‖f‖) ^ 2 := by
  set ψ : Vec d → ℝ := fun y => euclideanNorm (y - x) with hψdef
  have hψc : Continuous ψ := adj_dist_continuous x
  set E : Set (Vec d) := {y | ψ y < R} with hEdef
  have hEm : MeasurableSet E := measurableSet_lt hψc.measurable measurable_const
  set u := P s f with hu
  set g0 : Vec d → ℂ := E.indicator (fun y => star (u y)) with hg0
  have hg0m : MemLp g0 2 volume := (Lp.memLp u).star.indicator hEm
  set g : Lp ℂ 2 (volume : Measure (Vec d)) := hg0m.toLp g0 with hg
  have hgae : ∀ᵐ y ∂volume, g y = g0 y := hg0m.coeFn_toLp
  set N : ℝ := √(∫ y in E, ‖u y‖ ^ 2) with hN
  have hI : 0 ≤ ∫ y in E, ‖u y‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hN2 : N ^ 2 = ∫ y in E, ‖u y‖ ^ 2 := Real.sq_sqrt hI
  have hgN : ‖g‖ = N := by
    have h : ‖g‖ ^ 2 = N ^ 2 := by
      rw [hN2, adj_norm_sq_eq_integral, ← integral_indicator hEm]
      refine integral_congr_ae ?_
      filter_upwards [hgae] with y hy
      rw [hy, hg0]
      by_cases h : y ∈ E
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, norm_star]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero,
          zero_pow two_ne_zero]
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp h
  have hpair : (∫ y, u y * g y) = ((N ^ 2 : ℝ) : ℂ) := by
    rw [hN2, ← integral_indicator hEm, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hgae] with y hy
    rw [hy, hg0]
    by_cases h : y ∈ E
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ← starRingEnd_apply, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero, Complex.ofReal_zero]
  have hwg := adj_weight_bound g (fun y => Real.exp (q * ψ y))
    (Real.continuous_exp.comp (hψc.const_mul q)).measurable
    (fun y => (Real.exp_pos _).le) (Real.exp (q * R)) (Real.exp_pos _).le (by
      filter_upwards [hgae] with y hy h0
      have hyE : y ∈ E := by
        by_contra h
        exact h0 (by rw [hy, hg0, Set.indicator_of_notMem h])
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hyE) hq))
  have hwf := adj_weight_bound f (fun y => Real.exp (-q * ψ y))
    (Real.continuous_exp.comp (hψc.const_mul (-q))).measurable
    (fun y => (Real.exp_pos _).le) (Real.exp (-q * ρ)) (Real.exp_pos _).le (by
      filter_upwards [hf] with y hy h0
      refine Real.exp_le_exp.mpr ?_
      have h1 : ρ ≤ ψ y := not_lt.mp fun h => h0 (hy h)
      nlinarith [mul_le_mul_of_nonneg_left h1 hq])
  obtain ⟨hm, hn⟩ := s5_weighted_transpose hell hmeas i ζ hP s q (adj_dist_lipschitz x) g hwg.1
  set W : ℝ := Real.exp (q * R) * Real.exp (5 * Λ ^ 3 * (‖ζ‖ ^ 2 + q ^ 2) * (s : ℝ)) *
    Real.exp (-q * ρ) with hW
  have hW0 : 0 ≤ W := by positivity
  have h2 : N ^ 2 ≤ (Real.exp (-q * ρ) * ‖f‖) *
      (Real.exp (5 * Λ ^ 3 * (‖ζ‖ ^ 2 + q ^ 2) * (s : ℝ)) * (Real.exp (q * R) * N)) := by
    have h := adj_norm_integral_mul_le (hwf.1.toLp _) (hm.toLp _)
    have he : (∫ y, (hwf.1.toLp _) y * (hm.toLp _) y) = ∫ y, f y * (Pdag s g) y := by
      refine integral_congr_ae ?_
      filter_upwards [hwf.1.coeFn_toLp, hm.coeFn_toLp] with y h1 h2
      rw [h1, h2]
      have e : (Real.exp (-q * ψ y) : ℂ) * (Real.exp (q * ψ y) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
          Complex.ofReal_one]
      calc _ = ((Real.exp (-q * ψ y) : ℂ) * (Real.exp (q * ψ y) : ℂ)) *
            (f y * (Pdag s g) y) := by ring
        _ = _ := by rw [e, one_mul]
    rw [he, ← hP.2.2.2.2 s f g, ← hu, hpair, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), Lp.norm_toLp, Lp.norm_toLp] at h
    refine h.trans (mul_le_mul hwf.2 (hn.trans ?_) ENNReal.toReal_nonneg (by positivity))
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← hgN]
    exact hwg.2
  have h3 : N ≤ W * ‖f‖ := by
    rcases eq_or_lt_of_le (show 0 ≤ N from Real.sqrt_nonneg _) with h0 | h0
    · rw [← h0]
      positivity
    · refine le_of_mul_le_mul_right ?_ h0
      calc N * N = N ^ 2 := (sq _).symm
        _ ≤ _ := h2
        _ = W * ‖f‖ * N := by
          rw [hW]
          ring
  change (∫ y in E, ‖u y‖ ^ 2) ≤ _
  rw [← hN2]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2

end EinsteinFull
