import EinsteinFull.StroockVaradhan.GaussResolventAssembly
import EinsteinFull.StroockVaradhan.GlobalCZ

/-!
# The second-derivative bound for the Gaussian resolvent

The resolvent measure has mass `1 / λ`, so `‖R_λ h‖_p ≤ λ⁻¹ ‖h‖_p`. For compactly supported
smooth `g`, `Δ R_λ g = 2 (λ R_λ g - g)` has `‖Δ R_λ g‖_p ≤ 4 ‖g‖_p`, the second derivatives of
`R_λ g = R_λ` of those of `g` are square integrable, and the global Calderón–Zygmund bound gives
`‖∂ᵢ∂ⱼ R_λ g‖_p ≤ 4 K p ‖g‖_p`.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem expTime_univ {lam : ℝ} (hlam : 0 < lam) :
    expTime lam univ = ENNReal.ofReal (1 / lam) := by
  rw [expTime, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := exp_neg_integrableOn_Ioi 0 hlam
  rw [← show ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) = 1 / lam by
    rw [integral_exp_mul_Ioi (by linarith) 0]
    field_simp
    simp]
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun t => (Real.exp_pos _).le)]
  refine lintegral_congr fun t => ?_
  simp only [expDensity, ENNReal.ofReal]

theorem resMeasure_univ {lam : ℝ} (hlam : 0 < lam) :
    resMeasure d lam univ = ENNReal.ofReal (1 / lam) := by
  have := isFiniteMeasure_expTime hlam
  rw [resMeasure, Measure.map_apply measurable_sqrt_smul MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, expTime_univ hlam, measure_univ (μ := stdGauss d),
    mul_one]

/-- The resolvent is bounded on `Lᵖ` with norm `λ⁻¹`. -/
theorem eLpNorm_gaussRes_le {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp : 1 < p) (hptop : p ≠ ∞)
    {h : Vec d → ℝ} (hh : Continuous h) {C : ℝ} (hC : ∀ y, |h y| ≤ C) :
    eLpNorm (gaussRes lam h) p volume ≤ ENNReal.ofReal (1 / lam) * eLpNorm h p volume := by
  have := isFiniteMeasure_resMeasure (d := d) hlam
  have hcont : Continuous (gaussRes lam h) :=
    continuous_tavg hh (fun y => by simpa only [Real.norm_eq_abs] using hC y)
  have hb := eLpNorm_translate_le (ν := resMeasure d lam) hp hptop measurable_id hh.measurable
    hcont.aestronglyMeasurable (fun x => enorm_integral_le_lintegral_enorm _)
  rwa [resMeasure_univ hlam] at hb

/-- The Laplacian of the resolvent is bounded on `Lᵖ` by `4`. -/
theorem eLpNorm_lap_gaussRes_le {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp : 1 < p)
    (hptop : p ≠ ∞) {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) :
    eLpNorm (lap (gaussRes lam g)) p volume ≤ ENNReal.ofReal 4 * eLpNorm g p volume := by
  have hgb := allDerivBounded_of_hasCompactSupport hg hgc
  obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hgc
  have hC' : ∀ y, |g y| ≤ C := fun y => by simpa only [Real.norm_eq_abs] using hC y
  have hfun : lap (gaussRes lam g) = (2 * lam) • gaussRes lam g - (2 : ℝ) • g := by
    funext x
    have h := gaussRes_lap_eq hlam hgb x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    unfold lap
    linarith
  have hp1 : 1 ≤ p := hp.le
  rw [hfun]
  refine (eLpNorm_sub_le hp1).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity),
    Real.enorm_eq_ofReal (by norm_num)]
  calc ENNReal.ofReal (2 * lam) * eLpNorm (gaussRes lam g) p volume +
        ENNReal.ofReal 2 * eLpNorm g p volume
      ≤ ENNReal.ofReal (2 * lam) * (ENNReal.ofReal (1 / lam) * eLpNorm g p volume) +
        ENNReal.ofReal 2 * eLpNorm g p volume := by
        gcongr
        exact eLpNorm_gaussRes_le hlam hp hptop hg.continuous hC'
    _ = ENNReal.ofReal 4 * eLpNorm g p volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by norm_num)]
        congr 2
        field_simp
        norm_num

/-- The second-derivative bound for the resolvent: `‖∂ᵢ∂ⱼ R_λ g‖_p ≤ 4 K p ‖g‖_p`. -/
theorem exists_memLp_D2_gaussRes (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : ℝ, 4 ≤ p → ∀ lam : ℝ, 0 < lam → ∀ g : Vec d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ i j,
        MemLp (D2 (gaussRes lam g) i j) (ENNReal.ofReal p) volume ∧
          (eLpNorm (D2 (gaussRes lam g) i j) (ENNReal.ofReal p) volume).toReal ≤
            4 * K * p * (eLpNorm g (ENNReal.ofReal p) volume).toReal := by
  obtain ⟨K, hK, hCZ⟩ := exists_eLpNorm_D2_le hd
  refine ⟨K, hK, fun p hp lam hlam g hg hgc i j => ?_⟩
  have := isFiniteMeasure_resMeasure (d := d) hlam
  have hgb := allDerivBounded_of_hasCompactSupport hg hgc
  set w := gaussRes lam g with hwdef
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_tavg hgb
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hgLp : MemLp g (ENNReal.ofReal p) volume := hg.continuous.memLp_of_hasCompactSupport hgc
  -- square-integrable second derivatives
  have hD2L2 : ∀ a b : Fin d, MemLp (D2 w a b) 2 volume := by
    intro a b
    have hD2g : ContDiff ℝ (⊤ : ℕ∞) (D2 g a b) := contDiff_D2 hg a b
    have hD2gc : HasCompactSupport (D2 g a b) :=
      (hgc.fderiv_apply (𝕜 := ℝ) (unitVector b)).fderiv_apply (𝕜 := ℝ) (unitVector a)
    obtain ⟨C, hC⟩ := hD2g.continuous.bounded_above_of_compact_support hD2gc
    have hfun : D2 w a b = gaussRes lam (D2 g a b) := funext fun x => D2_tavg hgb a b x
    rw [hfun]
    have h := eLpNorm_gaussRes_le hlam (p := 2) (by norm_num) (by norm_num) hD2g.continuous
      (C := C) (fun y => by simpa only [Real.norm_eq_abs] using hC y)
    exact lt_of_le_of_lt h (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hD2g.continuous.memLp_of_hasCompactSupport hD2gc))
  have hJ : ∀ k, Integrable (fun x => PDE.vecNormSq (PDE.classicalGradient (D1 w k) x)) := by
    intro k
    have hfun : (fun x => PDE.vecNormSq (PDE.classicalGradient (D1 w k) x)) =
        fun x => ∑ a, D2 w a k x ^ 2 := by
      funext x
      unfold PDE.vecNormSq PDE.vecDot
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sq]
      rfl
    rw [hfun]
    exact integrable_finsetSum _ fun a _ =>
      (memLp_two_iff_integrable_sq ((contDiff_D2 hw a k).continuous.aestronglyMeasurable)).mp
        (hD2L2 a k)
  have hlapLp : MemLp (lap w) (ENNReal.ofReal p) volume :=
    lt_of_le_of_lt (eLpNorm_lap_gaussRes_le hlam hp1 ENNReal.ofReal_ne_top hg hgc)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgLp)
  have hb : eLpNorm (D2 w i j) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (K * p) * (ENNReal.ofReal 4 * eLpNorm g (ENNReal.ofReal p) volume) :=
    (hCZ p hp w hw hJ hlapLp i j).trans (by
      gcongr
      exact eLpNorm_lap_gaussRes_le hlam hp1 ENNReal.ofReal_ne_top hg hgc)
  have hfin : ENNReal.ofReal (K * p) * (ENNReal.ofReal 4 * eLpNorm g (ENNReal.ofReal p) volume) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgLp.ne)
  refine ⟨lt_of_le_of_lt hb (lt_top_iff_ne_top.mpr hfin), ?_⟩
  refine (ENNReal.toReal_mono hfin hb).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by norm_num)]
  ring

end EinsteinFull.StroockVaradhan
