import EinsteinFull.StroockVaradhan.MarginalUniqueness
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The martingale problem for smooth tests with bounded derivatives

A solution of the martingale problem for compactly supported smooth tests also satisfies the
martingale identity for every smooth test whose values and first two derivatives are bounded.
The test is multiplied by the rescaled cutoffs `χ(y / (k + 1))`; by the Leibniz rule these
products have uniformly bounded first and second derivatives, they agree with the test near any
point for large `k`, and dominated convergence passes to the limit.
-/

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- A smooth function whose values and first two iterated derivatives are bounded by `m`. -/
def BoundedC2 (m : ℝ) (u : Vec d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) u ∧ ∀ n : ℕ, n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n u x‖ ≤ m

theorem norm_unitVector_le (j : Fin d) : ‖unitVector j‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  by_cases h : k = j
  · subst h
    simp [unitVector]
  · simp [unitVector, h]

theorem BoundedC2.abs_le {u : Vec d → ℝ} {m : ℝ} (hu : BoundedC2 m u) (x : Vec d) :
    |u x| ≤ m := by
  have h0 := hu.2 0 (by norm_num) x
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0

theorem BoundedC2.nonneg {u : Vec d → ℝ} {m : ℝ} (hu : BoundedC2 m u) : 0 ≤ m :=
  (norm_nonneg _).trans (hu.2 0 (by norm_num) 0)

theorem BoundedC2.abs_D1_le {u : Vec d → ℝ} {m : ℝ} (hu : BoundedC2 m u) (j : Fin d)
    (x : Vec d) : |D1 u j x| ≤ m := by
  have h1 := hu.2 1 (by norm_num) x
  rw [norm_iteratedFDeriv_one] at h1
  calc |D1 u j x| = ‖fderiv ℝ u x (unitVector j)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ u x‖ * ‖unitVector j‖ := (fderiv ℝ u x).le_opNorm _
    _ ≤ m * 1 := mul_le_mul h1 (norm_unitVector_le j) (norm_nonneg _) hu.nonneg
    _ = m := mul_one m

theorem BoundedC2.abs_D2_le {u : Vec d → ℝ} {m : ℝ} (hu : BoundedC2 m u) (i j : Fin d)
    (x : Vec d) : |D2 u i j x| ≤ m := by
  have hu2 : ContDiff ℝ 2 u := contDiff_two_of_top hu.1
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have heq : D2 u i j x = fderiv ℝ (fderiv ℝ u) x (unitVector i) (unitVector j) := by
    unfold D2
    rw [fderiv_clm_apply hdiff (differentiableAt_const _)]
    simp
  have h2 := hu.2 2 le_rfl x
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2
  rw [heq, ← Real.norm_eq_abs]
  calc ‖fderiv ℝ (fderiv ℝ u) x (unitVector i) (unitVector j)‖
      ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖unitVector i‖ * ‖unitVector j‖ :=
        (fderiv ℝ (fderiv ℝ u) x).le_opNorm₂ _ _
    _ ≤ m * 1 * 1 :=
        mul_le_mul (mul_le_mul h2 (norm_unitVector_le i) (norm_nonneg _) hu.nonneg)
          (norm_unitVector_le j) (norm_nonneg _) (mul_nonneg hu.nonneg zero_le_one)
    _ = m := by ring

/-- The generator of bounded coefficients is bounded on a test with bounded derivatives. -/
theorem abs_svGenerator_le {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}
    (h : BddCoef A b M) {u : Vec d → ℝ} {m : ℝ} (hu : BoundedC2 m u) (y : Vec d) :
    |External.Draft.svGenerator A b u y| ≤
      (1 / 2 : ℝ) * (d * (d * (M * m))) + d * (M * m) := by
  unfold External.Draft.svGenerator
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j, A y i j *
          fderiv ℝ (fun z => fderiv ℝ u z (unitVector j)) y (unitVector i)|
        ≤ ∑ _i : Fin d, ((d : ℝ) * (M * m)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j, |A y i j * fderiv ℝ (fun z => fderiv ℝ u z (unitVector j)) y (unitVector i)|
              ≤ ∑ _j : Fin d, (M * m) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul]
                exact mul_le_mul (h.Ab y i j) (hu.abs_D2_le i j y) (abs_nonneg _)
                  ((abs_nonneg _).trans (h.Ab y i j))
            _ = d * (M * m) := by simp
      _ = d * (d * (M * m)) := by simp
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |b y i * fderiv ℝ u y (unitVector i)| ≤ ∑ _i : Fin d, (M * m) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (h.bb y i) (hu.abs_D1_le i y) (abs_nonneg _)
            ((abs_nonneg _).trans (h.bb y i))
      _ = d * (M * m) := by simp

/-- The fixed smooth cutoff, equal to one on the closed unit ball. -/
noncomputable def cutoff (d : ℕ) : ContDiffBump (0 : Vec d) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The test multiplied by the cutoff rescaled to the ball of radius `k + 1`. -/
noncomputable def cutoffApprox (u : Vec d → ℝ) (k : ℕ) (y : Vec d) : ℝ :=
  cutoff d (((k : ℝ) + 1)⁻¹ • y) * u y

theorem contDiff_cutoffApprox {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffApprox u k) :=
  ((cutoff d).contDiff.comp (contDiff_const_smul _)).mul hu

theorem hasCompactSupport_cutoffApprox (u : Vec d → ℝ) (k : ℕ) :
    HasCompactSupport (cutoffApprox u k) := by
  have hc : HasCompactSupport fun y : Vec d => cutoff d (((k : ℝ) + 1)⁻¹ • y) :=
    (cutoff d).hasCompactSupport.comp_smul (inv_ne_zero (by positivity))
  exact hc.mul_right

/-- Near any point the approximations eventually coincide with the test. -/
theorem eventually_cutoffApprox_eventuallyEq (u : Vec d → ℝ) (y : Vec d) :
    ∀ᶠ k in atTop, cutoffApprox u k =ᶠ[𝓝 y] u := by
  filter_upwards [eventually_ge_atTop ⌈‖y‖⌉₊] with k hk
  filter_upwards [Metric.ball_mem_nhds y one_pos] with z hz
  have hky : ‖y‖ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hz' : ‖z‖ ≤ (k : ℝ) + 1 := by
    have := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    linarith
  have hmem : ((k : ℝ) + 1)⁻¹ • z ∈ Metric.closedBall (0 : Vec d) (cutoff d).rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by positivity))]
    change ((k : ℝ) + 1)⁻¹ * ‖z‖ ≤ 1
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact hz'
  simp only [cutoffApprox, (cutoff d).one_of_mem_closedBall hmem, one_mul]

/-- The approximations have uniformly bounded first and second derivatives. -/
theorem exists_boundedC2_cutoffApprox {u : Vec d → ℝ} {m : ℝ} (hu : BoundedC2 m u) :
    ∃ m' : ℝ, ∀ k, BoundedC2 m' (cutoffApprox u k) := by
  have hbd (n : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (cutoff d) x‖ ≤ C :=
    ((cutoff d).contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      ((cutoff d).hasCompactSupport.iteratedFDeriv n)
  choose C hC using hbd
  have hC0 (n : ℕ) : 0 ≤ C n := (norm_nonneg _).trans (hC n 0)
  set c := C 0 + C 1 + C 2 with hc
  have hcn (n : ℕ) (hn : n ≤ 2) (x : Vec d) : ‖iteratedFDeriv ℝ n (cutoff d) x‖ ≤ c := by
    have h0 := hC0 0
    have h1 := hC0 1
    have h2 := hC0 2
    interval_cases n
    · linarith [hC 0 x]
    · linarith [hC 1 x]
    · linarith [hC 2 x]
  have hm := hu.nonneg
  have hc0 : 0 ≤ c := by
    have := hC0 0
    have := hC0 1
    have := hC0 2
    positivity
  refine ⟨4 * c * m, fun k => ⟨contDiff_cutoffApprox hu.1 k, fun n hn x => ?_⟩⟩
  set r : ℝ := ((k : ℝ) + 1)⁻¹ with hr
  have hr0 : 0 ≤ r := inv_nonneg.mpr (by positivity)
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  let g : Vec d →L[ℝ] Vec d := r • ContinuousLinearMap.id ℝ (Vec d)
  have hg : ‖g‖ ≤ 1 := by
    change ‖r • ContinuousLinearMap.id ℝ (Vec d)‖ ≤ 1
    refine (norm_smul_le r (ContinuousLinearMap.id ℝ (Vec d))).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    calc r * ‖ContinuousLinearMap.id ℝ (Vec d)‖ ≤ 1 * 1 :=
          mul_le_mul hr1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hχk : (fun y : Vec d => cutoff d (r • y)) = (cutoff d) ∘ g := by
    funext y
    simp [g]
  have hχd (i : ℕ) (hi : i ≤ 2) (y : Vec d) :
      ‖iteratedFDeriv ℝ i (fun y : Vec d => cutoff d (r • y)) y‖ ≤ c := by
    rw [hχk, g.iteratedFDeriv_comp_right (cutoff d).contDiff y (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    calc ‖iteratedFDeriv ℝ i (cutoff d) (g y)‖ * ∏ _k : Fin i, ‖g‖ ≤ c * 1 := by
          refine mul_le_mul (hcn i hi _) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hc0
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_one₀ (norm_nonneg _) hg
      _ = c := mul_one c
  have hχs : ContDiff ℝ 2 (fun y : Vec d => cutoff d (r • y)) :=
    contDiff_two_of_top ((cutoff d).contDiff.comp (contDiff_const_smul _))
  have hu2 : ContDiff ℝ 2 u := contDiff_two_of_top hu.1
  have hL := norm_iteratedFDeriv_mul_le hχs hu2 x (n := n) (by exact_mod_cast hn)
  change ‖iteratedFDeriv ℝ n (fun y => cutoff d (r • y) * u y) x‖ ≤ 4 * c * m
  refine hL.trans ?_
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y : Vec d => cutoff d (r • y)) x‖ *
        ‖iteratedFDeriv ℝ (n - i) u x‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * c * m := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        gcongr
        · exact hχd i (hin.trans hn) x
        · exact hu.2 (n - i) ((Nat.sub_le n i).trans hn) x
    _ = (2 : ℝ) ^ n * c * m := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose n
    _ ≤ 4 * c * m := by
        have : (2 : ℝ) ^ n ≤ 4 := by
          calc (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
            _ = 4 := by norm_num
        gcongr

/-- A path functional of approximations converges when the approximations coincide with the
test near every point eventually. -/
theorem tendsto_compensatedTest_of_eventuallyEq {A : Vec d → Mat d} {b : Vec d → Vec d}
    {M : ℝ} (h : BddCoef A b M) {f : Vec d → ℝ} {u : ℕ → Vec d → ℝ} {m : ℝ}
    (hu : ∀ k, BoundedC2 m (u k)) (hev : ∀ y, ∀ᶠ k in atTop, u k =ᶠ[𝓝 y] f)
    (γ : Path d) (t : ℝ≥0) :
    Tendsto (fun k => compensatedTest (External.Draft.svGenerator A b) (u k) t γ) atTop
      (𝓝 (compensatedTest (External.Draft.svGenerator A b) f t γ)) := by
  have hval (y : Vec d) : Tendsto (fun k => u k y) atTop (𝓝 (f y)) :=
    tendsto_const_nhds.congr' ((hev y).mono fun k hk => hk.eq_of_nhds.symm)
  have h1 (j : Fin d) (y : Vec d) : Tendsto (fun k => D1 (u k) j y) atTop (𝓝 (D1 f j y)) :=
    tendsto_const_nhds.congr' ((hev y).mono fun k hk => by
      show fderiv ℝ f y (unitVector j) = fderiv ℝ (u k) y (unitVector j)
      rw [hk.fderiv_eq])
  have h2 (i j : Fin d) (y : Vec d) :
      Tendsto (fun k => D2 (u k) i j y) atTop (𝓝 (D2 f i j y)) :=
    tendsto_const_nhds.congr' ((hev y).mono fun k hk => by
      have hk' : (fun z => fderiv ℝ (u k) z (unitVector j)) =ᶠ[𝓝 y]
          fun z => fderiv ℝ f z (unitVector j) :=
        hk.fderiv.mono fun z hz => by
          show fderiv ℝ (u k) z (unitVector j) = fderiv ℝ f z (unitVector j)
          rw [hz]
      show fderiv ℝ (fun z => fderiv ℝ f z (unitVector j)) y (unitVector i) =
        fderiv ℝ (fun z => fderiv ℝ (u k) z (unitVector j)) y (unitVector i)
      rw [hk'.fderiv_eq])
  unfold compensatedTest
  refine Tendsto.sub (Tendsto.sub (hval (γ t)) (hval (γ 0))) ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (1 / 2 : ℝ) * (d * (d * (M * m))) + d * (M * m)) ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun k =>
      ((h.measurable_gen (u k)).comp
        (γ.continuous.comp continuous_real_toNNReal).measurable).aestronglyMeasurable
  · exact Eventually.of_forall fun k => Eventually.of_forall fun s _ => by
      rw [Real.norm_eq_abs]
      exact abs_svGenerator_le h (hu k) _
  · exact Eventually.of_forall fun s _ => h.gen_tendsto h1 h2 _

/-- A solution satisfies the martingale identity for every smooth test whose values and first two
derivatives are bounded. -/
theorem setIntegral_compensatedTest_eq_zero {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}
    (h : BddCoef A b M) {μ : Measure (Vec d)} {P : Measure (Path d)}
    (hP : SolvesMPLaw (External.Draft.svGenerator A b) μ P) {u : Vec d → ℝ} {m : ℝ}
    (hu : BoundedC2 m u) {s t : ℝ≥0} (hst : s ≤ t) {B : Set (Path d)}
    (hB : MeasurableSet[pathFiltration d s] B) :
    ∫ γ in B, (compensatedTest (External.Draft.svGenerator A b) u t γ -
      compensatedTest (External.Draft.svGenerator A b) u s γ) ∂P = 0 := by
  have := hP.1
  obtain ⟨m', hm'⟩ := exists_boundedC2_cutoffApprox hu
  set L := External.Draft.svGenerator A b
  have hmeas (v : Vec d → ℝ) (hv : Continuous v) (r : ℝ≥0) :
      StronglyMeasurable (compensatedTest L v r) :=
    ((stronglyAdapted_compensatedTest_of_measurable L v hv (h.measurable_gen v)) r).mono
      ((pathFiltration d).le r)
  have hlim : Tendsto (fun k => ∫ γ in B, (compensatedTest L (cutoffApprox u k) t γ -
      compensatedTest L (cutoffApprox u k) s γ) ∂P) atTop
      (𝓝 (∫ γ in B, (compensatedTest L u t γ - compensatedTest L u s γ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => (2 * m' + ((1 / 2 : ℝ) * (d * (d * (M * m'))) + d * (M * m')) * t) +
        (2 * m' + ((1 / 2 : ℝ) * (d * (d * (M * m'))) + d * (M * m')) * s)) ?_
      (integrable_const _) ?_ ?_
    · exact fun k => ((hmeas _ (hm' k).1.continuous t).sub
        (hmeas _ (hm' k).1.continuous s)).aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun γ => ?_
      have hT := norm_compensatedTest_le L (cutoffApprox u k) (fun y => (hm' k).abs_le y)
        (fun y => abs_svGenerator_le h (hm' k) y) t γ
      have hS := norm_compensatedTest_le L (cutoffApprox u k) (fun y => (hm' k).abs_le y)
        (fun y => abs_svGenerator_le h (hm' k) y) s γ
      have h3 := norm_sub_le (compensatedTest L (cutoffApprox u k) t γ)
        (compensatedTest L (cutoffApprox u k) s γ)
      linarith
    · exact Eventually.of_forall fun γ =>
        (tendsto_compensatedTest_of_eventuallyEq h hm'
          (eventually_cutoffApprox_eventuallyEq u) γ t).sub
        (tendsto_compensatedTest_of_eventuallyEq h hm'
          (eventually_cutoffApprox_eventuallyEq u) γ s)
  have hzero (k : ℕ) : ∫ γ in B, (compensatedTest L (cutoffApprox u k) t γ -
      compensatedTest L (cutoffApprox u k) s γ) ∂P = 0 :=
    hP.2.2 _ (contDiff_cutoffApprox hu.1 k) (hasCompactSupport_cutoffApprox u k) s t hst B hB
  exact tendsto_nhds_unique hlim (by simpa only [hzero] using tendsto_const_nhds)

end EinsteinFull.StroockVaradhan
