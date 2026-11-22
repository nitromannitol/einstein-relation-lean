import EinsteinFull.StroockVaradhan.DriftLimit

/-!
# Existence for bounded measurable drifts near the identity

There is `κ > 0` such that, for a continuous uniformly continuous diffusion matrix `A` with
positive semidefinite values uniformly within `κ` of the identity and a bounded measurable drift
`b`, every solution of the martingale problem obeys the Krylov bound on bounded measurable
compactly supported functions, and from every point there is a solution with stopped
fourth-moment bounds depending only on the dimension, `κ` and the bound of `b`. The solution is a
weak cluster point of solutions for uniformly continuous drifts converging to `b` in `Lᵖ` on
balls, built from Euler laws with the dispersion `√A`.
-/

open MeasureTheory Filter Set Topology Metric
open scoped NNReal ENNReal BoundedContinuousFunction MatrixOrder

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The stopped fourth-moment constant for dispersions bounded by `Mσ` and drifts bounded by
`Mβ`. -/
noncomputable def stoppedMomentConst (d : ℕ) (Mσ Mβ : ℝ) (T : ℝ≥0) : ℝ :=
  d * (8 * eulerMomentConst d Mσ + 8 * Mβ ^ 4 * (T : ℝ) ^ 2)

theorem stoppedMomentConst_nonneg (d : ℕ) (Mσ Mβ : ℝ) (T : ℝ≥0) :
    0 ≤ stoppedMomentConst d Mσ Mβ T := by
  have := eulerMomentConst_nonneg d Mσ
  unfold stoppedMomentConst
  positivity

/-- Uniformly continuous approximations of the components of a bounded measurable drift,
converging in `Lᵖ` on every ball. -/
theorem exists_uniformContinuous_drift_approx {b : Vec d → Vec d} (hb : Measurable b) {Λ : ℝ}
    (hbb : ∀ y i, |b y i| ≤ Λ) {p : ℝ≥0∞} (hptop : p ≠ ∞) :
    ∃ bs : ℕ → Vec d → Vec d, (∀ n i, UniformContinuous fun y => bs n y i) ∧
      (∀ n y i, |bs n y i| ≤ Λ) ∧ ∀ R : ℝ, ∀ i, Tendsto (fun n =>
        eLpNorm (fun y => bs n y i - b y i) p (volume.restrict (closedBall 0 R))) atTop (𝓝 0) := by
  have hbi : ∀ i, Measurable fun y => b y i := fun i => (measurable_pi_apply i).comp hb
  choose gs hgsu hgsb hgsL using fun i =>
    exists_uniformContinuous_approx (hbi i) (fun y => hbb y i) hptop
  refine ⟨fun n y i => gs i n y, fun n i => hgsu i n, fun n y i => hgsb i n y, fun R i => ?_⟩
  have hup : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [ENNReal.ofReal_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop ⌈R⌉₊] with n hn
  have hRn : R ≤ n := (Nat.le_ceil R).trans (by exact_mod_cast hn)
  exact (eLpNorm_mono_measure _
    (Measure.restrict_mono (closedBall_subset_closedBall hRn) le_rfl)).trans (hgsL i n)

/-- Existence for bounded measurable drifts and diffusion matrices near the identity, with the
Krylov bound for all solutions and stopped fourth-moment bounds. -/
theorem exists_solvesMPLaw_near_identity (hd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {Λ : ℝ}, 0 ≤ Λ → ∃ lam : ℝ, 0 < lam ∧ ∃ p : ℝ≥0∞, 1 < p ∧ p ≠ ∞ ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Vec d → Mat d} {b : Vec d → Vec d}, Continuous A →
        (∀ y, 0 ≤ A y) → (∀ i j, UniformContinuous fun y => A y i j) →
        (∀ y i j, |A y i j - (1 : Mat d) i j| ≤ κ) → Measurable b → (∀ y i, |b y i| ≤ Λ) →
        (∀ {μ : Measure (Vec d)} {P : Measure (Path d)},
          SolvesMPLaw (External.Draft.svGenerator A b) μ P →
          ∀ {F : Vec d → ℝ}, Measurable F → (∃ B, ∀ y, |F y| ≤ B) → HasCompactSupport F →
            |occ P lam F| ≤ C * (eLpNorm F p volume).toReal) ∧
        ∀ x : Vec d, ∃ P : Measure (Path d),
          SolvesMPLaw (External.Draft.svGenerator A b) (Measure.dirac x) P ∧
          ∀ T a c : ℝ≥0, ∫⁻ η, edist (η (min a T)) (η (min c T)) ^ (4 : ℝ) ∂P ≤
            ENNReal.ofReal (stoppedMomentConst d (Real.sqrt (1 + κ)) Λ T * dist a c ^ 2) := by
  obtain ⟨κ₀, hκ₀, hkry⟩ := exists_krylov_estimate hd
  refine ⟨κ₀ / 2, by positivity, fun {Λ} hΛ => ?_⟩
  obtain ⟨lam, hlam, p, hp1, hptop, -, C, hC, hbound⟩ := hkry hΛ
  refine ⟨lam, hlam, p, hp1, hptop, C, hC, fun {A b} hA h0 hAu hAI hb hbb => ?_⟩
  have hAb : ∀ y i j, |A y i j| ≤ 1 + κ₀ / 2 := fun y i j => by
    have h1 : |(1 : Mat d) i j| ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    calc |A y i j| = |(A y i j - (1 : Mat d) i j) + (1 : Mat d) i j| := by ring_nf
      _ ≤ |A y i j - (1 : Mat d) i j| + |(1 : Mat d) i j| := abs_add_le _ _
      _ ≤ κ₀ / 2 + 1 := add_le_add (hAI y i j) h1
      _ = 1 + κ₀ / 2 := by ring
  have hω : ∀ᶠ n in atTop, ∀ y z : Vec d, ‖y - z‖ < mollScale n → ∀ i j,
      |A y i j - A z i j| ≤ κ₀ / 2 := by
    have hmod : ∀ i j, ∀ᶠ n in atTop, ∀ y z : Vec d, ‖y - z‖ < mollScale n →
        |A y i j - A z i j| ≤ κ₀ / 2 := fun i j =>
      eventually_modulus_of_uniformContinuous (hAu i j) (by positivity)
    have hall := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hmod i)
    filter_upwards [hall] with n hn y z hyz i j
    exact hn i j y z hyz
  -- the Krylov bound for every solution and every bounded measurable compactly supported `F`
  have hkryA : ∀ {b' : Vec d → Vec d}, Measurable b' → (∀ y i, |b' y i| ≤ Λ) →
      ∀ {μ : Measure (Vec d)} {P : Measure (Path d)},
        SolvesMPLaw (External.Draft.svGenerator A b') μ P →
        ∀ {F : Vec d → ℝ}, Measurable F → (∃ B, ∀ y, |F y| ≤ B) → HasCompactSupport F →
          |occ P lam F| ≤ C * (eLpNorm F p volume).toReal := by
    intro b' hb' hbb' μ P hP F hF ⟨B, hB⟩ hFc
    have hcoef : BddCoef A b' (max (1 + κ₀ / 2) Λ) :=
      ⟨fun i j => ((continuous_apply j).comp ((continuous_apply i).comp hA)).measurable,
        fun i => (measurable_pi_apply i).comp hb',
        fun y i j => (hAb y i j).trans (le_max_left _ _),
        fun y i => (hbb' y i).trans (le_max_right _ _)⟩
    have := hP.1
    exact abs_occ_le_of_continuous_bound hlam P hp1.le hptop hC
      (fun G hG hGc => hbound hcoef (by positivity) hAI hbb' (by positivity) hω (by linarith) hP
        hG hGc) hF hB hFc
  refine ⟨fun hP => hkryA hb hbb hP, fun x => ?_⟩
  -- the dispersion
  set σ := sqrtCoef A with hσdef
  have hσA : ∀ y, σ y * (σ y).transpose = A y := sqrtCoef_mul_transpose h0
  have hσm : Measurable σ := measurable_sqrtCoef hA h0
  have hσb : ∀ y i j, |σ y i j| ≤ Real.sqrt (1 + κ₀ / 2) :=
    abs_sqrtCoef_le h0 fun y i => by
      have := hAI y i i
      simp only [Matrix.one_apply_eq] at this
      have h2 := (abs_le.mp this).2
      linarith
  have hgen : ∀ β : Vec d → Vec d, External.Draft.svGenerator (fun y => σ y * (σ y).transpose) β =
      External.Draft.svGenerator A β := fun β => by
    simp_rw [hσA]
  have hσu : ∀ i j, UniformContinuous fun y => (σ y * (σ y).transpose) i j := fun i j => by
    simp_rw [hσA]
    exact hAu i j
  -- uniformly continuous approximations of the drift
  obtain ⟨bs, hbsu, hbsb, hlim⟩ := exists_uniformContinuous_drift_approx hb hbb hptop
  have hbsm : ∀ n, Measurable (bs n) := fun n =>
    measurable_pi_iff.mpr fun i => (hbsu n i).continuous.measurable
  have hex := fun n => exists_solvesMPLaw_dirac_bounds hσm (hbsm n) (Real.sqrt_nonneg _) hσb
    (hbsb n) hσu (hbsu n) x
  choose Q hQ hQb using hex
  have hQ' : ∀ n, SolvesMPLaw (External.Draft.svGenerator A (bs n)) (Measure.dirac x) (Q n) :=
    fun n => by rw [← hgen]; exact hQ n
  let Qp : ℕ → ProbabilityMeasure (Path d) := fun n => ⟨Q n, (hQ n).1⟩
  have hstart : ∀ μ ∈ Set.range fun n => ((Qp n : ProbabilityMeasure (Path d)) :
      Measure (Path d)), μ {η : Path d | η 0 ∉ ({x} : Set (Vec d))} = 0 := by
    rintro _ ⟨n, rfl⟩
    have h1 := (hQ n).2.1
    have hm0 : Measurable (pathPosition (d := d) 0) := measurable_pathPosition 0
    have h2 := congrArg (fun ν : Measure (Vec d) => ν ({x}ᶜ)) h1
    rw [Measure.map_apply hm0 (measurableSet_singleton x).compl, Measure.dirac_apply'
      _ (measurableSet_singleton x).compl] at h2
    have h3 : Q n (pathPosition 0 ⁻¹' ({x} : Set (Vec d))ᶜ) = 0 := by
      rw [h2]
      simp
    exact h3
  have hT : IsTightMeasureSet (Set.range fun n => ((Qp n : ProbabilityMeasure (Path d)) :
      Measure (Path d))) :=
    isTightMeasureSet_of_stopped_bounds x hstart
      (fun T => stoppedMomentConst d (Real.sqrt (1 + κ₀ / 2)) Λ T)
      (fun T => stoppedMomentConst_nonneg _ _ _ T) (by
        rintro _ ⟨n, rfl⟩ T a c
        exact hQb n T a c)
  obtain ⟨P, hP⟩ := exists_mapClusterPt_of_isTight hT
  have hK : ∀ R : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n, ∀ F : Vec d → ℝ, Measurable F →
      (∃ B, ∀ y, |F y| ≤ B) → (∀ y, R < ‖y‖ → F y = 0) →
        |occ (Qp n : Measure (Path d)) lam F| ≤ C' * (eLpNorm F p volume).toReal := by
    intro R
    refine ⟨C, hC, fun n F hF hFb hFR => hkryA (hbsm n) (hbsb n) (hQ' n) hF hFb ?_⟩
    exact HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) R) fun y hy => hFR y (by
      rw [mem_closedBall, dist_zero_right] at hy
      exact not_le.mp hy)
  have hsol := solvesMPLaw_of_mapClusterPt_drift hA (As := fun _ => A)
    (fun R => Eventually.of_forall fun n y _ => rfl) hb hbsm hbb hbsb hp1.le hptop hlim hlam hK
    (xs := fun _ => x) tendsto_const_nhds hQ' hP
  refine ⟨P, hsol, fun T a c => ?_⟩
  exact lintegral_edist_le_of_mapClusterPt hP (min a T) (min c T)
    (mul_nonneg (stoppedMomentConst_nonneg _ _ _ T) (sq_nonneg _)) fun n => by
      have := hQb n T a c
      unfold stoppedMomentConst
      exact this

end EinsteinFull.StroockVaradhan
