import EinsteinFull.StroockVaradhan.LocalKrylov

/-!
# Existence for continuous elliptic coefficients and bounded measurable drifts

The diffusion matrix `a` is approximated by the clamped matrices `a ∘ clampCube 0 n`, which agree
with `a` on growing balls and are uniformly continuous, and the drift by uniformly continuous
drifts converging in every `Lᵖ` on balls. The Euler construction gives solutions of the
approximating problems with uniform stopped moment bounds, hence a weak cluster point. Each ball
is covered by finitely many of the half balls of the local cover, near each of which every
solution of an approximating problem obeys a Krylov bound uniform in the approximation; summing
these bounds gives the Krylov bound on the ball needed to pass to the limit in the drift.
-/

open MeasureTheory Filter Set Topology Metric ProbabilityTheory
open MarkovProcess.ContinuousPath
open scoped NNReal ENNReal MatrixOrder

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-! ### Approximation of the drift in every `Lᵖ` -/

theorem eLpNorm_le_of_le_exponent_ball {f : Vec d → ℝ} (hf : Measurable f) {R : ℝ}
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hpq : p ≤ q) :
    eLpNorm f p (volume.restrict (closedBall 0 R)) ≤
      eLpNorm f q (volume.restrict (closedBall 0 R)) *
        max 1 (volume (closedBall (0 : Vec d) R)) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (closedBall (0 : Vec d) R))
    hpq hf.aestronglyMeasurable
  rw [Measure.restrict_apply_univ] at h
  refine h.trans ?_
  gcongr
  set V := volume (closedBall (0 : Vec d) R)
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have he0 : 0 ≤ 1 / p.toReal - 1 / q.toReal := by
    by_cases hq : q = ∞
    · rw [hq, ENNReal.toReal_top, div_zero, sub_zero]
      positivity
    · have hpt : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
      have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hpt
      have := ENNReal.toReal_mono hq hpq
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hp' this
  have he1 : 1 / p.toReal - 1 / q.toReal ≤ 1 := by
    have h1 : 1 / p.toReal ≤ 1 := by
      by_cases hpt : p = ∞
      · rw [hpt, ENNReal.toReal_top, div_zero]
        exact zero_le_one
      · have := ENNReal.toReal_mono hpt hp1
        rw [ENNReal.toReal_one] at this
        rw [div_le_one (lt_of_lt_of_le one_pos this)]
        exact this
    have h2 : 0 ≤ 1 / q.toReal := by positivity
    linarith
  rcases le_total V 1 with hV | hV
  · exact (ENNReal.rpow_le_one hV he0).trans (le_max_left _ _)
  · calc V ^ (1 / p.toReal - 1 / q.toReal) ≤ V ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le hV he1
      _ = V := ENNReal.rpow_one V
      _ ≤ max 1 V := le_max_right _ _

/-- Uniformly continuous drifts bounded by `Λ` converging to a bounded measurable drift in every
`Lᵖ` on every ball. -/
theorem exists_uniformContinuous_drift_approx_all {b : Vec d → Vec d} (hb : Measurable b)
    {Λ : ℝ} (hbb : ∀ y i, |b y i| ≤ Λ) :
    ∃ bs : ℕ → Vec d → Vec d, (∀ n i, UniformContinuous fun y => bs n y i) ∧
      (∀ n y i, |bs n y i| ≤ Λ) ∧ ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ R : ℝ, ∀ i,
        Tendsto (fun n => eLpNorm (fun y => bs n y i - b y i) p
          (volume.restrict (closedBall 0 R))) atTop (𝓝 0) := by
  have hbi : ∀ i, Measurable fun y => b y i := fun i => (measurable_pi_apply i).comp hb
  choose gs hgsu hgsb hgsL using fun (n : ℕ) (i : Fin d) =>
    exists_uniformContinuous_approx (hbi i) (fun y => hbb y i)
      (p := ((n : ℝ≥0∞) + 1)) (by simp)
  refine ⟨fun n y i => gs n i n y, fun n i => hgsu n i n, fun n y i => hgsb n i n y,
    fun p hp1 hptop R i => ?_⟩
  set V := volume (closedBall (0 : Vec d) R)
  have hVfin : max 1 V ≠ ∞ := max_ne_top ENNReal.one_ne_top measure_closedBall_lt_top.ne
  have hup : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)) * max 1 V) atTop
      (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rw [ENNReal.ofReal_zero] at h
    have := ENNReal.Tendsto.mul_const h (Or.inr hVfin)
    rwa [zero_mul] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max R p.toReal)
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hRn : R ≤ n := ((le_max_left _ _).trans hn₀.le).trans (by exact_mod_cast hn)
  have hpn : p ≤ (n : ℝ≥0∞) + 1 := by
    have h1 : p.toReal ≤ n := ((le_max_right _ _).trans hn₀.le).trans (by exact_mod_cast hn)
    calc p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hptop).symm
      _ ≤ ENNReal.ofReal n := ENNReal.ofReal_le_ofReal h1
      _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
      _ ≤ (n : ℝ≥0∞) + 1 := le_self_add
  have hm : Measurable fun y => gs n i n y - b y i :=
    (hgsu n i n).continuous.measurable.sub (hbi i)
  refine (eLpNorm_le_of_le_exponent_ball hm hp1 hpn).trans ?_
  gcongr
  exact (eLpNorm_mono_measure _
    (Measure.restrict_mono (closedBall_subset_closedBall hRn) le_rfl)).trans (hgsL n i n)

/-! ### Kernels and Krylov bounds from local well-posedness -/

theorem exists_kernel_of_localWellPosed {A : Vec d → Mat d} (hA : Continuous A) {Λ lam : ℝ}
    (hlam : 0 < lam) {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞) {C : ℝ} (hC : 0 ≤ C)
    {Cm : ℝ≥0 → ℝ} (hCm : ∀ T, 0 ≤ Cm T) (hwp : LocalWellPosed A Λ lam p C Cm)
    {b : Vec d → Vec d} (hb : Measurable b) (hbb : ∀ y i, |b y i| ≤ Λ) :
    ∃ κ : Kernel (Vec d) (Path d), IsMarkovKernel κ ∧
      (∀ y, SolvesMPLaw (External.Draft.svGenerator A b) (Measure.dirac y) (κ y)) ∧
      ∀ y, ∀ T a c : ℝ≥0, ∫⁻ η, edist (η (min a T)) (η (min c T)) ^ (4 : ℝ) ∂(κ y) ≤
        ENNReal.ofReal (Cm T * dist a c ^ 2) := by
  obtain ⟨huniq, hkry, hex⟩ := hwp hb hbb
  choose Q hQ hQm using hex
  let Qp : Vec d → ProbabilityMeasure (Path d) := fun x => ⟨Q x, (hQ x).1⟩
  have hcont : Continuous Qp :=
    continuous_of_unique_solutions hA hb hbb hlam hp1.le hptop hC hkry huniq hCm Qp
      (fun x => hQ x) (fun x => hQm x)
  exact ⟨pathKernel hcont, isMarkovKernel_pathKernel hcont, fun y => hQ y, fun y => hQm y⟩

theorem occ_anti_lam {P : Measure (Path d)} [IsProbabilityMeasure P] {F : Vec d → ℝ}
    (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y) {C : ℝ} (hC : ∀ y, |F y| ≤ C) {lam lam' : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ lam') : occ P lam' F ≤ occ P lam F := by
  unfold occ
  refine setIntegral_mono_on (integrableOn_occ hF hC (hlam.trans_le hll))
    (integrableOn_occ hF hC hlam) measurableSet_Ioi fun t ht => ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (integral_nonneg fun _ => hF0 _)
  have : (0 : ℝ) < t := ht
  nlinarith

/-- A Krylov bound at a discount rate and exponent gives one at larger rates for absolute
values. -/
theorem abs_occ_le_of_krylov {P : Measure (Path d)} [IsProbabilityMeasure P] {lam lam' : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ lam') {p : ℝ≥0∞} {C : ℝ}
    (hkry : ∀ {F : Vec d → ℝ}, Measurable F → (∃ B, ∀ y, |F y| ≤ B) → HasCompactSupport F →
      |occ P lam F| ≤ C * (eLpNorm F p volume).toReal)
    {F : Vec d → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (hFc : HasCompactSupport F) : |occ P lam' F| ≤ C * (eLpNorm F p volume).toReal := by
  have hFa : Measurable fun y => |F y| := continuous_abs.measurable.comp hF
  have hBa : ∀ y, |(fun y => |F y|) y| ≤ B := fun y => by simpa using hB y
  calc |occ P lam' F| ≤ occ P lam' (fun y => |F y|) :=
        abs_occ_le_occ_abs hF hB (hlam.trans_le hll)
    _ ≤ occ P lam (fun y => |F y|) := occ_anti_lam hFa (fun y => abs_nonneg _) hBa hlam hll
    _ ≤ |occ P lam (fun y => |F y|)| := le_abs_self _
    _ ≤ C * (eLpNorm (fun y => |F y|) p volume).toReal :=
        hkry hFa ⟨B, hBa⟩ (hFc.comp_left (g := fun t : ℝ => |t|) abs_zero)
    _ = C * (eLpNorm F p volume).toReal := by
        congr 2
        refine le_antisymm (eLpNorm_mono hFa.aestronglyMeasurable fun y => ?_)
          (eLpNorm_mono hF.aestronglyMeasurable fun y => ?_)
        · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
        · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]

end EinsteinFull.StroockVaradhan
