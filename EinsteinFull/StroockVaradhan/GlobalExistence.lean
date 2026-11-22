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

theorem exists_exp_neg_lt {lam : ℝ} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ≥0, 1 ≤ N ∧ Real.exp (-lam * N) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (lam * ε))
  refine ⟨(n : ℝ≥0) + 1, le_add_self, ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : lam * ((n : ℝ) + 1) + 1 ≤ Real.exp (lam * ((n : ℝ) + 1)) := Real.add_one_le_exp _
  have h2 : 1 / ε < lam * ((n : ℝ) + 1) := by
    rw [div_lt_iff₀ (by positivity)] at hn
    rw [div_lt_iff₀ hε]
    nlinarith
  have h3 : Real.exp (-lam * ((n : ℝ) + 1)) = 1 / Real.exp (lam * ((n : ℝ) + 1)) := by
    rw [neg_mul, Real.exp_neg, one_div]
  push_cast
  rw [h3, div_lt_iff₀ (Real.exp_pos _)]
  rw [div_lt_iff₀ hε] at h2
  nlinarith

/-- **Krylov bound on a ball.** For every ball there are a discount rate, an exponent and a
constant such that every solution of a problem whose diffusion matrix agrees with `a` on a
larger ball, with a drift bounded by `Λ`, obeys the Krylov bound for bounded measurable
functions vanishing outside the ball. -/
theorem exists_krylov_on_ball {a : Vec d → Mat d} (ha : Continuous a) {Ma Λ : ℝ}
    (haM : ∀ y i k, |a y i k| ≤ Ma) {c : ℕ → Vec d} {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (hcov : ∀ y, ∃ j, y ∈ ball (c j) (r j / 2)) {lamj : ℕ → ℝ} (hlamj : ∀ j, 0 < lamj j)
    {pj : ℕ → ℝ≥0∞} (hpj : ∀ j, 1 < pj j) (hptopj : ∀ j, pj j ≠ ∞) {Cj : ℕ → ℝ}
    (hCj : ∀ j, 0 ≤ Cj j) {Cmj : ℕ → ℝ≥0 → ℝ} (hCmj : ∀ j T, 0 ≤ Cmj j T)
    (hwpj : ∀ j, LocalWellPosed (fun y => a (clampCube (c j) (r j) y)) Λ (lamj j) (pj j) (Cj j)
      (Cmj j)) (R : ℝ) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ p : ℝ≥0∞, 1 ≤ p ∧ p ≠ ∞ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ R' : ℝ,
      ∀ {A : Vec d → Mat d} {β : Vec d → Vec d} {M : ℝ}, BddCoef A β M →
        (∀ y, ‖y‖ ≤ R' → A y = a y) → Measurable β → (∀ y i, |β y i| ≤ Λ) →
        ∀ {μ : Measure (Vec d)} {P : Measure (Path d)},
          SolvesMPLaw (External.Draft.svGenerator A β) μ P →
          ∀ F : Vec d → ℝ, Measurable F → (∃ B, ∀ y, |F y| ≤ B) → (∀ y, R < ‖y‖ → F y = 0) →
            |occ P lam F| ≤ C * (eLpNorm F p volume).toReal := by
  obtain ⟨J, hJ⟩ := (isCompact_closedBall (0 : Vec d) R).elim_finite_subcover
    (fun j => ball (c j) (r j / 2)) (fun j => isOpen_ball) (fun y _ => mem_iUnion.mpr (hcov y))
  set lam : ℝ := 1 + ∑ j ∈ J, lamj j with hlamdef
  have hlam : 0 < lam := by
    have := Finset.sum_nonneg fun j (_ : j ∈ J) => (hlamj j).le
    linarith
  have hlamj_le : ∀ j ∈ J, lamj j ≤ lam := fun j hj => by
    have := Finset.single_le_sum (f := lamj) (fun k _ => (hlamj k).le) hj
    linarith
  set p : ℝ≥0∞ := J.sup pj ⊔ 2 with hpdef
  have hp1 : 1 ≤ p := le_sup_of_le_right (by norm_num)
  have hptop : p ≠ ∞ := by
    refine (sup_lt_iff.mpr ⟨?_, by norm_num⟩).ne
    exact (Finset.sup_lt_iff (WithTop.coe_lt_top 0)).mpr fun j _ =>
      lt_top_iff_ne_top.mpr (hptopj j)
  have hpj_le : ∀ j ∈ J, pj j ≤ p := fun j hj => le_sup_of_le_left (Finset.le_sup hj)
  -- exit bounds and horizons
  have hq := fun j => exists_exit_laplace_le (d := d) (hCmj j) (hr j) hlam
  choose q hq1 hqb using hq
  have hN := fun j => exists_exp_neg_lt hlam (ε := (1 - q j) / 2) (by linarith [hq1 j])
  choose N hN1 hNlt using hN
  have hK : ∀ j, q j + Real.exp (-lam * N j) < 1 := fun j => by linarith [hNlt j, hq1 j]
  set V := volume (closedBall (0 : Vec d) R) with hVdef
  set H : ℝ := (max 1 V).toReal with hHdef
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  set C : ℝ := ∑ j ∈ J, Cj j / (1 - (q j + Real.exp (-lam * N j))) * H with hCdef
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg (hCj j) (by linarith [hK j])) hH0
  set R' : ℝ := ∑ j ∈ J, (‖c j‖ + r j) with hR'def
  refine ⟨lam, hlam, p, hp1, hptop, C, hC0, R', fun {A β M} hAb hAa hβ hββ μ P hP F hF hFb hFR =>
    ?_⟩
  have := hP.1
  obtain ⟨B, hB⟩ := hFb
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set M' := max M (max Ma Λ) with hM'
  have hglob : BddCoef A β M' := ⟨hAb.Am, hAb.bm, fun y i k => (hAb.Ab y i k).trans
    (le_max_left _ _), fun y k => (hAb.bb y k).trans (le_max_left _ _)⟩
  -- the pieces near each ball
  set Fj : ℕ → Vec d → ℝ := fun j => (closedBall (c j) (r j / 2)).indicator fun y => |F y|
    with hFjdef
  have hFjm : ∀ j, Measurable (Fj j) := fun j =>
    (continuous_abs.measurable.comp hF).indicator measurableSet_closedBall
  have hFjv : ∀ j y, Fj j y = (closedBall (c j) (r j / 2)).indicator (fun y => |F y|) y :=
    fun j y => rfl
  have hFj0 : ∀ j y, 0 ≤ Fj j y := fun j y => by
    rw [hFjv]
    by_cases hy : y ∈ closedBall (c j) (r j / 2)
    · rw [indicator_of_mem hy]; exact abs_nonneg _
    · rw [indicator_of_notMem hy]
  have hFjB : ∀ j y, Fj j y ≤ B := fun j y => by
    rw [hFjv]
    by_cases hy : y ∈ closedBall (c j) (r j / 2)
    · rw [indicator_of_mem hy]; exact hB y
    · rw [indicator_of_notMem hy]; exact hB0
  have hFjle : ∀ j y, |Fj j y| ≤ |F y| := fun j y => by
    rw [hFjv]
    by_cases hy : y ∈ closedBall (c j) (r j / 2)
    · rw [indicator_of_mem hy, abs_abs]
    · rw [indicator_of_notMem hy, abs_zero]; exact abs_nonneg _
  -- the Lᵖ norms
  have hFsupp : Function.support F ⊆ closedBall 0 R := fun y hy => by
    by_contra h
    rw [mem_closedBall, dist_zero_right, not_le] at h
    exact hy (hFR y h)
  have hFmem : ∀ p' : ℝ≥0∞, eLpNorm F p' volume ≠ ∞ := by
    intro p'
    rw [← eLpNorm_restrict_eq_of_support_subset hF.aestronglyMeasurable hFsupp]
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : Vec d) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    exact (MemLp.of_bound hF.aestronglyMeasurable B (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hB y)).eLpNorm_ne_top
  have hnorm : ∀ j ∈ J, (eLpNorm (Fj j) (pj j) volume).toReal ≤
      (eLpNorm F p volume).toReal * H := by
    intro j hj
    have h1 : eLpNorm (Fj j) (pj j) volume ≤ eLpNorm F (pj j) volume :=
      eLpNorm_mono (hFjm j).aestronglyMeasurable fun y => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hFjle j y
    have h2 : eLpNorm F (pj j) volume ≤ eLpNorm F p volume * max 1 V := by
      rw [← eLpNorm_restrict_eq_of_support_subset hF.aestronglyMeasurable hFsupp,
        ← eLpNorm_restrict_eq_of_support_subset (p := p) hF.aestronglyMeasurable hFsupp]
      exact eLpNorm_le_of_le_exponent_ball hF (hpj j).le (hpj_le j hj)
    have hVfin : max 1 V ≠ ∞ := max_ne_top ENNReal.one_ne_top measure_closedBall_lt_top.ne
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (hFmem p) hVfin) (h1.trans h2)
    rwa [ENNReal.toReal_mul] at h3
  -- the bound near each ball
  have hnear : ∀ j ∈ J, occ P lam (Fj j) ≤
      Cj j / (1 - (q j + Real.exp (-lam * N j))) * H * (eLpNorm F p volume).toReal := by
    intro j hj
    set Aj : Vec d → Mat d := fun y => a (clampCube (c j) (r j) y) with hAjdef
    have hAjc : Continuous Aj := ha.comp (continuous_clampCube (c j) (r j))
    have hloc : BddCoef Aj β M' := ⟨fun i k => ((continuous_apply k).comp
        ((continuous_apply i).comp hAjc)).measurable, hAb.bm,
      fun y i k => (haM _ i k).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun y k => (hββ y k).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    have hagree : ∀ y ∈ closure (ball (c j) (r j)), Aj y = A y := by
      intro y hy
      have hy' : y ∈ closedBall (c j) (r j) := closure_ball_subset_closedBall hy
      have hyR : ‖y‖ ≤ R' := by
        have h1 : ‖y‖ ≤ ‖c j‖ + r j := by
          have := mem_closedBall.mp hy'
          rw [dist_eq_norm] at this
          calc ‖y‖ = ‖(y - c j) + c j‖ := by rw [sub_add_cancel]
            _ ≤ ‖y - c j‖ + ‖c j‖ := norm_add_le _ _
            _ ≤ r j + ‖c j‖ := by linarith
            _ = ‖c j‖ + r j := by ring
        exact h1.trans (Finset.single_le_sum (f := fun k => ‖c k‖ + r k)
          (fun k _ => add_nonneg (norm_nonneg _) (hr k).le) hj)
      rw [hAjdef]
      simp only [clampCube_of_mem hy', hAa y hyR]
    obtain ⟨huniq, hkry, -⟩ := hwpj j hβ hββ
    obtain ⟨κ, hκM, hκ, hκm⟩ := exists_kernel_of_localWellPosed hAjc (hlamj j) (hpj j)
      (hptopj j) (hCj j) (hCmj j) (hwpj j) hβ hββ
    have hexit : ∀ y ∈ closedBall (c j) (r j / 2),
        ∫ η, Real.exp (-lam * exitTimeTrunc (ball (c j) (r j)) (N j) η) ∂(κ y) ≤ q j := by
      intro y hy
      refine hqb j (c j) (N j) (hN1 j) (κ y) inferInstance (hκm y) ?_
      refine measure_mono_null (fun η hη => ?_) (measure_start_ne_eq_zero (hκ y))
      simp only [mem_ofPred_eq] at hη ⊢
      intro h
      exact hη (h ▸ hy)
    have hb := occ_le_near_ball hglob hloc (hr j) hagree hκ huniq hlam
      (fun {μ'} {P'} hP' {G} hG hGb hGc => by
        have := hP'.1
        obtain ⟨BG, hBG⟩ := hGb
        exact abs_occ_le_of_krylov (hlamj j) (hlamj_le j hj)
          (fun {G'} hG' hG'b hG'c => hkry hP' hG' hG'b hG'c) hG hBG hGc)
      (hK j) hexit hP (hFjm j) (hFj0 j) (hFjB j) (fun y hy => by
        rw [hFjv, indicator_of_notMem hy])
    refine hb.trans ?_
    have hden : 0 < 1 - (q j + Real.exp (-lam * N j)) := by linarith [hK j]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc Cj j * (eLpNorm (Fj j) (pj j) volume).toReal * (1 - (q j + Real.exp (-lam * N j)))⁻¹
        ≤ Cj j * ((eLpNorm F p volume).toReal * H) *
            (1 - (q j + Real.exp (-lam * N j)))⁻¹ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hnorm j hj) (hCj j))
            (inv_nonneg.mpr hden.le)
      _ = Cj j * (1 - (q j + Real.exp (-lam * N j)))⁻¹ * H * (eLpNorm F p volume).toReal := by
          ring
  -- summing over the balls
  have hFa : Measurable fun y => |F y| := continuous_abs.measurable.comp hF
  have hsumm : Measurable fun y => ∑ j ∈ J, Fj j y := Finset.measurable_sum _ fun j _ => hFjm j
  have hcover : ∀ y, |F y| ≤ ∑ j ∈ J, Fj j y := by
    intro y
    by_cases hy : F y = 0
    · rw [hy, abs_zero]
      exact Finset.sum_nonneg fun j _ => hFj0 j y
    · have hyR : y ∈ closedBall (0 : Vec d) R := hFsupp hy
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp (hJ hyR)
      have hyj' : y ∈ closedBall (c j) (r j / 2) := ball_subset_closedBall hyj
      have h1 : Fj j y = |F y| := by rw [hFjv, indicator_of_mem hyj']
      rw [← h1]
      exact Finset.single_le_sum (f := fun k => Fj k y) (fun k _ => hFj0 k y) hj
  have hsumB : ∀ y, |∑ j ∈ J, Fj j y| ≤ J.card * B := fun y => by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hFj0 j y)]
    calc ∑ j ∈ J, Fj j y ≤ ∑ _j ∈ J, B := Finset.sum_le_sum fun j _ => hFjB j y
      _ = J.card * B := by simp
  have hBmax : ∀ y, |F y| ≤ max B (J.card * B) := fun y => (hB y).trans (le_max_left _ _)
  have hsummax : ∀ y, |∑ j ∈ J, Fj j y| ≤ max B (J.card * B) := fun y =>
    (hsumB y).trans (le_max_right _ _)
  calc |occ P lam F| ≤ occ P lam (fun y => |F y|) := abs_occ_le_occ_abs hF hB hlam
    _ ≤ occ P lam (fun y => ∑ j ∈ J, Fj j y) :=
        occ_mono hFa hsumm (fun y => by rw [abs_abs]; exact hBmax y) hsummax hcover hlam
    _ = ∑ j ∈ J, occ P lam (Fj j) :=
        occ_finset_sum J hFjm (fun j y => by
          rw [abs_of_nonneg (hFj0 j y)]; exact hFjB j y) hlam
    _ ≤ ∑ j ∈ J, Cj j / (1 - (q j + Real.exp (-lam * N j))) * H *
          (eLpNorm F p volume).toReal := Finset.sum_le_sum hnear
    _ = C * (eLpNorm F p volume).toReal := by rw [hCdef, Finset.sum_mul]

/-! ### Existence -/

/-- **Existence** for continuous elliptic diffusion matrices and bounded measurable drifts. -/
theorem exists_solvesMPLaw_elliptic (hd : 0 < d) {a : Vec d → Mat d} (ha : Continuous a)
    (hsym : ∀ y, (a y).transpose = a y)
    (hpos : ∀ y (ξ : Vec d), ξ ≠ 0 → 0 < dot ξ ((a y).mulVec ξ)) {Ma : ℝ}
    (haM : ∀ y i j, |a y i j| ≤ Ma) {b : Vec d → Vec d} (hb : Measurable b) {Λ : ℝ}
    (hbb : ∀ y i, |b y i| ≤ Λ) (x : Vec d) :
    ∃ P : Measure (Path d),
      SolvesMPLaw (External.Draft.svGenerator a b) (Measure.dirac x) P := by
  set Λ' := max Λ 0 with hΛ'def
  have hΛ' : 0 ≤ Λ' := le_max_right _ _
  have hbb' : ∀ y i, |b y i| ≤ Λ' := fun y i => (hbb y i).trans (le_max_left _ _)
  have hpsd : ∀ y, 0 ≤ a y := fun y => nonneg_of_quadratic (hsym y) fun ξ => by
    by_cases hξ : ξ = 0
    · subst hξ
      simp [dot]
    · exact (hpos y ξ hξ).le
  obtain ⟨c, r, hr, hcov, hdata⟩ := exists_local_balls hd ha hsym hpos hΛ'
  choose lamj hlamj pj hpj hptopj Cj hCj Cmj hCmj hwpj using hdata
  obtain ⟨bs, hbsu, hbsb, hlim⟩ := exists_uniformContinuous_drift_approx_all hb hbb'
  have hbsm : ∀ n, Measurable (bs n) := fun n =>
    measurable_pi_iff.mpr fun i => (hbsu n i).continuous.measurable
  -- the approximating diffusion matrices
  set an : ℕ → Vec d → Mat d := fun n y => a (clampCube 0 n y) with handef
  have hanc : ∀ n, Continuous (an n) := fun n => ha.comp (continuous_clampCube 0 n)
  have hanpsd : ∀ n y, 0 ≤ an n y := fun n y => hpsd _
  have hanu : ∀ n i j, UniformContinuous fun y => an n y i j := fun n =>
    uniformContinuous_comp_clampCube ha 0 (Nat.cast_nonneg n)
  have hagr : ∀ R : ℝ, ∀ᶠ n : ℕ in atTop, ∀ y, ‖y‖ ≤ R → an n y = a y := by
    intro R
    filter_upwards [eventually_ge_atTop ⌈R⌉₊] with n hn y hy
    have hmem : y ∈ closedBall (0 : Vec d) n := by
      rw [mem_closedBall, dist_zero_right]
      exact hy.trans ((Nat.le_ceil R).trans (by exact_mod_cast hn))
    simp only [handef, clampCube_of_mem hmem]
  set σn : ℕ → Vec d → Mat d := fun n => sqrtCoef (an n) with hσndef
  have hσA : ∀ n y, σn n y * (σn n y).transpose = an n y := fun n =>
    sqrtCoef_mul_transpose (hanpsd n)
  have hσm : ∀ n, Measurable (σn n) := fun n => measurable_sqrtCoef (hanc n) (hanpsd n)
  have hσb : ∀ n y i j, |σn n y i j| ≤ Real.sqrt Ma := fun n =>
    abs_sqrtCoef_le (hanpsd n) fun y i => (le_abs_self _).trans (haM _ i i)
  have hgen : ∀ n (β : Vec d → Vec d),
      External.Draft.svGenerator (fun y => σn n y * (σn n y).transpose) β =
        External.Draft.svGenerator (an n) β := fun n β => by
    simp_rw [hσA]
  have hσu : ∀ n i j, UniformContinuous fun y => (σn n y * (σn n y).transpose) i j :=
    fun n i j => by
      simp_rw [hσA]
      exact hanu n i j
  have hex := fun n => exists_solvesMPLaw_dirac_bounds (hσm n) (hbsm n) (Real.sqrt_nonneg _)
    (hσb n) (hbsb n) (hσu n) (hbsu n) x
  choose Q hQ hQb using hex
  have hQ' : ∀ n, SolvesMPLaw (External.Draft.svGenerator (an n) (bs n)) (Measure.dirac x)
      (Q n) := fun n => by rw [← hgen]; exact hQ n
  let Qp : ℕ → ProbabilityMeasure (Path d) := fun n => ⟨Q n, (hQ n).1⟩
  have hstart : ∀ μ ∈ Set.range fun n => ((Qp n : ProbabilityMeasure (Path d)) :
      Measure (Path d)), μ {η : Path d | η 0 ∉ ({x} : Set (Vec d))} = 0 := by
    rintro _ ⟨n, rfl⟩
    refine measure_mono_null (fun η hη => ?_) (measure_start_ne_eq_zero (hQ n))
    simp only [mem_ofPred_eq, mem_singleton_iff] at hη ⊢
    exact hη
  have hT : IsTightMeasureSet (Set.range fun n => ((Qp n : ProbabilityMeasure (Path d)) :
      Measure (Path d))) :=
    isTightMeasureSet_of_stopped_bounds x hstart
      (fun T => stoppedMomentConst d (Real.sqrt Ma) Λ' T)
      (fun T => stoppedMomentConst_nonneg _ _ _ T) (by
        rintro _ ⟨n, rfl⟩ T a' c'
        exact hQb n T a' c')
  obtain ⟨P, hP⟩ := exists_mapClusterPt_of_isTight hT
  have hK : ∀ R : ℝ, ∃ lam : ℝ, 0 < lam ∧ ∃ p : ℝ≥0∞, 1 ≤ p ∧ p ≠ ∞ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ F : Vec d → ℝ, Measurable F → (∃ B, ∀ y, |F y| ≤ B) →
        (∀ y, R < ‖y‖ → F y = 0) →
          |occ (Qp n : Measure (Path d)) lam F| ≤ C * (eLpNorm F p volume).toReal := by
    intro R
    obtain ⟨lam, hlam, p, hp1, hptop, C, hC0, R', hball⟩ := exists_krylov_on_ball ha haM hr
      hcov hlamj hpj hptopj hCj hCmj hwpj R
    refine ⟨lam, hlam, p, hp1, hptop, C, hC0, ?_⟩
    filter_upwards [hagr R'] with n hn
    intro F hF hFb hFR
    have hbdd : BddCoef (an n) (bs n) (max Ma Λ') :=
      ⟨fun i k => ((continuous_apply k).comp ((continuous_apply i).comp (hanc n))).measurable,
        fun i => (measurable_pi_apply i).comp (hbsm n),
        fun y i k => (haM _ i k).trans (le_max_left _ _),
        fun y i => (hbsb n y i).trans (le_max_right _ _)⟩
    exact hball hbdd hn (hbsm n) (hbsb n) (hQ' n) F hF hFb hFR
  exact ⟨P, solvesMPLaw_of_mapClusterPt_drift_local ha hagr hb hbsm hbb' hbsb hlim hK
    (xs := fun _ => x) tendsto_const_nhds hQ' hP⟩

end EinsteinFull.StroockVaradhan
