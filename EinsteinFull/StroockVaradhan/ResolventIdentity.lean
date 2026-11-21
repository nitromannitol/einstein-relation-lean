import EinsteinFull.StroockVaradhan.BoundedTests
import EinsteinFull.StroockVaradhan.LaplaceMarginal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The resolvent identity for solutions of the martingale problem

For a solution `P` with initial law `μ`, a smooth test `u` with bounded first and second
derivatives and `λ > 0`,
`∫₀^∞ e^{-λ t} E[(λ u - L u)(X_t)] dt = ∫ u dμ`.
The martingale identity gives `E u(X_t) - E u(X_0) = ∫₀ᵗ E Lu(X_r) dr`, and the identity
follows from Fubini's theorem on the region `0 < r ≤ t`.
-/

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

/-- `t ↦ t e^{-λ t}` is integrable on `(0, ∞)`. -/
theorem integrableOn_mul_exp_neg {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-lam * t)) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (half_pos hlam)).const_mul (2 / lam))
    ((continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
  have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (Real.exp_pos _).le)]
  have hx : lam / 2 * t ≤ Real.exp (lam / 2 * t) := by
    linarith [Real.add_one_le_exp (lam / 2 * t)]
  have hsplit : Real.exp (-lam * t) = Real.exp (-(lam / 2) * t) * Real.exp (-(lam / 2) * t) := by
    rw [← Real.exp_add]
    ring_nf
  have hinv : Real.exp (lam / 2 * t) * Real.exp (-(lam / 2) * t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [hsplit]
  have he := (Real.exp_pos (-(lam / 2) * t)).le
  calc t * (Real.exp (-(lam / 2) * t) * Real.exp (-(lam / 2) * t))
      = (2 / lam) * ((lam / 2 * t) * Real.exp (-(lam / 2) * t)) *
          Real.exp (-(lam / 2) * t) := by
        field_simp
    _ ≤ (2 / lam) * (Real.exp (lam / 2 * t) * Real.exp (-(lam / 2) * t)) *
          Real.exp (-(lam / 2) * t) := by gcongr
    _ = 2 / lam * Real.exp (-(lam / 2) * t) := by rw [hinv, mul_one]

/-- `∫_{(c, ∞)} λ e^{-λ t} dt = e^{-λ c}`. -/
theorem integral_lam_mul_exp_Ioi {lam : ℝ} (hlam : 0 < lam) (c : ℝ) :
    ∫ t in Ioi c, lam * Real.exp (-lam * t) = Real.exp (-lam * c) := by
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) c]
  field_simp

/-- Laplace transform of a primitive: `∫₀^∞ λ e^{-λ t} ∫₀ᵗ ψ dt = ∫₀^∞ e^{-λ r} ψ(r) dr`. -/
theorem integral_exp_mul_primitive {ψ : ℝ → ℝ} (hψ : Measurable ψ) {C : ℝ}
    (hC : ∀ r, |ψ r| ≤ C) {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Ioi (0 : ℝ), lam * Real.exp (-lam * t) * ∫ r in (0 : ℝ)..t, ψ r =
      ∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) * ψ r := by
  let f : ℝ → ℝ → ℝ := fun t r => lam * Real.exp (-lam * t) * (Iic t).indicator ψ r
  have hfm : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun p : ℝ × ℝ => lam * Real.exp (-lam * p.1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable.const_mul lam
    have h2 : Measurable fun p : ℝ × ℝ => (Iic p.1).indicator ψ p.2 := by
      have : (fun p : ℝ × ℝ => (Iic p.1).indicator ψ p.2) =
          {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => ψ p.2) := by
        funext p
        simp only [Set.indicator, Set.mem_Iic, Set.mem_ofPred_eq]
      rw [this]
      exact (hψ.comp measurable_snd).indicator (measurableSet_le measurable_snd measurable_fst)
    exact h1.mul h2
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hexp : Integrable (fun t : ℝ => Real.exp (-(lam / 2) * t)) (volume.restrict (Ioi 0)) :=
    exp_neg_integrableOn_Ioi 0 (half_pos hlam)
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine Integrable.mono' ((hexp.const_mul (lam * C)).mul_prod hexp)
      hfm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    obtain ⟨t, r⟩ := p
    simp only [Function.uncurry_apply_pair, f, Real.norm_eq_abs, abs_mul, Real.abs_exp,
      abs_of_pos hlam]
    by_cases h : r ∈ Iic t
    · rw [Set.indicator_of_mem h]
      have hr : r ≤ t := h
      have he : Real.exp (-lam * t) ≤ Real.exp (-(lam / 2) * t) * Real.exp (-(lam / 2) * r) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc lam * Real.exp (-lam * t) * |ψ r|
          ≤ lam * (Real.exp (-(lam / 2) * t) * Real.exp (-(lam / 2) * r)) * C := by
            gcongr
            exact hC r
        _ = lam * C * Real.exp (-(lam / 2) * t) * Real.exp (-(lam / 2) * r) := by ring
    · rw [Set.indicator_of_notMem h, abs_zero, mul_zero]
      positivity
  have hswap := integral_integral_swap hint
  have hL : ∫ t in Ioi (0 : ℝ), (∫ r in Ioi (0 : ℝ), f t r) =
      ∫ t in Ioi (0 : ℝ), lam * Real.exp (-lam * t) * ∫ r in (0 : ℝ)..t, ψ r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [f]
    rw [integral_const_mul, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      intervalIntegral.integral_of_le (le_of_lt ht)]
  have hR : ∫ r in Ioi (0 : ℝ), (∫ t in Ioi (0 : ℝ), f t r) =
      ∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) * ψ r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hfun : (fun t => f t r) =
        (Ici r).indicator (fun t => lam * Real.exp (-lam * t) * ψ r) := by
      funext t
      by_cases h : r ≤ t
      · simp [f, Set.indicator, h]
      · simp [f, Set.indicator, h]
    have hsub : Ioi (0 : ℝ) ∩ Ici r = Ici r :=
      Set.inter_eq_right.mpr fun t (ht : r ≤ t) =>
        show (0 : ℝ) < t from lt_of_lt_of_le (show (0 : ℝ) < r from hr) ht
    rw [hfun, setIntegral_indicator measurableSet_Ici, hsub, integral_mul_const,
      integral_Ici_eq_integral_Ioi, integral_lam_mul_exp_Ioi hlam r]
  rw [← hL, ← hR]
  exact hswap

variable {d : ℕ}

/-- Joint measurability of a Borel observable along paths. -/
theorem measurable_observable_time {g : Vec d → ℝ} (hg : Measurable g) :
    Measurable fun p : ℝ × Path d => g (p.2 p.1.toNNReal) := by
  have hc : Continuous fun p : ℝ × Path d => p.2 p.1.toNNReal :=
    continuous_eval.comp (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst))
  exact hg.comp hc.measurable

/-- The time-integrated generator commutes with the path expectation. -/
theorem integral_intervalIntegral_swap {g : Vec d → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) (P : Measure (Path d)) [IsFiniteMeasure P] {t : ℝ} (ht : 0 ≤ t) :
    ∫ γ, (∫ r in (0 : ℝ)..t, g (γ r.toNNReal)) ∂P =
      ∫ r in (0 : ℝ)..t, ∫ γ, g (γ r.toNNReal) ∂P := by
  simp_rw [intervalIntegral.integral_of_le ht]
  have hm := measurable_observable_time (d := d) hg
  have hint : Integrable (Function.uncurry fun (γ : Path d) (r : ℝ) => g (γ r.toNNReal))
      (P.prod (volume.restrict (Ioc 0 t))) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) := by
      rw [isFiniteMeasure_restrict]
      exact measure_Ioc_lt_top.ne
    refine Integrable.of_bound (C := C) ?_ (Eventually.of_forall fun p => ?_)
    · exact (hm.comp measurable_swap).aestronglyMeasurable
    · obtain ⟨γ, r⟩ := p
      simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using hC _
  exact integral_integral_swap hint

/-- The resolvent identity: `∫₀^∞ e^{-λ t} E[(λ u - L u)(X_t)] dt = ∫ u dμ`. -/
theorem resolvent_identity {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}
    (h : BddCoef A b M) {μ : Measure (Vec d)} {P : Measure (Path d)}
    (hP : SolvesMPLaw (External.Draft.svGenerator A b) μ P) {u : Vec d → ℝ} {m : ℝ}
    (hu : BoundedC2 m u) {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ∫ γ, (lam * u (γ t.toNNReal) -
      External.Draft.svGenerator A b u (γ t.toNNReal)) ∂P = ∫ y, u y ∂μ := by
  have := hP.1
  set L := External.Draft.svGenerator A b
  have hum : Measurable u := hu.1.continuous.measurable
  have hLm : Measurable (L u) := h.measurable_gen u
  set K : ℝ := (1 / 2 : ℝ) * (d * (d * (M * m))) + d * (M * m)
  have hLb : ∀ y, |L u y| ≤ K := abs_svGenerator_le h hu
  let φ : ℝ → ℝ := fun t => ∫ γ, u (γ t.toNNReal) ∂P
  let ψ : ℝ → ℝ := fun t => ∫ γ, L u (γ t.toNNReal) ∂P
  have hψm : Measurable ψ := by
    have hs := (measurable_observable_time (d := d) hLm).stronglyMeasurable
    exact (hs.integral_prod_right' :
      StronglyMeasurable fun t : ℝ => ∫ γ, L u (γ t.toNNReal) ∂P).measurable
  have hbd (g : Vec d → ℝ) (C : ℝ) (hC : ∀ y, |g y| ≤ C) (t : ℝ) :
      |∫ γ, g (γ t.toNNReal) ∂P| ≤ C := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := C)
      (Eventually.of_forall fun γ => by simpa only [Real.norm_eq_abs] using hC _)).trans ?_
    simp
  have hψb : ∀ r, |ψ r| ≤ K := hbd _ K hLb
  have hφb : ∀ t, |φ t| ≤ m := hbd _ m hu.abs_le
  have hφc : Continuous φ := continuous_marginalMean P hu.1.continuous hu.abs_le
  have hint (g : Vec d → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ y, |g y| ≤ C) :
      Integrable (fun γ : Path d => g (γ 0)) P ∧ ∀ t, Integrable (fun γ : Path d => g (γ t)) P :=
    ⟨Integrable.of_bound (hg.comp (continuous_eval_const 0).measurable).aestronglyMeasurable C
        (Eventually.of_forall fun γ => by simpa only [Real.norm_eq_abs] using hC _),
      fun t => Integrable.of_bound (hg.comp (continuous_eval_const t).measurable).aestronglyMeasurable
        C (Eventually.of_forall fun γ => by simpa only [Real.norm_eq_abs] using hC _)⟩
  -- the martingale identity at deterministic times
  have hstep (t : ℝ) (ht : 0 ≤ t) : φ t - φ 0 = ∫ r in (0 : ℝ)..t, ψ r := by
    have h0 : ∫ γ, (compensatedTest L u t.toNNReal γ - compensatedTest L u 0 γ) ∂P = 0 := by
      have h00 := setIntegral_compensatedTest_eq_zero h hP hu
        (zero_le : (0 : ℝ≥0) ≤ t.toNNReal) (B := Set.univ) MeasurableSet.univ
      rwa [Measure.restrict_univ] at h00
    have hM0 (γ : Path d) : compensatedTest L u 0 γ = 0 := by
      simp [compensatedTest]
    simp only [hM0, sub_zero] at h0
    unfold compensatedTest at h0
    have hI : Integrable (fun γ : Path d => ∫ r in (0 : ℝ)..(t.toNNReal : ℝ), L u (γ r.toNNReal))
        P := by
      refine Integrable.of_bound (C := K * |(t.toNNReal : ℝ) - 0|) ?_
        (Eventually.of_forall fun γ => ?_)
      · exact ((stronglyMeasurable_pathIntegral_of_measurable (L u) hLm t.toNNReal).mono
          (MarkovProcess.ContinuousPath.canonicalFiltration.le _)).aestronglyMeasurable
      · exact intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => by
          simpa only [Real.norm_eq_abs] using hLb _
    rw [integral_sub (f := fun γ : Path d => u (γ t.toNNReal) - u (γ 0))
        (((hint u hum m hu.abs_le).2 _).sub (hint u hum m hu.abs_le).1) hI,
      integral_sub ((hint u hum m hu.abs_le).2 _) (hint u hum m hu.abs_le).1,
      integral_intervalIntegral_swap hLm hLb P (NNReal.coe_nonneg _),
      Real.coe_toNNReal t ht] at h0
    have hφt : φ t = ∫ γ, u (γ t.toNNReal) ∂P := rfl
    have hφ0 : φ 0 = ∫ γ, u (γ 0) ∂P := by simp [φ]
    rw [hφt, hφ0]
    linarith
  -- Laplace transforms
  have hexpInt (c : ℝ) (hc : 0 < c) (F : ℝ → ℝ) (hF : AEStronglyMeasurable F (volume.restrict (Ioi 0)))
      (B : ℝ) (hB : ∀ t, |F t| ≤ B) :
      IntegrableOn (fun t => Real.exp (-c * t) * F t) (Ioi 0) :=
    integrableOn_exp_mul_of_bound hF (fun t _ => hB t) hc
  have hE : ∫ t in Ioi (0 : ℝ), lam * Real.exp (-lam * t) = 1 := by
    rw [integral_lam_mul_exp_Ioi hlam 0, mul_zero, Real.exp_zero]
  have hφeq : ∫ t in Ioi (0 : ℝ), lam * Real.exp (-lam * t) * φ t =
      φ 0 + ∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) * ψ r := by
    rw [← integral_exp_mul_primitive hψm hψb hlam]
    have hcongr : ∫ t in Ioi (0 : ℝ), lam * Real.exp (-lam * t) * φ t =
        ∫ t in Ioi (0 : ℝ), (lam * Real.exp (-lam * t) * φ 0 +
          lam * Real.exp (-lam * t) * ∫ r in (0 : ℝ)..t, ψ r) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [← mul_add, ← hstep t (le_of_lt ht)]
      ring
    rw [hcongr, integral_add, integral_mul_const, hE, one_mul]
    · exact ((exp_neg_integrableOn_Ioi 0 hlam).const_mul lam).mul_const _
    · have hprim : ∀ t, |∫ r in (0 : ℝ)..t, ψ r| ≤ |t| * K := fun t => by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
          (C := K) (f := ψ) fun r _ => by simpa only [Real.norm_eq_abs] using hψb r
        simpa [Real.norm_eq_abs, mul_comm] using this
      have hψii : ∀ a c : ℝ, IntervalIntegrable ψ volume a c := fun a c =>
        (intervalIntegrable_const (c := K)).mono_fun hψm.aestronglyMeasurable
          (Eventually.of_forall fun r => by
            simpa only [Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans (hψb 0))]
              using hψb r)
      have hcont : Continuous fun t => lam * Real.exp (-lam * t) * ∫ r in (0 : ℝ)..t, ψ r :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          (intervalIntegral.continuous_primitive hψii 0)
      refine Integrable.mono' ((integrableOn_mul_exp_neg hlam).const_mul (lam * K))
        hcont.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, abs_of_pos hlam]
      have h1 := hprim t
      rw [abs_of_pos (show (0 : ℝ) < t from ht)] at h1
      calc lam * Real.exp (-lam * t) * |∫ r in (0 : ℝ)..t, ψ r|
          ≤ lam * Real.exp (-lam * t) * (t * K) := by gcongr
        _ = lam * K * (t * Real.exp (-lam * t)) := by ring
  have hinner (t : ℝ) : ∫ γ, (lam * u (γ t.toNNReal) - L u (γ t.toNNReal)) ∂P =
      lam * φ t - ψ t := by
    rw [integral_sub ((hint u hum m hu.abs_le).2 _ |>.const_mul lam)
      ((hint (L u) hLm K hLb).2 _), integral_const_mul]
  have hsplit : ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (lam * φ t - ψ t) =
      (∫ t in Ioi (0 : ℝ), lam * Real.exp (-lam * t) * φ t) -
        ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ψ t := by
    have hA : Integrable (fun t => lam * Real.exp (-lam * t) * φ t) (volume.restrict (Ioi 0)) := by
      have := (hexpInt lam hlam φ hφc.aestronglyMeasurable m hφb).const_mul lam
      simpa only [mul_assoc] using this
    have hB : Integrable (fun t => Real.exp (-lam * t) * ψ t) (volume.restrict (Ioi 0)) :=
      hexpInt lam hlam ψ hψm.aestronglyMeasurable K hψb
    rw [← integral_sub hA hB]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    ring
  have hφ0 : φ 0 = ∫ y, u y ∂μ := by
    have h1 : φ 0 = ∫ γ, u (γ 0) ∂P := by simp [φ]
    rw [h1, ← hP.2.1, integral_map (measurable_pathPosition 0).aemeasurable
      hum.aestronglyMeasurable]
    rfl
  calc ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ∫ γ, (lam * u (γ t.toNNReal) -
        L u (γ t.toNNReal)) ∂P
      = ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (lam * φ t - ψ t) := by simp_rw [hinner]
    _ = (∫ t in Ioi (0 : ℝ), lam * Real.exp (-lam * t) * φ t) -
          ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ψ t := hsplit
    _ = (φ 0 + ∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) * ψ r) -
          ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ψ t := by rw [hφeq]
    _ = φ 0 := add_sub_cancel_right _ _
    _ = ∫ y, u y ∂μ := hφ0

end EinsteinFull.StroockVaradhan
