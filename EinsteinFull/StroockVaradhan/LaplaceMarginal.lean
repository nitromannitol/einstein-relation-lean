import EinsteinFull.StroockVaradhan.MarginalUniqueness
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# One-dimensional marginals from Laplace transforms

A bounded function, continuous on `[0, ∞)`, whose Laplace transform vanishes at the points
`λ + n`, `n ∈ ℕ`, vanishes identically: after the substitution `x = e^{-t}` the vanishing
transforms are vanishing moments on `[0, 1]`, and the Weierstrass approximation theorem applied to
`x ↦ x φ(-log x)` shows that `∫ e^{-(λ+1) t} φ(t)² dt = 0`.

Consequently two path laws whose Laplace transforms of `t ↦ E g(γ t)` agree for every continuous
compactly supported `g` have the same one-dimensional marginals.
-/

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

/-- A bounded function is integrable against a decaying exponential on `(0, ∞)`. -/
theorem integrableOn_exp_mul_of_bound {φ : ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioi 0))) {C : ℝ}
    (hC : ∀ t, 0 < t → |φ t| ≤ C) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t => Real.exp (-c * t) * φ t) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hc).const_mul C) ?_ ?_
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      hφ
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC t ht) (Real.exp_pos _).le

/-- Uniqueness of the Laplace transform on the lattice `λ + ℕ`, for bounded functions continuous
on `[0, ∞)`. -/
theorem eq_zero_of_laplace_eq_zero {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ici 0)) {C : ℝ}
    (hC : ∀ t, 0 ≤ t → |φ t| ≤ C) {lam : ℝ} (hlam : 0 < lam)
    (h : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), Real.exp (-(lam + n) * t) * φ t = 0) :
    ∀ t, 0 ≤ t → φ t = 0 := by
  have hmeas : AEStronglyMeasurable φ (volume.restrict (Ioi 0)) :=
    (hφ.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hC' : ∀ t, 0 < t → |φ t| ≤ C := fun t ht => hC t ht.le
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
  have hterm (p : Polynomial ℝ) (t : ℝ) :
      Real.exp (-lam * t) * (p.eval (Real.exp (-t)) * φ t) =
        ∑ i ∈ Finset.range (p.natDegree + 1),
          p.coeff i * (Real.exp (-(lam + i) * t) * φ t) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.exp_nat_mul]
    have he : Real.exp (-(lam + i) * t) = Real.exp (-lam * t) * Real.exp (i * -t) := by
      rw [← Real.exp_add]
      ring_nf
    rw [he]
    ring
  have hpolyInt (p : Polynomial ℝ) :
      IntegrableOn (fun t => Real.exp (-lam * t) * (p.eval (Real.exp (-t)) * φ t)) (Ioi 0) := by
    rw [show (fun t => Real.exp (-lam * t) * (p.eval (Real.exp (-t)) * φ t)) =
      fun t => ∑ i ∈ Finset.range (p.natDegree + 1),
        p.coeff i * (Real.exp (-(lam + i) * t) * φ t) from funext (hterm p)]
    exact integrable_finset_sum _ fun i _ =>
      (integrableOn_exp_mul_of_bound hmeas hC' (by positivity)).const_mul _
  have hpoly (p : Polynomial ℝ) :
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (p.eval (Real.exp (-t)) * φ t) = 0 := by
    simp_rw [hterm p]
    rw [integral_finset_sum _ fun i _ =>
      (integrableOn_exp_mul_of_bound hmeas hC' (by positivity)).const_mul _]
    simp_rw [integral_const_mul, h, mul_zero, Finset.sum_const_zero]
  let k : ℝ → ℝ := fun x => x * φ (-Real.log x)
  have hmaps : MapsTo (fun y : ℝ => -Real.log y) (Icc 0 1) (Ici 0) := fun y hy =>
    neg_nonneg.mpr (Real.log_nonpos hy.1 hy.2)
  have hk : ContinuousOn k (Icc 0 1) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h0 | hpos
    · subst h0
      have hval : k 0 = 0 := zero_mul _
      rw [ContinuousWithinAt, hval]
      refine squeeze_zero_norm' (a := fun y : ℝ => C * |y|) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC _ (hmaps hy)) (abs_nonneg _)
      · have ht : Tendsto (fun y : ℝ => C * |y|) (𝓝[Icc 0 1] 0) (𝓝 (C * |(0 : ℝ)|)) :=
          ((continuous_const.mul continuous_abs).tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using ht
    · have hlog : ContinuousAt (fun y : ℝ => -Real.log y) x :=
        (Real.continuousAt_log hpos.ne').neg
      have hcomp : ContinuousWithinAt (fun y : ℝ => φ (-Real.log y)) (Icc 0 1) x :=
        ContinuousWithinAt.comp (g := φ) (f := fun y : ℝ => -Real.log y)
          (hφ (-Real.log x) (hmaps hx)) hlog.continuousWithinAt hmaps
      exact continuousWithinAt_id.mul hcomp
  have hkexp (t : ℝ) : k (Real.exp (-t)) = Real.exp (-t) * φ t := by
    simp only [k, Real.log_exp, neg_neg]
  have hexp_mem (t : ℝ) (ht : 0 < t) : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)⟩
  have hkb (t : ℝ) (ht : 0 < t) : |k (Real.exp (-t)) * φ t| ≤ C * C := by
    rw [hkexp, abs_mul, abs_mul, Real.abs_exp]
    have h1 : Real.exp (-t) ≤ 1 := (hexp_mem t ht).2
    have h2 := hC' t ht
    calc Real.exp (-t) * |φ t| * |φ t| ≤ 1 * C * C := by gcongr
      _ = C * C := by ring
  have hkm : AEStronglyMeasurable (fun t => k (Real.exp (-t)) * φ t)
      (volume.restrict (Ioi 0)) := by
    simp_rw [hkexp]
    exact ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul hmeas).mul hmeas
  have hint : IntegrableOn (fun t => Real.exp (-lam * t) * (k (Real.exp (-t)) * φ t)) (Ioi 0) :=
    integrableOn_exp_mul_of_bound hkm hkb hlam
  set I := ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (k (Real.exp (-t)) * φ t) with hIdef
  set E := ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) with hEdef
  have hle (ε : ℝ) (hε : 0 < ε) : |I| ≤ ε * C * E := by
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 k hk ε hε
    have hdiff : I = ∫ t in Ioi (0 : ℝ), (Real.exp (-lam * t) * (k (Real.exp (-t)) * φ t) -
        Real.exp (-lam * t) * (p.eval (Real.exp (-t)) * φ t)) := by
      rw [integral_sub hint (hpolyInt p), hpoly p, sub_zero]
    rw [hdiff, hEdef, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 hlam).const_mul (ε * C))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
    have hpt := hp _ (hexp_mem t ht)
    rw [Real.norm_eq_abs, ← mul_sub, ← sub_mul, abs_mul, abs_mul, Real.abs_exp, abs_sub_comm]
    calc Real.exp (-lam * t) * (|Polynomial.eval (Real.exp (-t)) p - k (Real.exp (-t))| *
          |φ t|) ≤ Real.exp (-lam * t) * (ε * C) := by
          gcongr <;> first | exact hpt.le | exact hC' t ht
      _ = ε * C * Real.exp (-lam * t) := by ring
  have hE0 : 0 ≤ E := setIntegral_nonneg measurableSet_Ioi fun t _ => (Real.exp_pos _).le
  have hI : I = 0 := by
    by_contra hne
    have hpos : 0 < |I| := abs_pos.mpr hne
    have h1 := hle (|I| / (2 * (C * E + 1))) (by positivity)
    have h2 : |I| / (2 * (C * E + 1)) * C * E < |I| := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hC0 hE0]
    linarith
  have hF (t : ℝ) : Real.exp (-lam * t) * (k (Real.exp (-t)) * φ t) =
      Real.exp (-lam * t) * Real.exp (-t) * φ t ^ 2 := by
    rw [hkexp]
    ring
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      fun t => Real.exp (-lam * t) * (k (Real.exp (-t)) * φ t) :=
    Eventually.of_forall fun t => by
      simp only [Pi.zero_apply, hF]
      positivity
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hI
  have hae' := (ae_restrict_iff' measurableSet_Ioi).mp hae
  have hopen : IsOpen (Ioi (0 : ℝ) ∩ φ ⁻¹' {0}ᶜ) :=
    (hφ.mono Ioi_subset_Ici_self).isOpen_inter_preimage isOpen_Ioi isOpen_compl_singleton
  have hnull : volume (Ioi (0 : ℝ) ∩ φ ⁻¹' {0}ᶜ) = 0 := by
    refine measure_mono_null (fun t ht => ?_) (ae_iff.mp hae')
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, hF, not_imp]
    refine ⟨ht.1, ?_⟩
    have hφt : φ t ≠ 0 := ht.2
    positivity
  have hempty := (hopen.measure_eq_zero_iff volume).mp hnull
  have hposz (t : ℝ) (ht : 0 < t) : φ t = 0 := by
    by_contra hne
    have hmem : t ∈ Ioi (0 : ℝ) ∩ φ ⁻¹' {0}ᶜ := ⟨ht, hne⟩
    rw [hempty] at hmem
    exact hmem
  intro t ht
  rcases eq_or_lt_of_le ht with h0 | hpos
  · subst h0
    have h1 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) :=
      ((hφ 0 (Set.mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
    have h2 : Tendsto φ (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => (hposz s hs).symm)
    exact tendsto_nhds_unique h1 h2
  · exact hposz t hpos

/-- The mean of a bounded continuous observable of the position is continuous in time. -/
theorem continuous_marginalMean {d : ℕ} (P : Measure (Path d)) [IsFiniteMeasure P]
    {g : Vec d → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    Continuous fun t : ℝ => ∫ γ, g (γ t.toNNReal) ∂P := by
  refine continuous_of_dominated (bound := fun _ => C)
    (fun t => (hg.comp (continuous_eval_const _)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun γ => by simpa only [Real.norm_eq_abs] using hC _)
    (integrable_const C) (Eventually.of_forall fun γ => ?_)
  exact hg.comp (γ.continuous.comp continuous_real_toNNReal)

/-- Finite measures on `Vec d` agreeing on continuous compactly supported functions are equal. -/
theorem measure_eq_of_integral_hasCompactSupport_eq {d : ℕ} {μ ν : Measure (Vec d)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : Vec d → ℝ, Continuous g → HasCompactSupport g → ∫ y, g y ∂μ = ∫ y, g y ∂ν) :
    μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  let χ : ℕ → Vec d → ℝ := fun n y => max 0 (min 1 ((n : ℝ) + 1 - ‖y‖))
  have hχc (n : ℕ) : Continuous (χ n) :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hχs (n : ℕ) : HasCompactSupport (χ n) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) ((n : ℝ) + 1))
      fun y hy => ?_
    have hy' : (n : ℝ) + 1 < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have : min 1 ((n : ℝ) + 1 - ‖y‖) ≤ 0 := (min_le_right _ _).trans (by linarith)
    exact max_eq_left this
  have hχb (n : ℕ) (y : Vec d) : |χ n y| ≤ 1 := by
    have h0 : 0 ≤ χ n y := le_max_left _ _
    rw [abs_of_nonneg h0]
    exact max_le zero_le_one (min_le_left _ _)
  have hχlim (y : Vec d) : Tendsto (fun n => χ n y) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖y‖⌉₊] with n hn
    have hn' : ‖y‖ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have : min 1 ((n : ℝ) + 1 - ‖y‖) = 1 := min_eq_left (by linarith)
    simp only [χ, this, max_eq_right zero_le_one]
  have key (m : Measure (Vec d)) [IsFiniteMeasure m] :
      Tendsto (fun n => ∫ y, f y * χ n y ∂m) atTop (𝓝 (∫ y, f y ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.mul (hχc n)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · rw [norm_mul, Real.norm_eq_abs]
      calc ‖f y‖ * |χ n y| ≤ ‖f‖ * 1 := by
            gcongr
            · exact f.norm_coe_le_norm y
            · exact hχb n y
        _ = ‖f‖ := mul_one _
    · simpa using (tendsto_const_nhds (x := f y)).mul (hχlim y)
  have heq (n : ℕ) : ∫ y, f y * χ n y ∂μ = ∫ y, f y * χ n y ∂ν :=
    h _ (f.continuous.mul (hχc n)) (hχs n).mul_left
  exact tendsto_nhds_unique (key μ) ((key ν).congr fun n => (heq n).symm)

/-- Equal Laplace transforms on `λ + ℕ` of the marginal means of all continuous compactly
supported observables give equal one-dimensional marginals. -/
theorem marginal_eq_of_laplace_eq {d : ℕ} {P Q : Measure (Path d)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam)
    (h : ∀ n : ℕ, ∀ g : Vec d → ℝ, Continuous g → HasCompactSupport g →
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lam + n) * t) * ∫ γ, g (γ t.toNNReal) ∂P =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(lam + n) * t) * ∫ γ, g (γ t.toNNReal) ∂Q)
    (t : ℝ≥0) : P.map (pathPosition t) = Q.map (pathPosition t) := by
  refine measure_eq_of_integral_hasCompactSupport_eq fun g hg hgc => ?_
  rw [integral_map (measurable_pathPosition t).aemeasurable hg.aestronglyMeasurable,
    integral_map (measurable_pathPosition t).aemeasurable hg.aestronglyMeasurable]
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have hC' : ∀ y, |g y| ≤ C := fun y => by simpa only [Real.norm_eq_abs] using hC y
  have hmP := continuous_marginalMean P hg hC'
  have hmQ := continuous_marginalMean Q hg hC'
  have hbd (R : Measure (Path d)) [IsProbabilityMeasure R] (s : ℝ) :
      |∫ γ, g (γ s.toNNReal) ∂R| ≤ C := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := C)
      (Eventually.of_forall fun γ => by simpa only [Real.norm_eq_abs] using hC' _)).trans ?_
    simp
  let φ : ℝ → ℝ := fun s => ∫ γ, g (γ s.toNNReal) ∂P - ∫ γ, g (γ s.toNNReal) ∂Q
  have hφc : Continuous φ := hmP.sub hmQ
  have hφb (s : ℝ) (_ : 0 ≤ s) : |φ s| ≤ C + C :=
    (abs_sub _ _).trans (add_le_add (hbd P s) (hbd Q s))
  have hint (R : Measure (Path d)) [IsProbabilityMeasure R] (c : ℝ) (hc : 0 < c) :
      IntegrableOn (fun s => Real.exp (-c * s) * ∫ γ, g (γ s.toNNReal) ∂R) (Ioi 0) :=
    integrableOn_exp_mul_of_bound
      (continuous_marginalMean R hg hC').aestronglyMeasurable (fun s _ => hbd R s) hc
  have hzero := eq_zero_of_laplace_eq_zero hφc.continuousOn hφb hlam fun n => by
    have hc : 0 < lam + n := by positivity
    simp only [φ, mul_sub]
    rw [integral_sub (hint P _ hc) (hint Q _ hc), h n g hg hgc, sub_self]
  have := hzero t t.2
  simp only [φ, Real.toNNReal_coe, sub_eq_zero] at this
  simpa only [pathPosition] using this

end EinsteinFull.StroockVaradhan
