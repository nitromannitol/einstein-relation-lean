import EinsteinFull.StroockVaradhan.Krylov

/-!
# The occupation bound for bounded measurable functions

If `|occ P λ F| ≤ K ‖F‖_p` for continuous compactly supported `F` and for all mollifications of
`Lᵖ` functions, then the discounted occupation functional does not charge Lebesgue-null sets,
converges along Lebesgue-almost everywhere bounded convergent sequences, and satisfies
`|occ P λ F| ≤ K ‖F‖_p` for every bounded measurable `F` in `Lᵖ`.
-/

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The compactly supported cutoff `max 0 (min 1 (k + 1 - ‖y‖))`. -/
noncomputable def ballCutoff (k : ℕ) (y : Vec d) : ℝ := max 0 (min 1 ((k : ℝ) + 1 - ‖y‖))

theorem continuous_ballCutoff (k : ℕ) : Continuous (ballCutoff (d := d) k) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))

theorem hasCompactSupport_ballCutoff (k : ℕ) : HasCompactSupport (ballCutoff (d := d) k) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) ((k : ℝ) + 1)) fun y hy => ?_
  have hy' : (k : ℝ) + 1 < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
  have : min 1 ((k : ℝ) + 1 - ‖y‖) ≤ 0 := (min_le_right _ _).trans (by linarith)
  exact max_eq_left this

theorem ballCutoff_nonneg (k : ℕ) (y : Vec d) : 0 ≤ ballCutoff k y := le_max_left _ _

theorem ballCutoff_le_one (k : ℕ) (y : Vec d) : ballCutoff k y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem eventually_ballCutoff_eq_one (y : Vec d) : ∀ᶠ k in atTop, ballCutoff k y = 1 := by
  filter_upwards [eventually_ge_atTop ⌈‖y‖⌉₊] with k hk
  have hk' : ‖y‖ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have : min 1 ((k : ℝ) + 1 - ‖y‖) = 1 := min_eq_left (by linarith)
  simp only [ballCutoff, this, max_eq_right zero_le_one]

section Bound

variable {P : Measure (Path d)} [IsProbabilityMeasure P] {lam : ℝ} {p : ℝ≥0∞} {K : ℝ}

/-- Continuous compactly supported functions increasing to the indicator of an open set. -/
theorem exists_approx_indicator_open {U : Set (Vec d)} (hU : IsOpen U) :
    ∃ f : ℕ → Vec d → ℝ, (∀ k, Continuous (f k)) ∧ (∀ k, HasCompactSupport (f k)) ∧
      (∀ k y, 0 ≤ f k y) ∧ (∀ k y, f k y ≤ U.indicator (fun _ => (1 : ℝ)) y) ∧
      ∀ y, Tendsto (fun k => f k y) atTop (𝓝 (U.indicator (fun _ => (1 : ℝ)) y)) := by
  by_cases hUc : (Uᶜ).Nonempty
  · let f : ℕ → Vec d → ℝ := fun k y => min 1 ((k : ℝ) * infDist y Uᶜ) * ballCutoff k y
    have hclosed : IsClosed Uᶜ := hU.isClosed_compl
    refine ⟨f, fun k => ?_, fun k => ?_, fun k y => ?_, fun k y => ?_, fun y => ?_⟩
    · exact (continuous_const.min (continuous_const.mul (continuous_infDist_pt _))).mul
        (continuous_ballCutoff k)
    · exact (hasCompactSupport_ballCutoff k).mul_left
    · exact mul_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg k) infDist_nonneg))
        (ballCutoff_nonneg k y)
    · by_cases hy : y ∈ U
      · rw [Set.indicator_of_mem hy]
        calc f k y ≤ 1 * 1 := mul_le_mul (min_le_left _ _) (ballCutoff_le_one k y)
              (ballCutoff_nonneg k y) zero_le_one
          _ = 1 := one_mul 1
      · rw [Set.indicator_of_notMem hy]
        have h0 : infDist y Uᶜ = 0 := (hclosed.mem_iff_infDist_zero hUc).mp hy
        simp [f, h0]
    · by_cases hy : y ∈ U
      · rw [Set.indicator_of_mem hy]
        have hpos : 0 < infDist y Uᶜ := by
          have := (hclosed.mem_iff_infDist_zero hUc).not.mp (fun h => h hy)
          exact lt_of_le_of_ne infDist_nonneg (Ne.symm this)
        refine tendsto_const_nhds.congr' ?_
        have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ (k : ℝ) * infDist y Uᶜ := by
          have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hpos
          exact ht.eventually_ge_atTop 1
        filter_upwards [hev, eventually_ballCutoff_eq_one y] with k hk hc
        simp only [f, min_eq_left hk, hc, one_mul]
      · rw [Set.indicator_of_notMem hy]
        have h0 : infDist y Uᶜ = 0 := (hclosed.mem_iff_infDist_zero hUc).mp hy
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
        simp [f, h0]
  · have hUu : U = univ := by
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
      exact hUc
    refine ⟨fun k => ballCutoff k, fun k => continuous_ballCutoff k,
      fun k => hasCompactSupport_ballCutoff k, fun k y => ballCutoff_nonneg k y,
      fun k y => ?_, fun y => ?_⟩
    · rw [hUu, Set.indicator_univ]
      exact ballCutoff_le_one k y
    · rw [hUu, Set.indicator_univ]
      exact tendsto_const_nhds.congr' ((eventually_ballCutoff_eq_one y).mono fun k hk => hk.symm)

/-- The occupation of an open set is bounded by the `Lᵖ` norm of its indicator. -/
theorem occ_indicator_open_le (hlam : 0 < lam) (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hK : ∀ F : Vec d → ℝ, Continuous F → HasCompactSupport F →
      |occ P lam F| ≤ K * (eLpNorm F p volume).toReal)
    {U : Set (Vec d)} (hU : IsOpen U) (hUfin : volume U < ∞) (hK0 : 0 ≤ K) :
    occ P lam (U.indicator fun _ => (1 : ℝ)) ≤
      K * (volume U ^ (1 / p.toReal)).toReal := by
  obtain ⟨f, hfc, hfs, hf0, hf1, hflim⟩ := exists_approx_indicator_open hU
  have hind : Measurable (U.indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator hU.measurableSet
  have hbd : ∀ k y, |f k y| ≤ 1 := fun k y => by
    rw [abs_of_nonneg (hf0 k y)]
    refine (hf1 k y).trans ?_
    by_cases hy : y ∈ U <;> simp [hy]
  have hlim := tendsto_occ (P := P) (fun k => (hfc k).measurable) hbd hflim hlam
  have hnorm : (eLpNorm (U.indicator fun _ => (1 : ℝ)) p volume).toReal =
      (volume U ^ (1 / p.toReal)).toReal := by
    rw [eLpNorm_indicator_const hU.measurableSet.nullMeasurableSet hp0 hptop]
    simp
  have hfin : eLpNorm (U.indicator fun _ => (1 : ℝ)) p volume ≠ ∞ := by
    rw [eLpNorm_indicator_const hU.measurableSet.nullMeasurableSet hp0 hptop]
    simp only [enorm_one, one_mul]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hUfin.ne
  refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
  refine (le_abs_self _).trans ((hK _ (hfc k) (hfs k)).trans ?_)
  rw [← hnorm]
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin
    (eLpNorm_mono (hfc k).aestronglyMeasurable fun y => ?_)) hK0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf0 k y)]
  exact (hf1 k y).trans (le_abs_self _)

/-- The occupation functional does not charge Lebesgue-null sets. -/
theorem occ_indicator_null (hlam : 0 < lam) (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hK : ∀ F : Vec d → ℝ, Continuous F → HasCompactSupport F →
      |occ P lam F| ≤ K * (eLpNorm F p volume).toReal) (hK0 : 0 ≤ K)
    {N : Set (Vec d)} (hN : MeasurableSet N) (hN0 : volume N = 0) :
    occ P lam (N.indicator fun _ => (1 : ℝ)) = 0 := by
  have hind (S : Set (Vec d)) (hS : MeasurableSet S) :
      Measurable (S.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hS
  have hbd (S : Set (Vec d)) : ∀ y, |S.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := fun y => by
    by_cases hy : y ∈ S <;> simp [hy]
  have hnonneg : 0 ≤ occ P lam (N.indicator fun _ => (1 : ℝ)) := by
    have h := occ_mono (P := P) (F := fun _ => (0 : ℝ)) measurable_const (hind N hN)
      (C := 1) (fun _ => by simp) (hbd N) (fun y => by by_cases hy : y ∈ N <;> simp [hy]) hlam
    have h0 : occ P lam (fun _ => (0 : ℝ)) = 0 := by simp [occ]
    linarith
  have hp' : 0 < 1 / p.toReal := by
    have : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    positivity
  have hex (k : ℕ) : ∃ U : Set (Vec d), U ⊇ N ∧ IsOpen U ∧ volume U < (k : ℝ≥0∞)⁻¹ :=
    Set.exists_isOpen_lt_of_lt N _ (by rw [hN0]; exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top k))
  choose U hNU hUo hUr using hex
  have hUfin (k : ℕ) : volume (U k) < ∞ := (hUr k).trans_le le_top
  have hle (k : ℕ) : occ P lam (N.indicator fun _ => (1 : ℝ)) ≤
      K * (volume (U k) ^ (1 / p.toReal)).toReal := by
    refine (occ_mono (hind N hN) (hind _ (hUo k).measurableSet) (hbd N) (hbd _) (fun y => ?_)
      hlam).trans (occ_indicator_open_le hlam hp0 hptop hK (hUo k) (hUfin k) hK0)
    by_cases hy : y ∈ N
    · simp [hy, hNU k hy]
    · simp only [Set.indicator_of_notMem hy]
      by_cases hy' : y ∈ U k <;> simp [hy']
  have hvol : Tendsto (fun k => volume (U k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
      (fun _ => bot_le) (fun k => (hUr k).le)
  have hlim : Tendsto (fun k => K * (volume (U k) ^ (1 / p.toReal)).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => volume (U k) ^ (1 / p.toReal)) atTop (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hvol
      have hp'' : 0 < p.toReal⁻¹ := by simpa using hp'
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hp''] using this
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa using (tendsto_const_nhds (x := K)).mul h2
  exact le_antisymm (ge_of_tendsto' hlim hle) hnonneg

end Bound

end EinsteinFull.StroockVaradhan
