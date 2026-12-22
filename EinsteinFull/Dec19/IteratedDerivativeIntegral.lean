import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.Module

/-!
# Recovering a value from an iterated derivative relation

Let `u 0, …, u n` be bounded functions on `[0, ∞)`, continuous there, such that
`(u k)' = u k - u (k + 1)` on `(0, ∞)` for `k < n`. Then `u 0 0` equals the weighted average
`((n - 1)!)⁻¹ ∫₀^∞ v ^ (n - 1) e ^ (-v) u n v dv`. The proof integrates by parts repeatedly
against the Gamma weights `v ^ k e ^ (-v)`.
-/

open MeasureTheory Set Filter Topology

namespace EinsteinFull

/-- The Gamma weight `v ^ k * exp (-v)` is integrable on `(0, ∞)`. -/
lemma integrableOn_pow_mul_exp_neg_Ioi (k : ℕ) :
    IntegrableOn (fun v : ℝ => v ^ k * Real.exp (-v)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
  refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
  change Real.exp (-v) * v ^ ((k : ℝ) + 1 - 1) = v ^ k * Real.exp (-v)
  rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

/-- A bounded function, continuous on `[0, ∞)`, multiplied by a Gamma weight is integrable
on `(0, ∞)`. -/
lemma integrableOn_weight_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {M : ℝ} (hcont : ContinuousOn f (Ici 0))
    (hbound : ∀ v, 0 ≤ v → ‖f v‖ ≤ M) (k : ℕ) :
    IntegrableOn (fun v : ℝ => (v ^ k * Real.exp (-v)) • f v) (Ioi 0) := by
  refine Integrable.mono' ((integrableOn_pow_mul_exp_neg_Ioi k).mul_const M) ?_ ?_
  · exact ((by fun_prop : Continuous fun v : ℝ => v ^ k * Real.exp (-v)).continuousOn.smul
      (hcont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
    have hv' : 0 ≤ v := (mem_Ioi.mp hv).le
    have hw : 0 ≤ v ^ k * Real.exp (-v) := mul_nonneg (pow_nonneg hv' k) (Real.exp_pos _).le
    rw [norm_smul, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (hbound v hv') hw

/-- One integration by parts: if `(u j)' = u j - u (j + 1)` on `(0, ∞)`, then
`k ∫ v ^ (k - 1) e ^ (-v) u j - ∫ v ^ k e ^ (-v) u (j + 1) = - 0 ^ k u j 0`. -/
lemma integral_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {u : ℕ → ℝ → E} {M : ℝ}
    (hcont : ∀ k ≤ n, ContinuousOn (u k) (Ici 0))
    (hbound : ∀ k ≤ n, ∀ v, 0 ≤ v → ‖u k v‖ ≤ M)
    (hderiv : ∀ k < n, ∀ v, 0 < v → HasDerivAt (u k) (u k v - u (k + 1) v) v)
    {j : ℕ} (hj : j < n) (k : ℕ) :
    (k : ℝ) • (∫ v in Ioi (0 : ℝ), (v ^ (k - 1) * Real.exp (-v)) • u j v) -
      ∫ v in Ioi (0 : ℝ), (v ^ k * Real.exp (-v)) • u (j + 1) v =
      0 - ((0 : ℝ) ^ k * Real.exp (-0)) • u j 0 := by
  have hI1 := integrableOn_weight_smul (hcont j hj.le) (hbound j hj.le) (k - 1)
  have hI2 := integrableOn_weight_smul (hcont (j + 1) hj) (hbound (j + 1) hj) k
  have hint : IntegrableOn (fun v : ℝ => (k : ℝ) • ((v ^ (k - 1) * Real.exp (-v)) • u j v) -
      (v ^ k * Real.exp (-v)) • u (j + 1) v) (Ioi 0) := (hI1.smul (k : ℝ)).sub hI2
  have hc : ContinuousWithinAt (fun v : ℝ => (v ^ k * Real.exp (-v)) • u j v) (Ici 0) 0 :=
    (by fun_prop : Continuous fun v : ℝ => v ^ k * Real.exp (-v)).continuousWithinAt.smul
      (hcont j hj.le 0 self_mem_Ici)
  have hd : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt (fun v : ℝ => (v ^ k * Real.exp (-v)) • u j v)
      ((k : ℝ) • ((v ^ (k - 1) * Real.exp (-v)) • u j v) -
        (v ^ k * Real.exp (-v)) • u (j + 1) v) v := by
    intro v hv
    have h1 := ((hasDerivAt_pow k v).mul ((hasDerivAt_neg (x := v)).exp)).smul
      (hderiv j hj v hv)
    refine h1.congr_deriv ?_
    simp only [Pi.mul_apply]
    module
  have hlim : Tendsto (fun v : ℝ => (v ^ k * Real.exp (-v)) • u j v) atTop (𝓝 0) := by
    have h0 : Tendsto (fun v : ℝ => v ^ k * Real.exp (-v) * M) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).mul_const M
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop 0] with v hv
    have hw : 0 ≤ v ^ k * Real.exp (-v) := mul_nonneg (pow_nonneg hv k) (Real.exp_pos _).le
    rw [norm_smul, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (hbound j hj.le v hv) hw
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hint hlim
  rw [integral_sub (f := fun v : ℝ => (k : ℝ) • ((v ^ (k - 1) * Real.exp (-v)) • u j v))
    (g := fun v : ℝ => (v ^ k * Real.exp (-v)) • u (j + 1) v) (hI1.smul (k : ℝ)) hI2,
    integral_smul] at key
  exact key

/-- If `u 0, …, u n` are bounded and continuous on `[0, ∞)` and satisfy
`(u k)' = u k - u (k + 1)` on `(0, ∞)` for `k < n`, then
`u 0 0 = ((n - 1)!)⁻¹ ∫₀^∞ v ^ (n - 1) e ^ (-v) u n v dv`. -/
theorem eq_integral_of_iterated_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (hn : 1 ≤ n) {u : ℕ → ℝ → E} {M : ℝ}
    (hcont : ∀ k ≤ n, ContinuousOn (u k) (Ici 0))
    (hbound : ∀ k ≤ n, ∀ v, 0 ≤ v → ‖u k v‖ ≤ M)
    (hderiv : ∀ k < n, ∀ v, 0 < v → HasDerivAt (u k) (u k v - u (k + 1) v) v) :
    u 0 0 = ((n - 1).factorial : ℝ)⁻¹ •
      ∫ v in Ioi (0 : ℝ), (v ^ (n - 1) * Real.exp (-v)) • u n v := by
  -- By induction on `m`, `u 0 0 = (m!)⁻¹ ∫ v ^ m e ^ (-v) u (m + 1) v` whenever `m + 1 ≤ n`.
  have main : ∀ m, m + 1 ≤ n → u 0 0 = ((m.factorial : ℝ))⁻¹ •
      ∫ v in Ioi (0 : ℝ), (v ^ m * Real.exp (-v)) • u (m + 1) v := by
    intro m
    induction m with
    | zero =>
      intro h
      have key := integral_step hcont hbound hderiv (j := 0) (by omega) 0
      simp only [Nat.cast_zero, zero_smul, zero_sub, pow_zero, one_mul, neg_zero, Real.exp_zero,
        one_smul, neg_inj] at key
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, one_mul]
      exact key.symm
    | succ m ih =>
      intro h
      have key := integral_step hcont hbound hderiv (j := m + 1) (by omega) (m + 1)
      rw [zero_pow (by omega : m + 1 ≠ 0), zero_mul, zero_smul, sub_zero, sub_eq_zero,
        Nat.add_sub_cancel] at key
      rw [ih (by omega), ← key, smul_smul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      field_simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa only [Nat.add_sub_cancel] using main m le_rfl

end EinsteinFull
