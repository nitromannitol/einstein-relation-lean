import EinsteinFull.Dec19.Statements
import EinsteinFull.Frozen.UniformLatticeRenewal
import EinsteinFull.Regeneration.ReducedCoupling
import EinsteinFull.Calculus.C3RemainderMomentSupport

/-!
# Exponential moments of all regeneration times

The coupling, the positivity of the probability of no return and the moment bounds are already
proved; here they are put under one threshold for the radius and written in units of the grid step.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- A time measured in grid steps is the time multiplied by the square of the force. -/
theorem expTime_div_regenDelta (a : ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ≥0∞) :
    expTime a (t / (Regeneration.Renewal.regenDelta lam : ℝ≥0∞)) =
      if t = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (a * lam ^ 2 * t.toReal)) := by
  have hpos : 0 < Regeneration.Renewal.regenDelta lam :=
    Real.toNNReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos hlam))
  by_cases ht : t = ⊤
  · rw [if_pos ht, ht, ENNReal.top_div_of_ne_top ENNReal.coe_ne_top]
    exact if_pos rfl
  · have htd : t / (Regeneration.Renewal.regenDelta lam : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.div_ne_top ht (ENNReal.coe_ne_zero.mpr hpos.ne')
    rw [if_neg ht, expTime, if_neg htd, ENNReal.toReal_div, ENNReal.coe_toReal]
    have hΔ : (Regeneration.Renewal.regenDelta lam : ℝ) = (lam ^ 2)⁻¹ :=
      Real.coe_toNNReal _ (by positivity)
    rw [hΔ, div_inv_eq_mul]
    ring_nf

/-- For every large radius there is a coupling, and for every coupling the event of no return has
positive probability, the renewal sequence converges exponentially fast and the regeneration times
have exponential moments, with constants that do not depend on the law and on the force. -/
theorem renewal_facts_of_coupling (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ rStar : ℝ, 0 < rStar ∧ D.dependenceRange < 2 * rStar ∧ ∀ r₁ : ℝ, rStar ≤ r₁ →
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ RegenerationCouplingExists hd D r₁ δ₀) ∧
    ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < 1 → ∃ (c C a M : ℝ), 0 < c ∧ 0 < C ∧ 0 < a ∧ 0 < M ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange), HasSmoothBounds D Q →
    ∀ (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1)
      (Y : QuenchedPathLaws d) (K : Regeneration.CoupledQuenchedLaws d),
      IsRegenerationCoupling hd Q lam r₁ δ₀ h₀.le h₁ Y K →
    ∃ (hK : Regeneration.HasProbabilityLaws Q.measure K)
      (hD : Regeneration.annealedCoupledLaw Q.measure K
        (regenerationNoReturn hd (r₁ / lam)) ≠ 0),
      (∀ n : ℕ,
        |(∑' j : ℕ, latticeConvolutionPower (regenerationLatticeMass hd Q lam r₁ K hK hD) j n) -
            (∑' n : ℕ, regenerationLatticeMass hd Q lam r₁ K hK hD n * (n : ℝ))⁻¹| ≤
          C * Real.exp (-c * n)) ∧
      (∀ j : ℕ,
        (∫⁻ ωz, (if regenerationTime hd lam r₁ j ωz.2 = ⊤ then ⊤ else
            ENNReal.ofReal (Real.exp (a * lam ^ 2 * (regenerationTime hd lam r₁ j ωz.2).toReal)))
          ∂regenerationConditionedLaw hd Q lam r₁ K hK hD) ≤ ENNReal.ofReal (M ^ j)) ∧
      (∀ j : ℕ,
        (∫⁻ ωz, (if regenerationTime hd lam r₁ j ωz.2 = ⊤ then ⊤ else
            ENNReal.ofReal (Real.exp (a * lam ^ 2 * (regenerationTime hd lam r₁ j ωz.2).toReal)))
          ∂ Regeneration.annealedCoupledLaw Q.measure K) ≤ ENNReal.ofReal (C * M ^ j)) := by
  obtain ⟨L, hL, hsep, hcouple⟩ :=
    Regeneration.full_range_reduced_coupling_nonreturn d hd D.ellipticity D.dependenceRange
  obtain ⟨l₁, hl₁, -, hhalf⟩ := c3Remainder_exists_noReturn_half
    Regeneration.regeneration_tails_reduced d hd D.ellipticity D.dependenceRange
  obtain ⟨l₂, hl₂, -, hrenewal⟩ := Frozen.uniform_lattice_renewal d hd D.ellipticity
    D.dependenceRange D.one_le_ellipticity D.one_le_dependenceRange
  refine ⟨max L (max l₁ l₂), lt_max_of_lt_left hL,
    lt_of_lt_of_le hsep (by have := le_max_left L (max l₁ l₂); linarith), fun r₁ hr₁ => ?_⟩
  have hrL : L ≤ r₁ := (le_max_left _ _).trans hr₁
  have hr1 : l₁ ≤ r₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans hr₁
  have hr2 : l₂ ≤ r₁ := ((le_max_right _ _).trans (le_max_right _ _)).trans hr₁
  refine ⟨?_, fun δ₀ hδ₀ hδ₁ => ?_⟩
  · obtain ⟨δ, hδ, hδ', hc⟩ := hcouple r₁ hrL
    refine ⟨δ, hδ, hδ', fun Q lam h₀ h₁ => ?_⟩
    obtain ⟨Y, K, hK, -⟩ := hc Q lam h₀ h₁
    exact ⟨Y, K, hK⟩
  · obtain ⟨c, C, a, M, hc, hC, ha, hM, h⟩ := hrenewal r₁ hr2 δ₀ hδ₀ hδ₁
    refine ⟨c, C, a, M, hc, hC, ha, hM, fun Q hQ lam h₀ h₁ Y K hK => ?_⟩
    have hD : Regeneration.annealedCoupledLaw Q.measure K
        (regenerationNoReturn hd (r₁ / lam)) ≠ 0 := by
      intro h0
      have := hhalf r₁ δ₀ hr1 hδ₀ hδ₁ Q lam h₀ h₁ Y K hK
      rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
      norm_num at this
    exact ⟨hK.1, hD, h D.derivativeBound D.derivativeBound_pos Q hQ lam h₀ h₁ Y K hK hD⟩

/-- All regeneration times have exponential moments. -/
theorem renewalMoment_proved : RenewalMomentStatement := by
  intro d hd D
  obtain ⟨rs, hrs, hrange, h⟩ := renewal_facts_of_coupling d hd D
  refine ⟨rs, hrs, hrange, fun r₁ hr₁ => ⟨(h r₁ hr₁).1, fun δ₀ hδ₀ hδ₁ => ?_⟩⟩
  obtain ⟨c, C, a, M, -, hC, ha, hM, h⟩ := (h r₁ hr₁).2 δ₀ hδ₀ hδ₁
  refine ⟨(C + 1) * max M 1, a, mul_pos (by linarith) (lt_max_of_lt_left hM), ha, ?_⟩
  intro Q hQ lam h₀ h₁ Y K hK j hj
  obtain ⟨hK', hD, -, hcond, hann⟩ := h Q hQ lam h₀ h₁ Y K hK
  have hlaw : noReturnLaw hd Q lam r₁ K = regenerationConditionedLaw hd Q lam r₁ K hK' hD := rfl
  simp only [expTime_div_regenDelta a h₀, hlaw]
  refine (add_le_add (hann j) (hcond j)).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hC.le (pow_nonneg hM.le _)) (pow_nonneg hM.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc C * M ^ j + M ^ j = (C + 1) * M ^ j := by ring
    _ ≤ (C + 1) ^ j * (max M 1) ^ j :=
      mul_le_mul (le_self_pow₀ (by linarith) (by omega))
        (pow_le_pow_left₀ hM.le (le_max_left _ _) _) (pow_nonneg hM.le _)
        (pow_nonneg (by linarith) _)
    _ = ((C + 1) * max M 1) ^ j := (mul_pow _ _ _).symm

#print axioms renewalMoment_proved

end EinsteinFull.Dec19
