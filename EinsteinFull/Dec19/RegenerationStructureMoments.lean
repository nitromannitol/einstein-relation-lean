import EinsteinFull.Dec19.Definitions
import EinsteinFull.Regeneration.ReducedCoupling
import EinsteinFull.Work.W1.RegenerationReuseSupport
import EinsteinFull.Work.W5.StructuralRegenerationMomentsProof
import EinsteinFull.Work.W5.UniformLatticeRenewalProof

/-!
# Exponential moments of the first regeneration time

For every scale above a threshold that depends only on the structural data there is a coupling, and
for every coupling at such a scale the probability of no return is bounded below and the first
regeneration time, divided by the grid step, has exponential moments, both under the annealed law
and under the law conditioned on no return.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- The exponential weight of the time divided by the grid step is the weight of the time multiplied
by the square of the force. -/
theorem expTime_regenerationTime_div_regenDelta {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) (l a : ℝ)
    (z : Regeneration.CoupledSample d) :
    expTime a (regenerationTime hd lam l 1 z /
        (Regeneration.Renewal.regenDelta lam : ℝ≥0∞)) =
      Work.W5.regenerationExponentialWeight hd lam l a 1 z := by
  have hΔ : 0 < Regeneration.Renewal.regenDelta lam :=
    Real.toNNReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos hlam))
  have hΔr : (Regeneration.Renewal.regenDelta lam : ℝ) = (lam ^ 2)⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg lam))
  unfold expTime Work.W5.regenerationExponentialWeight
  by_cases h : regenerationTime hd lam l 1 z = ⊤
  · rw [if_pos h, if_pos]
    rw [h]
    exact ENNReal.top_div_of_ne_top ENNReal.coe_ne_top
  · rw [if_neg h, if_neg]
    · rw [ENNReal.toReal_div, ENNReal.coe_toReal, hΔr, div_inv_eq_mul]
      ring_nf
    · exact ENNReal.div_ne_top h (by exact_mod_cast hΔ.ne')

/-- One threshold for the existence of the coupling, the lower bound of the probability of no return
and the exponential moments of the first regeneration time. -/
theorem exists_regeneration_moment_threshold (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ rStar : ℝ, 0 < rStar ∧ D.dependenceRange < 2 * rStar ∧ ∀ r₁ : ℝ, rStar ≤ r₁ →
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ RegenerationCouplingExists hd D r₁ δ₀) ∧
    ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < 1 → ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange)
      (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1)
      (Y : QuenchedPathLaws d) (K : Regeneration.CoupledQuenchedLaws d),
      IsRegenerationCoupling hd Q lam r₁ δ₀ h₀.le h₁ Y K →
      annealedLaw Q K (regenerationNoReturn hd (r₁ / lam)) ≠ 0 ∧
      (∀ᵐ q ∂annealedLaw Q K, regenerationTime hd lam r₁ 1 q.2 ≠ ⊤) ∧
      ENNReal.ofReal C⁻¹ ≤ annealedLaw Q K (regenerationNoReturn hd (r₁ / lam)) ∧
      (∫⁻ ωz, expTime c (regenerationTime hd lam r₁ 1 ωz.2 /
          (Regeneration.Renewal.regenDelta lam : ℝ≥0∞)) ∂annealedLaw Q K) +
        (∫⁻ ωz, expTime c (regenerationTime hd lam r₁ 1 ωz.2 /
          (Regeneration.Renewal.regenDelta lam : ℝ≥0∞)) ∂noReturnLaw hd Q lam r₁ K) ≤
        ENNReal.ofReal C := by
  obtain ⟨L, hL, hsep, hex⟩ := Regeneration.full_range_reduced_coupling_nonreturn d hd
    D.ellipticity D.dependenceRange
  obtain ⟨L', _, _, hmom⟩ := Work.W5.exists_structural_first_cycle_moments d hd
    D.ellipticity D.dependenceRange
  refine ⟨max L L', lt_of_lt_of_le hL (le_max_left _ _),
    lt_of_lt_of_le hsep (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)),
    fun r₁ hr => ⟨?_, ?_⟩⟩
  · obtain ⟨δ₀, hδ₀, hδ₁, h⟩ := hex r₁ ((le_max_left _ _).trans hr)
    refine ⟨δ₀, hδ₀, hδ₁, fun Q lam h₀ h₁ => ?_⟩
    obtain ⟨Y, K, hK, _⟩ := h Q lam h₀ h₁
    exact ⟨Y, K, hK⟩
  · intro δ₀ hδ₀ hδ₁
    obtain ⟨a, M, ha, _, h⟩ := hmom r₁ ((le_max_right _ _).trans hr) δ₀ hδ₀ hδ₁
    refine ⟨max M 2, a, lt_of_lt_of_le two_pos (le_max_right _ _), ha, ?_⟩
    intro Q lam h₀ h₁ Y K hK
    obtain ⟨hD, hno, hm, _, hsum, _⟩ := h Q lam h₀ h₁ Y K hK
    refine ⟨hD, Work.W5.regenerationTime_ne_top_ae_of_exponentialMoment hd lam r₁ a 1 _
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm), ?_, ?_⟩
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hno
      rw [one_div]
      exact inv_anti₀ two_pos (le_max_right _ _)
    · simp only [expTime_regenerationTime_div_regenDelta hd h₀]
      rw [regenerationConditionedLaw_eq_cond] at hsum
      exact hsum.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

end EinsteinFull.Dec19

#print axioms EinsteinFull.Dec19.exists_regeneration_moment_threshold
