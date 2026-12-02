import EinsteinFull.Proofs.LipschitzRegenerationFactorization
import EinsteinFull.Blueprint.Roots.node_rt_u3A_factorization
import EinsteinRelation.Regeneration.EndpointGap

/-! Environmental factorization under the standing environment law. -/

open MeasureTheory EinsteinRelation EinsteinFull.Blueprint
open scoped NNReal ENNReal

namespace EinsteinFull.Proofs

/-- Lemma 3.1 (`rt:factorization`) under Assumption 1.1. The first-regeneration slice
factors under both laws, and the actual restricted past kernel has a local version. -/
theorem environmental_factorization_of_environmentLaw : node_rt_u3A_factorizationStmt := by
  classical
  intro d hd Lambda range Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK hD
  constructor
  · intro F hF hbF Φ hΦ hbΦ n μ hμ
    by_cases hn : 2 ≤ n
    · have hh := (regeneration_factorization_of_environmentLaw d hd Lambda range Q
        lam h₀ h₁ l δ hl hsep hδ₀ hδ₁
        P K hK hD Φ hΦ hbΦ μ hμ).2 F hF hbF n hn (fun _ => 1)
        measurable_const ⟨1, fun _ => by norm_num⟩
      simpa only [mul_one] using hh
    · rw [cls3_cl_node_rt_u3A_factorization_u23_small_u2D_indices d hd lam l h₀ hl n
        (by omega)]
      simp only [Measure.restrict_empty, integral_zero_measure, zero_mul]
  · intro m H hH hbH y
    let R := l / lam
    let i := Regeneration.Renewal.forceCoord hd
    let Δ := Regeneration.Renewal.regenDelta lam
    have hR : 0 < R := div_pos hl h₀
    have hΔ : 0 < Δ := Real.toNNReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos h₀))
    let G := (Regeneration.forcedBitTrialEvent Δ lam R i m).indicator H
    let E : Set (Regeneration.CoupledSample d) :=
      {z | y ∈ Regeneration.endpointBall i R (z.1 ((m : ℝ≥0) * Δ))}
    let J := E.indicator G
    have hJ : Measurable[Regeneration.finiteHistorySigma Δ m] J :=
      (hH.indicator (Regeneration.measurableSet_forcedBitTrialEvent_finiteHistory
        Δ hΔ lam R hR i m)).indicator
        (Regeneration.measurableSet_endpointBall_past Δ R i m y)
    have hbJ : Regeneration.BoundedRealTest J := by
      obtain ⟨C, hC⟩ := hbH
      refine ⟨max C 0, fun z => ?_⟩
      by_cases hz : z ∈ E
      · by_cases hΓ : z ∈ Regeneration.forcedBitTrialEvent Δ lam R i m
        · simpa only [J, G, Set.indicator_of_mem hz, Set.indicator_of_mem hΓ] using
            (hC z).trans (le_max_left C 0)
        · simpa only [J, G, Set.indicator_of_mem hz, Set.indicator_of_notMem hΓ,
            abs_zero] using (le_max_right C 0)
      · simpa only [J, Set.indicator_of_notMem hz, abs_zero] using (le_max_right C 0)
    have hbar : ∀ z, (¬ ∀ t : ℝ≥0, t ≤ (m : ℝ≥0) * Δ →
        z.1 t i ≤ y i - 7 * R) → J z = 0 := by
      intro z hz
      by_cases he : z ∈ E
      · by_cases hΓ : z ∈ Regeneration.forcedBitTrialEvent Δ lam R i m
        · exact (hz (Regeneration.forcedBitTrialEvent_endpoint_past_barrier
            Δ hΔ lam R h₀ hR i m z hΓ y he)).elim
        · simp only [J, G, Set.indicator_of_mem he, Set.indicator_of_notMem hΓ]
      · exact Set.indicator_of_notMem he G
    obtain ⟨A, hA, hAe⟩ :=
      cls3_cl_node_app_u3A_factorization_u23_past_u2D_kernel
        d hd Lambda range Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁
        P K hK m (y i - 7 * R) J hJ hbJ hbar
    have hv : y i - 7 * R + 3 * R = y i - 4 * R := by ring
    rw [hv] at hA
    refine ⟨A, hA, ?_⟩
    filter_upwards [hAe] with ω hω
    rw [← hω]
    change (∫ z, G z *
      (if y ∈ Regeneration.endpointBall i R (z.1 ((m : ℝ≥0) * Δ)) then 1 else 0)
      ∂K (0, ω)) = ∫ z, J z ∂K (0, ω)
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : z ∈ E
    · change G z * (if z ∈ E then 1 else 0) = E.indicator G z
      simp [hz]
    · change G z * (if z ∈ E then 1 else 0) = E.indicator G z
      simp [hz]

end EinsteinFull.Proofs
