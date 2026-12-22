import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.BlockRecordIndependence
import EinsteinFull.Dec19.RegenerationRecordLaws
import EinsteinFull.Dec19.RegenerationStructureMoments
import EinsteinFull.Dec19.RegenerationBlockOfRecord
import EinsteinFull.Dec19.RestartedBlocks

/-!
# Structure of the regeneration times from a restart map

The structure of the regeneration times and the moment bounds follow once the record at the next
regeneration time is a measurable function of the record at the current one.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- The regeneration statement, given a measurable map from each record to the next one. -/
theorem regenerationStructure_of_restartMap
    (hrestart : ∀ (d : ℕ) (hd : 2 ≤ d) (lam r₁ : ℝ), 0 < lam → 0 < r₁ →
      ∃ θ : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (r₁ / lam) →
          Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (r₁ / lam),
        Measurable θ ∧ ∀ (k : ℕ) (q : FieldPair d × Regeneration.CoupledSample d),
          regenerationTime hd lam r₁ k q.2 ≠ ⊤ → regenerationTime hd lam r₁ (k + 1) q.2 ≠ ⊤ →
          regenerationRecord hd lam r₁ (k + 1) q = θ (regenerationRecord hd lam r₁ k q)) :
    RegenerationStructureStatement := by
  intro d hd D
  obtain ⟨rStar, hr, hsep, h⟩ := exists_regeneration_moment_threshold d hd D
  refine ⟨rStar, hr, hsep, fun r₁ hr₁ => ⟨(h r₁ hr₁).1, fun δ₀ hδ₀ hδ₁ => ?_⟩⟩
  obtain ⟨C, c, hC, hc, hm⟩ := (h r₁ hr₁).2 δ₀ hδ₀ hδ₁
  refine ⟨C, c, hC, hc, fun Q _ lam h₀ h₁ Y K hK => ?_⟩
  obtain ⟨hD, hfin, hbound⟩ := hm Q lam h₀ h₁ Y K hK
  have hl : 0 < r₁ := lt_of_lt_of_le hr hr₁
  have hs : D.dependenceRange < 2 * r₁ := by linarith
  haveI : IsProbabilityMeasure (annealedLaw Q K) :=
    Regeneration.annealedCoupledLaw_isProbabilityMeasure Q.measure K hK.1
  haveI : IsProbabilityMeasure (noReturnLaw hd Q lam r₁ K) := cond_isProbabilityMeasure hD
  have hac : noReturnLaw hd Q lam r₁ K ≪ annealedLaw Q K := cond_absolutelyContinuous
  have hP := regenerationRecord_laws hd Q lam h₀ h₁ r₁ δ₀ hl hs hδ₀ hδ₁ Y K hK hD hfin _
    (Or.inl rfl)
  have hP' := regenerationRecord_laws hd Q lam h₀ h₁ r₁ δ₀ hl hs hδ₀ hδ₁ Y K hK hD hfin _
    (Or.inr rfl)
  refine ⟨?_, ?_, hbound⟩
  · filter_upwards [hP.1] with q hq k
    obtain ⟨n, _, hn⟩ := regenerationTime_grid_two_mul hd lam r₁ h₀ hl q.2 k (hq k)
    exact ⟨⟨n, hn⟩, (hq k).lt_top, two_step_le_regenerationIncrement hd lam r₁ h₀ hl q.2 k (hq k)⟩
  obtain ⟨θ, hθ, hstep⟩ := hrestart d hd lam r₁ h₀ hl
  obtain ⟨B, hB, hBk⟩ := exists_measurable_block_of_record hd h₀ hl
  have hind := indepFun_record_block_record hd Q lam h₀ h₁ r₁ δ₀ hl hs hδ₀ hδ₁ Y K hK hD hfin
    B hBk
  have hres := iIndepFun_and_identDistrib_of_restart (P := annealedLaw Q K)
    (P' := noReturnLaw hd Q lam r₁ K) (Y := fun k => regenerationRecord hd lam r₁ k) (θ := θ)
    (B := B) hθ hB
    (fun k => (measurable_regenerationRecord hd lam r₁ k).aemeasurable)
    (fun k => (measurable_regenerationRecord hd lam r₁ k).aemeasurable)
    (fun k => by
      filter_upwards [hP.1] with q hq
      exact hstep k q (hq k) (hq (k + 1)))
    (by
      filter_upwards [hP'.1] with q hq
      exact hstep 0 q (hq 0) (hq 1))
    (hP.2 1 le_rfl) (hP'.2 1 le_rfl) hind.1 hind.2
  have hae : ∀ μ : Measure (FieldPair d × Regeneration.CoupledSample d),
      (∀ᵐ q ∂μ, ∀ k, regenerationTime hd lam r₁ k q.2 ≠ ⊤) → ∀ k,
      (fun q => B (regenerationRecord hd lam r₁ k q)) =ᵐ[μ]
        fun q => regenerationBlock hd lam r₁ k q.2 := by
    intro μ hμ k
    filter_upwards [hμ] with q hq
    exact hBk k q (hq k) (hq (k + 1))
  refine ⟨hres.1.congr (hae _ hP.1), fun k hk => ?_⟩
  have e := hres.2 k hk
  exact ((IdentDistrib.of_ae_eq e.aemeasurable_fst (hae _ hP.1 k)).symm.trans e).trans
    (IdentDistrib.of_ae_eq e.aemeasurable_snd (hae _ hP'.1 0))

end EinsteinFull.Dec19

#print axioms EinsteinFull.Dec19.regenerationStructure_of_restartMap
