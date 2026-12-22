import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.BlockRecordIndependence
import EinsteinFull.Dec19.RegenerationRecordLaws
import EinsteinFull.Dec19.RegenerationStructureMoments
import EinsteinFull.Dec19.RegenerationBlockOfRecord
import EinsteinFull.Dec19.RestartedBlocks
import EinsteinRelation.Regeneration.FirstRegenerationForward
import EinsteinRelation.Regeneration.RenewalRecordIteration
import EinsteinRelation.Probability.FutureFieldDecoder

/-!
# Structure of the regeneration times

The record at the next regeneration time is almost surely a measurable function of the record at
the current one. With the independence of the first block from the next record and the laws of the
records, this gives the independence and the equal laws of the regeneration blocks. Together with
the grid property and the moment bounds it gives the structure of the regeneration times.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- One measurable map sends each regeneration record to the next one, almost surely under the
annealed law. -/
theorem exists_restartMap_ae {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1) (l δ : ℝ) (hl : 0 < l) (hsep : r₀ < 2 * l)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (P : QuenchedPathLaws d)
    (K : Regeneration.CoupledQuenchedLaws d)
    (hK : IsRegenerationCoupling hd Q lam l δ h₀.le h₁ P K)
    (hD : Regeneration.annealedCoupledLaw Q.measure K
      (regenerationNoReturn hd (l / lam)) ≠ 0)
    (hfin : ∀ᵐ q ∂annealedLaw Q K, regenerationTime hd lam l 1 q.2 ≠ ⊤) :
    ∃ θ : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (l / lam) →
        Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (l / lam),
      Measurable θ ∧ ∀ k, ∀ᵐ q ∂annealedLaw Q K,
        regenerationRecord hd lam l (k + 1) q = θ (regenerationRecord hd lam l k q) := by
  set Δ := Regeneration.Renewal.regenDelta lam with hΔdef
  set i := Regeneration.Renewal.forceCoord hd with hidef
  set R := l / lam with hRdef
  have hΔ : 0 < Δ := Real.toNNReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos h₀))
  haveI : IsProbabilityMeasure (annealedLaw Q K) :=
    Regeneration.annealedCoupledLaw_isProbabilityMeasure Q.measure K hK.1
  have hac : noReturnLaw hd Q lam l K ≪ annealedLaw Q K := cond_absolutelyContinuous
  have hP := regenerationRecord_laws hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK hD hfin _
    (Or.inl rfl)
  obtain ⟨D, hDm, hdecode⟩ := Probability.exists_future_halfSpace_decoder i R
  have hfwd := Regeneration.ae_firstRegenerationTime_forward Q.measure K hK.1 Δ hΔ lam R h₀
    (div_pos hl h₀) i hK.2.2.2.2.2.1
  have hcan0 : ∀ᵐ q ∂annealedLaw Q K,
      Regeneration.RecordCanShift Δ lam R i (Regeneration.iteratedRecord Δ lam R i 0 q) := by
    filter_upwards [hfin, hfwd] with q hq hforward
    change Regeneration.RecordCanShift Δ lam R i (Regeneration.futureRecord Δ R q.1 q.2 i 0)
    rw [Regeneration.recordCanShift_futureRecord_iff, Regeneration.sampleTimeShift_zero,
      zero_add]
    rw [regenerationTime_one_eq_first] at hq
    exact ⟨hq, hforward hq⟩
  have hcan : ∀ k, ∀ᵐ q ∂annealedLaw Q K,
      Regeneration.RecordCanShift Δ lam R i (regenerationRecord hd lam l k q) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hcan0
    have hset := Regeneration.measurableSet_recordCanShift (d := d) Δ lam R i
    have h0 : ∀ᵐ y ∂(noReturnLaw hd Q lam l K).map (regenerationRecord hd lam l 0),
        Regeneration.RecordCanShift Δ lam R i y :=
      (ae_map_iff (measurable_regenerationRecord hd lam l 0).aemeasurable hset).mpr
        (hac.ae_le hcan0)
    rw [← hP.2 k hk] at h0
    exact ae_of_ae_map (measurable_regenerationRecord hd lam l k).aemeasurable h0
  refine ⟨Regeneration.shiftRestrictedRecord Δ lam R i D,
    Regeneration.measurable_shiftRestrictedRecord Δ lam R i D hDm, fun k => ?_⟩
  filter_upwards [hP.1, hcan k] with q hq hc
  exact (Regeneration.iteratedRecord_succ_of_canShift Δ hΔ lam R i D hdecode q k (hq k) hc).2

/-- The structure of the regeneration times, with exponential moment bounds. -/
theorem regenerationStructure : RegenerationStructureStatement := by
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
  obtain ⟨θ, hθ, hstep⟩ := exists_restartMap_ae hd Q lam h₀ h₁ r₁ δ₀ hl hs hδ₀ hδ₁ Y K hK hD hfin
  obtain ⟨B, hB, hBk⟩ := exists_measurable_block_of_record hd h₀ hl
  have hind := indepFun_record_block_record hd Q lam h₀ h₁ r₁ δ₀ hl hs hδ₀ hδ₁ Y K hK hD hfin
    B hBk
  have hres := iIndepFun_and_identDistrib_of_restart (P := annealedLaw Q K)
    (P' := noReturnLaw hd Q lam r₁ K) (Y := fun k => regenerationRecord hd lam r₁ k) (θ := θ)
    (B := B) hθ hB
    (fun k => (measurable_regenerationRecord hd lam r₁ k).aemeasurable)
    (fun k => (measurable_regenerationRecord hd lam r₁ k).aemeasurable)
    hstep (hac.ae_le (hstep 0))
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

#print axioms EinsteinFull.Dec19.regenerationStructure
