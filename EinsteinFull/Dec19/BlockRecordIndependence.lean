import EinsteinFull.Dec19.HistoryProductIdentity
import EinsteinFull.Dec19.Definitions
import EinsteinFull.Closures.RootClosuresS3
import EinsteinFull.Work.W1.RegenerationReuseSupport

/-!
# The first regeneration block and the record at the first regeneration time

The first block is independent of the record at the first regeneration time, both under the annealed
law and under the annealed law conditioned on no return, and the law of this record under either of
the two is the law of the record at time zero under the conditioned law.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull

open EinsteinRelation EinsteinFull.Blueprint EinsteinFull.Dec19
open EinsteinRelation.Regeneration (CoupledSample finiteHistorySigma)

/-- The path stopped at a time of the finite history is measurable for the finite history. -/
theorem measurable_stoppedSegment_history {d : ℕ} (Δ : ℝ≥0) (m : ℕ) :
    @Measurable (CoupledSample d) (Path d) (finiteHistorySigma Δ m) _
      (fun z => stoppedSegment z.1 0 ((m : ℝ≥0) * Δ)) ∧
    @Measurable (CoupledSample d) (Vec d) (finiteHistorySigma Δ m) _ (fun z => z.1 0) := by
  let _inst : MeasurableSpace (CoupledSample d) := finiteHistorySigma Δ m
  have heval : ∀ u : ℝ≥0, u ≤ (m : ℝ≥0) * Δ →
      Measurable (fun z : CoupledSample d => z.1 u) := by
    intro u hu
    refine Measurable.of_comap_le (le_trans ?_ le_sup_left)
    exact le_iSup (fun t : Set.Icc 0 ((m : ℝ≥0) * Δ) =>
      MeasurableSpace.comap (fun z : CoupledSample d => z.1 t) inferInstance)
      ⟨u, zero_le, hu⟩
  refine ⟨ContinuousMap.measurable_iff_eval.mpr fun u => ?_, heval 0 (zero_le)⟩
  exact (heval _ (min_le_right _ _)).sub (heval 0 (zero_le))

/-- The factorization on the slices of the first regeneration time gives the factorization of the
joint law of the first block and of the record at the first regeneration time. -/
theorem measure_block_inter_record {d : ℕ} (hd : 2 ≤ d) (lam l : ℝ) (h₀ : 0 < lam)
    (ρ ν : Measure (FieldPair d × CoupledSample d)) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (hgrid : ∀ᵐ q ∂ρ, ∃ n : ℕ, 2 ≤ n ∧ regenerationTime hd lam l 1 q.2 =
      (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞))
    (hprod : ∀ n : ℕ, 2 ≤ n → ∀ H : CoupledSample d → ℝ,
      @Measurable (CoupledSample d) ℝ
        (finiteHistorySigma (Regeneration.Renewal.regenDelta lam) (n - 1)) _ H →
      Regeneration.BoundedRealTest H → ∀ g : Vec d → ℝ, Measurable g →
      Regeneration.BoundedRealTest g →
      ∀ Φ : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (l / lam) → ℝ,
      Measurable Φ → Regeneration.BoundedRealTest Φ →
      (∫ q in {q : FieldPair d × CoupledSample d | regenerationTime hd lam l 1 q.2 =
          (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)},
        H q.2 * g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) *
          Φ (regenerationRecord hd lam l 1 q) ∂ρ) =
        (∫ q in {q : FieldPair d × CoupledSample d | regenerationTime hd lam l 1 q.2 =
          (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)},
          H q.2 * g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) ∂ρ) *
        ∫ q, Φ (regenerationRecord hd lam l 0 q) ∂ν)
    (s : Set (Path d × Vec d × ℝ≥0∞)) (hs : MeasurableSet s)
    (t : Set (Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (l / lam)))
    (ht : MeasurableSet t) :
    ρ ((fun q => regenerationBlock hd lam l 0 q.2) ⁻¹' s ∩ regenerationRecord hd lam l 1 ⁻¹' t) =
      ν (regenerationRecord hd lam l 0 ⁻¹' t) *
        ρ ((fun q => regenerationBlock hd lam l 0 q.2) ⁻¹' s) := by
  set Δ := Regeneration.Renewal.regenDelta lam with hΔdef
  have hΔ : 0 < Δ := Real.toNNReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos h₀))
  set X : Set (FieldPair d × CoupledSample d) :=
    (fun q => regenerationBlock hd lam l 0 q.2) ⁻¹' s with hX
  set Y := regenerationRecord hd lam l 1 ⁻¹' t with hY
  set c := ν (regenerationRecord hd lam l 0 ⁻¹' t) with hc
  let S : ℕ → Set (FieldPair d × CoupledSample d) := fun j =>
    {q | regenerationTime hd lam l 1 q.2 = ((((j + 2 : ℕ) : ℝ≥0) * Δ : ℝ≥0) : ℝ≥0∞)}
  have hSm : ∀ j, MeasurableSet (S j) := fun j =>
    measurableSet_eq_fun ((measurable_regenerationTime hd lam l 1).comp measurable_snd)
      measurable_const
  have hSd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun q hi hj => hij ?_
    have h := ENNReal.coe_injective (hi.symm.trans hj)
    have h' := mul_right_cancel₀ hΔ.ne' h
    have : i + 2 = j + 2 := by exact_mod_cast h'
    omega
  have hY' : MeasurableSet Y := measurable_regenerationRecord hd lam l 1 ht
  have hslice : ∀ j, ρ (X ∩ Y ∩ S j) = c * ρ (X ∩ S j) := by
    intro j
    set n := j + 2 with hn
    have hn2 : 2 ≤ n := by omega
    have hm : finiteHistorySigma Δ (n - 1) ≤
        (inferInstance : MeasurableSpace (CoupledSample d)) := by
      refine sup_le (iSup_le fun u => ?_) (iSup_le fun k => ?_)
      · exact ((continuous_eval_const (u : ℝ≥0)).measurable.comp measurable_fst :
          Measurable (fun z : CoupledSample d => z.1 u)).comap_le
      · exact ((measurable_pi_apply (k : ℕ)).comp measurable_snd :
          Measurable (fun z : CoupledSample d => z.2 k)).comap_le
    let mm : MeasurableSpace (CoupledSample d × Vec d) :=
      (finiteHistorySigma Δ (n - 1)).prod inferInstance
    let W : FieldPair d × CoupledSample d → CoupledSample d × Vec d :=
      fun q => (q.2, q.2.1 ((n : ℝ≥0) * Δ))
    have hW : @Measurable _ _ _ mm W :=
      (measurable_snd.mono le_rfl hm).prodMk
        ((continuous_eval_const _).measurable.comp (measurable_fst.comp measurable_snd))
    have key : (ρ.restrict (S j ∩ Y)).map W =
        (c • (ρ.restrict (S j)).map W : @Measure _ mm) := by
      haveI : IsFiniteMeasure (c • (ρ.restrict (S j)).map W) :=
        Measure.smul_finite _ (measure_ne_top _ _)
      refine Measure.ext_prod fun {A B} hA hB => ?_
      have hE : MeasurableSet[_] (W ⁻¹' (A ×ˢ B)) := hW (hA.prod hB)
      rw [Measure.map_apply hW (hA.prod hB), Measure.smul_apply,
        Measure.map_apply hW (hA.prod hB), smul_eq_mul]
      have h := hprod n hn2 (A.indicator (1 : CoupledSample d → ℝ))
        (measurable_const.indicator hA)
        ⟨1, fun z => by by_cases hz : z ∈ A <;> simp [hz]⟩
        (B.indicator (1 : Vec d → ℝ)) (measurable_const.indicator hB)
        ⟨1, fun y => by by_cases hy : y ∈ B <;> simp [hy]⟩
        (t.indicator (1 : Regeneration.FutureState d
          (Regeneration.Renewal.forceCoord hd) (l / lam) → ℝ)) (measurable_const.indicator ht)
        ⟨1, fun x => by by_cases hx : x ∈ t <;> simp [hx]⟩
      have e1 : ∀ q : FieldPair d × CoupledSample d,
          (A.indicator (1 : CoupledSample d → ℝ) q.2) *
              (B.indicator (1 : Vec d → ℝ) (q.2.1 ((n : ℝ≥0) * Δ))) =
            (W ⁻¹' (A ×ˢ B)).indicator 1 q := by
        intro q
        by_cases ha : q.2 ∈ A <;> by_cases hb : q.2.1 ((n : ℝ≥0) * Δ) ∈ B <;>
          simp [Set.indicator_apply, W, ha, hb]
      have e2 : ∀ q : FieldPair d × CoupledSample d,
          (W ⁻¹' (A ×ˢ B)).indicator (1 : FieldPair d × CoupledSample d → ℝ) q *
              t.indicator 1 (regenerationRecord hd lam l 1 q) =
            (W ⁻¹' (A ×ˢ B) ∩ Y).indicator 1 q := by
        intro q
        by_cases ha : q ∈ W ⁻¹' (A ×ˢ B) <;>
          by_cases hb : regenerationRecord hd lam l 1 q ∈ t <;>
          simp [Set.indicator_apply, Y, ha, hb]
      have e3 : (∫ q, t.indicator (1 : Regeneration.FutureState d
          (Regeneration.Renewal.forceCoord hd) (l / lam) → ℝ)
          (regenerationRecord hd lam l 0 q) ∂ν) =
          ν.real (regenerationRecord hd lam l 0 ⁻¹' t) := by
        rw [← integral_indicator_one (measurable_regenerationRecord hd lam l 0 ht)]
        rfl
      simp only [e1, e2] at h
      change (∫ q in S j, (W ⁻¹' (A ×ˢ B) ∩ Y).indicator
          (1 : FieldPair d × CoupledSample d → ℝ) q ∂ρ) =
        (∫ q in S j, (W ⁻¹' (A ×ˢ B)).indicator
          (1 : FieldPair d × CoupledSample d → ℝ) q ∂ρ) * _ at h
      have hEm : MeasurableSet (W ⁻¹' (A ×ˢ B)) :=
        hW (hA.prod hB)
      rw [e3, integral_indicator_one (hEm.inter hY'), integral_indicator_one hEm,
        measureReal_restrict_apply (hEm.inter hY'), measureReal_restrict_apply hEm] at h
      rw [Measure.restrict_apply hEm, Measure.restrict_apply hEm]
      have hset : W ⁻¹' (A ×ˢ B) ∩ (S j ∩ Y) = W ⁻¹' (A ×ˢ B) ∩ Y ∩ S j := by
        rw [Set.inter_comm (S j), Set.inter_assoc]
      rw [hset]
      refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp ?_
      rw [ENNReal.toReal_mul, mul_comm]
      exact h
    let Ψ : CoupledSample d × Vec d → Path d × Vec d × ℝ≥0∞ := fun p =>
      (stoppedSegment p.1.1 0 (((n - 1 : ℕ) : ℝ≥0) * Δ), p.2 - p.1.1 0,
        (((n : ℝ≥0) * Δ : ℝ≥0) : ℝ≥0∞))
    have hΨ : @Measurable _ _ mm _ Ψ := by
      let _inst : MeasurableSpace (CoupledSample d) := finiteHistorySigma Δ (n - 1)
      have h := measurable_stoppedSegment_history (d := d) Δ (n - 1)
      exact (h.1.comp measurable_fst).prodMk
        ((measurable_snd.sub (h.2.comp measurable_fst)).prodMk measurable_const)
    have hblock : ∀ q ∈ S j, regenerationBlock hd lam l 0 q.2 = Ψ (W q) := by
      intro q hq
      have h1 : regenerationTime hd lam l 1 q.2 = (((n : ℝ≥0) * Δ : ℝ≥0) : ℝ≥0∞) := hq
      have h0 : regenerationTime hd lam l 0 q.2 = 0 := rfl
      have hsub : (n : ℝ≥0) * Δ - Δ = ((n - 1 : ℕ) : ℝ≥0) * Δ := by
        rw [Nat.cast_tsub, Nat.cast_one, tsub_mul, one_mul]
      simp only [regenerationBlock, regenerationIncrement, zero_add, h0, h1, ENNReal.toNNReal_zero,
        ENNReal.toNNReal_coe, tsub_zero, ← hΔdef, hsub, Ψ, W]
    have hΨs : MeasurableSet[mm] (Ψ ⁻¹' s) := hΨ hs
    have hXS : X ∩ S j = W ⁻¹' (Ψ ⁻¹' s) ∩ S j := by
      ext q
      refine and_congr_left fun hq => ?_
      change regenerationBlock hd lam l 0 q.2 ∈ s ↔ Ψ (W q) ∈ s
      rw [hblock q hq]
    have hXm : MeasurableSet (W ⁻¹' (Ψ ⁻¹' s)) := hW hΨs
    have h := congrArg (fun μ : @Measure _ mm => μ (Ψ ⁻¹' s)) key
    simp only [Measure.smul_apply, smul_eq_mul] at h
    rw [Measure.map_apply hW hΨs, Measure.map_apply hW hΨs, Measure.restrict_apply hXm,
      Measure.restrict_apply hXm] at h
    rw [Set.inter_right_comm, hXS, ← h, Set.inter_comm (S j), Set.inter_assoc]
    rw [Set.inter_comm (S j) Y]
  have hsum : ∀ A : Set (FieldPair d × CoupledSample d), ρ A = ∑' j, ρ (A ∩ S j) := by
    intro A
    have hae : ∀ᵐ q ∂ρ, q ∈ ⋃ j, S j := by
      filter_upwards [hgrid] with q ⟨n, hn, hq⟩
      refine Set.mem_iUnion.mpr ⟨n - 2, ?_⟩
      change regenerationTime hd lam l 1 q.2 = _
      rw [Nat.sub_add_cancel hn]
      exact hq
    conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hae, Measure.restrict_iUnion hSd hSm]
    rw [Measure.sum_apply_of_countable]
    exact tsum_congr fun j => Measure.restrict_apply' (hSm j)
  rw [hsum (X ∩ Y), hsum X, ← ENNReal.tsum_mul_left]
  exact tsum_congr hslice

/-- The first regeneration time is a grid time, at least two steps, when it is finite. -/
theorem first_regeneration_grid_two {d : ℕ} (hd : 2 ≤ d) (lam l : ℝ) (h₀ : 0 < lam) (hl : 0 < l)
    (z : CoupledSample d) (h : regenerationTime hd lam l 1 z ≠ ⊤) :
    ∃ n : ℕ, 2 ≤ n ∧ regenerationTime hd lam l 1 z =
      (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞) := by
  set Δ := Regeneration.Renewal.regenDelta lam with hΔdef
  have hΔ : 0 < Δ := Real.toNNReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos h₀))
  obtain ⟨n, hn⟩ := Regeneration.regenerationTime_mem_grid Δ hΔ lam (l / lam) z
    (Regeneration.Renewal.forceCoord hd) 1 h
  have h0 : Regeneration.regenerationTime Δ lam (l / lam) z (Regeneration.Renewal.forceCoord hd) 0 =
      ((((0 : ℕ) : ℝ≥0) * Δ : ℝ≥0) : ℝ≥0∞) := by
    simp [Regeneration.regenerationTime]
  have h2 := (regenerationTime_succ_grid Δ hΔ lam (l / lam) h₀ (div_pos hl h₀) z
    (Regeneration.Renewal.forceCoord hd) 0 0 n h0 hn).1
  exact ⟨n, by omega, hn⟩

/-- Independence of the first block from the record at the first regeneration time, and the law of
this record, under the annealed law and under the law conditioned on no return. -/
theorem indepFun_block_record {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1) (l δ : ℝ) (hl : 0 < l) (hsep : r₀ < 2 * l)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (P : QuenchedPathLaws d)
    (K : Regeneration.CoupledQuenchedLaws d)
    (hK : IsRegenerationCoupling hd Q lam l δ h₀.le h₁ P K)
    (hD : annealedLaw Q K (regenerationNoReturn hd (l / lam)) ≠ 0)
    (hfin : ∀ᵐ q ∂annealedLaw Q K, regenerationTime hd lam l 1 q.2 ≠ ⊤) :
    (ProbabilityTheory.IndepFun (fun q => regenerationBlock hd lam l 0 q.2)
        (regenerationRecord hd lam l 1) (annealedLaw Q K) ∧
      (annealedLaw Q K).map (regenerationRecord hd lam l 1) =
        (noReturnLaw hd Q lam l K).map (regenerationRecord hd lam l 0)) ∧
    (ProbabilityTheory.IndepFun (fun q => regenerationBlock hd lam l 0 q.2)
        (regenerationRecord hd lam l 1) (noReturnLaw hd Q lam l K) ∧
      (noReturnLaw hd Q lam l K).map (regenerationRecord hd lam l 1) =
        (noReturnLaw hd Q lam l K).map (regenerationRecord hd lam l 0)) := by
  haveI : IsProbabilityMeasure (annealedLaw Q K) :=
    Regeneration.annealedCoupledLaw_isProbabilityMeasure Q.measure K hK.1
  haveI : IsProbabilityMeasure (noReturnLaw hd Q lam l K) :=
    ProbabilityTheory.cond_isProbabilityMeasure hD
  have hgrid : ∀ᵐ q ∂annealedLaw Q K, ∃ n : ℕ, 2 ≤ n ∧ regenerationTime hd lam l 1 q.2 =
      (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞) := by
    filter_upwards [hfin] with q hq
    exact first_regeneration_grid_two hd lam l h₀ hl q.2 hq
  have main : ∀ ρ : Measure (FieldPair d × CoupledSample d), IsProbabilityMeasure ρ →
      (∀ᵐ q ∂ρ, ∃ n : ℕ, 2 ≤ n ∧ regenerationTime hd lam l 1 q.2 =
        (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)) →
      (ρ = annealedLaw Q K ∨ ρ = noReturnLaw hd Q lam l K) →
      ProbabilityTheory.IndepFun (fun q => regenerationBlock hd lam l 0 q.2)
          (regenerationRecord hd lam l 1) ρ ∧
        ρ.map (regenerationRecord hd lam l 1) =
          (noReturnLaw hd Q lam l K).map (regenerationRecord hd lam l 0) := by
    intro ρ _ hρgrid hρ
    have h := measure_block_inter_record hd lam l h₀ ρ (noReturnLaw hd Q lam l K) hρgrid (by
      intro n hn H hH hbH g hg hbg Φ hΦ hbΦ
      have hF : Measurable[localSigma {x : Vec d | x (Regeneration.Renewal.forceCoord hd) ≤
          (10 * ((1 : ℕ) : ℝ) - 4) * (l / lam)}] (fun _ : FieldPair d => (1 : ℝ)) :=
        measurable_const
      have hbF : Regeneration.BoundedRealTest (fun _ : FieldPair d => (1 : ℝ)) :=
        ⟨1, fun _ => by norm_num⟩
      rcases hρ with rfl | rfl
      · have h := product_identity_history_annealed hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK hD
          cls3_cl_node_rt_u3A_global_u2D_geometry
          cls3_cl_node_app_u3A_factorization_u23_past_u2D_kernel
          cls3_cl_node_app_u3A_factorization_u23_independence
          cls3_cl_node_rt_u3A_prebridge_u2D_k 1 n le_rfl (by omega) _ hF hbF H hH hbH g hg hbg
          Φ hΦ hbΦ
        simp only [one_mul] at h
        exact h
      · have h := product_identity_history_noReturn hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK hD
          cls3_cl_node_rt_u3A_global_u2D_geometry
          cls3_cl_node_app_u3A_factorization_u23_past_u2D_kernel
          cls3_cl_node_app_u3A_factorization_u23_independence
          cls3_cl_node_rt_u3A_prebridge_u2D_k 1 n le_rfl (by omega) _ hF hbF H hH hbH g hg hbg
          Φ hΦ hbΦ
        simp only [one_mul] at h
        exact h)
    have hlaw : ∀ t, MeasurableSet t → ρ (regenerationRecord hd lam l 1 ⁻¹' t) =
        noReturnLaw hd Q lam l K (regenerationRecord hd lam l 0 ⁻¹' t) := by
      intro t ht
      have h' := h Set.univ MeasurableSet.univ t ht
      simpa only [Set.preimage_univ, Set.univ_inter, measure_univ, mul_one] using h'
    refine ⟨?_, ?_⟩
    · refine ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht => ?_
      rw [h s hs t ht, hlaw t ht, mul_comm]
    · refine Measure.ext fun t ht => ?_
      rw [Measure.map_apply (measurable_regenerationRecord hd lam l 1) ht,
        Measure.map_apply (measurable_regenerationRecord hd lam l 0) ht]
      exact hlaw t ht
  have hac : noReturnLaw hd Q lam l K ≪ annealedLaw Q K :=
    ProbabilityTheory.cond_absolutelyContinuous
  exact ⟨main _ inferInstance hgrid (Or.inl rfl),
    main _ inferInstance (hac.ae_le hgrid) (Or.inr rfl)⟩

/-- The same independence with the block written as a function of the record at time zero. -/
theorem indepFun_record_block_record {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1) (l δ : ℝ) (hl : 0 < l)
    (hsep : r₀ < 2 * l) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (P : QuenchedPathLaws d)
    (K : Regeneration.CoupledQuenchedLaws d)
    (hK : IsRegenerationCoupling hd Q lam l δ h₀.le h₁ P K)
    (hD : annealedLaw Q K (regenerationNoReturn hd (l / lam)) ≠ 0)
    (hfin : ∀ᵐ q ∂annealedLaw Q K, regenerationTime hd lam l 1 q.2 ≠ ⊤)
    (B : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (l / lam) →
      Path d × Vec d × ℝ≥0∞)
    (hB : ∀ (k : ℕ) (q : FieldPair d × CoupledSample d),
      regenerationTime hd lam l k q.2 ≠ ⊤ → regenerationTime hd lam l (k + 1) q.2 ≠ ⊤ →
      B (regenerationRecord hd lam l k q) = regenerationBlock hd lam l k q.2) :
    ProbabilityTheory.IndepFun (fun q => B (regenerationRecord hd lam l 0 q))
        (regenerationRecord hd lam l 1) (annealedLaw Q K) ∧
    ProbabilityTheory.IndepFun (fun q => B (regenerationRecord hd lam l 0 q))
        (regenerationRecord hd lam l 1) (noReturnLaw hd Q lam l K) := by
  have h := indepFun_block_record hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK hD hfin
  have hae : ∀ᵐ q ∂annealedLaw Q K,
      regenerationBlock hd lam l 0 q.2 = B (regenerationRecord hd lam l 0 q) := by
    filter_upwards [hfin] with q hq
    refine (hB 0 q ?_ hq).symm
    change (0 : ℝ≥0∞) ≠ ⊤
    exact ENNReal.zero_ne_top
  have hac : noReturnLaw hd Q lam l K ≪ annealedLaw Q K :=
    ProbabilityTheory.cond_absolutelyContinuous
  exact ⟨h.1.1.congr hae (Filter.EventuallyEq.refl _ _),
    h.2.1.congr (hac.ae_le hae) (Filter.EventuallyEq.refl _ _)⟩

end EinsteinFull

#print axioms EinsteinFull.indepFun_block_record
#print axioms EinsteinFull.indepFun_record_block_record
