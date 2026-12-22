import EinsteinFull.Dec19.Definitions
import EinsteinFull.Dec19.HistoryProductIdentity
import EinsteinFull.Closures.RootClosuresS3
import EinsteinFull.Regeneration.RecordCycleObservables
import EinsteinFull.Work.W1.RegenerationReuseSupport

/-!
# The laws of the regeneration records

When the first regeneration time is almost surely finite, all regeneration times are almost surely
finite, and every record at a regeneration time of positive index has the law of the record at time
zero under the law conditioned on no return.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull

open EinsteinRelation EinsteinFull.Blueprint EinsteinFull.Dec19
open EinsteinRelation.Regeneration (CoupledSample)

/-- A finite regeneration time of index `k` is a grid time, at least `2k` steps. -/
theorem regenerationTime_grid_two_mul {d : ℕ} (hd : 2 ≤ d) (lam l : ℝ) (h₀ : 0 < lam)
    (hl : 0 < l) (z : CoupledSample d) (k : ℕ) (h : regenerationTime hd lam l k z ≠ ⊤) :
    ∃ n : ℕ, 2 * k ≤ n ∧ regenerationTime hd lam l k z =
      (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞) := by
  have hΔ : 0 < Regeneration.Renewal.regenDelta lam :=
    Real.toNNReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos h₀))
  induction k with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    change (0 : ℝ≥0∞) = _
    simp
  | succ k ih =>
    have hk : regenerationTime hd lam l k z ≠ ⊤ := by
      intro htop
      apply h
      change Regeneration.regenerationTime _ lam (l / lam) z _ (k + 1) = ⊤
      change Regeneration.regenerationTime _ lam (l / lam) z _ k = ⊤ at htop
      rw [Regeneration.regenerationTime, if_pos htop]
    obtain ⟨n, hn, heq⟩ := ih hk
    obtain ⟨m, hm⟩ := Regeneration.regenerationTime_mem_grid _ hΔ lam (l / lam) z
      (Regeneration.Renewal.forceCoord hd) (k + 1) h
    have h2 := (regenerationTime_succ_grid _ hΔ lam (l / lam) h₀ (div_pos hl h₀) z
      (Regeneration.Renewal.forceCoord hd) k n m heq hm).1
    exact ⟨m, by omega, hm⟩

/-- A finite regeneration time is followed by the next one after at least two grid steps. -/
theorem two_step_le_regenerationIncrement {d : ℕ} (hd : 2 ≤ d) (lam l : ℝ) (h₀ : 0 < lam)
    (hl : 0 < l) (z : CoupledSample d) (k : ℕ) (h : regenerationTime hd lam l k z ≠ ⊤) :
    2 * (Regeneration.Renewal.regenDelta lam : ℝ≥0∞) ≤ regenerationIncrement hd lam l k z := by
  have hΔ : 0 < Regeneration.Renewal.regenDelta lam :=
    Real.toNNReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos h₀))
  have hsucc := EinsteinRelation.regenerationTime_succ_eq (Regeneration.Renewal.regenDelta lam)
    lam (l / lam) z (Regeneration.Renewal.forceCoord hd) k h
  have h2 := Regeneration.two_step_le_firstRegenerationTime
    (Regeneration.Renewal.regenDelta lam) hΔ lam (l / lam) h₀ (div_pos hl h₀)
    (Regeneration.sampleTimeShift (Regeneration.Renewal.regenDelta lam) z
      (regenerationTime hd lam l k z).toNNReal) (Regeneration.Renewal.forceCoord hd)
  have e : regenerationIncrement hd lam l k z =
      Regeneration.firstRegenerationTime (Regeneration.Renewal.regenDelta lam) lam (l / lam)
        (Regeneration.sampleTimeShift (Regeneration.Renewal.regenDelta lam) z
          (regenerationTime hd lam l k z).toNNReal) (Regeneration.Renewal.forceCoord hd) := by
    unfold regenerationIncrement
    change Regeneration.regenerationTime _ lam (l / lam) z _ (k + 1) -
      Regeneration.regenerationTime _ lam (l / lam) z _ k = _
    rw [hsucc]
    exact ENNReal.add_sub_cancel_left h
  rw [e]
  exact h2

/-- All regeneration times are almost surely finite, and the records at positive indices have the
law of the record at time zero conditioned on no return; both under the annealed law and under the
annealed law conditioned on no return. -/
theorem regenerationRecord_laws {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1) (l δ : ℝ) (hl : 0 < l) (hsep : r₀ < 2 * l)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (P : QuenchedPathLaws d)
    (K : Regeneration.CoupledQuenchedLaws d)
    (hK : IsRegenerationCoupling hd Q lam l δ h₀.le h₁ P K)
    (hD : annealedLaw Q K (regenerationNoReturn hd (l / lam)) ≠ 0)
    (hfin : ∀ᵐ q ∂annealedLaw Q K, regenerationTime hd lam l 1 q.2 ≠ ⊤)
    (μ : Measure (FieldPair d × CoupledSample d))
    (hμ : μ = annealedLaw Q K ∨ μ = noReturnLaw hd Q lam l K) :
    (∀ᵐ q ∂μ, ∀ k, regenerationTime hd lam l k q.2 ≠ ⊤) ∧
      ∀ k, 1 ≤ k → μ.map (regenerationRecord hd lam l k) =
        (noReturnLaw hd Q lam l K).map (regenerationRecord hd lam l 0) := by
  haveI : IsProbabilityMeasure (annealedLaw Q K) :=
    Regeneration.annealedCoupledLaw_isProbabilityMeasure Q.measure K hK.1
  haveI : IsProbabilityMeasure (noReturnLaw hd Q lam l K) :=
    ProbabilityTheory.cond_isProbabilityMeasure hD
  have hμp : IsProbabilityMeasure μ := by
    rcases hμ with rfl | rfl <;> infer_instance
  have hac : noReturnLaw hd Q lam l K ≪ annealedLaw Q K :=
    ProbabilityTheory.cond_absolutelyContinuous
  have hfinμ : ∀ᵐ q ∂μ, regenerationTime hd lam l 1 q.2 ≠ ⊤ := by
    rcases hμ with rfl | rfl
    · exact hfin
    · exact hac.ae_le hfin
  set ν := noReturnLaw hd Q lam l K with hν
  have hlaw : ∀ k, 1 ≤ k → (∀ᵐ q ∂μ, regenerationTime hd lam l k q.2 ≠ ⊤) →
      μ.map (regenerationRecord hd lam l k) = ν.map (regenerationRecord hd lam l 0) := by
    intro k hk hkfin
    set S : ℕ → Set (FieldPair d × CoupledSample d) := fun n =>
      {q | regenerationTime hd lam l k q.2 =
        (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)} with hS
    have hSm : ∀ n, MeasurableSet (S n) := fun n =>
      measurableSet_eq_fun ((measurable_regenerationTime hd lam l k).comp measurable_snd)
        measurable_const
    have hΔ : 0 < Regeneration.Renewal.regenDelta lam :=
      Real.toNNReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos h₀))
    have hSd : Pairwise (Function.onFun Disjoint S) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun q hi hj => hij ?_
      have h := ENNReal.coe_injective (hi.symm.trans hj)
      exact_mod_cast mul_right_cancel₀ hΔ.ne' h
    have hsum : ∀ A : Set (FieldPair d × CoupledSample d), μ A = ∑' n, μ (A ∩ S n) := by
      intro A
      have hae : ∀ᵐ q ∂μ, q ∈ ⋃ n, S n := by
        filter_upwards [hkfin] with q hq
        obtain ⟨n, _, hn⟩ := regenerationTime_grid_two_mul hd lam l h₀ hl q.2 k hq
        exact Set.mem_iUnion.mpr ⟨n, hn⟩
      conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hae, Measure.restrict_iUnion hSd hSm]
      rw [Measure.sum_apply_of_countable]
      exact tsum_congr fun n => Measure.restrict_apply' (hSm n)
    refine Measure.ext fun t ht => ?_
    have hY : MeasurableSet (regenerationRecord hd lam l k ⁻¹' t) :=
      measurable_regenerationRecord hd lam l k ht
    have hslice : ∀ n, μ (regenerationRecord hd lam l k ⁻¹' t ∩ S n) =
        ν (regenerationRecord hd lam l 0 ⁻¹' t) * μ (S n) := by
      intro n
      by_cases hn : 2 * k ≤ n
      swap
      · have hempty : S n = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun q hq => hn ?_
          have hq' : regenerationTime hd lam l k q.2 =
              (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞) := hq
          obtain ⟨m, hm, hm'⟩ := regenerationTime_grid_two_mul hd lam l h₀ hl q.2 k
            (by rw [hq']; exact ENNReal.coe_ne_top)
          have h := ENNReal.coe_injective (hm'.symm.trans hq')
          have : m = n := by exact_mod_cast mul_right_cancel₀ hΔ.ne' h
          omega
        rw [hempty, Set.inter_empty, measure_empty, mul_zero]
      have hF : Measurable[localSigma {x : Vec d | x (Regeneration.Renewal.forceCoord hd) ≤
          (10 * (k : ℝ) - 4) * (l / lam)}] (fun _ : FieldPair d => (1 : ℝ)) :=
        measurable_const
      have hbF : Regeneration.BoundedRealTest (fun _ : FieldPair d => (1 : ℝ)) :=
        ⟨1, fun _ => by norm_num⟩
      have hH : @Measurable (CoupledSample d) ℝ
          (Regeneration.finiteHistorySigma (Regeneration.Renewal.regenDelta lam) (n - 1)) _
          (fun _ => (1 : ℝ)) := measurable_const
      have hbH : Regeneration.BoundedRealTest (fun _ : CoupledSample d => (1 : ℝ)) :=
        ⟨1, fun _ => by norm_num⟩
      have hg : Measurable (fun _ : Vec d => (1 : ℝ)) := measurable_const
      have hbg : Regeneration.BoundedRealTest (fun _ : Vec d => (1 : ℝ)) :=
        ⟨1, fun _ => by norm_num⟩
      have hΦ : Measurable (t.indicator
          (1 : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (l / lam) → ℝ)) :=
        measurable_const.indicator ht
      have hbΦ : Regeneration.BoundedRealTest (t.indicator
          (1 : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (l / lam) → ℝ)) :=
        ⟨1, fun x => by by_cases hx : x ∈ t <;> simp [hx]⟩
      have h : (∫ q in S n, (1 : ℝ) * 1 * 1 *
            t.indicator 1 (regenerationRecord hd lam l k q) ∂μ) =
          (∫ _ in S n, (1 : ℝ) * 1 * 1 ∂μ) *
            ∫ q, t.indicator 1 (regenerationRecord hd lam l 0 q) ∂ν := by
        rcases hμ with rfl | rfl
        · exact product_identity_history_annealed hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK hD
            cls3_cl_node_rt_u3A_global_u2D_geometry
            cls3_cl_node_app_u3A_factorization_u23_past_u2D_kernel
            cls3_cl_node_app_u3A_factorization_u23_independence
            cls3_cl_node_rt_u3A_prebridge_u2D_k k n hk hn _ hF hbF _ hH hbH _ hg hbg _ hΦ hbΦ
        · exact product_identity_history_noReturn hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK hD
            cls3_cl_node_rt_u3A_global_u2D_geometry
            cls3_cl_node_app_u3A_factorization_u23_past_u2D_kernel
            cls3_cl_node_app_u3A_factorization_u23_independence
            cls3_cl_node_rt_u3A_prebridge_u2D_k k n hk hn _ hF hbF _ hH hbH _ hg hbg _ hΦ hbΦ
      have e1 : ∀ q : FieldPair d × CoupledSample d,
          (1 : ℝ) * 1 * 1 * t.indicator 1 (regenerationRecord hd lam l k q) =
            (regenerationRecord hd lam l k ⁻¹' t).indicator 1 q := by
        intro q
        rw [one_mul, one_mul, one_mul]
        rfl
      have e2 : (∫ q, t.indicator (1 : Regeneration.FutureState d
            (Regeneration.Renewal.forceCoord hd) (l / lam) → ℝ)
            (regenerationRecord hd lam l 0 q) ∂ν) =
          ν.real (regenerationRecord hd lam l 0 ⁻¹' t) := by
        rw [← integral_indicator_one (measurable_regenerationRecord hd lam l 0 ht)]
        rfl
      simp only [e1] at h
      rw [e2, integral_indicator_one hY, measureReal_restrict_apply hY] at h
      simp only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply
        MeasurableSet.univ, Set.univ_inter] at h
      refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp ?_
      rw [ENNReal.toReal_mul, mul_comm]
      exact h
    rw [Measure.map_apply (measurable_regenerationRecord hd lam l k) ht,
      Measure.map_apply (measurable_regenerationRecord hd lam l 0) ht, hsum,
      tsum_congr hslice, ENNReal.tsum_mul_left]
    have h1 : (∑' n, μ (S n)) = 1 := by
      have h := hsum Set.univ
      simp only [Set.univ_inter, measure_univ] at h
      exact h.symm
    rw [h1, mul_one]
  have hfinν : ∀ᵐ q ∂ν, Regeneration.firstRegenerationTime
      (Regeneration.Renewal.regenDelta lam) lam (l / lam)
      (Regeneration.recordSample (regenerationRecord hd lam l 0 q))
      (Regeneration.Renewal.forceCoord hd) ≠ ⊤ := by
    filter_upwards [hac.ae_le hfin] with q hq
    rw [regenerationRecord_eq_iteratedRecord, Regeneration.firstRegenerationTime_iteratedRecord]
    rw [regenerationTime_one_eq_first] at hq
    simpa [Regeneration.regenerationTime, Regeneration.sampleTimeShift_zero] using hq
  have hmeas : MeasurableSet {y : Regeneration.FutureState d
      (Regeneration.Renewal.forceCoord hd) (l / lam) |
      Regeneration.firstRegenerationTime (Regeneration.Renewal.regenDelta lam) lam (l / lam)
        (Regeneration.recordSample y) (Regeneration.Renewal.forceCoord hd) ≠ ⊤} :=
    (((Regeneration.measurable_firstRegenerationTime _ lam (l / lam)
      (Regeneration.Renewal.forceCoord hd)).comp (Regeneration.measurable_recordSample _ _))
      (measurableSet_singleton ⊤)).compl
  have hall : ∀ k, ∀ᵐ q ∂μ, regenerationTime hd lam l k q.2 ≠ ⊤ := by
    intro k
    induction k with
    | zero => exact Filter.Eventually.of_forall fun q => ENNReal.zero_ne_top
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact hfinμ
      have h := hlaw k hk ih
      have h2 : ∀ᵐ y ∂ν.map (regenerationRecord hd lam l 0),
          Regeneration.firstRegenerationTime (Regeneration.Renewal.regenDelta lam) lam (l / lam)
            (Regeneration.recordSample y) (Regeneration.Renewal.forceCoord hd) ≠ ⊤ :=
        (ae_map_iff (measurable_regenerationRecord hd lam l 0).aemeasurable hmeas).mpr hfinν
      rw [← h] at h2
      have h3 := (ae_map_iff (measurable_regenerationRecord hd lam l k).aemeasurable hmeas).mp h2
      filter_upwards [ih, h3] with q hq hq3
      rw [regenerationRecord_eq_iteratedRecord,
        Regeneration.firstRegenerationTime_iteratedRecord] at hq3
      have hsucc := EinsteinRelation.regenerationTime_succ_eq (Regeneration.Renewal.regenDelta lam)
        lam (l / lam) q.2 (Regeneration.Renewal.forceCoord hd) k hq
      change Regeneration.regenerationTime _ lam (l / lam) q.2 _ (k + 1) ≠ ⊤
      rw [hsucc]
      exact ENNReal.add_ne_top.mpr ⟨hq, hq3⟩
  exact ⟨ae_all_iff.mpr hall, fun k hk => hlaw k hk (hall k)⟩

end EinsteinFull

#print axioms EinsteinFull.regenerationRecord_laws
#print axioms EinsteinFull.two_step_le_regenerationIncrement
