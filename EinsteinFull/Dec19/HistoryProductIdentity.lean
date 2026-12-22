import EinsteinFull.Dec19.SliceFactorization
import EinsteinFull.Blueprint.G1.Proofs.S3KFactorBounded

/-!
# The product identity at a regeneration slice with a history factor

On the event `τ_k = n Δ` the expectation of `F H g Φ(record at τ_k)` is the expectation of `F H g`
on the same event times the expectation of `Φ(record at time zero)` under the law conditioned on no
return. Here `F` is a function of the field below the slab, `H` is a function of the finite history
up to time `(n - 1) Δ` and `g` is a function of the position at time `n Δ`. The identity holds under
the annealed law and under the annealed law conditioned on no return.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull

open EinsteinRelation EinsteinFull.Blueprint
open EinsteinRelation.Regeneration (CoupledSample sampleTimeShift pathTimeShift
  forcedBitTrialEvent NoBacktracking finiteHistorySigma firstRegenerationTime couplingRegion)

open scoped Classical in
/-- The product identity with a history factor and the endpoint under the annealed law. -/
theorem product_identity_history_annealed {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1) (l δ : ℝ) (hl : 0 < l)
    (hsep : r₀ < 2 * l) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (P : QuenchedPathLaws d)
    (K : Regeneration.CoupledQuenchedLaws d)
    (hK : IsRegenerationCoupling hd Q lam l δ h₀.le h₁ P K)
    (hD : Regeneration.annealedCoupledLaw Q.measure K (regenerationNoReturn hd (l / lam)) ≠ 0)
    (hgeom : node_rt_u3A_global_u2D_geometryStmt)
    (hpast : node_app_u3A_factorization_u23_past_u2D_kernelStmt)
    (hindep : node_app_u3A_factorization_u23_independenceStmtV2)
    (hprebridge : node_rt_u3A_prebridge_u2D_kStmt)
    (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (F : FieldPair d → ℝ)
    (hFloc : Measurable[localSigma {x : Vec d | x (Regeneration.Renewal.forceCoord hd) ≤
      (10 * (k : ℝ) - 4) * (l / lam)}] F)
    (hbF : Regeneration.BoundedRealTest F)
    (H : CoupledSample d → ℝ)
    (hH : @Measurable (CoupledSample d) ℝ
      (finiteHistorySigma (Regeneration.Renewal.regenDelta lam) (n - 1)) inferInstance H)
    (hbH : Regeneration.BoundedRealTest H)
    (g : Vec d → ℝ) (hg : Measurable g) (hbg : Regeneration.BoundedRealTest g)
    (Φ : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (l / lam) → ℝ)
    (hΦ : Measurable Φ) (hbΦ : Regeneration.BoundedRealTest Φ) :
    (∫ q in {q : FieldPair d × CoupledSample d | regenerationTime hd lam l k q.2 =
        (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)},
      F q.1 * H q.2 * g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) *
        Φ (regenerationRecord hd lam l k q) ∂Regeneration.annealedCoupledLaw Q.measure K) =
      (∫ q in {q : FieldPair d × CoupledSample d | regenerationTime hd lam l k q.2 =
        (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)},
        F q.1 * H q.2 * g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam))
          ∂Regeneration.annealedCoupledLaw Q.measure K) *
      ∫ q, Φ (regenerationRecord hd lam l 0 q)
        ∂ProbabilityTheory.cond (Regeneration.annealedCoupledLaw Q.measure K)
          (regenerationNoReturn hd (l / lam)) := by
  haveI hμprob : IsProbabilityMeasure (Regeneration.annealedCoupledLaw Q.measure K) :=
    Regeneration.annealedCoupledLaw_isProbabilityMeasure Q.measure K hK.1
  let μ := Regeneration.annealedCoupledLaw Q.measure K
  let D := regenerationNoReturn hd (l / lam)
  let slice : Set (FieldPair d × CoupledSample d) := {q | regenerationTime hd lam l k q.2 =
    (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)}
  have hs : MeasurableSet slice :=
    measurableSet_eq_fun
      ((Regeneration.measurable_regenerationTime (Regeneration.Renewal.regenDelta lam) lam
        (l / lam) (Regeneration.Renewal.forceCoord hd) k).comp measurable_snd)
      measurable_const
  let Φ1 : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (l / lam) → ℝ :=
    fun _ => 1
  have hcore := slice_factor_with_history_and_endpoint hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK
    hD hgeom hpast hindep hprebridge k n hk hn false F hFloc hbF Φ hΦ hbΦ H hH hbH g hg hbg
  have hcore1 := slice_factor_with_history_and_endpoint hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK
    hD hgeom hpast hindep hprebridge k n hk hn false F hFloc hbF Φ1 measurable_const
    ⟨1, fun _ => by norm_num⟩ H hH hbH g hg hbg
  have hpre := (hprebridge d hd Λ₀ r₀ Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK k n hk hn).2
  have hGk : ∀ᵐ q ∂μ, q ∈ slice →
      Gk (Regeneration.Renewal.regenDelta lam) lam (l / lam)
        (Regeneration.Renewal.forceCoord hd) k n false q.2 = 1 := by
    filter_upwards [hpre] with q hq hmem
    have hΓ := (hq.1.mp hmem).1
    have hmemG : q.2 ∈ GsetK (Regeneration.Renewal.regenDelta lam) lam (l / lam)
        (Regeneration.Renewal.forceCoord hd) k n false :=
      ⟨hΓ, fun h => absurd h (by simp)⟩
    simp only [Gk, Set.indicator_of_mem hmemG]
  have e1 : (∫ q in slice, F q.1 * (H q.2 * Gk (Regeneration.Renewal.regenDelta lam) lam (l / lam)
      (Regeneration.Renewal.forceCoord hd) k n false q.2) *
        g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) *
      Φ (regenerationRecord hd lam l k q) ∂μ) =
      ∫ q in slice, F q.1 * H q.2 * g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) *
        Φ (regenerationRecord hd lam l k q) ∂μ := by
    apply setIntegral_congr_ae hs
    filter_upwards [hGk] with q hq hmem
    rw [hq hmem, mul_one]
  have e2 : (∫ q in slice, F q.1 * (H q.2 * Gk (Regeneration.Renewal.regenDelta lam) lam (l / lam)
      (Regeneration.Renewal.forceCoord hd) k n false q.2) *
        g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) *
      Φ1 (regenerationRecord hd lam l k q) ∂μ) =
      ∫ q in slice, F q.1 * H q.2 *
        g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) ∂μ := by
    apply setIntegral_congr_ae hs
    filter_upwards [hGk] with q hq hmem
    simp only [Φ1, hq hmem, mul_one]
  have hc1 : (∫ q in D, Φ1 (regenerationRecord hd lam l 0 q) ∂μ) = (μ D).toReal := by
    simp [Φ1, measureReal_def]
  have hμD : 0 < (μ D).toReal := ENNReal.toReal_pos hD (measure_ne_top _ _)
  rw [e1] at hcore
  rw [e2, hc1] at hcore1
  change (∫ q in slice, F q.1 * H q.2 *
    g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) *
      Φ (regenerationRecord hd lam l k q) ∂μ) =
    (∫ q in slice, F q.1 * H q.2 * g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) ∂μ) *
      ∫ q, Φ (regenerationRecord hd lam l 0 q) ∂ProbabilityTheory.cond μ D
  rw [integral_cond_eq, hcore, hcore1]
  have := hμD.ne'
  field_simp
  try ring

open scoped Classical in
/-- The product identity with a history factor and the endpoint
    under the law conditioned on no return. -/
theorem product_identity_history_noReturn {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1) (l δ : ℝ) (hl : 0 < l)
    (hsep : r₀ < 2 * l) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (P : QuenchedPathLaws d)
    (K : Regeneration.CoupledQuenchedLaws d)
    (hK : IsRegenerationCoupling hd Q lam l δ h₀.le h₁ P K)
    (hD : Regeneration.annealedCoupledLaw Q.measure K (regenerationNoReturn hd (l / lam)) ≠ 0)
    (hgeom : node_rt_u3A_global_u2D_geometryStmt)
    (hpast : node_app_u3A_factorization_u23_past_u2D_kernelStmt)
    (hindep : node_app_u3A_factorization_u23_independenceStmtV2)
    (hprebridge : node_rt_u3A_prebridge_u2D_kStmt)
    (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (F : FieldPair d → ℝ)
    (hFloc : Measurable[localSigma {x : Vec d | x (Regeneration.Renewal.forceCoord hd) ≤
      (10 * (k : ℝ) - 4) * (l / lam)}] F)
    (hbF : Regeneration.BoundedRealTest F)
    (H : CoupledSample d → ℝ)
    (hH : @Measurable (CoupledSample d) ℝ
      (finiteHistorySigma (Regeneration.Renewal.regenDelta lam) (n - 1)) inferInstance H)
    (hbH : Regeneration.BoundedRealTest H)
    (g : Vec d → ℝ) (hg : Measurable g) (hbg : Regeneration.BoundedRealTest g)
    (Φ : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (l / lam) → ℝ)
    (hΦ : Measurable Φ) (hbΦ : Regeneration.BoundedRealTest Φ) :
    (∫ q in {q : FieldPair d × CoupledSample d | regenerationTime hd lam l k q.2 =
        (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)},
      F q.1 * H q.2 * g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) *
        Φ (regenerationRecord hd lam l k q)
        ∂ProbabilityTheory.cond (Regeneration.annealedCoupledLaw Q.measure K)
          (regenerationNoReturn hd (l / lam))) =
      (∫ q in {q : FieldPair d × CoupledSample d | regenerationTime hd lam l k q.2 =
        (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)},
        F q.1 * H q.2 * g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam))
          ∂ProbabilityTheory.cond (Regeneration.annealedCoupledLaw Q.measure K)
          (regenerationNoReturn hd (l / lam))) *
      ∫ q, Φ (regenerationRecord hd lam l 0 q)
        ∂ProbabilityTheory.cond (Regeneration.annealedCoupledLaw Q.measure K)
          (regenerationNoReturn hd (l / lam)) := by
  haveI hμprob : IsProbabilityMeasure (Regeneration.annealedCoupledLaw Q.measure K) :=
    Regeneration.annealedCoupledLaw_isProbabilityMeasure Q.measure K hK.1
  let μ := Regeneration.annealedCoupledLaw Q.measure K
  let D := regenerationNoReturn hd (l / lam)
  have hDm : MeasurableSet D :=
    (Regeneration.measurableSet_NoBacktracking (l / lam)
      (Regeneration.Renewal.forceCoord hd)).preimage measurable_snd.fst
  let slice : Set (FieldPair d × CoupledSample d) := {q | regenerationTime hd lam l k q.2 =
    (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)}
  have hs : MeasurableSet slice :=
    measurableSet_eq_fun
      ((Regeneration.measurable_regenerationTime (Regeneration.Renewal.regenDelta lam) lam
        (l / lam) (Regeneration.Renewal.forceCoord hd) k).comp measurable_snd)
      measurable_const
  let Φ1 : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (l / lam) → ℝ :=
    fun _ => 1
  have hcore := slice_factor_with_history_and_endpoint hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK
    hD hgeom hpast hindep hprebridge k n hk hn true F hFloc hbF Φ hΦ hbΦ H hH hbH g hg hbg
  have hcore1 := slice_factor_with_history_and_endpoint hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK
    hD hgeom hpast hindep hprebridge k n hk hn true F hFloc hbF Φ1 measurable_const
    ⟨1, fun _ => by norm_num⟩ H hH hbH g hg hbg
  have hpre := (hprebridge d hd Λ₀ r₀ Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK k n hk hn).2
  have hnr := ae_noReturn_iff_surv hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK hgeom hprebridge
    k n hk hn
  have hind : ∀ Φ' : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd)
      (l / lam) → ℝ,
      (∫ q in slice ∩ D, F q.1 * H q.2 *
        g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) *
        Φ' (regenerationRecord hd lam l k q) ∂μ) =
      ∫ q in slice, F q.1 * (H q.2 * Gk (Regeneration.Renewal.regenDelta lam) lam (l / lam)
        (Regeneration.Renewal.forceCoord hd) k n true q.2) *
          g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) *
        Φ' (regenerationRecord hd lam l k q) ∂μ := by
    intro Φ'
    rw [← setIntegral_indicator hDm]
    apply setIntegral_congr_ae hs
    filter_upwards [hpre, hnr] with q hq hq2 hmem
    have hΓ := (hq.1.mp hmem).1
    by_cases hqD : q ∈ D
    · have hsurv := (hq2 hmem).mp hqD
      have hmemG : q.2 ∈ GsetK (Regeneration.Renewal.regenDelta lam) lam (l / lam)
          (Regeneration.Renewal.forceCoord hd) k n true := ⟨hΓ, fun _ => hsurv⟩
      rw [Set.indicator_of_mem hqD]
      simp only [Gk, Set.indicator_of_mem hmemG, mul_one]
    · have hnotG : q.2 ∉ GsetK (Regeneration.Renewal.regenDelta lam) lam (l / lam)
          (Regeneration.Renewal.forceCoord hd) k n true :=
        fun h => hqD ((hq2 hmem).mpr (h.2 rfl))
      rw [Set.indicator_of_notMem hqD]
      simp only [Gk, Set.indicator_of_notMem hnotG, mul_zero, zero_mul]
  have hind1 : (∫ q in slice ∩ D, F q.1 * H q.2 *
    g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) ∂μ) =
      ∫ q in slice, F q.1 * (H q.2 * Gk (Regeneration.Renewal.regenDelta lam) lam (l / lam)
        (Regeneration.Renewal.forceCoord hd) k n true q.2) *
          g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) *
        Φ1 (regenerationRecord hd lam l k q) ∂μ := by
    rw [← hind Φ1]
    simp [Φ1]
  have hc1 : (∫ q in D, Φ1 (regenerationRecord hd lam l 0 q) ∂μ) = (μ D).toReal := by
    simp [Φ1, measureReal_def]
  have hμD : 0 < (μ D).toReal := ENNReal.toReal_pos hD (measure_ne_top _ _)
  rw [← hind] at hcore
  rw [← hind1, hc1] at hcore1
  change (∫ q in slice, F q.1 * H q.2 *
    g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) *
      Φ (regenerationRecord hd lam l k q) ∂ProbabilityTheory.cond μ D) =
    (∫ q in slice, F q.1 * H q.2 *
      g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) ∂ProbabilityTheory.cond μ D) *
      ∫ q, Φ (regenerationRecord hd lam l 0 q) ∂ProbabilityTheory.cond μ D
  rw [setIntegral_cond_eq μ D slice hs, setIntegral_cond_eq μ D slice hs, integral_cond_eq,
    hcore, hcore1]
  have := hμD.ne'
  field_simp
  try ring

end EinsteinFull

#print axioms EinsteinFull.product_identity_history_annealed
#print axioms EinsteinFull.product_identity_history_noReturn
