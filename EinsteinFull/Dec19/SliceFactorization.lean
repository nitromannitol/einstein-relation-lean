import EinsteinFull.Blueprint.G1.Proofs.S3KFactorSlice

/-!
# The factorization at a regeneration slice with a history factor and the endpoint

The product identity at the `k`-th regeneration time on the slice `τ_k = n Δ`, where the test
carries in addition a bounded function `H` of the finite history up to time `(n - 1) Δ` and a
bounded function `g` of the position at time `n Δ`.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull

open EinsteinRelation EinsteinFull.Blueprint
open EinsteinRelation.Regeneration (CoupledSample sampleTimeShift pathTimeShift
  forcedBitTrialEvent NoBacktracking finiteHistorySigma firstRegenerationTime couplingRegion)

open scoped Classical in
/-- The quenched past factor of the slice, with a history factor `H`. -/
noncomputable def quenchedHistoryFactor {d : ℕ} (K : Regeneration.CoupledQuenchedLaws d)
    (Δ : ℝ≥0) (lam R : ℝ) (i : Fin d) (k n : ℕ) (b : Bool) (H : CoupledSample d → ℝ)
    (y : Vec d) (ω : FieldPair d) : ℝ :=
  ∫ z, H z * Gk Δ lam R i k n b z *
    (if y ∈ Regeneration.endpointBall i R (z.1 (((n - 1 : ℕ) : ℝ≥0) * Δ)) then (1 : ℝ) else 0)
    ∂K (0, ω)

open scoped Classical in
/-- Disintegration of the `k`-th regeneration slice, with a function of the position at the
slice time. -/
theorem slice_disintegration_with_endpoint {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1) (l δ : ℝ) (hl : 0 < l)
    (hsep : r₀ < 2 * l) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (P : QuenchedPathLaws d)
    (K : Regeneration.CoupledQuenchedLaws d)
    (hK : IsRegenerationCoupling hd Q lam l δ h₀.le h₁ P K)
    (hprebridge : node_rt_u3A_prebridge_u2D_kStmt) (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (G : CoupledSample d → ℝ)
    (hG : @Measurable (CoupledSample d) ℝ
      (finiteHistorySigma (Regeneration.Renewal.regenDelta lam) (n - 1)) inferInstance G)
    (hbG : Regeneration.BoundedRealTest G)
    (hGΓ : ∀ z, G z ≠ 0 → z ∈ tupleUnionS (Regeneration.Renewal.regenDelta lam) lam (l / lam)
      (Regeneration.Renewal.forceCoord hd) k n)
    (F : FieldPair d → ℝ) (hF : Measurable F) (hbF : Regeneration.BoundedRealTest F)
    (g : Vec d → ℝ) (hg : Measurable g) (hbg : Regeneration.BoundedRealTest g)
    (Φ : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (l / lam) → ℝ)
    (hΦ : Measurable Φ) (hbΦ : Regeneration.BoundedRealTest Φ) :
    (∫ q in {q : FieldPair d × CoupledSample d | regenerationTime hd lam l k q.2 =
        (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)},
      F q.1 * G q.2 * g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) *
        Φ (regenerationRecord hd lam l k q)
        ∂Regeneration.annealedCoupledLaw Q.measure K) =
      δ / (volume (Regeneration.endpointBall (Regeneration.Renewal.forceCoord hd) (l / lam)
        (0 : Vec d))).toReal *
        ∫ y, ∫ ω, g y * (F ω * (∫ z, G z * (if y ∈ Regeneration.endpointBall
          (Regeneration.Renewal.forceCoord hd) (l / lam)
          (z.1 (((n - 1 : ℕ) : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) then (1 : ℝ) else 0)
          ∂K (0, ω)) *
          (∫ z, Regeneration.killedFutureTest (l / lam) (Regeneration.Renewal.forceCoord hd) Φ
            ((y, ω), z) ∂K (y, ω))) ∂Q.measure := by
  classical
  have hΔ : 0 < Regeneration.Renewal.regenDelta lam :=
    Real.toNNReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos h₀))
  have hR : 0 < l / lam := div_pos hl h₀
  obtain ⟨C, _, B, hB, hbB, _hBo, hBp⟩ :=
    Regeneration.exists_globally_bounded_measurable_killed_future_version Q.measure K hK.1
      (l / lam) (Regeneration.Renewal.forceCoord hd) Φ hΦ hbΦ
  have hbF' : Regeneration.BoundedRealTest (fun p : Vec d × FieldPair d => F p.2) := by
    obtain ⟨D, hD⟩ := hbF
    exact ⟨D, fun p => hD _⟩
  have hbg' : Regeneration.BoundedRealTest (fun p : Vec d × FieldPair d => g p.1) := by
    obtain ⟨D, hD⟩ := hbg
    exact ⟨D, fun p => hD _⟩
  let W : Vec d × FieldPair d → ℝ := fun p => g p.1 * F p.2 * B p
  have hW : Measurable W := ((hg.comp measurable_fst).mul (hF.comp measurable_snd)).mul hB
  have hbW : Regeneration.BoundedRealTest W := bt_mul (bt_mul hbg' hbF') ⟨C, hbB⟩
  let Ψ : (Vec d × FieldPair d) × CoupledSample d → ℝ := fun p =>
    g p.1.1 * F p.1.2 *
      Regeneration.killedFutureTest (l / lam) (Regeneration.Renewal.forceCoord hd) Φ p
  have hΨ : Measurable Ψ :=
    ((hg.comp measurable_fst.fst).mul (hF.comp measurable_fst.snd)).mul
      (Regeneration.measurable_killedFutureTest _ _ Φ hΦ)
  have hbΨ : Regeneration.BoundedRealTest Ψ := by
    refine bt_mul (bt_mul ?_ ?_)
      (Regeneration.boundedRealTest_killedFutureTest _ _ Φ hbΦ)
    · obtain ⟨D, hD⟩ := hbg
      exact ⟨D, fun p => hD _⟩
    · obtain ⟨D, hD⟩ := hbF
      exact ⟨D, fun p => hD _⟩
  have hWp : ∀ᵐ p ∂(volume : Measure (Vec d)).prod Q.measure,
      W p = ∫ z, Ψ (p, z) ∂K p := by
    filter_upwards [hBp] with p hp
    dsimp only [W, Ψ]
    rw [integral_const_mul, hp]
    rfl
  have hGg : Measurable G :=
    hG.mono (Probability.finiteHistorySigma_le (d := d) (Regeneration.Renewal.regenDelta lam)
      (n - 1)) le_rfl
  have he := Regeneration.integral_annealed_future_eq_uniformEndpointAverage hd Q lam h₀.le h₁
    P K hK.1 hK.2.1 hK.2.2.1 (Regeneration.Renewal.regenDelta lam) hΔ δ (l / lam)
    (Regeneration.Renewal.forceCoord hd) hK.2.2.2.2.1 hK.2.2.2.2.2.2.1 (n - 1) G hG hbG
    Ψ hΨ hbΨ W hW hbW hWp
  have hfu := Regeneration.integral_annealed_endpointAverage_fubini Q.measure K hK.1
    (Regeneration.Renewal.regenDelta lam) (n - 1) (Regeneration.Renewal.forceCoord hd) (l / lam)
    hR G hGg hbG W hW hbW
  rw [integral_const_mul, hfu] at he
  have hn' : n - 1 + 1 = n := by omega
  rw [hn'] at he
  have hs : MeasurableSet {q : FieldPair d × CoupledSample d | regenerationTime hd lam l k q.2 =
      (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)} :=
    measurableSet_eq_fun
      ((Regeneration.measurable_regenerationTime (Regeneration.Renewal.regenDelta lam) lam
        (l / lam) (Regeneration.Renewal.forceCoord hd) k).comp measurable_snd)
      measurable_const
  rw [← integral_indicator hs]
  have hpre := (hprebridge d hd Λ₀ r₀ Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK k n hk hn).2
  have hint : (∫ q, ({q : FieldPair d × CoupledSample d | regenerationTime hd lam l k q.2 =
        (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)}.indicator
        (fun q => F q.1 * G q.2 *
          g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) *
          Φ (regenerationRecord hd lam l k q))) q
        ∂Regeneration.annealedCoupledLaw Q.measure K) =
      ∫ q, G q.2 * (if q.2.2 (n - 1) = true then (1 : ℝ) else 0) *
        Ψ ((q.2.1 (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)), q.1),
          sampleTimeShift (Regeneration.Renewal.regenDelta lam) q.2
            ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam))
        ∂Regeneration.annealedCoupledLaw Q.measure K := by
    apply integral_congr_ae
    filter_upwards [hpre] with q hq
    have hrec : regenerationTime hd lam l k q.2 =
        (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞) →
        regenerationRecord hd lam l k q = Regeneration.futureRecord
          (Regeneration.Renewal.regenDelta lam) (l / lam) q.1 q.2
          (Regeneration.Renewal.forceCoord hd)
          ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam) := by
      intro hτ
      have hτ' : Regeneration.regenerationTime (Regeneration.Renewal.regenDelta lam) lam
          (l / lam) q.2 (Regeneration.Renewal.forceCoord hd) k =
          (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞) := hτ
      unfold regenerationRecord Regeneration.Renewal.cycleRecord
      rw [hτ', ENNReal.toNNReal_coe]
    by_cases ht : regenerationTime hd lam l k q.2 =
        (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)
    · obtain ⟨_, hcoin, hNB⟩ := hq.1.mp ht
      rw [Set.indicator_of_mem (show q ∈ {q : FieldPair d × CoupledSample d |
        regenerationTime hd lam l k q.2 =
          (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)} from ht),
        hrec ht]
      dsimp only [Ψ]
      rw [Regeneration.killedFutureTest_sampleTimeShift, ite_eq_left hNB]
      simp only [hcoin, ↓reduceIte, mul_one]
      ring
    · rw [Set.indicator_of_notMem (show q ∉ {q : FieldPair d × CoupledSample d |
        regenerationTime hd lam l k q.2 =
          (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)} from ht)]
      by_cases hG0 : G q.2 = 0
      · simp [hG0]
      · have hΓq := hGΓ _ hG0
        by_cases hcoin : q.2.2 (n - 1) = true
        · have hNB : ¬ NoBacktracking (l / lam) (pathTimeShift q.2.1
              ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam))
              (Regeneration.Renewal.forceCoord hd) :=
            fun h => ht (hq.1.mpr ⟨hΓq, hcoin, h⟩)
          dsimp only [Ψ]
          rw [Regeneration.killedFutureTest_sampleTimeShift, ite_eq_right hNB]
          simp
        · simp [hcoin]
  rw [hint, he, div_eq_mul_inv δ, mul_assoc δ]
  congr 1
  congr 1
  apply integral_congr_ae
  have hp := Measure.ae_ae_of_ae_prod hBp
  filter_upwards [hp] with y hy
  apply integral_congr_ae
  filter_upwards [hy] with ω hω
  change (∫ z, G z * (if y ∈ Regeneration.endpointBall (Regeneration.Renewal.forceCoord hd)
      (l / lam) (z.1 (((n - 1 : ℕ) : ℝ≥0) * Regeneration.Renewal.regenDelta lam))
      then (1 : ℝ) else 0) ∂K (0, ω)) * (g y * F ω * B (y, ω)) =
    g y * (F ω * (∫ z, G z * (if y ∈ Regeneration.endpointBall
      (Regeneration.Renewal.forceCoord hd) (l / lam)
      (z.1 (((n - 1 : ℕ) : ℝ≥0) * Regeneration.Renewal.regenDelta lam))
      then (1 : ℝ) else 0) ∂K (0, ω)) *
      ∫ z, Regeneration.killedFutureTest (l / lam) (Regeneration.Renewal.forceCoord hd) Φ
        ((y, ω), z) ∂K (y, ω))
  change B (y, ω) = ∫ z, Regeneration.killedFutureTest (l / lam)
    (Regeneration.Renewal.forceCoord hd) Φ ((y, ω), z) ∂K (y, ω) at hω
  rw [hω]
  ring

/-- The past factor vanishes for endpoints below the slab. -/
theorem quenchedHistoryFactor_support {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1) (l δ : ℝ) (hl : 0 < l)
    (hsep : r₀ < 2 * l) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (P : QuenchedPathLaws d)
    (K : Regeneration.CoupledQuenchedLaws d)
    (hK : IsRegenerationCoupling hd Q lam l δ h₀.le h₁ P K)
    (hgeom : node_rt_u3A_global_u2D_geometryStmt) (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (b : Bool) (H : CoupledSample d → ℝ) (y : Vec d)
    (hy : y (Regeneration.Renewal.forceCoord hd) < 10 * (k : ℝ) * (l / lam)) :
    ∀ᵐ ω ∂Q.measure, quenchedHistoryFactor K (Regeneration.Renewal.regenDelta lam) lam (l / lam)
      (Regeneration.Renewal.forceCoord hd) k n b H y ω = 0 := by
  classical
  filter_upwards [geometry_quenched hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK hgeom] with ω hω
  unfold quenchedHistoryFactor
  apply integral_eq_zero_of_ae
  filter_upwards [hω] with z hz
  by_cases hG : Gk (Regeneration.Renewal.regenDelta lam) lam (l / lam)
      (Regeneration.Renewal.forceCoord hd) k n b z = 0
  · simp [hG]
  · have hΓ := Gk_ne_zero_mem _ _ _ _ _ _ _ z hG
    by_cases hb : y ∈ Regeneration.endpointBall (Regeneration.Renewal.forceCoord hd) (l / lam)
        (z.1 (((n - 1 : ℕ) : ℝ≥0) * Regeneration.Renewal.regenDelta lam))
    · exact absurd ((hz k n hk hn hΓ y hb).1) (not_le.mpr hy)
    · simp only [ite_eq_right hb, mul_zero, Pi.zero_apply]

/-- The past factor is measurable for the field in a half-space below the endpoint. -/
theorem quenchedHistoryFactor_local {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1) (l δ : ℝ) (hl : 0 < l)
    (hsep : r₀ < 2 * l) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (P : QuenchedPathLaws d)
    (K : Regeneration.CoupledQuenchedLaws d)
    (hK : IsRegenerationCoupling hd Q lam l δ h₀.le h₁ P K)
    (hgeom : node_rt_u3A_global_u2D_geometryStmt)
    (hpast : node_app_u3A_factorization_u23_past_u2D_kernelStmt) (k n : ℕ) (hk : 1 ≤ k)
    (hn : 2 * k ≤ n) (b : Bool) (H : CoupledSample d → ℝ)
    (hH : @Measurable (CoupledSample d) ℝ
      (finiteHistorySigma (Regeneration.Renewal.regenDelta lam) (n - 1)) inferInstance H)
    (hbH : Regeneration.BoundedRealTest H) (y : Vec d) :
    ∃ A' : FieldPair d → ℝ,
      Measurable[localSigma {x : Vec d | x (Regeneration.Renewal.forceCoord hd) ≤
        y (Regeneration.Renewal.forceCoord hd) - 4 * (l / lam)}] A' ∧
      (fun ω => quenchedHistoryFactor K (Regeneration.Renewal.regenDelta lam) lam (l / lam)
        (Regeneration.Renewal.forceCoord hd) k n b H y ω) =ᵐ[Q.measure] A' := by
  classical
  have hΔ : 0 < Regeneration.Renewal.regenDelta lam :=
    Real.toNNReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos h₀))
  have hR : 0 < l / lam := div_pos hl h₀
  let Δ := Regeneration.Renewal.regenDelta lam
  let R := l / lam
  let i := Regeneration.Renewal.forceCoord hd
  let v : ℝ := y i - 7 * R
  let ballS : Set (CoupledSample d) :=
    {z | y ∈ Regeneration.endpointBall i R (z.1 (((n - 1 : ℕ) : ℝ≥0) * Δ))}
  let belowS : Set (CoupledSample d) :=
    {z | ∀ u : ℝ≥0, u ≤ ((n - 1 : ℕ) : ℝ≥0) * Δ → z.1 u i ≤ v}
  let Sy : Set (CoupledSample d) := (GsetK Δ lam R i k n b ∩ ballS) ∩ belowS
  have hSy : @MeasurableSet (CoupledSample d) (finiteHistorySigma Δ (n - 1)) Sy := by
    refine @MeasurableSet.inter _ (finiteHistorySigma Δ (n - 1)) _ _ ?_ ?_
    · exact @MeasurableSet.inter _ (finiteHistorySigma Δ (n - 1)) _ _
        (measurableSet_GsetK Δ hΔ lam R hR i k n b)
        (Regeneration.measurableSet_endpointBall_past Δ R i (n - 1) y)
    · exact measurableSet_forall_mem_finiteHistory (d := d) Δ (n - 1) {x : Vec d | x i ≤ v}
        (Or.inr (isClosed_le (continuous_apply i) continuous_const))
  let J : CoupledSample d → ℝ := fun z => H z * Sy.indicator (fun _ => (1 : ℝ)) z
  have hJ : @Measurable (CoupledSample d) ℝ (finiteHistorySigma Δ (n - 1)) inferInstance J :=
    Measurable.mul hH (Measurable.indicator measurable_const hSy)
  have hbJ : Regeneration.BoundedRealTest J := bt_mul hbH ⟨1, fun z => by
    by_cases hz : z ∈ Sy <;> simp [hz]⟩
  have hsupp : ∀ z : CoupledSample d,
      (¬ ∀ t : ℝ≥0, t ≤ ((n - 1 : ℕ) : ℝ≥0) * Δ → z.1 t i ≤ v) → J z = 0 := by
    intro z hz
    have : z ∉ Sy := fun h => hz h.2
    simp [J, this]
  obtain ⟨A, hA, hAe⟩ := hpast d hd Λ₀ r₀ Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK
    (n - 1) v J hJ hbJ hsupp
  have hv : {x : Vec d | x i ≤ v + 3 * R} = {x : Vec d | x i ≤ y i - 4 * R} := by
    ext x
    simp only [Set.mem_ofPred_eq, v]
    constructor <;> intro h <;> linarith
  rw [hv] at hA
  refine ⟨A, hA, ?_⟩
  refine Filter.EventuallyEq.trans ?_ hAe
  filter_upwards [geometry_quenched hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK hgeom]
    with ω hω
  unfold quenchedHistoryFactor
  apply integral_congr_ae
  filter_upwards [hω] with z hz
  change H z * Gk Δ lam R i k n b z *
    (if y ∈ Regeneration.endpointBall i R (z.1 (((n - 1 : ℕ) : ℝ≥0) * Δ)) then (1 : ℝ) else 0) =
    H z * Sy.indicator (fun _ => (1 : ℝ)) z
  rw [mul_assoc]
  congr 1
  by_cases hzG : z ∈ GsetK Δ lam R i k n b
  · have e1 : Gk Δ lam R i k n b z = 1 := by simp only [Gk, Set.indicator_of_mem hzG]
    by_cases hb : y ∈ Regeneration.endpointBall i R (z.1 (((n - 1 : ℕ) : ℝ≥0) * Δ))
    · have hbelow : z ∈ belowS := fun u hu => (hz k n hk hn hzG.1 y hb).2 u hu
      have hzSy : z ∈ Sy := ⟨⟨hzG, hb⟩, hbelow⟩
      rw [e1, ite_eq_left hb, mul_one, Set.indicator_of_mem hzSy]
    · have hzSy : z ∉ Sy := fun h => hb h.1.2
      rw [e1, ite_eq_right hb, mul_zero, Set.indicator_of_notMem hzSy]
  · have hzSy : z ∉ Sy := fun h => hzG h.1.1
    have e1 : Gk Δ lam R i k n b z = 0 := by simp only [Gk, Set.indicator_of_notMem hzG]
    rw [e1, zero_mul, Set.indicator_of_notMem hzSy]

/-- The independence of the past and future factors, for almost every endpoint. -/
theorem history_factor_ae_endpoint {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1) (l δ : ℝ) (hl : 0 < l)
    (hsep : r₀ < 2 * l) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (P : QuenchedPathLaws d)
    (K : Regeneration.CoupledQuenchedLaws d)
    (hK : IsRegenerationCoupling hd Q lam l δ h₀.le h₁ P K)
    (hD : Regeneration.annealedCoupledLaw Q.measure K (regenerationNoReturn hd (l / lam)) ≠ 0)
    (hgeom : node_rt_u3A_global_u2D_geometryStmt)
    (hpast : node_app_u3A_factorization_u23_past_u2D_kernelStmt)
    (hindep : node_app_u3A_factorization_u23_independenceStmtV2)
    (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) (b : Bool)
    (F : FieldPair d → ℝ)
    (hFloc : Measurable[localSigma {x : Vec d | x (Regeneration.Renewal.forceCoord hd) ≤
      (10 * (k : ℝ) - 4) * (l / lam)}] F)
    (H : CoupledSample d → ℝ)
    (hH : @Measurable (CoupledSample d) ℝ
      (finiteHistorySigma (Regeneration.Renewal.regenDelta lam) (n - 1)) inferInstance H)
    (hbH : Regeneration.BoundedRealTest H)
    (Φ : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (l / lam) → ℝ)
    (hΦ : Measurable Φ) (hbΦ : Regeneration.BoundedRealTest Φ) :
    ∀ᵐ y ∂(volume : Measure (Vec d)),
      (∫ ω, F ω * quenchedHistoryFactor K (Regeneration.Renewal.regenDelta lam) lam (l / lam)
          (Regeneration.Renewal.forceCoord hd) k n b H y ω *
        (∫ z, Regeneration.killedFutureTest (l / lam) (Regeneration.Renewal.forceCoord hd) Φ
          ((y, ω), z) ∂K (y, ω)) ∂Q.measure) =
        (∫ ω, F ω * quenchedHistoryFactor K (Regeneration.Renewal.regenDelta lam) lam (l / lam)
          (Regeneration.Renewal.forceCoord hd) k n b H y ω ∂Q.measure) *
        ∫ q in regenerationNoReturn hd (l / lam),
          Φ (regenerationRecord hd lam l 0 q) ∂Regeneration.annealedCoupledLaw Q.measure K := by
  have hR : 0 < l / lam := div_pos hl h₀
  have hlR : l ≤ l / lam := by
    rw [le_div_iff₀ h₀]
    nlinarith
  have hgap : r₀ < 2 * (l / lam) := by linarith
  have hind := (hindep d hd Λ₀ r₀ Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK hD Φ hΦ hbΦ).1
    (fun _ => (1 : ℝ)) measurable_const ⟨1, fun _ => by norm_num⟩ 2 le_rfl
    (fun _ => (1 : ℝ)) measurable_const ⟨1, fun _ => by norm_num⟩
  obtain ⟨-, -, hb', hc, -⟩ := hind
  filter_upwards [hb', hc] with y hby hcy
  have hcy' : (∫ ω, (∫ z, Regeneration.killedFutureTest (l / lam)
      (Regeneration.Renewal.forceCoord hd) Φ ((y, ω), z) ∂K (y, ω)) ∂Q.measure) =
      ∫ q in regenerationNoReturn hd (l / lam),
        Φ (regenerationRecord hd lam l 0 q) ∂Regeneration.annealedCoupledLaw Q.measure K := hcy
  by_cases hy : y (Regeneration.Renewal.forceCoord hd) < 10 * (k : ℝ) * (l / lam)
  · have hA0 := quenchedHistoryFactor_support hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK hgeom
      k n hk hn b H y hy
    have e1 : (fun ω => F ω * quenchedHistoryFactor K (Regeneration.Renewal.regenDelta lam) lam
        (l / lam) (Regeneration.Renewal.forceCoord hd) k n b H y ω *
        (∫ z, Regeneration.killedFutureTest (l / lam) (Regeneration.Renewal.forceCoord hd) Φ
          ((y, ω), z) ∂K (y, ω))) =ᵐ[Q.measure] 0 := by
      filter_upwards [hA0] with ω hω
      simp [hω]
    have e2 : (fun ω => F ω * quenchedHistoryFactor K (Regeneration.Renewal.regenDelta lam) lam
        (l / lam) (Regeneration.Renewal.forceCoord hd) k n b H y ω) =ᵐ[Q.measure] 0 := by
      filter_upwards [hA0] with ω hω
      simp [hω]
    rw [integral_congr_ae e1, integral_congr_ae e2]
    simp
  · have hy' : 10 * (k : ℝ) * (l / lam) ≤ y (Regeneration.Renewal.forceCoord hd) :=
      not_lt.mp hy
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h10 : 10 * (l / lam) ≤ y (Regeneration.Renewal.forceCoord hd) := by
      nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hk1)]
    obtain ⟨⟨_A', B', _hA', hB', _hAe, hBe⟩, -⟩ := hby h10
    obtain ⟨A'', hA'', hAe⟩ := quenchedHistoryFactor_local hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁
      P K hK hgeom hpast k n hk hn b H hH hbH y
    have hF' : Measurable[localSigma {x : Vec d | x (Regeneration.Renewal.forceCoord hd) ≤
        y (Regeneration.Renewal.forceCoord hd) - 4 * (l / lam)}] F :=
      hFloc.mono (Probability.localSigma_mono (fun x hx => by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        nlinarith)) le_rfl
    have hprod := Regeneration.integral_mul_eq_of_corrected_halfSpace_versions Q
      (Regeneration.Renewal.forceCoord hd) (y (Regeneration.Renewal.forceCoord hd)) (l / lam)
      hgap
      (fun ω => F ω * quenchedHistoryFactor K (Regeneration.Renewal.regenDelta lam) lam
        (l / lam) (Regeneration.Renewal.forceCoord hd) k n b H y ω)
      (fun ω => ∫ z, Regeneration.killedFutureTest (l / lam)
        (Regeneration.Renewal.forceCoord hd) Φ ((y, ω), z) ∂K (y, ω))
      (fun ω => F ω * A'' ω) B' (hF'.fun_mul hA'')
      hB'
      (by filter_upwards [hAe] with ω hω; simp [hω])
      hBe
    rw [hprod, hcy']

open scoped Classical in
/-- The product identity at the `k`-th slice, with a history factor `H` and a function `g` of
the position at the slice time. -/
theorem slice_factor_with_history_and_endpoint {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1) (l δ : ℝ) (hl : 0 < l)
    (hsep : r₀ < 2 * l) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (P : QuenchedPathLaws d)
    (K : Regeneration.CoupledQuenchedLaws d)
    (hK : IsRegenerationCoupling hd Q lam l δ h₀.le h₁ P K)
    (hD : Regeneration.annealedCoupledLaw Q.measure K (regenerationNoReturn hd (l / lam)) ≠ 0)
    (hgeom : node_rt_u3A_global_u2D_geometryStmt)
    (hpast : node_app_u3A_factorization_u23_past_u2D_kernelStmt)
    (hindep : node_app_u3A_factorization_u23_independenceStmtV2)
    (hprebridge : node_rt_u3A_prebridge_u2D_kStmt)
    (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) (b : Bool)
    (F : FieldPair d → ℝ)
    (hFloc : Measurable[localSigma {x : Vec d | x (Regeneration.Renewal.forceCoord hd) ≤
      (10 * (k : ℝ) - 4) * (l / lam)}] F)
    (hbF : Regeneration.BoundedRealTest F)
    (Φ : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (l / lam) → ℝ)
    (hΦ : Measurable Φ) (hbΦ : Regeneration.BoundedRealTest Φ)
    (H : CoupledSample d → ℝ)
    (hH : @Measurable (CoupledSample d) ℝ
      (finiteHistorySigma (Regeneration.Renewal.regenDelta lam) (n - 1)) inferInstance H)
    (hbH : Regeneration.BoundedRealTest H)
    (g : Vec d → ℝ) (hg : Measurable g) (hbg : Regeneration.BoundedRealTest g) :
    (∫ q in {q : FieldPair d × CoupledSample d | regenerationTime hd lam l k q.2 =
        (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)},
      F q.1 * (H q.2 * Gk (Regeneration.Renewal.regenDelta lam) lam (l / lam)
        (Regeneration.Renewal.forceCoord hd) k n b q.2) *
        g (q.2.1 ((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam)) *
        Φ (regenerationRecord hd lam l k q) ∂Regeneration.annealedCoupledLaw Q.measure K) =
      (∫ q in regenerationNoReturn hd (l / lam),
        Φ (regenerationRecord hd lam l 0 q) ∂Regeneration.annealedCoupledLaw Q.measure K) *
      (δ / (volume (Regeneration.endpointBall (Regeneration.Renewal.forceCoord hd) (l / lam)
        (0 : Vec d))).toReal *
        ∫ y, g y * ∫ ω, F ω * (∫ z, H z * Gk (Regeneration.Renewal.regenDelta lam) lam (l / lam)
          (Regeneration.Renewal.forceCoord hd) k n b z *
          (if y ∈ Regeneration.endpointBall (Regeneration.Renewal.forceCoord hd) (l / lam)
            (z.1 (((n - 1 : ℕ) : ℝ≥0) * Regeneration.Renewal.regenDelta lam))
            then (1 : ℝ) else 0) ∂K (0, ω)) ∂Q.measure) := by
  have hΔ : 0 < Regeneration.Renewal.regenDelta lam :=
    Real.toNNReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos h₀))
  have hR : 0 < l / lam := div_pos hl h₀
  have hFg : Measurable F := hFloc.mono (Probability.localSigma_le_borel _) le_rfl
  rw [slice_disintegration_with_endpoint hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK hprebridge
    k n hk hn
    (fun z => H z * Gk (Regeneration.Renewal.regenDelta lam) lam (l / lam)
      (Regeneration.Renewal.forceCoord hd) k n b z)
    (hH.mul (measurable_Gk _ hΔ lam _ hR _ k n b))
    (bt_mul hbH (boundedRealTest_Gk _ lam _ _ k n b))
    (fun z hz => Gk_ne_zero_mem _ _ _ _ _ _ _ z (right_ne_zero_of_mul hz))
    F hFg hbF g hg hbg Φ hΦ hbΦ]
  have hy := history_factor_ae_endpoint hd Q lam h₀ h₁ l δ hl hsep hδ₀ hδ₁ P K hK hD hgeom
    hpast hindep k n hk hn b F hFloc H hH hbH Φ hΦ hbΦ
  unfold quenchedHistoryFactor at hy
  rw [mul_left_comm (∫ q in regenerationNoReturn hd (l / lam),
    Φ (regenerationRecord hd lam l 0 q) ∂Regeneration.annealedCoupledLaw Q.measure K),
    ← integral_const_mul (∫ q in regenerationNoReturn hd (l / lam),
      Φ (regenerationRecord hd lam l 0 q) ∂Regeneration.annealedCoupledLaw Q.measure K)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hy] with y hy
  rw [integral_const_mul, hy]
  ring

end EinsteinFull

#print axioms EinsteinFull.slice_factor_with_history_and_endpoint
