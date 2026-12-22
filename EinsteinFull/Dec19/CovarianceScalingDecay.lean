import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.HalfTimeFormula
import EinsteinFull.Closures.RootClosuresS3
import EinsteinFull.Blueprint.G3.Proofs.W1SplitTailClosure
import EinsteinFull.Calculus.C7UnitInitializationSupport

/-!
# Decay of the Gaussian averages of the truncated commutator fields

The joint observation is approximated by the finite time commutator. The difference is the time
integral of the fluxes of the evolved drift after time `τ`, so that the decay of the smoothed
fluxes makes its Gaussian averages small in `τ`. The value at time zero is a local field, whose
Gaussian averages decay by finite range of dependence.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace EinsteinFull

open EinsteinRelation EinsteinFull.Dec19

/-! ## General facts -/

/-- `(1 + r)^(-1-δ)` integrates over `[a, ∞)` to `(1 + a)^(-δ) / δ`. -/
theorem integrableOn_and_integral_one_add_rpow {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    IntegrableOn (fun r : ℝ => (1 + r) ^ (-1 - δ)) (Ici a) ∧
      ∫ r in Ici a, (1 + r) ^ (-1 - δ) = (1 + a) ^ (-δ) / δ := by
  have hderiv : ∀ r ∈ Ici a,
      HasDerivAt (fun r : ℝ => -(1 + r) ^ (-δ) / δ) ((1 + r) ^ (-1 - δ)) r := by
    intro r hr
    have h1 : 0 < 1 + r := by linarith [mem_Ici.1 hr]
    have h := (((hasDerivAt_id r).const_add 1).rpow_const (p := -δ) (Or.inl h1.ne')).neg.div_const δ
    refine h.congr_deriv ?_
    have he : -δ - 1 = -1 - δ := by ring
    simp only [id_eq, one_mul, he]
    field_simp
  have hpos : ∀ r ∈ Ioi a, 0 ≤ (1 + r) ^ (-1 - δ) := fun r hr =>
    Real.rpow_nonneg (by linarith [mem_Ioi.1 hr]) _
  have hlim : Tendsto (fun r : ℝ => -(1 + r) ^ (-δ) / δ) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hδ).comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).neg.div_const δ
    rw [neg_zero, zero_div] at h
    exact h
  constructor
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim
  · rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
    ring

/-- The Gaussian average at a fixed variance is a bounded operator. -/
theorem exists_gaussianSemigroup_clm {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (s : ℝ≥0) :
    ∃ T : Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      (∀ F, gaussianSemigroup hd Q s F = T F) ∧ ∀ F, ‖T F‖ ≤ ‖F‖ := by
  by_cases hs : 0 < (s : ℝ)
  · refine ⟨homogeneousAverageCLM Q ⟨0, by omega⟩ (s : ℝ) hs 0, fun F => ?_, fun F => ?_⟩
    · rw [gaussianSemigroup, dif_pos hs]
      rfl
    · exact Blueprint.SplitTail.norm_gaussianAverage_le hd Q (s : ℝ) hs F
  · refine ⟨ContinuousLinearMap.id ℂ _, fun F => ?_, fun F => le_rfl⟩
    rw [gaussianSemigroup, dif_neg hs]
    rfl

/-- A forced semigroup and its transpose exist for every smooth law and every force. -/
theorem exists_isEvolutionPair {d : ℕ} (hd : 2 ≤ d) {D : StructuralData d}
    {Q : EnvironmentLaw d D.ellipticity D.dependenceRange} (hQ : HasSmoothBounds D Q) :
    ∃ P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsEvolutionPair hd Q P Pdag := by
  have h : ∀ ζ : ℂ, ∃ P : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsComplexEnvironmentSemigroup Q (firstDir hd) ζ P := fun ζ =>
    ⟨_, (((Blueprint.cls3_cl_node_stationary_u2D_analytic_u2D_semigroup d hd D).1 Q hQ).1 ζ).1⟩
  choose P hP using h
  choose Pdag hPdag using fun ζ => exists_complexTransposeSemigroup Q (P ζ)
  exact ⟨P, Pdag, ⟨hP, hPdag⟩⟩

/-! ## Local fields -/

/-- The value of an entry of the coefficient matrix at the origin is measurable near the origin. -/
theorem measurable_localSigma_coefficient {d : ℕ} {U : Set (Vec d)} (h0 : (0 : Vec d) ∈ U)
    (j k : Fin d) : Measurable[localSigma U] (fun ω : FieldPair d => ω.1 0 j k) := by
  have hle : MeasurableSpace.comap (fun ω : FieldPair d => (ω.1 0, ω.2 0)) inferInstance ≤
      localSigma U :=
    le_iSup (fun x : U => MeasurableSpace.comap
      (fun ω : FieldPair d => (ω.1 (x : Vec d), ω.2 (x : Vec d))) inferInstance) ⟨0, h0⟩
  have hentry : Measurable (fun M : Mat d => M j k) :=
    ((continuous_apply k).comp (continuous_apply j)).borel_measurable
  exact ((hentry.comp measurable_fst).comp
    (comap_measurable (fun ω : FieldPair d => (ω.1 0, ω.2 0)))).mono hle le_rfl

/-- The value of the clock density at the origin is measurable near the origin. -/
theorem measurable_localSigma_clock {d : ℕ} {U : Set (Vec d)} (h0 : (0 : Vec d) ∈ U) :
    Measurable[localSigma U] (fun ω : FieldPair d => ω.2 0) := by
  have hle : MeasurableSpace.comap (fun ω : FieldPair d => (ω.1 0, ω.2 0)) inferInstance ≤
      localSigma U :=
    le_iSup (fun x : U => MeasurableSpace.comap
      (fun ω : FieldPair d => (ω.1 (x : Vec d), ω.2 (x : Vec d))) inferInstance) ⟨0, h0⟩
  exact (measurable_snd.comp
    (comap_measurable (fun ω : FieldPair d => (ω.1 0, ω.2 0)))).mono hle le_rfl

/-- The clock density at the origin is bounded. -/
theorem ae_abs_clock_le {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀) :
    ∀ᵐ ω ∂reducedLaw Q, |ω.2 0| ≤ Real.exp (2 * Λ₀) := by
  apply (ae_map_iff Probability.measurable_reduce.aemeasurable
    (measurableSet_le (((continuous_eval_const (0 : Vec d)).comp
      continuous_snd).abs.measurable) measurable_const)).mpr
  filter_upwards [Q.regular] with ω hω
  change |clockDensity ω 0| ≤ _
  rw [abs_of_pos (clockDensity_pos _ _)]
  exact (clockDensity_bounds ω 0 Λ₀ (hω.2.1 0)).2

/-- A centered bounded local field has Gaussian averages of order `s^(-d/4)`. -/
theorem exists_norm_gaussianSemigroup_le_of_local (d : ℕ) (Λ r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (hd : 2 ≤ d) (Q : EnvironmentLaw d Λ r) (B : ℝ), 0 ≤ B →
      ∀ f : Lp ℂ 2 (reducedLaw Q), IsComplexLocalObservation Q 1 f →
      (∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ B) → (∫ ω, f ω ∂reducedLaw Q) = 0 →
      ∀ s : ℝ≥0, 0 < s →
        ‖gaussianSemigroup hd Q s f‖ ≤ C * B * (s : ℝ) ^ (-((d : ℝ) / 4)) := by
  obtain ⟨C, hC, h⟩ := UnitInitialization.exists_gaussian_average_local_L2_bound d Λ r
  set N : ℕ := ⌈r + 3⌉₊ + 1 with hN
  haveI : NeZero N := ⟨by omega⟩
  have hNr : r < (N : ℝ) - 1 - 2 * 1 := by
    have h1 : r + 3 ≤ (⌈r + 3⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) = (⌈r + 3⌉₊ : ℝ) + 1 := by rw [hN]; push_cast; ring
    linarith
  refine ⟨C * (N : ℝ) ^ d, mul_nonneg hC (by positivity), ?_⟩
  intro hd Q B hB f hloc hbound hmean s hs
  letI := reducedLaw_probability Q
  have hs' : 0 < (s : ℝ) := NNReal.coe_pos.2 hs
  have hf : ‖f‖ ≤ B := by
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hB hbound
  have hmain := h hd Q (reducedLaw_hasFiniteRange Q) 1 N hNr B hB f hloc hbound hmean
    (s : ℝ) hs'
  rw [gaussianSemigroup, dif_pos hs']
  refine hmain.trans ?_
  have he : -(d : ℝ) / 4 = -((d : ℝ) / 4) := by ring
  rw [he]
  have h0 : 0 ≤ C * (N : ℝ) ^ d := mul_nonneg hC (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf h0)
    (Real.rpow_nonneg hs'.le _)

/-! ## The truncated fields -/

/-- The truncated fields: the centered finite time commutator for the coefficient entries, and the
observation itself for the clock. -/
def IsTruncatedObservation {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (P : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (hP : IsComplexEnvironmentSemigroup Q (firstDir hd) 0 P)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (τ : ℝ≥0)
    (Z Y : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q)) : Prop :=
  (∀ i : Fin d, ∃ H X : Fin d → Lp ℂ 2 (reducedLaw Q),
    IsFiniteTimeCommutator Q P hP.2.2.1 β τ i H X ∧
      ∀ j, Y (.inl (j, i)) = centeredComplexLp Q (X j)) ∧
    Y (.inr ()) = Z (.inr ())

/-- The truncated fields have uniformly decaying Gaussian averages, and they differ from the joint
observation by a field whose Gaussian averages are small in the truncation time. -/
theorem exists_truncatedObservation_decay (hflux : SmoothedFluxDecayStatement)
    (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)), IsReducedDriftObservation Q hQ β →
    ∀ (P : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
      (hP : IsComplexEnvironmentSemigroup Q (firstDir hd) 0 P)
      (Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q)), IsJointObservation Q Z →
    ∀ τ : ℝ≥0, 1 ≤ (τ : ℝ) → ∃ Y : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q),
      IsTruncatedObservation hd Q P hP β τ Z Y ∧
      (∀ a, ‖Y a‖ ≤ C) ∧
      (∀ a, ∀ s : ℝ≥0, 0 < s →
        ‖gaussianSemigroup hd Q s (Z a)‖ ≤ C * (s : ℝ) ^ (-((d : ℝ) / 4))) ∧
      (∀ a, ∀ s : ℝ≥0, 0 < s →
        ‖gaussianSemigroup hd Q s (Z a - Y a)‖ ≤
          C * (τ : ℝ) ^ (-δ) * (s : ℝ) ^ (-((d : ℝ) / 4))) := by
  obtain ⟨δ, Cs, hδ, _, hCs, hS⟩ := hflux d hd D
  obtain ⟨Cl, hCl, hloc⟩ := exists_norm_gaussianSemigroup_le_of_local d D.ellipticity
    D.dependenceRange
  set L := sourceReducedBound D.ellipticity with hLdef
  have hL : 0 ≤ L := by
    rw [hLdef]
    unfold sourceReducedBound
    have h1 : 0 ≤ D.ellipticity := zero_le_one.trans D.one_le_ellipticity
    positivity
  set B : ℝ := 2 * L + 2 * Real.exp (2 * D.ellipticity) with hBdef
  have hE : 0 ≤ Real.exp (2 * D.ellipticity) := Real.exp_nonneg _
  have hB : 0 ≤ B := by rw [hBdef]; linarith
  set K : ℝ := Cs / δ with hKdef
  have hK : 0 ≤ K := div_nonneg hCs.le hδ.le
  have hClB : 0 ≤ Cl * B := mul_nonneg hCl hB
  refine ⟨δ, Cl * B + B + 2 * K + 1, hδ, by linarith, ?_⟩
  intro Q hQ β hβ P0 hP0 Z hZ τ hτ
  letI := reducedLaw_probability Q
  set C : ℝ := Cl * B + B + 2 * K + 1 with hCdef
  -- observables and a full family of semigroups that agrees with `P0` at zero force
  obtain ⟨_, a, μ, _, _, ha, hμ, _⟩ := exists_reducedObservations D Q hQ
  obtain ⟨P', Pdag', hPP'⟩ := exists_isEvolutionPair hd hQ
  set P : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q) :=
    fun ζ => if ζ = 0 then P0 else P' ζ with hPdef
  set Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q) :=
    fun ζ => if ζ = 0 then Classical.choose (exists_complexTransposeSemigroup Q P0) else Pdag' ζ
    with hPdagdef
  have hpair : IsEvolutionPair hd Q P Pdag := by
    constructor
    · intro ζ
      by_cases h : ζ = 0
      · subst h
        simpa [hPdef] using hP0
      · simpa [hPdef, h] using hPP'.forward ζ
    · intro ζ
      by_cases h : ζ = 0
      · subst h
        simpa [hPdef, hPdagdef] using
          Classical.choose_spec (exists_complexTransposeSemigroup Q P0)
      · simpa [hPdef, hPdagdef, h] using hPP'.transpose ζ
  have hP00 : P 0 = P0 := by simp [hPdef]
  have hflx := hS Q hQ β a μ ⟨hβ, ha, hμ⟩ P Pdag hpair
  -- the finite time commutator and its tail
  obtain ⟨G, J, H, X, hG, hJ, hX, htail⟩ :=
    Blueprint.cls3_cl_node_l_u3A_finite_u2D_xi_u23_commutator_u2D_tail d hd D Q hQ β hβ P0 hP0 Z hZ
  -- the fluxes decay
  have hflux1 : ∀ (i j : Fin d) (s r : ℝ≥0),
      ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J r i j))‖ ≤
        Cs * (1 + (r : ℝ)) ^ (-1 - δ) * (1 + (s : ℝ)) ^ (-((d : ℝ) / 4)) := by
    intro i j s r
    have hU : indexedEndpoint hd Q (.inl i) 0 (P 0) (Pdag 0) β a μ r =
        centeredComplexLp Q (P0 r (β i)) := by
      simp [indexedEndpoint, velocityEndpoint, hP00]
    have hweak : IsEndpointWeakFlux hd Q (.inl i) 0 a
        (indexedEndpoint hd Q (.inl i) 0 (P 0) (Pdag 0) β a μ r) (G r i) (J r i) := by
      refine ⟨?_, fun j' => ?_⟩
      · rw [hU]
        exact (hG r i).centered
      · filter_upwards [hJ r i j', ae_all_iff.2 (fun k => ha j' k)] with ω h1 h2
        rw [h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [h2 k]
        push_cast
        ring
    have h := (hflx (.inl i) 0 (by simp) r).2 (G r i) (J r i) hweak s
    have h1 : ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J r i j))‖ ≤
        Real.sqrt (∑ k : Fin d,
          ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J r i k))‖ ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      exact Finset.single_le_sum
        (f := fun k => ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J r i k))‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    refine h1.trans (h.trans ?_)
    have hr : 0 < 1 + (r : ℝ) := by positivity
    have he : (1 + (r : ℝ)) ^ (-1 - δ) = (1 + (r : ℝ)) ^ (-1 : ℝ) * (1 + (r : ℝ)) ^ (-δ) := by
      rw [← Real.rpow_add hr]
      ring_nf
    rw [he]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, Real.exp_zero, mul_one]
    have h0 : 0 ≤ Cs * (1 + (r : ℝ)) ^ (-1 : ℝ) :=
      mul_nonneg hCs.le (Real.rpow_nonneg hr.le _)
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) h0).trans (le_of_eq ?_)
    ring
  -- the integral of the fluxes after time `b`
  have hint : ∀ (i j : Fin d) (b : ℝ≥0),
      IntegrableOn (fun r : ℝ => centeredComplexLp Q (J r.toNNReal i j)) (Ici (b : ℝ)) →
      ∀ s : ℝ≥0, ‖gaussianSemigroup hd Q s
          (∫ r in Ici (b : ℝ), centeredComplexLp Q (J r.toNNReal i j))‖ ≤
        K * (1 + (b : ℝ)) ^ (-δ) * (1 + (s : ℝ)) ^ (-((d : ℝ) / 4)) := by
    intro i j b hi s
    obtain ⟨T, hT, _⟩ := exists_gaussianSemigroup_clm hd Q s
    obtain ⟨hpow, hval⟩ := integrableOn_and_integral_one_add_rpow b.coe_nonneg hδ
    set c : ℝ := Cs * (1 + (s : ℝ)) ^ (-((d : ℝ) / 4)) with hc
    have hbound : ∀ᵐ r ∂volume.restrict (Ici (b : ℝ)),
        ‖T (centeredComplexLp Q (J r.toNNReal i j))‖ ≤ c * (1 + r) ^ (-1 - δ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
      have hr0 : 0 ≤ r := b.coe_nonneg.trans hr
      rw [← hT]
      refine (hflux1 i j s r.toNNReal).trans (le_of_eq ?_)
      rw [Real.coe_toNNReal r hr0, hc]
      ring
    rw [hT, ← T.integral_comp_comm hi]
    refine (norm_integral_le_of_norm_le (hpow.const_mul c) hbound).trans (le_of_eq ?_)
    rw [integral_const_mul, hval, hc, hKdef]
    ring
  -- the value at time zero is the local coefficient
  have hzero : ∀ (i j : Fin d), centeredComplexLp Q (X 0 i j) = centeredComplexLp Q (a j i) := by
    intro i j
    have hF : finiteTimeCorrector Q P0 hP0.2.2.1 β 0 i = 0 := by
      simp [finiteTimeCorrector]
    have hH : H 0 i = fun _ => 0 := by
      have h1 := (hX 0 i).1
      rw [hF] at h1
      have h2 := hasComplexHorizontalGradient_const (reducedLaw Q) (reducedLaw_stationary Q) 0
      rw [map_zero] at h2
      exact HasComplexHorizontalGradient.unique h1 h2
    have he : X 0 i j = a j i -
        Lp.const 2 (reducedLaw Q) ((homogenizedCoefficient Q j i : ℝ) : ℂ) := by
      apply Lp.ext
      have h0 : ∀ᵐ ω ∂reducedLaw Q, ∀ k, (H 0 i k : FieldPair d → ℂ) ω = 0 := by
        rw [ae_all_iff]
        intro k
        rw [congrFun hH k]
        exact Lp.coeFn_zero ℂ 2 (reducedLaw Q)
      filter_upwards [(hX 0 i).2 j, h0, ha j i,
        Lp.coeFn_sub (a j i)
          (Lp.const 2 (reducedLaw Q) ((homogenizedCoefficient Q j i : ℝ) : ℂ)),
        Lp.coeFn_const 2 (reducedLaw Q) ((homogenizedCoefficient Q j i : ℝ) : ℂ)]
        with ω h1 h2 h3 h4 h5
      rw [h1, h4, Pi.sub_apply, h3, h5]
      simp only [h2, add_zero, Function.const_apply]
      rw [Finset.sum_eq_single i]
      · simp [unitVector]
      · intro k _ hk
        simp [unitVector, hk]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [he]
    unfold centeredComplexLp
    have hm : (∫ ω, (a j i - Lp.const 2 (reducedLaw Q)
        ((homogenizedCoefficient Q j i : ℝ) : ℂ) : Lp ℂ 2 (reducedLaw Q)) ω ∂reducedLaw Q) =
        (∫ ω, a j i ω ∂reducedLaw Q) - ((homogenizedCoefficient Q j i : ℝ) : ℂ) := by
      rw [integral_congr_ae (Lp.coeFn_sub _ _)]
      simp only [Pi.sub_apply]
      rw [integral_sub ((Lp.memLp (a j i)).integrable one_le_two)
        ((Lp.memLp _).integrable one_le_two),
        integral_congr_ae (Lp.coeFn_const 2 (reducedLaw Q) _)]
      simp
    rw [hm, map_sub]
    abel
  -- local fields: the coefficient entries and the clock
  have h0mem : (0 : Vec d) ∈ {x : Vec d | euclideanNorm x < 1} := by
    simp [euclideanNorm, euclideanSq, dot]
  have hcentered : ∀ (f : Lp ℂ 2 (reducedLaw Q)) (g : FieldPair d → ℝ) (M : ℝ), 0 ≤ M →
      Measurable[localSigma {x : Vec d | euclideanNorm x < 1}] g →
      (f : FieldPair d → ℂ) =ᵐ[reducedLaw Q] (fun ω => (g ω : ℂ)) →
      (∀ᵐ ω ∂reducedLaw Q, |g ω| ≤ M) →
      IsComplexLocalObservation Q 1 (centeredComplexLp Q f) ∧
        (∀ᵐ ω ∂reducedLaw Q, ‖(centeredComplexLp Q f : Lp ℂ 2 (reducedLaw Q)) ω‖ ≤ 2 * M) ∧
        (∫ ω, (centeredComplexLp Q f : Lp ℂ 2 (reducedLaw Q)) ω ∂reducedLaw Q) = 0 ∧
        ‖centeredComplexLp Q f‖ ≤ 2 * M := by
    intro f g M hM hg hf hgb
    set m : ℂ := ∫ ω, f ω ∂reducedLaw Q with hm
    have hrep : (centeredComplexLp Q f : Lp ℂ 2 (reducedLaw Q)) =ᵐ[reducedLaw Q]
        fun ω => (g ω : ℂ) - m := by
      unfold centeredComplexLp
      filter_upwards [Lp.coeFn_sub f (Lp.const 2 (reducedLaw Q) m),
        Lp.coeFn_const 2 (reducedLaw Q) m, hf] with ω h1 h2 h3
      rw [← hm, h1, Pi.sub_apply, h2, h3, Function.const_apply]
    have hmb : ‖m‖ ≤ M := by
      have h : ∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ M := by
        filter_upwards [hf, hgb] with ω h1 h2
        rwa [h1, Complex.norm_real, Real.norm_eq_abs]
      simpa [hm] using norm_integral_le_of_norm_le_const h
    have hbd : ∀ᵐ ω ∂reducedLaw Q,
        ‖(centeredComplexLp Q f : Lp ℂ 2 (reducedLaw Q)) ω‖ ≤ 2 * M := by
      filter_upwards [hrep, hgb] with ω h1 h2
      rw [h1]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
    refine ⟨⟨fun ω => (g ω : ℂ) - m, ?_, hrep.symm⟩, hbd, ?_, ?_⟩
    · exact (Complex.measurable_ofReal.comp hg).sub_const m
    · unfold centeredComplexLp
      rw [integral_congr_ae (Lp.coeFn_sub _ _)]
      simp only [Pi.sub_apply]
      rw [integral_sub ((Lp.memLp f).integrable one_le_two)
        ((Lp.memLp _).integrable one_le_two),
        integral_congr_ae (Lp.coeFn_const 2 (reducedLaw Q) _)]
      simp
    · simpa [measureUnivNNReal] using
        Lp.norm_le_of_ae_bound (mul_nonneg zero_le_two hM) hbd
  have hcoeff : ∀ i j : Fin d,
      (∀ s : ℝ≥0, 0 < s → ‖gaussianSemigroup hd Q s (centeredComplexLp Q (a j i))‖ ≤
        Cl * B * (s : ℝ) ^ (-((d : ℝ) / 4))) ∧ ‖centeredComplexLp Q (a j i)‖ ≤ B := by
    intro i j
    have hb : ∀ᵐ ω ∂reducedLaw Q, |ω.1 0 j i| ≤ L := by
      filter_upwards [Calculus.C2TestReplacement.ae_abs_reducedCoefficient_entry_le Q] with ω hω
      exact hω j i
    obtain ⟨h1, h2, h3, h4⟩ := hcentered (a j i) (fun ω => ω.1 0 j i) L hL
      (measurable_localSigma_coefficient h0mem j i) (ha j i) hb
    have hLB : 2 * L ≤ B := by rw [hBdef]; linarith
    refine ⟨fun s hs => ?_, h4.trans hLB⟩
    refine (hloc hd Q (2 * L) (by linarith) _ h1 h2 h3 s hs).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLB hCl)
      (Real.rpow_nonneg s.coe_nonneg _)
  have hclock : (∀ s : ℝ≥0, 0 < s → ‖gaussianSemigroup hd Q s (Z (.inr ()))‖ ≤
        Cl * B * (s : ℝ) ^ (-((d : ℝ) / 4))) ∧ ‖Z (.inr ())‖ ≤ B := by
    set m : ℝ := ∫ ω', ω'.2 0 ∂reducedLaw Q with hm
    set E := Real.exp (2 * D.ellipticity) with hEdef
    have hmb : |m| ≤ E := by
      have h : ∀ᵐ ω ∂reducedLaw Q, ‖ω.2 0‖ ≤ E := by
        filter_upwards [ae_abs_clock_le Q] with ω hω
        rwa [Real.norm_eq_abs]
      simpa [hm, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const h
    have hbd : ∀ᵐ ω ∂reducedLaw Q, ‖(Z (.inr ())) ω‖ ≤ 2 * E := by
      filter_upwards [hZ.2, ae_abs_clock_le Q] with ω h1 h2
      rw [h1, Complex.norm_real, Real.norm_eq_abs, ← hm]
      exact (abs_sub _ _).trans (by linarith)
    have h1 : IsComplexLocalObservation Q 1 (Z (.inr ())) :=
      ⟨fun ω => ((ω.2 0 - m : ℝ) : ℂ), Complex.measurable_ofReal.comp
        ((measurable_localSigma_clock h0mem).sub_const m), hZ.2.symm⟩
    have h3 : (∫ ω, (Z (.inr ())) ω ∂reducedLaw Q) = 0 := by
      have hμi : Integrable (fun ω : FieldPair d => ω.2 0) (reducedLaw Q) := by
        refine Integrable.of_bound
          (((continuous_eval_const (0 : Vec d)).comp
            continuous_snd).measurable.aestronglyMeasurable) E ?_
        filter_upwards [ae_abs_clock_le Q] with ω hω
        rwa [Real.norm_eq_abs]
      rw [integral_congr_ae hZ.2, integral_complex_ofReal, integral_sub hμi (integrable_const _),
        integral_const, ← hm]
      simp
    have hEB : 2 * E ≤ B := by rw [hBdef]; linarith
    have h4 : ‖Z (.inr ())‖ ≤ 2 * E := by
      simpa [measureUnivNNReal] using
        Lp.norm_le_of_ae_bound (mul_nonneg zero_le_two hE) hbd
    refine ⟨fun s hs => ?_, h4.trans hEB⟩
    refine (hloc hd Q (2 * E) (by linarith) _ h1 hbd h3 s hs).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEB hCl)
      (Real.rpow_nonneg s.coe_nonneg _)
  -- assembly
  set Y : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q) := fun
    | .inl (j, i) => centeredComplexLp Q (X τ i j)
    | .inr () => Z (.inr ()) with hY
  have hdiffeq : ∀ i j : Fin d, Z (.inl (j, i)) - centeredComplexLp Q (X τ i j) =
      ∫ r in Ici (τ : ℝ), centeredComplexLp Q (J r.toNNReal i j) := by
    intro i j
    rw [← neg_sub, (htail τ i j).2, neg_neg]
  have hZeq : ∀ i j : Fin d, Z (.inl (j, i)) = centeredComplexLp Q (a j i) +
      ∫ r in Ici ((0 : ℝ≥0) : ℝ), centeredComplexLp Q (J r.toNNReal i j) := by
    intro i j
    have h := (htail 0 i j).2
    rw [hzero i j, sub_eq_iff_eq_add] at h
    rw [h]
    abel
  have hτ0 : 0 < (τ : ℝ) := lt_of_lt_of_le one_pos hτ
  have hsmall : ∀ i j : Fin d, ∀ s : ℝ≥0,
      ‖gaussianSemigroup hd Q s (Z (.inl (j, i)) - centeredComplexLp Q (X τ i j))‖ ≤
        K * (τ : ℝ) ^ (-δ) * (1 + (s : ℝ)) ^ (-((d : ℝ) / 4)) := by
    intro i j s
    rw [hdiffeq i j]
    refine (hint i j τ (htail τ i j).1 s).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK)
      (Real.rpow_nonneg (by positivity) _)
    exact Real.rpow_le_rpow_of_nonpos hτ0 (by linarith) (by linarith)
  have hsone : ∀ s : ℝ≥0, 0 < s →
      (1 + (s : ℝ)) ^ (-((d : ℝ) / 4)) ≤ (s : ℝ) ^ (-((d : ℝ) / 4)) := by
    intro s hs
    exact Real.rpow_le_rpow_of_nonpos (NNReal.coe_pos.2 hs) (by linarith)
      (neg_nonpos.2 (by positivity))
  have hsone' : ∀ s : ℝ≥0, (1 + (s : ℝ)) ^ (-((d : ℝ) / 4)) ≤ 1 := fun s =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [s.coe_nonneg])
      (neg_nonpos.2 (by positivity))
  have hτone : (τ : ℝ) ^ (-δ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hτ (by linarith)
  have hZnorm : ∀ i j : Fin d, ‖Z (.inl (j, i))‖ ≤ B + K := by
    intro i j
    rw [hZeq i j]
    refine (norm_add_le _ _).trans (add_le_add (hcoeff i j).2 ?_)
    have h := hint i j 0 (htail 0 i j).1 0
    rw [gaussianSemigroup, dif_neg (by simp)] at h
    simpa using h
  refine ⟨Y, ⟨fun i => ⟨H τ i, X τ i, hX τ i, fun j => rfl⟩, rfl⟩, ?_, ?_, ?_⟩
  · rintro (⟨j, i⟩ | ⟨⟩)
    · change ‖centeredComplexLp Q (X τ i j)‖ ≤ C
      have h1 := hsmall i j 0
      rw [gaussianSemigroup, dif_neg (by simp)] at h1
      simp only [NNReal.coe_zero, add_zero, Real.one_rpow, mul_one] at h1
      have h2 : K * (τ : ℝ) ^ (-δ) ≤ K := mul_le_of_le_one_right hK hτone
      have h3 := norm_le_norm_add_norm_sub' (centeredComplexLp Q (X τ i j)) (Z (.inl (j, i)))
      rw [norm_sub_rev] at h3
      have h4 := hZnorm i j
      linarith
    · change ‖Z (.inr ())‖ ≤ C
      have h := hclock.2
      linarith
  · rintro (⟨j, i⟩ | ⟨⟩) s hs
    · have hsp : 0 ≤ (s : ℝ) ^ (-((d : ℝ) / 4)) := Real.rpow_nonneg s.coe_nonneg _
      obtain ⟨T, hT, _⟩ := exists_gaussianSemigroup_clm hd Q s
      have h1 : ‖gaussianSemigroup hd Q s (Z (.inl (j, i)))‖ ≤
          Cl * B * (s : ℝ) ^ (-((d : ℝ) / 4)) + K * (s : ℝ) ^ (-((d : ℝ) / 4)) := by
        have h2 := hint i j 0 (htail 0 i j).1 s
        simp only [NNReal.coe_zero, add_zero, Real.one_rpow, mul_one] at h2
        have h3 := (hcoeff i j).1 s hs
        rw [hZeq i j, hT, map_add, ← hT, ← hT]
        refine (norm_add_le _ _).trans (add_le_add h3 ?_)
        simp only [NNReal.coe_zero]
        exact h2.trans (mul_le_mul_of_nonneg_left (hsone s hs) hK)
      refine h1.trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hsp
    · refine (hclock.1 s hs).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg s.coe_nonneg _)
  · rintro (⟨j, i⟩ | ⟨⟩) s hs
    · have hsp : 0 ≤ (s : ℝ) ^ (-((d : ℝ) / 4)) := Real.rpow_nonneg s.coe_nonneg _
      have hτp : 0 ≤ (τ : ℝ) ^ (-δ) := Real.rpow_nonneg τ.coe_nonneg _
      change ‖gaussianSemigroup hd Q s (Z (.inl (j, i)) - centeredComplexLp Q (X τ i j))‖ ≤ _
      refine (hsmall i j s).trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hτp) (hsone s hs)
        (Real.rpow_nonneg (by positivity) _) (mul_nonneg (by linarith) hτp)
    · change ‖gaussianSemigroup hd Q s (Z (.inr ()) - Z (.inr ()))‖ ≤ _
      obtain ⟨T, hT, _⟩ := exists_gaussianSemigroup_clm hd Q s
      rw [sub_self, hT, map_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg τ.coe_nonneg _))
        (Real.rpow_nonneg s.coe_nonneg _)

end EinsteinFull
