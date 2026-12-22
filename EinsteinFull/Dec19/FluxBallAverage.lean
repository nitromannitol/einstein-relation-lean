import EinsteinFull.Dec19.Definitions
import EinsteinFull.Dec19.LocalizedEvolution
import EinsteinFull.Dec19.WeightedEnergyDifference
import EinsteinFull.Frozen.ForcedLocalEstimates
import EinsteinFull.Frozen.EndpointWeakFlux
import EinsteinFull.Calculus.CarverSFluxBlockGain
import EinsteinFull.Calculus.LocalEnergySupport
import EinsteinFull.Calculus.LocalEnergyDomainSupport
import EinsteinFull.Calculus.ComplexTranslationSupport
import EinsteinFull.Calculus.ComplexTransposeSupport
import EinsteinFull.Calculus.MigrationMeasurabilitySupport
import EinsteinFull.Calculus.S2DeconvMatrix
import EinsteinFull.Work.W2.CorrectorReuseSupport

/-!
# The weak flux of an evolved field on balls of parabolic size

The root mean square of the weak flux of an evolved field over a ball of radius `√t` is
controlled in `L^p` of the environment by `t^(-1/2)` times the field at time `t / 8`.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull

open EinsteinRelation

/-- The root mean square of a measurable observable over a spatial window is a measurable
function of the environment. -/
theorem measurable_sqrt_orbit_average {d : ℕ} {u : FieldPair d → ℝ} (hu : Measurable u)
    (S : Set (Vec d)) :
    Measurable fun ω : FieldPair d => Real.sqrt (⨍ y in S, u (translate y ω)) := by
  have hF : Measurable (Function.uncurry fun (ω : FieldPair d) (y : Vec d) =>
      u (translate y ω)) :=
    hu.comp (Probability.continuous_translate.measurable.comp
      (measurable_snd.prodMk measurable_fst))
  have hI := hF.stronglyMeasurable.integral_prod_right (ν := volume.restrict S)
  have hm : Measurable fun ω : FieldPair d => ⨍ y in S, u (translate y ω) := by
    simp only [setAverage_eq]
    exact hI.measurable.const_smul ((volume : Measure (Vec d)).real S)⁻¹
  exact Real.continuous_sqrt.measurable.comp hm

/-- The pointwise bound of a centered flux by the gradient and the value. -/
theorem norm_sq_flux_le {d : ℕ} (hd : 2 ≤ d) {B w u : ℝ} (hB : 0 ≤ B)
    (c g v : Fin d → ℂ) (hc : ∀ k, ‖c k‖ ≤ B)
    (hv : ∀ k, ‖v k‖ ≤ if k = (⟨0, by omega⟩ : Fin d) then 2 * w * u else 0) :
    ‖∑ k, c k * (g k - v k)‖ ^ 2 ≤
      (2 * (d : ℝ) + 8) * B ^ 2 * ((∑ k, ‖g k‖ ^ 2) + w ^ 2 * u ^ 2) := by
  have hsumv : ∑ k, ‖v k‖ ≤ 2 * w * u := by
    refine (Finset.sum_le_sum fun k _ => hv k).trans_eq ?_
    rw [Finset.sum_ite_eq' Finset.univ]
    simp
  set S : ℝ := ∑ k, ‖g k‖ with hS
  set T : ℝ := ∑ k, ‖g k‖ ^ 2 with hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hST : S ^ 2 ≤ (d : ℝ) * T := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k : Fin d => ‖g k‖)
    simpa using h
  have hmain : ‖∑ k, c k * (g k - v k)‖ ≤ B * (S + 2 * w * u) := by
    calc ‖∑ k, c k * (g k - v k)‖ ≤ ∑ k, ‖c k * (g k - v k)‖ := norm_sum_le _ _
      _ ≤ ∑ k, B * (‖g k‖ + ‖v k‖) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul (hc k) (norm_sub_le _ _) (norm_nonneg _) hB
      _ = B * (S + ∑ k, ‖v k‖) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ B * (S + 2 * w * u) := by gcongr
  have h2 : (S + 2 * w * u) ^ 2 ≤ (2 * (d : ℝ) + 8) * (T + w ^ 2 * u ^ 2) := by
    have h3 : (S + 2 * w * u) ^ 2 ≤ 2 * S ^ 2 + 8 * (w ^ 2 * u ^ 2) := by
      nlinarith [sq_nonneg (S - 2 * w * u)]
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith [mul_nonneg hd0 (mul_nonneg (sq_nonneg w) (sq_nonneg u))]
  calc ‖∑ k, c k * (g k - v k)‖ ^ 2 ≤ (B * (S + 2 * w * u)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hmain 2
    _ = B ^ 2 * (S + 2 * w * u) ^ 2 := by ring
    _ ≤ B ^ 2 * ((2 * (d : ℝ) + 8) * (T + w ^ 2 * u ^ 2)) := by gcongr
    _ = (2 * (d : ℝ) + 8) * B ^ 2 * (T + w ^ 2 * u ^ 2) := by ring

/-- A power of `1 + x` is absorbed by a Gaussian factor. -/
theorem one_add_rpow_le_exp_sq {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    (1 + x) ^ m ≤ Real.exp (m ^ 2 / 4) * Real.exp (x ^ 2) := by
  rw [← Real.exp_add]
  have h1 : (1 + x) ^ m ≤ (Real.exp x) ^ m :=
    Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp x]) hm
  refine h1.trans ?_
  rw [← Real.exp_mul]
  exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x - m / 2)])

set_option maxHeartbeats 1000000 in
/-- The root mean square of the weak flux of an evolved field over a ball of radius `√t`. -/
theorem exists_eLpNorm_flux_ball_average_le (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d)
    (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)), Dec19.IsObservationTriple Q hQ β a μ →
    ∀ (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)),
      Dec19.IsEvolutionPair hd Q P Pdag →
    ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 2 → ∀ t : ℝ≥0, 1 ≤ (t : ℝ) →
    ∀ G J : Fin d → Lp ℂ 2 (reducedLaw Q),
      IsEndpointWeakFlux hd Q ν ζ a (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) G J →
    ∀ (j : Fin d) (x : Vec d),
      eLpNorm (fun ω : FieldPair d => Real.sqrt
          (⨍ y in {y : Vec d | euclideanNorm (y - x) < Real.sqrt (t : ℝ)},
            ‖J j (translate y ω)‖ ^ 2)) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal (C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * (t : ℝ) ^ (-(1 / 2 : ℝ))) *
          eLpNorm (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ (t / 8) : FieldPair d → ℂ)
            (ENNReal.ofReal p) (reducedLaw Q) := by
  obtain ⟨α, Cdet, c, N, -, -, -, hfl⟩ := Frozen.forced_local_estimates d hd D
  obtain ⟨C₁, Cp, hC₁, hCp, hfl'⟩ := hfl p hp
  obtain ⟨C₂, Cq, hC₂, hCq, hcar⟩ :=
    Blueprint.carverS_transpose_terminal_local_value_moment d hd D p hp
  obtain ⟨Λ, F₀, M, hΛ, -, hae⟩ := Dec19.reducedLaw_ae_bounds d D
  set K : ℝ := sourceReducedBound D.ellipticity with hKdef
  set B : ℝ := Λ + |K| with hBdef
  set K₁ : ℝ := (2 * (d : ℝ) + 8) * B ^ 2 with hK₁def
  set A₀ : ℝ := Real.sqrt K₁ * (C₁ * Real.exp (C₁ ^ 2 / 4) + C₂ * Real.exp (2 ^ 2 / 4))
    with hA₀def
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hB0 : 0 ≤ B := add_nonneg hΛ0.le (abs_nonneg _)
  have hK₁0 : 0 ≤ K₁ := mul_nonneg (by positivity) (sq_nonneg _)
  have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  have hC₂0 : 0 ≤ C₂ := zero_le_one.trans hC₂
  have hA₀0 : 0 ≤ A₀ := by
    rw [hA₀def]
    exact mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  set C : ℝ := A₀ + Cp + Cq + 1 with hCdef
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC0, ?_⟩
  intro Q hQ β a μ hobs P Pdag hP ν ζ _ t ht G J hJ j x
  let := reducedLaw_probability Q
  have htpos : 0 < (t : ℝ) := lt_of_lt_of_le one_pos ht
  have hst : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.2 htpos
  obtain ⟨G', V', hG', hbd, -, -⟩ := hfl' Q hQ β a μ hobs.drift hobs.coefficient hobs.clock ζ
    (P ζ) (Pdag ζ) (hP.forward ζ) (hP.transpose ζ) ν
  have hGG : G = G' t := funext fun i =>
    HasComplexHorizontalDerivative.unique (hJ.1 i) ((hG' t htpos).1 i)
  have hbdt := hbd t htpos
  dsimp only at hbdt
  obtain ⟨hU₈, hE, -⟩ := hbdt
  have hEx := hE (Real.sqrt (t : ℝ)) x le_rfl
  set U := indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t with hUdef
  set U₈ := indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ (t / 8) with hU₈def
  set 𝓑 : Set (Vec d) := {y : Vec d | euclideanNorm (y - x) < Real.sqrt (t : ℝ)} with h𝓑
  set w : ℝ := (match ν with
    | .inr true => ‖ζ‖
    | _ => 0) with hwdef
  have hw0 : 0 ≤ w := by
    rcases ν with i | b
    · exact le_rfl
    · cases b
      · exact le_rfl
      · exact norm_nonneg _
  -- the pointwise inequality under the reduced law
  have hKpos : 0 < K := sourceReducedBound_pos_of_law Q
  have hpt : ∀ᵐ η ∂reducedLaw Q, ‖J j η‖ ^ 2 ≤
      K₁ * ((∑ k, ‖G k η‖ ^ 2) + w ^ 2 * ‖U η‖ ^ 2) := by
    filter_upwards [hJ.2 j, ae_all_iff.2 (fun k => hobs.coefficient j k), hae Q hQ]
      with η hJη haη hbdη
    rw [hJη]
    refine norm_sq_flux_le hd hB0 _ _ _ (fun k => ?_) (fun k => ?_)
    · rw [haη k]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hBdef]
      exact add_le_add (abs_apply_le_of_isElliptic hΛ0 hbdη.1 0 j k)
        ((abs_apply_le_of_isElliptic hKpos (homogenizedCoefficient_isElliptic Q)
          (0 : Vec d) j k).trans (le_abs_self K))
    · rcases ν with i | b
      · simp only [norm_zero]
        split_ifs
        · exact mul_nonneg (mul_nonneg two_pos.le hw0) (norm_nonneg _)
        · exact le_rfl
      · cases b
        · simp only [norm_zero]
          split_ifs
          · exact mul_nonneg (mul_nonneg two_pos.le hw0) (norm_nonneg _)
          · exact le_rfl
        · have hwz : w = ‖ζ‖ := hwdef
          dsimp only
          split_ifs with hk
          · subst hk
            simp [unitVector, hwz]
          · simp [unitVector, hk]
  -- the same on spatial orbits
  have hmJ : Measurable fun η : FieldPair d => ‖J j η‖ ^ 2 :=
    (Lp.stronglyMeasurable (J j)).measurable.norm.pow_const 2
  have hmG : Measurable fun η : FieldPair d => ∑ k, ‖G k η‖ ^ 2 :=
    Finset.measurable_fun_sum _ fun k _ =>
      (Lp.stronglyMeasurable (G k)).measurable.norm.pow_const 2
  have hmU : Measurable fun η : FieldPair d => ‖U η‖ ^ 2 :=
    (Lp.stronglyMeasurable U).measurable.norm.pow_const 2
  have hmV : Measurable fun η : FieldPair d => (t : ℝ) * ‖V' t η‖ ^ 2 :=
    ((Lp.stronglyMeasurable (V' t)).measurable.norm.pow_const 2).const_mul _
  have horb : ∀ᵐ ω ∂reducedLaw Q, ∀ᵐ y : Vec d ∂volume, ‖J j (translate y ω)‖ ^ 2 ≤
      K₁ * ((∑ k, ‖G k (translate y ω)‖ ^ 2) + w ^ 2 * ‖U (translate y ω)‖ ^ 2) := by
    classical
    have hset : MeasurableSet {η : FieldPair d | ‖J j η‖ ^ 2 ≤
        K₁ * ((∑ k, ‖G k η‖ ^ 2) + w ^ 2 * ‖U η‖ ^ 2)} :=
      measurableSet_le hmJ ((hmG.add (hmU.const_mul _)).const_mul _)
    have h := ae_ae_stationary_orbit_eq (reducedLaw_stationary Q)
      (u := fun η => if ‖J j η‖ ^ 2 ≤ K₁ * ((∑ k, ‖G k η‖ ^ 2) + w ^ 2 * ‖U η‖ ^ 2)
        then (0 : ℝ) else 1) (v := fun _ => 0)
      (Measurable.ite hset measurable_const measurable_const) measurable_const
      (by
        filter_upwards [hpt] with η hη
        exact ite_eq_left hη)
    filter_upwards [h] with ω hω
    filter_upwards [hω] with y hy
    by_contra hcon
    rw [ite_eq_right hcon] at hy
    exact one_ne_zero hy
  have h𝓑fin : volume 𝓑 ≠ ⊤ := (Dec19.volume_openBall_lt_top x (Real.sqrt (t : ℝ))).ne
  have hiJ := ae_integrableOn_stationary_orbit (reducedLaw_stationary Q) hmJ
    ((Lp.memLp (J j)).integrable_norm_pow (by norm_num)) h𝓑fin
  have hiG := ae_integrableOn_stationary_orbit (reducedLaw_stationary Q) hmG
    (integrable_finsetSum _ fun k _ => (Lp.memLp (G k)).integrable_norm_pow (by norm_num)) h𝓑fin
  have hiU := ae_integrableOn_stationary_orbit (reducedLaw_stationary Q) hmU
    ((Lp.memLp U).integrable_norm_pow (by norm_num)) h𝓑fin
  have hiV := ae_integrableOn_stationary_orbit (reducedLaw_stationary Q) hmV
    (((Lp.memLp (V' t)).integrable_norm_pow (by norm_num)).const_mul _) h𝓑fin
  set F : FieldPair d → ℝ := fun ω => Real.sqrt (⨍ y in 𝓑, ‖J j (translate y ω)‖ ^ 2) with hF
  set E : FieldPair d → ℝ :=
    localSpatialEnergy Q t (Real.sqrt (t : ℝ)) hst x (G' t) (V' t) with hEdef
  set A : FieldPair d → ℝ := fun ω => Real.sqrt (⨍ y in 𝓑, ‖U (translate y ω)‖ ^ 2) with hA
  have hFm : AEStronglyMeasurable F (reducedLaw Q) :=
    (measurable_sqrt_orbit_average hmJ 𝓑).aestronglyMeasurable
  have hEm : AEStronglyMeasurable E (reducedLaw Q) :=
    localSpatialEnergy_aestronglyMeasurable Q t _ hst x (G' t) (V' t)
  have hFle : ∀ᵐ ω ∂reducedLaw Q, ‖F ω‖ ≤ ‖Real.sqrt K₁ * (E ω + w * A ω)‖ := by
    filter_upwards [horb, hiJ, hiG, hiU, hiV] with ω hω hJi hGi hUi hVi
    have hE0 : 0 ≤ E ω := Real.sqrt_nonneg _
    have hA0 : 0 ≤ A ω := Real.sqrt_nonneg _
    have hR0 : 0 ≤ Real.sqrt K₁ * (E ω + w * A ω) :=
      mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hE0 (mul_nonneg hw0 hA0))
    rw [Real.norm_of_nonneg (show 0 ≤ F ω from Real.sqrt_nonneg _), Real.norm_of_nonneg hR0]
    have hEsq : E ω ^ 2 = ⨍ y in 𝓑, (∑ k, ‖G' t k (translate y ω)‖ ^ 2) +
        (t : ℝ) * ‖V' t (translate y ω)‖ ^ 2 :=
      localSpatialEnergy_sq Q t _ hst x (G' t) (V' t) ω
    have hAsq : A ω ^ 2 = ⨍ y in 𝓑, ‖U (translate y ω)‖ ^ 2 :=
      Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)
    have hsum : IntegrableOn (fun y => (∑ k, ‖G k (translate y ω)‖ ^ 2) +
        w ^ 2 * ‖U (translate y ω)‖ ^ 2) 𝓑 := hGi.add (hUi.const_mul _)
    have hGV : IntegrableOn (fun y => (∑ k, ‖G k (translate y ω)‖ ^ 2) +
        (t : ℝ) * ‖V' t (translate y ω)‖ ^ 2) 𝓑 := hGi.add hVi
    have hGle : (∫ y in 𝓑, ∑ k, ‖G k (translate y ω)‖ ^ 2) ≤
        ∫ y in 𝓑, (∑ k, ‖G k (translate y ω)‖ ^ 2) + (t : ℝ) * ‖V' t (translate y ω)‖ ^ 2 :=
      integral_mono hGi hGV fun y =>
        le_add_of_nonneg_right (mul_nonneg t.property (sq_nonneg _))
    have havg : (⨍ y in 𝓑, ‖J j (translate y ω)‖ ^ 2) ≤
        K₁ * (E ω ^ 2 + w ^ 2 * A ω ^ 2) := by
      rw [hEsq, hAsq, ← hGG]
      simp only [setAverage_eq, smul_eq_mul]
      have hm0 : 0 ≤ ((volume : Measure (Vec d)).real 𝓑)⁻¹ := inv_nonneg.2 measureReal_nonneg
      have hint : (∫ y in 𝓑, ‖J j (translate y ω)‖ ^ 2) ≤
          K₁ * ((∫ y in 𝓑, ∑ k, ‖G k (translate y ω)‖ ^ 2) +
            w ^ 2 * ∫ y in 𝓑, ‖U (translate y ω)‖ ^ 2) := by
        rw [← integral_const_mul (w ^ 2), ← integral_add hGi (hUi.const_mul _),
          ← integral_const_mul K₁]
        exact integral_mono_ae hJi (hsum.const_mul _) (ae_restrict_of_ae hω)
      refine (mul_le_mul_of_nonneg_left (hint.trans (mul_le_mul_of_nonneg_left
        (add_le_add hGle le_rfl) hK₁0)) hm0).trans_eq ?_
      ring
    refine (Real.sqrt_le_sqrt havg).trans ?_
    rw [Real.sqrt_mul hK₁0]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (add_nonneg hE0 (mul_nonneg hw0 hA0))]
    nlinarith [mul_nonneg hE0 (mul_nonneg hw0 hA0)]
  -- the two norms
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set z : ℝ := ‖ζ‖ * Real.sqrt (t : ℝ) with hz
  have hz0 : 0 ≤ z := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hzsq : z ^ 2 = ‖ζ‖ ^ 2 * (t : ℝ) := by
    rw [hz, mul_pow, Real.sq_sqrt htpos.le]
  set n : ℝ := (eLpNorm (U₈ : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal with hn
  have hn0 : 0 ≤ n := ENNReal.toReal_nonneg
  set τ : ℝ := (t : ℝ) ^ (-(1 / 2 : ℝ)) with hτ
  have hτ0 : 0 ≤ τ := Real.rpow_nonneg htpos.le _
  have hτs : Real.sqrt (t : ℝ) * τ = 1 := by
    rw [hτ, Real.sqrt_eq_rpow, ← Real.rpow_add htpos]
    norm_num
  -- the local energy
  set bE : ℝ := C₁ * (1 + z) ^ C₁ * τ * Real.exp (Cp * ‖ζ‖ ^ 2 * (t : ℝ)) * n with hbE
  have hbE0 : 0 ≤ bE := by
    have : 0 ≤ (1 + z) ^ C₁ := Real.rpow_nonneg (by linarith) _
    rw [hbE]
    positivity
  have hEnorm : eLpNorm E (ENNReal.ofReal p) (reducedLaw Q) ≤ ENNReal.ofReal bE := by
    rw [← ENNReal.ofReal_toReal hEx.1.ne]
    exact ENNReal.ofReal_le_ofReal hEx.2
  -- the value term, present only for the transposed equation
  set bA : ℝ := C₂ * (1 + z) * Real.exp (Cq * ‖ζ‖ ^ 2 * (t : ℝ)) * n with hbA
  have hbA0 : 0 ≤ bA := by
    rw [hbA]
    have : 0 ≤ 1 + z := by linarith
    positivity
  have hAnorm : ENNReal.ofReal w * eLpNorm A (ENNReal.ofReal p) (reducedLaw Q) ≤
      ENNReal.ofReal (‖ζ‖ * bA) := by
    rcases ν with i | b
    · have hw' : w = 0 := hwdef
      simp [hw']
    cases b
    · have hw' : w = 0 := hwdef
      simp [hw']
    have hw' : w = ‖ζ‖ := hwdef
    rw [hw', ENNReal.ofReal_mul (norm_nonneg ζ)]
    refine mul_le_mul_right ?_ _
    set t' : ℝ≥0 := 7 * t / 8 with ht'
    have ht'R : (t' : ℝ) = 7 * (t : ℝ) / 8 := by rw [ht']; push_cast; ring
    have ht'pos : 0 < (t' : ℝ) := by rw [ht'R]; linarith
    have ht'le : (t' : ℝ) ≤ (t : ℝ) := by rw [ht'R]; linarith
    have hsplit : t' + t / 8 = t := by
      rw [ht']
      apply NNReal.eq
      push_cast
      ring
    have hUeq : Pdag ζ t' U₈ = U := by
      have h := (hP.transpose ζ).add (hP.forward ζ) t' (t / 8)
      rw [hsplit] at h
      rw [hUdef, hU₈def]
      change Pdag ζ t' (Pdag ζ (t / 8) (β ⟨0, by omega⟩)) = Pdag ζ t (β ⟨0, by omega⟩)
      rw [h]
      rfl
    have hc := (hcar Q ⟨0, by omega⟩ ζ (P ζ) (Pdag ζ) (hP.forward ζ) (hP.transpose ζ) U₈ hU₈
      t' ht'pos (Real.sqrt (t : ℝ)) x (Real.sqrt_le_sqrt ht'le))
    dsimp only at hc
    rw [hUeq] at hc
    have hballs : {y : Vec d | euclideanNorm (y - x) ≤ Real.sqrt (t : ℝ)} =ᵐ[volume] 𝓑 := by
      have h0 := volume_euclidean_sphere (d := d) (by omega) x (Real.sqrt (t : ℝ))
      rw [measure_eq_zero_iff_ae_notMem] at h0
      filter_upwards [h0] with y hy
      exact propext ⟨fun h => lt_of_le_of_ne h hy, fun h => le_of_lt h⟩
    have hAeq : (fun ω : FieldPair d => Real.sqrt
        (⨍ y in {y : Vec d | euclideanNorm (y - x) ≤ Real.sqrt (t : ℝ)},
          ‖U (translate y ω)‖ ^ 2)) = A := by
      funext ω
      rw [hA]
      exact congrArg Real.sqrt (setAverage_congr hballs)
    rw [hAeq] at hc
    rw [← ENNReal.ofReal_toReal hc.1.ne]
    refine ENNReal.ofReal_le_ofReal (hc.2.trans ?_)
    rw [hbA]
    have hz' : ‖ζ‖ * Real.sqrt (t' : ℝ) ≤ z :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht'le) (norm_nonneg _)
    have hexp : Cq * ‖ζ‖ ^ 2 * (t' : ℝ) ≤ Cq * ‖ζ‖ ^ 2 * (t : ℝ) :=
      mul_le_mul_of_nonneg_left ht'le (mul_nonneg hCq.le (sq_nonneg _))
    have h1z : 0 ≤ 1 + z := by linarith
    gcongr
  have hmain : eLpNorm F (ENNReal.ofReal p) (reducedLaw Q) ≤
      ENNReal.ofReal (Real.sqrt K₁ * (bE + ‖ζ‖ * bA)) := by
    have hsm : (fun ω => Real.sqrt K₁ * (E ω + w * A ω)) =
        Real.sqrt K₁ • (E + w • A) := by
      funext ω
      simp [smul_eq_mul]
    have h1 := eLpNorm_mono_ae (p := ENNReal.ofReal p) hFm hFle
    rw [hsm, eLpNorm_const_smul] at h1
    have h2 : eLpNorm (E + w • A) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal bE + ENNReal.ofReal (‖ζ‖ * bA) := by
      refine (eLpNorm_add_le hp1).trans ?_
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg hw0]
      exact add_le_add hEnorm hAnorm
    refine h1.trans ?_
    rw [Real.enorm_of_nonneg (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ENNReal.ofReal_add hbE0 (mul_nonneg (norm_nonneg _) hbA0)]
    exact mul_le_mul_right h2 _
  -- constants
  have hreal : Real.sqrt K₁ * (bE + ‖ζ‖ * bA) ≤
      C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * τ * n := by
    set X : ℝ := Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) with hX
    have hexpX : ∀ q : ℝ, q + 1 ≤ C →
        Real.exp (z ^ 2) * Real.exp (q * ‖ζ‖ ^ 2 * (t : ℝ)) ≤ X := by
      intro q hq
      rw [hX, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : (q + 1) * (‖ζ‖ ^ 2 * (t : ℝ)) ≤ C * (‖ζ‖ ^ 2 * (t : ℝ)) :=
        mul_le_mul_of_nonneg_right hq (mul_nonneg (sq_nonneg _) htpos.le)
      rw [hzsq]
      linear_combination this
    have hE' : bE ≤ C₁ * Real.exp (C₁ ^ 2 / 4) * X * τ * n := by
      have h1 := one_add_rpow_le_exp_sq hz0 hC₁0
      have h2 := hexpX Cp (by linarith)
      have h3 : (1 + z) ^ C₁ * Real.exp (Cp * ‖ζ‖ ^ 2 * (t : ℝ)) ≤
          Real.exp (C₁ ^ 2 / 4) * X := by
        refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg hC₁0 hτ0) hn0)
      rw [hbE]
      linear_combination h4
    have hA' : ‖ζ‖ * bA ≤ C₂ * Real.exp (2 ^ 2 / 4) * X * τ * n := by
      have hζz : ‖ζ‖ = z * τ := by
        rw [hz, mul_assoc, hτs, mul_one]
      have h1 : z * (1 + z) ≤ (1 + z) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith
      have h1' := h1.trans (one_add_rpow_le_exp_sq hz0 (by norm_num : (0 : ℝ) ≤ 2))
      have h2 := hexpX Cq (by linarith)
      have h3 : z * (1 + z) * Real.exp (Cq * ‖ζ‖ ^ 2 * (t : ℝ)) ≤
          Real.exp (2 ^ 2 / 4) * X := by
        refine (mul_le_mul_of_nonneg_right h1' (Real.exp_pos _).le).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg hC₂0 hτ0) hn0)
      have h5 : ‖ζ‖ * bA =
          C₂ * τ * n * (z * (1 + z) * Real.exp (Cq * ‖ζ‖ ^ 2 * (t : ℝ))) := by
        rw [hbA]
        conv_lhs => arg 1; rw [hζz]
        ring
      rw [h5]
      linear_combination h4
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hE' hA') (Real.sqrt_nonneg K₁)
    refine hsum.trans ?_
    have hA₀C : A₀ ≤ C := by linarith
    have hXτn : 0 ≤ X * τ * n := mul_nonneg (mul_nonneg (Real.exp_pos _).le hτ0) hn0
    have h6 := mul_le_mul_of_nonneg_right hA₀C hXτn
    rw [hA₀def] at h6
    linear_combination h6
  calc eLpNorm F (ENNReal.ofReal p) (reducedLaw Q)
      ≤ ENNReal.ofReal (Real.sqrt K₁ * (bE + ‖ζ‖ * bA)) := hmain
    _ ≤ ENNReal.ofReal (C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * τ * n) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * τ) *
          eLpNorm (U₈ : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) := by
        have hC00 := hC0.le
        rw [ENNReal.ofReal_mul (by positivity), hn, ENNReal.ofReal_toReal hU₈.ne]

end EinsteinFull
