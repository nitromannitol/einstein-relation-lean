import EinsteinFull.Dec19.FieldComparisonFlux
import EinsteinFull.Dec19.SourceAverageBound
import EinsteinFull.Calculus.C3SmoothedDuhamelClosureSupport

open MeasureTheory Set
open scoped NNReal

namespace EinsteinFull.Dec19
open EinsteinRelation

private theorem norm_star_field {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (f : Lp ℂ 2 (reducedLaw Q)) : ‖star f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star f), eLpNorm_star]

private theorem fieldPairing_eq_inner {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (f g : Lp ℂ 2 (reducedLaw Q)) : fieldPairing Q f g = inner ℂ (star g) f := by
  rw [fieldPairing_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star g] with ω hω
  rw [hω]
  simp [RCLike.inner_apply]

private theorem norm_fieldPairing_le {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (f g : Lp ℂ 2 (reducedLaw Q)) : ‖fieldPairing Q f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [fieldPairing_eq_inner]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_star_field Q, mul_comm]

private theorem fieldPairing_star_self {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (f : Lp ℂ 2 (reducedLaw Q)) : ‖fieldPairing Q f (star f)‖ = ‖f‖ ^ 2 := by
  rw [fieldPairing_eq_inner, star_star, inner_self_eq_norm_sq_to_K]
  simp

/-- The Gaussian average of a centered flux depends Lipschitz continuously on the field that
carries the flux. -/
private theorem exists_norm_smoothedFlux_sub_le {d : ℕ} (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (hβ : IsReducedDriftObservation Q hQ β) (ha : IsReducedCoefficientObservation Q a)
    (ν : EndpointIndex d) (ζ : ℂ) (s : ℝ) (hs : 0 < s) (j : Fin d) :
    ∃ K : ℝ, ∀ (U U' : Lp ℂ 2 (reducedLaw Q)) (G J G' J' : Fin d → Lp ℂ 2 (reducedLaw Q)),
      IsEndpointWeakFlux hd Q ν ζ a U G J → IsEndpointWeakFlux hd Q ν ζ a U' G' J' →
      ‖gaussianAverage hd Q s hs (centeredComplexLp Q (J j) - centeredComplexLp Q (J' j))‖ ≤
        K * ‖U - U'‖ := by
  obtain ⟨K, hK, h⟩ := exists_smoothedFlux_pairing hd D Q hQ β a hβ ha ν s hs j
  refine ⟨(1 + ‖ζ‖) * K, fun U U' G J G' J' hw hw' => ?_⟩
  set X := gaussianAverage hd Q s hs (centeredComplexLp Q (J j) - centeredComplexLp Q (J' j))
    with hX
  have hsub : X = gaussianAverage hd Q s hs (centeredComplexLp Q (J j)) -
      gaussianAverage hd Q s hs (centeredComplexLp Q (J' j)) :=
    (homogeneousAverageCLM Q ⟨0, by omega⟩ s hs 0).map_sub _ _
  obtain ⟨A₁, A₂, h₁, h₂, he⟩ := h (star X)
  rw [norm_star_field Q] at h₁ h₂
  have hpair : fieldPairing Q X (star X) =
      fieldPairing Q (U - U') A₁ + ζ * fieldPairing Q (U - U') A₂ := by
    have e := he ζ U G J hw
    have e' := he ζ U' G' J' hw'
    conv_lhs => arg 1; arg 2; rw [hsub]
    simp only [map_sub, sub_apply]
    rw [e, e']
    ring
  have hsq : ‖X‖ ^ 2 ≤ (1 + ‖ζ‖) * K * ‖U - U'‖ * ‖X‖ := by
    rw [← fieldPairing_star_self Q X, hpair]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have b₁ : ‖fieldPairing Q (U - U') A₁‖ ≤ ‖U - U'‖ * (K * ‖X‖) :=
      (norm_fieldPairing_le Q _ _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
    have b₂ : ‖fieldPairing Q (U - U') A₂‖ ≤ ‖U - U'‖ * (K * ‖X‖) :=
      (norm_fieldPairing_le Q _ _).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
    refine (add_le_add b₁ (mul_le_mul_of_nonneg_left b₂ (norm_nonneg ζ))).trans_eq ?_
    ring
  rcases (norm_nonneg X).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (add_nonneg zero_le_one (norm_nonneg _)) hK) (norm_nonneg _)
  · rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq h0

/-- The source of the integral identity between an evolved field and its homogenized evolution is
integrable in time. -/
theorem weak_duhamel_integrableOn {d : ℕ} (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)) (hobs : IsObservationTriple Q hQ β a μ)
    (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (hPair : IsEvolutionPair hd Q P Pdag) (ν : EndpointIndex d) (ζ : ℂ)
    (G J : ℝ≥0 → Fin d → Lp ℂ 2 (reducedLaw Q))
    (hflux : ∀ t : ℝ≥0, 0 < (t : ℝ) → IsEndpointWeakFlux hd Q ν ζ a
      (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) (G t) (J t))
    (T : ℝ) (hT : 0 < T)
    (B : ℝ) (hB : ∀ t : ℝ≥0, 0 < (t : ℝ) → (t : ℝ) ≤ T → ∀ (j : Fin d) (s : ℝ≥0),
      ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J t j))‖ ≤ B)
    (S : ℝ → Lp ℂ 2 (reducedLaw Q))
    (hS : ∀ r : ℝ, 0 < r → ∀ hr : r < T, S r =
      (1 / 2 : ℂ) • ∑ j : Fin d,
          homogeneousDerivativeAverage Q ⟨0, by omega⟩ (T - r) (sub_pos.mpr hr)
            ((endpointDriftSign ν : ℂ) * ζ) 1 (fun _ => j)
            (centeredComplexLp Q (J r.toNNReal j)) +
        c4EndpointSourceCoefficient ν ζ •
          homogeneousAverage Q ⟨0, by omega⟩ (T - r) (sub_pos.mpr hr)
            ((endpointDriftSign ν : ℂ) * ζ)
            (centeredComplexLp Q (J r.toNNReal ⟨0, by omega⟩))) :
    IntegrableOn S (Ioo 0 T) := by
  have hΛ : 1 ≤ D.ellipticity := Q.ellipticity_parameter
  obtain ⟨C, hC, hsource⟩ := exists_norm_derivative_add_homogeneousAverage_le d hd D.ellipticity hΛ
  set w : ℂ := (endpointDriftSign ν : ℂ) * ζ with hwdef
  set c : ℂ := c4EndpointSourceCoefficient ν ζ with hcdef
  have hcw : ‖c‖ ≤ ‖w‖ := by
    rcases ν with i | b
    · simp [hwdef, hcdef, c4EndpointSourceCoefficient, endpointDriftSign]
    · cases b <;> simp [hwdef, hcdef, c4EndpointSourceCoefficient, endpointDriftSign]
  -- The source operator at time `u`, applied to a family `F`.
  set Φ : (Fin d → Lp ℂ 2 (reducedLaw Q)) → ℝ → Lp ℂ 2 (reducedLaw Q) := fun F u =>
    if hu : 0 < u then
      (1 / 2 : ℂ) • ∑ j : Fin d,
          homogeneousDerivativeAverage Q ⟨0, by omega⟩ u hu w 1 (fun _ => j) (F j) +
        c • homogeneousAverage Q ⟨0, by omega⟩ u hu w (F ⟨0, by omega⟩)
    else 0 with hΦdef
  have hΦ : ∀ F (u : ℝ) (hu : 0 < u), Φ F u =
      (1 / 2 : ℂ) • ∑ j : Fin d,
          homogeneousDerivativeAverage Q ⟨0, by omega⟩ u hu w 1 (fun _ => j) (F j) +
        c • homogeneousAverage Q ⟨0, by omega⟩ u hu w (F ⟨0, by omega⟩) :=
    fun F u hu => dite_eq_left hu
  have hΦsub : ∀ F F' (u : ℝ), 0 < u → Φ (F - F') u = Φ F u - Φ F' u := by
    intro F F' u hu
    simp only [hΦ _ u hu,
      ← Blueprint.UnforcedIdentification.homogeneousDerivativeAverageCLM_apply,
      ← homogeneousAverageCLM_apply, Pi.sub_apply, map_sub, Finset.sum_sub_distrib, smul_sub]
    abel
  have hb := fun F => hsource D.dependenceRange Q w c hcw F (Φ F) (hΦ F)
  set F : ℝ → Fin d → Lp ℂ 2 (reducedLaw Q) :=
    fun r j => centeredComplexLp Q (J r.toNNReal j) with hFdef
  have hSΦ : ∀ r ∈ Ioo (0 : ℝ) T, S r = Φ (F r) (T - r) := by
    intro r hr
    rw [hS r hr.1 hr.2, hΦ (F r) (T - r) (sub_pos.mpr hr.2)]
  -- `B` bounds every Gaussian average of each component of `F`.
  have havg : ∀ r ∈ Ioo (0 : ℝ) T, ∀ (j : Fin d) (s : ℝ) (hs : 0 < s),
      ‖gaussianAverage hd Q s hs (F r j)‖ ≤ B := by
    intro r hr j s hs
    have hr' : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr.1.le
    have key : ∀ x : ℝ≥0, ∀ hx : 0 < (x : ℝ), ‖gaussianAverage hd Q x hx (F r j)‖ ≤ B := by
      intro x hx
      have := hB r.toNNReal (by rw [hr']; exact hr.1) (by rw [hr']; exact hr.2.le) j x
      rwa [gaussianSemigroup, dite_eq_left hx] at this
    exact key ⟨s, hs.le⟩ hs
  have hB0 : 0 ≤ B :=
    (norm_nonneg _).trans (havg (T / 2) ⟨by linarith, by linarith⟩ ⟨0, by omega⟩ 1 one_pos)
  have hsq : ∀ r ∈ Ioo (0 : ℝ) T, ∀ (s : ℝ) (hs : 0 < s),
      Real.sqrt (∑ j : Fin d, ‖gaussianAverage hd Q s hs (F r j)‖ ^ 2) ≤
        Real.sqrt d * B := by
    intro r hr s hs
    rw [← Real.sqrt_sq hB0, ← Real.sqrt_mul (Nat.cast_nonneg d)]
    refine Real.sqrt_le_sqrt ?_
    refine (Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (havg r hr j s hs) 2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : 0 ≤ Real.sqrt d * B := mul_nonneg (Real.sqrt_nonneg _) hB0
  have hexp : ∀ u : ℝ, u ≤ T →
      Real.exp (C * ‖w‖ ^ 2 * u) ≤ Real.exp (C * ‖w‖ ^ 2 * T) := fun u hu =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (mul_nonneg hC.le (sq_nonneg _)))
  -- Continuity in time of the evolved field.
  have hU : Continuous fun r : ℝ =>
      indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ r.toNNReal :=
    (EndpointLocalization.continuous_indexed hd Q ν ζ (P ζ) (Pdag ζ) β a μ
      (hPair.forward ζ) (hPair.transpose ζ)).comp continuous_real_toNNReal
  have hcont : ContinuousOn S (Ioo 0 T) := by
    intro r₀ hr₀
    refine ContinuousAt.continuousWithinAt ?_
    set v₀ := T - r₀ with hv₀def
    have hv₀ : 0 < v₀ := sub_pos.mpr hr₀.2
    have hv₀4 : 0 < v₀ / 4 := by positivity
    choose K hK using fun j : Fin d => exists_norm_smoothedFlux_sub_le hd D Q hQ β a
      hobs.drift hobs.coefficient ν ζ (v₀ / 4) hv₀4 j
    set M₁ := C * (v₀ / 2) ^ (-(3 / 2 : ℝ)) * Real.exp (C * ‖w‖ ^ 2 * T) *
      (Real.sqrt d * B) with hM₁
    set M₂ := C * Real.exp (C * ‖w‖ ^ 2 * v₀) * v₀ ^ (-(1 / 2 : ℝ)) with hM₂
    set ΔU : ℝ → ℝ := fun r => ‖indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ r.toNNReal -
      indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ r₀.toNNReal‖ with hΔU
    set g : ℝ → ℝ := fun r => M₁ * |r - r₀| +
      M₂ * Real.sqrt (∑ j : Fin d, (K j * ΔU r) ^ 2) with hgdef
    have hg : Filter.Tendsto g (nhds r₀) (nhds 0) := by
      have hgc : Continuous g := by
        have hΔ : Continuous ΔU := (hU.sub continuous_const).norm
        rw [hgdef]
        fun_prop
      have h0 : g r₀ = 0 := by simp [hgdef, hΔU]
      simpa only [h0] using hgc.tendsto r₀
    have hev : ∀ᶠ r in nhds r₀, ‖S r - S r₀‖ ≤ g r := by
      have hδ : 0 < min r₀ (v₀ / 2) := lt_min hr₀.1 (by positivity)
      filter_upwards [Metric.ball_mem_nhds r₀ hδ] with r hr
      rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hr
      obtain ⟨h1, h2⟩ := hr
      rw [abs_lt] at h1 h2
      have hrI : r ∈ Ioo (0 : ℝ) T :=
        ⟨by linarith [h1.1], by linarith [h2.2]⟩
      have hstep : ∀ v h : ℝ, v₀ / 2 ≤ v → 0 ≤ h → v + h ≤ T →
          ‖Φ (F r) (v + h) - Φ (F r) v‖ ≤ M₁ * h := by
        intro v h hv hh hvh
        have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
        refine ((hb (F r) v hv').2 h hh).trans ?_
        have hp : v ^ (-(3 / 2 : ℝ)) ≤ (v₀ / 2) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hv (by norm_num)
        have h8 := hsq r hrI (v / 8) (by positivity)
        rw [hM₁]
        calc _ ≤ C * h * (v₀ / 2) ^ (-(3 / 2 : ℝ)) * Real.exp (C * ‖w‖ ^ 2 * T) *
              (Real.sqrt d * B) := by
              gcongr
          _ = _ := by ring
      have hfirst : ‖Φ (F r) (T - r) - Φ (F r) v₀‖ ≤ M₁ * |r - r₀| := by
        rcases le_total r r₀ with h | h
        · have e : T - r = v₀ + (r₀ - r) := by rw [hv₀def]; ring
          rw [e, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
          exact hstep v₀ (r₀ - r) (by linarith) (sub_nonneg.mpr h) (by linarith [hrI.1])
        · have e : v₀ = (T - r) + (r - r₀) := by rw [hv₀def]; ring
          rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr h)]
          have := hstep (T - r) (r - r₀) (by linarith [h2.2]) (sub_nonneg.mpr h)
            (by linarith [hr₀.1])
          rwa [← e] at this
      have hsecond : ‖Φ (F r) v₀ - Φ (F r₀) v₀‖ ≤
          M₂ * Real.sqrt (∑ j : Fin d, (K j * ΔU r) ^ 2) := by
        rw [← hΦsub _ _ _ hv₀]
        refine ((hb (F r - F r₀) v₀ hv₀).1).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2))
          (mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) (Real.rpow_nonneg hv₀.le _))
        have hpos : ∀ x ∈ Ioo (0 : ℝ) T, 0 < ((x.toNNReal : ℝ≥0) : ℝ) := fun x hx => by
          rw [Real.coe_toNNReal x hx.1.le]; exact hx.1
        exact hK j _ _ _ _ _ _ (hflux _ (hpos r hrI)) (hflux _ (hpos r₀ hr₀))
      rw [hSΦ r hrI, hSΦ r₀ hr₀, ← hv₀def]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (Φ (F r) v₀) _).trans
        (add_le_add hfirst hsecond)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hev hg)
  -- The bound `(T - r)^(-1/2)`.
  set M := C * Real.exp (C * ‖w‖ ^ 2 * T) * (Real.sqrt d * B) with hMdef
  have hbound : ∀ r ∈ Ioo (0 : ℝ) T, ‖S r‖ ≤ M * (T - r) ^ (-(1 / 2 : ℝ)) := by
    intro r hr
    have hv : 0 < T - r := sub_pos.mpr hr.2
    rw [hSΦ r hr]
    refine ((hb (F r) (T - r) hv).1).trans ?_
    have h4 := hsq r hr ((T - r) / 4) (by positivity)
    have he := hexp (T - r) (by linarith [hr.1])
    have hp : 0 ≤ (T - r) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hv.le _
    rw [hMdef]
    calc _ ≤ C * Real.exp (C * ‖w‖ ^ 2 * T) * (T - r) ^ (-(1 / 2 : ℝ)) *
          (Real.sqrt d * B) := by gcongr
      _ = _ := by ring
  have hpow : IntegrableOn (fun r : ℝ => (T - r) ^ (-(1 / 2 : ℝ))) (Ioo 0 T) := by
    have h : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 T :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h' := (h.comp_sub_left T).symm
    rw [sub_zero, sub_self] at h'
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp h'
  refine Integrable.mono' (hpow.const_mul M) (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hbound)

end EinsteinFull.Dec19
