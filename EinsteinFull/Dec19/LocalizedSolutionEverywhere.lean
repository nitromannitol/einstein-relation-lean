import EinsteinFull.Dec19.LocalizedPointValues
import EinsteinFull.Dec19.LocalizedSolutionProof
import EinsteinFull.Calculus.S5SemigroupSupport

/-!
# The localized solution has a measurable value at every point

A strongly continuous semigroup is determined by its generator graph: on the domain the map
`s ↦ P (t - s) (R s f)` has derivative zero, and the domain is dense. Hence a solution of the
spatial evolution equation is determined by the coefficients, the datum and the force. The
solution in the comparison of the evolved observables with the localized solution therefore is the
one whose value at every point is measurable for the field on the ball of radius `2ρ`.
-/

open MeasureTheory Filter
open scoped Topology NNReal ENNReal BigOperators

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull.Blueprint

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P R : ℝ≥0 → E →L[ℂ] E} {Gen : E → E → Prop}

/-- A strongly continuous semigroup applied to a convergent family at convergent times. -/
private theorem tendsto_semigroup_apply (hP : S5Semigroup P Gen) {α : Type*} {l : Filter α}
    {τ : α → ℝ≥0} {v : α → E} {t₀ T : ℝ≥0} {v₀ : E} (hτ : Tendsto τ l (𝓝 t₀))
    (hT : ∀ᶠ a in l, τ a ≤ T) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun a => P (τ a) (v a)) l (𝓝 (P t₀ v₀)) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ s : Set.Icc (0 : ℝ≥0) T, ‖P s‖ ≤ M := by
    refine banach_steinhaus fun f => ?_
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (hP.cont f).continuousOn
    exact ⟨M, fun s => hM s s.2⟩
  have h1 : Tendsto (fun a => P (τ a) (v a - v₀)) l (𝓝 0) := by
    have h0 : Tendsto (fun a => M * ‖v a - v₀‖) l (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hv).const_mul M
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hT] with a ha
    exact (P (τ a)).le_of_opNorm_le (hM ⟨τ a, zero_le, ha⟩) _
  have h2 : Tendsto (fun a => P (τ a) v₀) l (𝓝 (P t₀ v₀)) := ((hP.cont v₀).tendsto t₀).comp hτ
  have h := h1.add h2
  rw [zero_add] at h
  refine h.congr fun a => ?_
  rw [map_sub, sub_add_cancel]

/-- Two strongly continuous semigroups with the same generator graph are equal. -/
private theorem semigroup_unique (hP : S5Semigroup P Gen) (hR : S5Semigroup R Gen) : P = R := by
  have hdom : ∀ (t : ℝ≥0) (f g : E), Gen f g → P t f = R t f := by
    intro t f g hfg
    let σ : ℝ → ℝ≥0 := fun s => ((t : ℝ) - s).toNNReal
    let u : ℝ → E := fun s => P (σ s) (R s.toNNReal f)
    have hσ : Continuous σ := continuous_real_toNNReal.comp (continuous_const.sub continuous_id)
    have hσt : ∀ s : ℝ, 0 ≤ s → σ s ≤ t := fun s hs => by
      refine Real.toNNReal_le_iff_le_coe.2 ?_
      linarith
    have hRc : Continuous (fun s : ℝ => R s.toNNReal f) :=
      (hR.cont f).comp continuous_real_toNNReal
    have hcont : ContinuousOn u (Set.Icc 0 (t : ℝ)) := by
      intro s hs
      refine tendsto_semigroup_apply hP (T := t)
        ((hσ.tendsto s).mono_left nhdsWithin_le_nhds) ?_
        ((hRc.tendsto s).mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hσt r hr.1
    have hder : ∀ x ∈ Set.Ico (0 : ℝ) t, HasDerivWithinAt u 0 (Set.Ici x) x := by
      intro x hx
      set w := R x.toNNReal f with hw
      set wg := R x.toNNReal g with hwg
      have hGen : Gen w wg := hR.map_gen hfg x.toNNReal
      apply HasDerivWithinAt.Ici_of_Ioi
      apply (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mpr
      have he : Tendsto (fun s : ℝ => (s - x).toNNReal) (𝓝[>] x) (𝓝[>] (0 : ℝ≥0)) := by
        apply tendsto_nhdsWithin_iff.mpr
        constructor
        · have := (continuous_real_toNNReal.comp (continuous_sub_right x)).tendsto x
          simpa only [Function.comp_def, sub_self, Real.toNNReal_zero] using
            this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact Real.toNNReal_pos.mpr (sub_pos.mpr hs)
      have hlim : Tendsto (fun s : ℝ =>
          (((s - x).toNNReal : ℝ) : ℂ)⁻¹ • (R (s - x).toNNReal w - w) -
            (((s - x).toNNReal : ℝ) : ℂ)⁻¹ • (P (s - x).toNNReal w - w))
          (𝓝[>] x) (𝓝 0) := by
        have := (((hR.gen w wg).mpr hGen).comp he).sub (((hP.gen w wg).mpr hGen).comp he)
        rwa [sub_self] at this
      have h := tendsto_semigroup_apply hP (T := t)
        ((hσ.tendsto x).mono_left (nhdsWithin_le_nhds (s := Set.Ioi x)))
        (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact hσt s (hx.1.trans (le_of_lt hs))) hlim
      rw [map_zero] at h
      apply h.congr'
      have hlt : ∀ᶠ s in 𝓝[>] x, s < (t : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)
      filter_upwards [self_mem_nhdsWithin, hlt] with s hs hst
      change x < s at hs
      have hsx : 0 ≤ s - x := (sub_pos.mpr hs).le
      have h1 : R s.toNNReal f = R (s - x).toNNReal w := by
        rw [hw, ← ContinuousLinearMap.comp_apply, ← hR.add, ← Real.toNNReal_add hsx hx.1,
          sub_add_cancel]
      have h2 : P (σ x) w = P (σ s) (P (s - x).toNNReal w) := by
        rw [show P (σ s) (P (s - x).toNNReal w) = ((P (σ s)).comp (P (s - x).toNNReal)) w from rfl,
          ← hP.add]
        simp only [σ]
        rw [← Real.toNNReal_add (sub_nonneg.mpr hst.le) hsx]
        congr 3
        ring
      have h3 : u s - u x = P (σ s) (R (s - x).toNNReal w - P (s - x).toNNReal w) := by
        rw [map_sub, ← h1, ← h2]
      rw [slope_def_module, h3, ← smul_sub, sub_sub_sub_cancel_right, map_smul,
        Real.coe_toNNReal _ hsx, ← Complex.ofReal_inv, Complex.coe_smul]
    have h := constant_of_has_deriv_right_zero hcont hder (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
    have h0 : σ (t : ℝ) = 0 := by simp [σ]
    have h1 : σ 0 = t := by simp [σ]
    simp only [u, h0, h1, Real.toNNReal_coe, Real.toNNReal_zero, hP.zero, hR.zero,
      ContinuousLinearMap.id_apply] at h
    exact h.symm
  funext t
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨F, G, hFG, hF⟩ := hP.exists_gen_approx f
  have hP' := ((P t).continuous.tendsto f).comp hF
  have hR' := ((R t).continuous.tendsto f).comp hF
  refine tendsto_nhds_unique (hP'.congr' ?_) hR'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hdom t _ _ (hFG δ hδ)

end Uniqueness

/-- A solution of the spatial evolution equation is determined by the coefficients, the datum
and the force. -/
theorem spatialEvolution_unique {d : ℕ} (hd : 2 ≤ d) (b : FieldPair d) (ν : EndpointIndex d)
    (ζ : ℂ) {w w' : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d))}
    (hw : IsSpatialEvolution hd b ν ζ w) (hw' : IsSpatialEvolution hd b ν ζ w') : w = w' := by
  obtain ⟨S, Sdag, g, hS, hSd, hg, hws⟩ := hw
  obtain ⟨S', Sdag', g', hS', hSd', hg', hws'⟩ := hw'
  have h1 : S = S' := semigroup_unique
    (Gen := IsPhysicalComplexGeneratorPair b.1 (firstDir hd) ζ)
    ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2⟩ ⟨hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2⟩
  have h2 : Sdag = Sdag' := semigroup_unique
    (Gen := IsPhysicalComplexTransposeGeneratorPair b.1 (firstDir hd) ζ)
    ⟨hSd.1, hSd.2.1, hSd.2.2.1, hSd.2.2.2.1⟩ ⟨hSd'.1, hSd'.2.1, hSd'.2.2.1, hSd'.2.2.2.1⟩
  have h3 : g = g' := Lp.ext (hg.trans hg'.symm)
  funext t
  rw [hws t, hws' t, h1, h2, h3]

/-- The comparison of the evolved observables with the localized solution, where the solution has
a value at every point and each of these values is measurable for the field on the ball of radius
`2ρ` around the centre of the localization. -/
theorem localizedSolution_everywhere (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d)
    (χ : C(Vec d, ℝ)) (hχ : IsUnitCutoff χ) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
    ∀ P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsEvolutionPair hd Q P Pdag →
    ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 4 → ∀ t : ℝ≥0,
    ∃ G : Fin d → Lp ℂ 2 (reducedLaw Q),
      HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q)
        (uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) G ∧
      (∀ x : Vec d, ∀ᵐ ω ∂reducedLaw Q,
        IntegrableOn (fun y => ∑ j, ‖G j (translate y ω)‖ ^ 2) (openBall x 1) ∧
        ‖uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t (translate x ω)‖ +
            Real.sqrt (∫ y in openBall x 1, ∑ j, ‖G j (translate y ω)‖ ^ 2) ≤
          C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ))) ∧
      ∀ (ρ : ℝ), 1 ≤ ρ → ∀ x : Vec d,
        ∃ value : Vec d → FieldPair d → ℂ,
          (∀ y : Vec d,
            @Measurable _ _ (localSigma (openBall x (2 * ρ))) inferInstance (value y)) ∧
          ∀ᵐ ω ∂reducedLaw Q, ∃ (w : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)))
            (Gw : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
            IsSpatialEvolution hd (localizedPair χ ρ x ω) ν ζ w ∧
            IsPhysicalH1Graph volume (Or.inl rfl) (w t) Gw ∧
            (∀ y : Vec d,
              HasPointValue (fun z => initialDatumAtInfinity hd ν ζ + w t z) y (value y ω)) ∧
            ‖uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t (translate x ω) - value x ω‖ +
                Real.sqrt (∫ y in openBall x 1, ∑ j, ‖G j (translate y ω) - Gw j y‖ ^ 2) ≤
              C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ) - c * ρ ^ 2 / (1 + (t : ℝ))) := by
  obtain ⟨C, c, hC, hc, H⟩ := localizedSolution_proved d hd D χ hχ
  refine ⟨C, c, hC, hc, fun Q hQ β a μ hobs P Pdag hPP ν ζ hζ t => ?_⟩
  obtain ⟨G, hG, hb, hcmp⟩ := H Q hQ β a μ hobs P Pdag hPP ν ζ hζ t
  refine ⟨G, hG, hb, fun ρ hρ x => ?_⟩
  obtain ⟨value₀, -, h0⟩ := hcmp ρ hρ x
  obtain ⟨value, hvm, hv⟩ :=
    localized_point_value_everywhere d hd D χ hχ Q hQ ν ζ hζ t ρ hρ x
  refine ⟨value, hvm, ?_⟩
  filter_upwards [h0, hv] with ω ⟨w, Gw, hw, hGw, hval, hest⟩ ⟨w', hw', hpt⟩
  obtain rfl : w = w' := spatialEvolution_unique hd _ ν ζ hw hw'
  have he : value₀ ω = value x ω := tendsto_nhds_unique hval (hpt x)
  exact ⟨w, Gw, hw, hGw, hpt, he ▸ hest⟩

end EinsteinFull.Dec19
