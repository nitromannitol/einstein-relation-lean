import EinsteinFull.Dec19.LocalizedEvolution

/-!
# Point values of the localized evolution at every point

For the localized field the evolution of the initial datum has a continuous representative at
every positive time, and also at time zero. Its value at any point `y` is the limit of the averages
over small balls around `y`. Since these averages depend measurably on the `L²` class of the
evolution, and this class is measurable for the field on the ball of radius `2ρ` around the centre,
the value at every point is measurable for that field.
-/

open MeasureTheory Filter
open scoped Topology NNReal ENNReal BigOperators

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- The solution for the localized coefficients has a value at every point `y`, and this value is
measurable for the field on the ball of radius `2ρ` around the centre of the localization. -/
theorem localized_point_value_everywhere (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d)
    (χ : C(Vec d, ℝ)) (hχ : IsUnitCutoff χ)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (ν : EndpointIndex d) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 4) (t : ℝ≥0) (ρ : ℝ) (hρ : 1 ≤ ρ) (x : Vec d) :
    ∃ value : Vec d → FieldPair d → ℂ,
      (∀ y : Vec d,
        @Measurable _ _ (localSigma (openBall x (2 * ρ))) inferInstance (value y)) ∧
      ∀ᵐ ω ∂reducedLaw Q, ∃ w : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)),
        IsSpatialEvolution hd (localizedPair χ ρ x ω) ν ζ w ∧
        ∀ y : Vec d,
          HasPointValue (fun z => initialDatumAtInfinity hd ν ζ + w t z) y (value y ω) := by
  obtain ⟨Λ, F₀, M, hΛ, hF₀, hae⟩ := reducedLaw_ae_bounds d D
  obtain ⟨M', hM'⟩ := localizedPair_smooth hχ M F₀
  obtain ⟨C₁, N₁, -, hC1⟩ := clr_det_C1 d Λ hΛ M'
  set B : ℝ := d * (|M' 1| * Real.sqrt d) + 4 * (F₀ + 1) + 4 with hB
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  set χc : C(Vec d, ℝ) := locCutoff χ ρ x with hχc
  set O : Set (Vec d) := openBall x (2 * ρ) with hO
  have hχO : ∀ y, y ∉ O → χc y = 0 := fun y hy => locCutoff_eq_zero hχ hρ0 x y hy
  set c : ℂ := initialDatumAtInfinity hd ν ζ with hcdef
  let : MeasurableSpace (Lp ℂ 2 (volume : Measure (Vec d))) := borel _
  let : BorelSpace (Lp ℂ 2 (volume : Measure (Vec d))) := ⟨rfl⟩
  -- The datum, cut to a bounded function supported in the ball of radius `2ρ`.
  let g : FieldPair d → Lp ℂ 2 (volume : Measure (Vec d)) := fun b =>
    (memLp_datumCut hd ν ζ B ρ x b).toLp (datumCut hd ν ζ B ρ x b)
  have hg : Measurable g := measurable_toLp_two _ (measurable_datumCut hd ν ζ B ρ x) _
  -- The evolution, as a measurable function of the retained field.
  obtain ⟨P, Pdag, hP, -, hPm, hPdm⟩ :=
    Blueprint.short_time_clock_retained_physical_evolution χc O hχO Λ hΛ (firstDir hd) ζ
  set G : Set (FieldPair d) :=
    {ω | ∀ y, S5Elliptic ((ForcedLocality.retainedPair χc ω).1 y) Λ} with hG
  let U : G → ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Vec d)) := fun ω =>
    match ν with
    | .inr true => Pdag ω
    | _ => P ω
  classical
  let V : FieldPair d → Lp ℂ 2 (volume : Measure (Vec d)) := fun ω =>
    if h : ω ∈ G then U ⟨ω, h⟩ t (g (ForcedLocality.retainedPair χc ω)) else 0
  have hV : @Measurable _ _ (localSigma O) (borel _) V := by
    have hret := ForcedLocality.measurable_retainedPair χc O hχO
    have hGm : @MeasurableSet _ (localSigma O) G :=
      (isClosed_elliptic_fields Λ hΛ).measurableSet.preimage hret
    let : MeasurableSpace (FieldPair d) := localSigma O
    have hdata : Measurable (fun ω : G => (ω, (t, g (ForcedLocality.retainedPair χc ω.1)))) :=
      measurable_id.prodMk (measurable_const.prodMk
        (hg.comp (hret.comp measurable_subtype_coe)))
    have hU : Measurable (fun ω : G => U ω t (g (ForcedLocality.retainedPair χc ω.1))) := by
      rcases ν with i | b
      · exact hPm.comp hdata
      · cases b
        · exact hPm.comp hdata
        · exact hPdm.comp hdata
    exact Measurable.dite (s := G) hU measurable_const hGm
  -- The averages over small balls around a point `y`.
  set rad : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hrad
  have hrad0 : ∀ n, 0 < rad n := fun n => by rw [hrad]; positivity
  set A : Vec d → ℕ → FieldPair d → ℂ :=
    fun y n ω => ⨍ z in openBall y (rad n), (c + V ω z) with hA
  set value : Vec d → FieldPair d → ℂ := fun y ω =>
    ((limsup (fun n => (A y n ω).re) atTop : ℝ) : ℂ) +
      ((limsup (fun n => (A y n ω).im) atTop : ℝ) : ℂ) * Complex.I with hvalue
  have hAm : ∀ y n, @Measurable _ _ (localSigma O) _ (A y n) := by
    intro y n
    have hm := (isOpen_openBall y (rad n)).measurableSet
    have htop := (volume_openBall_lt_top y (rad n)).ne
    set e := indicatorConstLp 2 hm htop (1 : ℂ) with he
    have hcont : Continuous (fun f : Lp ℂ 2 (volume : Measure (Vec d)) =>
        ((volume : Measure (Vec d)).real (openBall y (rad n)))⁻¹ •
          ((volume : Measure (Vec d)).real (openBall y (rad n)) • c + inner ℂ e f)) := by
      fun_prop
    have heq : A y n = (fun f : Lp ℂ 2 (volume : Measure (Vec d)) =>
        ((volume : Measure (Vec d)).real (openBall y (rad n)))⁻¹ •
          ((volume : Measure (Vec d)).real (openBall y (rad n)) • c + inner ℂ e f)) ∘ V := by
      funext ω
      have hcst : Integrable (fun _ : Vec d => c)
          ((volume : Measure (Vec d)).restrict (openBall y (rad n))) := integrableOn_const htop
      have hint : Integrable (fun z => V ω z)
          ((volume : Measure (Vec d)).restrict (openBall y (rad n))) := by
        have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict (openBall y (rad n))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBall_lt_top y (rad n)⟩
        exact ((Lp.memLp (V ω)).restrict _).integrable one_le_two
      simp only [hA, Function.comp_apply, setAverage_eq]
      rw [integral_add hcst hint, setIntegral_const,
        he, MeasureTheory.L2.inner_indicatorConstLp_one]
    rw [heq]
    exact hcont.measurable.comp hV
  have hvm : ∀ y, @Measurable _ _ (localSigma O) inferInstance (value y) := by
    intro y
    let : MeasurableSpace (FieldPair d) := localSigma O
    have hre : Measurable (fun ω => limsup (fun n => (A y n ω).re) atTop) :=
      Measurable.limsup fun n => Complex.measurable_re.comp (hAm y n)
    have him : Measurable (fun ω => limsup (fun n => (A y n ω).im) atTop) :=
      Measurable.limsup fun n => Complex.measurable_im.comp (hAm y n)
    exact (Complex.measurable_ofReal.comp hre).add
      ((Complex.measurable_ofReal.comp him).mul_const Complex.I)
  refine ⟨value, hvm, ?_⟩
  filter_upwards [hae Q hQ] with ω ⟨hell, hsm, ha, hμ⟩
  set b : FieldPair d := localizedPair χ ρ x ω with hb
  have hbell : IsElliptic Λ b.1 := localizedPair_elliptic hχ hΛ hell ρ x
  have hbsm : IsSmoothWithBounds M' b := hM' ω hsm ha hμ ρ hρ x
  have hbS5 : ∀ y, S5Elliptic (b.1 y) Λ := s5Elliptic_of_isElliptic hΛ hbell
  have hmem : ω ∈ G := hbS5
  -- The localized field is bounded by one more than the bound of the field.
  have hba : ∀ y i j, |b.1 y i j| ≤ F₀ + 1 := by
    intro y i j
    have hs : 0 ≤ χc y ∧ χc y ≤ 1 := hχ.mem_unit _
    have hone : |(1 : Mat d) i j| ≤ 1 := by
      rw [Matrix.one_apply]
      split <;> simp
    have hval : b.1 y i j = χc y * ω.1 y i j + (1 - χc y) * (1 : Mat d) i j := rfl
    rw [hval]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (ha y i j)
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hs.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1])).trans hone
  have hbμ : ∀ y, |b.2 y| ≤ F₀ + 1 := by
    intro y
    have hs : 0 ≤ χc y ∧ χc y ≤ 1 := hχ.mem_unit _
    have hval : b.2 y = χc y * ω.2 y + (1 - χc y) := rfl
    rw [hval]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hμ y)
    · rw [abs_of_nonneg (sub_nonneg.2 hs.2)]
      linarith [hs.1]
  -- For the localized field the cut does not change the datum.
  have hdatum : ∀ y, datumCut hd ν ζ B ρ x b y = datumExcess hd ν ζ b y := by
    intro y
    have hbound : ‖datumExcess hd ν ζ b y‖ ≤ B :=
      norm_datumExcess_le hd ν hζ hbsm hba hbμ y
    unfold datumCut
    split
    · rfl
    · rename_i h
      have hy : 2 * ρ ≤ ‖y - x‖ := not_lt.1 fun hlt => h ⟨hbound, hlt⟩
      refine (datumExcess_eq_zero hd ν ζ ?_).symm
      filter_upwards [locCutoff_eventually_zero hχ hρ0
        (hy.trans (norm_le_euclideanNorm_vec _))] with z hz
      have hz' : χc z = 0 := hz
      constructor
      · change χc z • ω.1 z + (1 - χc z) • (1 : Mat d) = 1
        rw [hz']
        simp
      · change χc z * ω.2 z + (1 - χc z) = 1
        rw [hz']
        simp
  have hgae : (g b : Vec d → ℂ) =ᵐ[volume] datumExcess hd ν ζ b :=
    (memLp_datumCut hd ν ζ B ρ x b).coeFn_toLp.trans (Eventually.of_forall hdatum)
  set ωG : G := ⟨ω, hmem⟩ with hωG
  have hPb : IsPhysicalComplexSemigroup b.1 (firstDir hd) ζ (P ωG) := (hP ωG).1
  have hPdb : IsPhysicalComplexTransposeSemigroup b.1 (firstDir hd) ζ (P ωG) (Pdag ωG) :=
    (hP ωG).2
  set w : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) := fun s => U ωG s (g b) with hw
  have hspat : IsSpatialEvolution hd b ν ζ w := by
    refine ⟨P ωG, Pdag ωG, g b, hPb, hPdb, hgae, fun s => ?_⟩
    rcases ν with i | q
    · rfl
    · cases q <;> rfl
  -- The evolution at time `t` has a continuous representative.
  have hrep : ∃ u : Vec d → ℂ, Continuous u ∧ u =ᵐ[volume] (w t : Vec d → ℂ) := by
    rcases eq_or_lt_of_le (zero_le (a := t)) with ht | ht
    · refine ⟨datumExcess hd ν ζ b, continuous_datumExcess hd ν ζ hbsm.1.1, ?_⟩
      have h0 : w t = g b := by
        have hP0 : P ωG 0 (g b) = g b := by rw [hPb.1]; rfl
        have hPd0 : Pdag ωG 0 (g b) = g b := by rw [hPdb.1]; rfl
        rw [← ht]
        rcases ν with i | q
        · exact hP0
        · cases q
          · exact hP0
          · exact hPd0
      rw [h0]
      exact hgae.symm
    · have hUmem : U ωG ∈ [P ωG, Pdag ωG] := by
        rcases ν with i | q
        · exact List.mem_cons_self ..
        · cases q
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      obtain ⟨u, hu, hue, -⟩ := hC1 b hbell hbsm (firstDir hd) ζ hζ (P ωG) (Pdag ωG) hPb hPdb
        (U ωG) hUmem t (by exact_mod_cast ht) (g b)
      exact ⟨u, hu.continuous, hue⟩
  obtain ⟨u, hu, hue⟩ := hrep
  set v : Vec d → ℂ := fun y => c + u y with hv
  have hvc : Continuous v := continuous_const.add hu
  have hvae : (fun y => c + w t y) =ᵐ[volume] v := by
    filter_upwards [hue] with y hy
    simp only [hv, hy]
  -- The value at every point is the limit of the averages, hence equal to `value`.
  have hpoint : ∀ y, HasPointValue (fun z => c + w t z) y (v y) := fun y =>
    hasPointValue_of_ae_continuous hvc hvae y
  have hVw : V ω = w t := by
    simp only [V, dif_pos hmem]
    rfl
  have hlim : ∀ y, Tendsto (fun n => A y n ω) atTop (𝓝 (v y)) := by
    intro y
    have h0 : Tendsto rad atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall hrad0⟩
    have h1 := Tendsto.comp (hpoint y) h0
    simp only [hA, hVw]
    exact h1
  have hval : ∀ y, value y ω = v y := by
    intro y
    have hre := ((Complex.continuous_re.tendsto _).comp (hlim y)).limsup_eq
    have him := ((Complex.continuous_im.tendsto _).comp (hlim y)).limsup_eq
    simp only [Function.comp_def] at hre him
    simp only [hvalue, hre, him]
    exact Complex.re_add_im _
  exact ⟨w, hspat, fun y => hval y ▸ hpoint y⟩

end EinsteinFull.Dec19
