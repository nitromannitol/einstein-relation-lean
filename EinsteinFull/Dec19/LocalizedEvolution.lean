import EinsteinFull.Dec19.LocalizedField
import EinsteinFull.Dec19.AdjointBoundedData
import EinsteinFull.Dec19.AdjointForwardData
import EinsteinFull.Calculus.C1ShortTimeClockEndpointProjection
import EinsteinFull.Calculus.CLDeterministicPointKernel

/-!
# The evolution of the localized field

For the localized field the initial datum minus its value at infinity is bounded with compact
support. Its evolution is therefore defined in `L²`, is bounded uniformly in the scale and the
centre, and has a value at the centre which is measurable for the field on the ball of radius `2ρ`.
-/

open MeasureTheory Filter
open scoped Topology NNReal ENNReal BigOperators

namespace EinsteinFull.Dec19

open EinsteinRelation

variable {d : ℕ}

/-- The initial datum minus its value at infinity. -/
noncomputable def datumExcess (hd : 2 ≤ d) (ν : EndpointIndex d) (ζ : ℂ) (b : FieldPair d)
    (y : Vec d) : ℂ :=
  spatialInitialDatum hd b ν ζ y - initialDatumAtInfinity hd ν ζ

theorem norm_initialDatumAtInfinity_le (hd : 2 ≤ d) (ν : EndpointIndex d) (ζ : ℂ) :
    ‖initialDatumAtInfinity hd ν ζ‖ ≤ ‖ζ‖ := by
  rcases ν with i | b
  · simp only [initialDatumAtInfinity]
    split <;> simp
  · cases b <;> simp [initialDatumAtInfinity]

theorem measurable_datumExcess (hd : 2 ≤ d) (ν : EndpointIndex d) (ζ : ℂ) :
    Measurable (fun p : FieldPair d × Vec d => datumExcess hd ν ζ p.1 p.2) := by
  have hder (j i : Fin d) : Measurable (fun p : FieldPair d × Vec d =>
      coordinateDerivative j (fun z => p.1.1 z j i) p.2) :=
    measurable_fderiv_apply_const_with_param ℝ
      (f := fun (b : FieldPair d) (z : Vec d) => b.1 z j i)
      (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
        |>.matrix_elem j i) (unitVector j)
  have hsum (i : Fin d) : Measurable (fun p : FieldPair d × Vec d =>
      (((1 / 2 : ℝ) * ∑ j, coordinateDerivative j (fun z => p.1.1 z j i) p.2 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp
      ((Finset.measurable_sum _ fun j _ => hder j i).const_mul (1 / 2 : ℝ))
  have h1 : Continuous (fun p : FieldPair d × Vec d => p.1.1 p.2) := by fun_prop
  have h2 : Continuous (fun p : FieldPair d × Vec d => (p.1.2 p.2 : ℂ)) := by fun_prop
  unfold datumExcess
  refine Measurable.sub ?_ measurable_const
  rcases ν with i | b
  · exact (hsum i).add ((Complex.continuous_ofReal.comp
      (h1.matrix_elem (firstDir hd) i)).measurable.const_mul ζ)
  · cases b
    · exact h2.measurable.const_mul ζ
    · exact hsum (firstDir hd)

theorem continuous_datumExcess (hd : 2 ≤ d) (ν : EndpointIndex d) (ζ : ℂ) {b : FieldPair d}
    (hb : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun z => b.1 z i j)) :
    Continuous (datumExcess hd ν ζ b) := by
  have hder (j i : Fin d) : Continuous (coordinateDerivative j (fun z => b.1 z j i)) :=
    ((hb j i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hsum (i : Fin d) : Continuous (fun y =>
      (((1 / 2 : ℝ) * ∑ j, coordinateDerivative j (fun z => b.1 z j i) y : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_finsetSum _ fun j _ => hder j i))
  unfold datumExcess
  refine Continuous.sub ?_ continuous_const
  rcases ν with i | c
  · exact (hsum i).add (continuous_const.mul
      (Complex.continuous_ofReal.comp (hb (firstDir hd) i).continuous))
  · cases c
    · exact continuous_const.mul (Complex.continuous_ofReal.comp b.2.continuous)
    · exact hsum (firstDir hd)

/-- Where the field is the identity and the clock is one, the datum is its value at infinity. -/
theorem datumExcess_eq_zero (hd : 2 ≤ d) (ν : EndpointIndex d) (ζ : ℂ) {b : FieldPair d}
    {y : Vec d} (h : ∀ᶠ z in 𝓝 y, b.1 z = 1 ∧ b.2 z = 1) : datumExcess hd ν ζ b y = 0 := by
  have hy := h.self_of_nhds
  have hder (j i : Fin d) : coordinateDerivative j (fun z => b.1 z j i) y = 0 := by
    have he : (fun z => b.1 z j i) =ᶠ[𝓝 y] fun _ => (1 : Mat d) j i := by
      filter_upwards [h] with z hz
      rw [hz.1]
    unfold coordinateDerivative
    rw [he.fderiv_eq]
    simp
  unfold datumExcess
  rcases ν with i | c
  · simp only [spatialInitialDatum, initialDatumAtInfinity, hder, hy.1, Matrix.one_apply]
    by_cases hi : i = firstDir hd
    · subst hi
      simp
    · rw [if_neg hi, if_neg (Ne.symm hi)]
      simp
  · cases c
    · simp [spatialInitialDatum, initialDatumAtInfinity, hy.2]
    · simp [spatialInitialDatum, initialDatumAtInfinity, hder]

theorem norm_datumExcess_le (hd : 2 ≤ d) (ν : EndpointIndex d) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 4)
    {M : ℕ → ℝ} {F : ℝ} {b : FieldPair d} (hb : IsSmoothWithBounds M b)
    (ha : ∀ y i j, |b.1 y i j| ≤ F) (hμ : ∀ y, |b.2 y| ≤ F) (y : Vec d) :
    ‖datumExcess hd ν ζ b y‖ ≤ d * (|M 1| * Real.sqrt d) + 4 * F + 4 := by
  have hF : 0 ≤ F := (abs_nonneg _).trans (hμ 0)
  have hder (j i : Fin d) :
      |coordinateDerivative j (fun z => b.1 z j i) y| ≤ |M 1| * Real.sqrt d := by
    have h1 := (smoothWithBounds_entry_deriv hb le_rfl y).1 j i
    rw [pow_one, norm_iteratedFDeriv_one] at h1
    have h2 : ‖(unitVector j : Vec d)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
      simp only [unitVector, Pi.single_apply]
      split <;> simp
    unfold coordinateDerivative
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hsum (i : Fin d) : ‖(((1 / 2 : ℝ) * ∑ j, coordinateDerivative j
      (fun z => b.1 z j i) y : ℝ) : ℂ)‖ ≤ d * (|M 1| * Real.sqrt d) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2)]
    have h1 : |∑ j, coordinateDerivative j (fun z => b.1 z j i) y| ≤
        d * (|M 1| * Real.sqrt d) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hder j i).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h0 := abs_nonneg (∑ j, coordinateDerivative j (fun z => b.1 z j i) y)
    linarith
  have hconst := (norm_initialDatumAtInfinity_le hd ν ζ).trans hζ
  have hζF (c : ℝ) (hc : |c| ≤ F) : ‖ζ * (c : ℂ)‖ ≤ 4 * F := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hζ hc (abs_nonneg _) (by norm_num)
  have hM0 : 0 ≤ d * (|M 1| * Real.sqrt d) := by positivity
  unfold datumExcess
  refine (norm_sub_le _ _).trans (add_le_add ?_ hconst)
  rcases ν with i | c
  · exact (norm_add_le _ _).trans (add_le_add (hsum i) (hζF _ (ha y _ _)))
  · cases c
    · exact (hζF _ (hμ y)).trans (le_add_of_nonneg_left hM0)
    · exact (hsum (firstDir hd)).trans (le_add_of_nonneg_right (by linarith))

open scoped Classical in
/-- The datum cut to a box and to a size, which is in `L²` for every field. -/
noncomputable def datumCut (hd : 2 ≤ d) (ν : EndpointIndex d) (ζ : ℂ) (B ρ : ℝ) (x : Vec d)
    (b : FieldPair d) (y : Vec d) : ℂ :=
  if ‖datumExcess hd ν ζ b y‖ ≤ B ∧ ‖y - x‖ < 2 * ρ then datumExcess hd ν ζ b y else 0

theorem measurable_datumCut (hd : 2 ≤ d) (ν : EndpointIndex d) (ζ : ℂ) (B ρ : ℝ) (x : Vec d) :
    Measurable (fun p : FieldPair d × Vec d => datumCut hd ν ζ B ρ x p.1 p.2) := by
  classical
  have hm := measurable_datumExcess hd ν ζ
  refine Measurable.ite (MeasurableSet.inter ?_ ?_) hm measurable_const
  · exact measurableSet_le hm.norm measurable_const
  · exact measurableSet_lt (measurable_snd.sub_const x).norm measurable_const

theorem memLp_datumCut (hd : 2 ≤ d) (ν : EndpointIndex d) (ζ : ℂ) (B ρ : ℝ) (x : Vec d)
    (b : FieldPair d) : MemLp (datumCut hd ν ζ B ρ x b) 2 (volume : Measure (Vec d)) := by
  have hmeas : Measurable (datumCut hd ν ζ B ρ x b) := by
    have hpair : Measurable (fun y : Vec d => (b, y)) := measurable_const.prodMk measurable_id
    have h := (measurable_datumCut hd ν ζ B ρ x).comp hpair
    exact h
  have hdom : MemLp ((Metric.ball x (2 * ρ)).indicator fun _ => |B|) 2
      (volume : Measure (Vec d)) :=
    memLp_indicator_const 2 measurableSet_ball |B| (Or.inr measure_ball_lt_top.ne)
  refine hdom.of_le hmeas.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  unfold datumCut
  split
  · rename_i h
    have hy : y ∈ Metric.ball x (2 * ρ) := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact h.2
    rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_abs]
    exact h.1.trans (le_abs_self _)
  · simp

/-- The `L²` class of a jointly measurable family depends measurably on the parameter. -/
theorem measurable_toLp_two {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → Vec d → ℂ) (hf : Measurable (fun s : Ω × Vec d => f s.1 s.2))
    (hL : ∀ ω, MemLp (f ω) 2 (volume : Measure (Vec d))) :
    @Measurable Ω (Lp ℂ 2 (volume : Measure (Vec d))) _ (borel _)
      (fun ω => (hL ω).toLp (f ω)) := by
  let : MeasurableSpace (Lp ℂ 2 (volume : Measure (Vec d))) := borel _
  let : BorelSpace (Lp ℂ 2 (volume : Measure (Vec d))) := ⟨rfl⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℂ 2 (volume : Measure (Vec d))) :=
    Lp.SecondCountableTopology
  have hcriterion (g : Ω → Lp ℂ 2 (volume : Measure (Vec d)))
      (hg : ∀ y, Measurable (fun ω => dist (g ω) y)) : Measurable g := by
    apply measurable_of_isOpen
    intro s hs
    let I := {b : Lp ℂ 2 (volume : Measure (Vec d)) × ℝ // Metric.ball b.1 b.2 ⊆ s}
    have heq : (⋃ b : I, Metric.ball b.val.1 b.val.2) = s := by
      apply Set.Subset.antisymm
      · exact Set.iUnion_subset fun b => b.property
      · intro y hy
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hs y hy
        exact Set.mem_iUnion.mpr ⟨⟨(y, ε), hsub⟩, Metric.mem_ball_self hε⟩
    obtain ⟨T, hT, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun b : I => Metric.ball b.val.1 b.val.2) (fun _ => Metric.isOpen_ball)
    rw [← heq, ← hcover, Set.preimage_iUnion₂]
    exact MeasurableSet.biUnion hT
      (fun b _ => measurableSet_lt (hg b.val.1) measurable_const)
  apply hcriterion
  intro u
  have hm : Measurable (fun s : Ω × Vec d => f s.1 s.2 - u s.2) :=
    hf.sub ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
  have hnorm : Measurable (fun ω => eLpNorm (fun x => f ω x - u x) 2 volume) := by
    have hformula (ω : Ω) : eLpNorm (fun x => f ω x - u x) 2 volume =
        (∫⁻ x, ‖f ω x - u x‖ₑ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) :=
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        ((hL ω).aestronglyMeasurable.sub (Lp.aestronglyMeasurable u))
    simp_rw [hformula]
    exact ENNReal.continuous_rpow_const.measurable.comp
      ((ENNReal.continuous_rpow_const.measurable.comp hm.enorm).lintegral_prod_right')
  have heq : (fun ω => dist ((hL ω).toLp (f ω)) u) =
      (fun ω => (eLpNorm (fun x => f ω x - u x) 2 volume).toReal) := by
    funext ω
    rw [Lp.dist_def, eLpNorm_congr_ae ((hL ω).coeFn_toLp.sub Filter.EventuallyEq.rfl)]
    rfl
  rw [heq]
  exact hnorm.ennreal_toReal

theorem isOpen_openBall (x : Vec d) (r : ℝ) : IsOpen (openBall x r) := by
  have hnorm : Continuous (fun y : Vec d => euclideanNorm (y - x)) := by
    unfold euclideanNorm euclideanSq dot
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp (continuous_id.sub continuous_const)).mul
        ((continuous_apply k).comp (continuous_id.sub continuous_const)))
  exact isOpen_lt hnorm continuous_const

theorem openBall_subset_closedBall (x : Vec d) (r : ℝ) :
    openBall x r ⊆ Metric.closedBall x r := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_le_euclideanNorm_vec _).trans (le_of_lt hy)

theorem volume_openBall_lt_top (x : Vec d) (r : ℝ) :
    (volume : Measure (Vec d)) (openBall x r) < ∞ :=
  (measure_mono (openBall_subset_closedBall x r)).trans_lt measure_closedBall_lt_top

theorem volume_openBall_pos (x : Vec d) {r : ℝ} (hr : 0 < r) :
    0 < (volume : Measure (Vec d)) (openBall x r) := by
  refine (isOpen_openBall x r).measure_pos _ ⟨x, ?_⟩
  change euclideanNorm (x - x) < r
  simpa [euclideanNorm, euclideanSq, dot] using hr

/-- A function which agrees almost everywhere with a continuous one has the value of the latter
at every point. -/
theorem hasPointValue_of_ae_continuous {f v : Vec d → ℂ} (hv : Continuous v)
    (h : f =ᵐ[volume] v) (x : Vec d) : HasPointValue f x (v x) := by
  unfold HasPointValue
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 hv x (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with r hr hrδ
  have h0 : (volume : Measure (Vec d)) (openBall x r) ≠ 0 := (volume_openBall_pos x hr).ne'
  have htop : (volume : Measure (Vec d)) (openBall x r) ≠ ∞ := (volume_openBall_lt_top x r).ne
  have hmem : (⨍ y in openBall x r, v y) ∈ Metric.closedBall (v x) (ε / 2) := by
    refine (convex_closedBall (v x) (ε / 2)).set_average_mem Metric.isClosed_closedBall h0 htop
      ?_ ?_
    · filter_upwards [ae_restrict_mem (isOpen_openBall x r).measurableSet] with y hy
      have hyx : dist y x < δ :=
        (openBall_subset_closedBall x r hy).trans_lt hrδ
      exact (hcont y hyx).le
    · exact (hv.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
        (openBall_subset_closedBall x r)
  rw [setAverage_congr_fun (isOpen_openBall x r).measurableSet
    (h.mono fun y hy _ => hy)]
  exact lt_of_le_of_lt hmem (half_lt_self hε)

/-- The fields with elliptic coefficient form a closed set. -/
theorem isClosed_elliptic_fields (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    IsClosed {b : FieldPair d | ∀ y, S5Elliptic (b.1 y) Λ} := by
  have heval (y : Vec d) (j k : Fin d) : Continuous (fun b : FieldPair d => b.1 y j k) :=
    ((continuous_eval_const y).comp continuous_fst).matrix_elem j k
  have hq (y ξ : Vec d) : Continuous (fun b : FieldPair d => s5Bil (b.1 y) ξ ξ) := by
    unfold s5Bil
    exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
      (continuous_const.mul (heval y j k)).mul continuous_const
  have h : {b : FieldPair d | ∀ y, S5Elliptic (b.1 y) Λ} =
      ⋂ y, ({b : FieldPair d | ∀ j k, b.1 y j k = b.1 y k j} ∩
        ((⋂ ξ : Vec d, {b | Λ⁻¹ * ∑ j, ξ j ^ 2 ≤ s5Bil (b.1 y) ξ ξ}) ∩
          ⋂ ξ : Vec d, {b | s5Bil (b.1 y) ξ ξ ≤ Λ * ∑ j, ξ j ^ 2})) := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    exact ⟨fun h y => ⟨(h y).symm, (h y).lower, (h y).upper⟩,
      fun h y => ⟨hΛ, (h y).1, (h y).2.1, (h y).2.2⟩⟩
  rw [h]
  refine isClosed_iInter fun y => IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun k => isClosed_eq (heval y j k) (heval y k j)
  · exact isClosed_iInter fun ξ => isClosed_le continuous_const (hq y ξ)
  · exact isClosed_iInter fun ξ => isClosed_le (hq y ξ) continuous_const

/-- The evolution of the localized field: it exists, it is bounded uniformly in the scale and the
centre, and its value at the centre is measurable for the field on the ball of radius `2ρ`. -/
theorem localized_point_value (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) (χ : C(Vec d, ℝ))
    (hχ : IsUnitCutoff χ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Q : EnvironmentLaw d D.ellipticity D.dependenceRange, HasSmoothBounds D Q →
    ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 4 → ∀ t : ℝ≥0, ∀ ρ : ℝ, 1 ≤ ρ → ∀ x : Vec d,
      ∃ value : FieldPair d → ℂ,
        @Measurable _ _ (localSigma (openBall x (2 * ρ))) inferInstance value ∧
        ∀ᵐ ω ∂reducedLaw Q, ∃ w : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)),
          IsSpatialEvolution hd (localizedPair χ ρ x ω) ν ζ w ∧
          HasPointValue (fun y => initialDatumAtInfinity hd ν ζ + w t y) x (value ω) ∧
          (∀ s : ℝ≥0, ∀ᵐ y ∂volume, ‖initialDatumAtInfinity hd ν ζ + w s y‖ ≤
            C * Real.exp (C * ‖ζ‖ ^ 2 * (s : ℝ))) ∧
          ‖value ω‖ ≤ C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) := by
  obtain ⟨Λ, F₀, M, hΛ, hF₀, hae⟩ := reducedLaw_ae_bounds d D
  obtain ⟨M', hM'⟩ := localizedPair_smooth hχ M F₀
  obtain ⟨CF, hCF, hfwd⟩ := forward_bounded_data d hd Λ hΛ
  obtain ⟨CT, hCT, htr⟩ := transpose_bounded_data d hd Λ hΛ
  obtain ⟨C₁, N₁, -, hC1⟩ := clr_det_C1 d Λ hΛ M'
  set B : ℝ := d * (|M' 1| * Real.sqrt d) + 4 * (F₀ + 1) + 4 with hB
  set K : ℝ := max CF CT with hK
  have hK0 : 0 < K := lt_max_of_lt_left hCF
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  set C : ℝ := 4 + K * B + K with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun Q hQ ν ζ hζ t ρ hρ x => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  set χc : C(Vec d, ℝ) := locCutoff χ ρ x with hχc
  set O : Set (Vec d) := openBall x (2 * ρ) with hO
  have hχO : ∀ y, y ∉ O → χc y = 0 := fun y hy => locCutoff_eq_zero hχ hρ0 x y hy
  set c : ℂ := initialDatumAtInfinity hd ν ζ with hcdef
  have hc4 : ‖c‖ ≤ 4 := (norm_initialDatumAtInfinity_le hd ν ζ).trans hζ
  let : MeasurableSpace (Lp ℂ 2 (volume : Measure (Vec d))) := borel _
  let : BorelSpace (Lp ℂ 2 (volume : Measure (Vec d))) := ⟨rfl⟩
  -- the data
  let g : FieldPair d → Lp ℂ 2 (volume : Measure (Vec d)) := fun b =>
    (memLp_datumCut hd ν ζ B ρ x b).toLp (datumCut hd ν ζ B ρ x b)
  have hg : Measurable g := measurable_toLp_two _ (measurable_datumCut hd ν ζ B ρ x) _
  -- the evolution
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
  -- the averages at the centre
  set rad : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hrad
  have hrad0 : ∀ n, 0 < rad n := fun n => by rw [hrad]; positivity
  set A : ℕ → FieldPair d → ℂ := fun n ω => ⨍ y in openBall x (rad n), (c + V ω y) with hA
  set value : FieldPair d → ℂ := fun ω =>
    ((limsup (fun n => (A n ω).re) atTop : ℝ) : ℂ) +
      ((limsup (fun n => (A n ω).im) atTop : ℝ) : ℂ) * Complex.I with hvalue
  have hAm : ∀ n, @Measurable _ _ (localSigma O) _ (A n) := by
    intro n
    have hm := (isOpen_openBall x (rad n)).measurableSet
    have htop := (volume_openBall_lt_top x (rad n)).ne
    set e := indicatorConstLp 2 hm htop (1 : ℂ) with he
    have hcont : Continuous (fun f : Lp ℂ 2 (volume : Measure (Vec d)) =>
        ((volume : Measure (Vec d)).real (openBall x (rad n)))⁻¹ •
          ((volume : Measure (Vec d)).real (openBall x (rad n)) • c + inner ℂ e f)) := by
      fun_prop
    have heq : A n = (fun f : Lp ℂ 2 (volume : Measure (Vec d)) =>
        ((volume : Measure (Vec d)).real (openBall x (rad n)))⁻¹ •
          ((volume : Measure (Vec d)).real (openBall x (rad n)) • c + inner ℂ e f)) ∘ V := by
      funext ω
      have hcst : Integrable (fun _ : Vec d => c)
          ((volume : Measure (Vec d)).restrict (openBall x (rad n))) := integrableOn_const htop
      have hint : Integrable (fun y => V ω y)
          ((volume : Measure (Vec d)).restrict (openBall x (rad n))) := by
        have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict (openBall x (rad n))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBall_lt_top x (rad n)⟩
        exact ((Lp.memLp (V ω)).restrict _).integrable one_le_two
      simp only [hA, Function.comp_apply, setAverage_eq]
      rw [integral_add hcst hint, setIntegral_const,
        he, MeasureTheory.L2.inner_indicatorConstLp_one]
    rw [heq]
    exact hcont.measurable.comp hV
  have hvm : @Measurable _ _ (localSigma O) inferInstance value := by
    let : MeasurableSpace (FieldPair d) := localSigma O
    have hre : Measurable (fun ω => limsup (fun n => (A n ω).re) atTop) :=
      Measurable.limsup fun n => Complex.measurable_re.comp (hAm n)
    have him : Measurable (fun ω => limsup (fun n => (A n ω).im) atTop) :=
      Measurable.limsup fun n => Complex.measurable_im.comp (hAm n)
    exact (Complex.measurable_ofReal.comp hre).add
      ((Complex.measurable_ofReal.comp him).mul_const Complex.I)
  refine ⟨value, hvm, ?_⟩
  filter_upwards [hae Q hQ] with ω ⟨hell, hsm, ha, hμ⟩
  set b : FieldPair d := localizedPair χ ρ x ω with hb
  have hbell : IsElliptic Λ b.1 := localizedPair_elliptic hχ hΛ hell ρ x
  have hbsm : IsSmoothWithBounds M' b := hM' ω hsm ha hμ ρ hρ x
  have hbS5 : ∀ y, S5Elliptic (b.1 y) Λ := s5Elliptic_of_isElliptic hΛ hbell
  have hmem : ω ∈ G := hbS5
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
  have hgbound : ∀ᵐ y ∂volume, ‖g b y‖ ≤ B := by
    filter_upwards [hgae] with y hy
    rw [hy]
    exact norm_datumExcess_le hd ν hζ hbsm hba hbμ y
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
  have hbound : ∀ s : ℝ≥0, ∀ᵐ y ∂volume,
      ‖c + w s y‖ ≤ C * Real.exp (C * ‖ζ‖ ^ 2 * (s : ℝ)) := by
    intro s
    have hwb : ∀ᵐ y ∂volume, ‖w s y‖ ≤ K * Real.exp (K * ‖ζ‖ ^ 2 * (s : ℝ)) * B := by
      have hmono : ∀ C' : ℝ, 0 < C' → C' ≤ K →
          C' * Real.exp (C' * ‖ζ‖ ^ 2 * (s : ℝ)) * B ≤
            K * Real.exp (K * ‖ζ‖ ^ 2 * (s : ℝ)) * B := by
        intro C' h0 h1
        have he : Real.exp (C' * ‖ζ‖ ^ 2 * (s : ℝ)) ≤ Real.exp (K * ‖ζ‖ ^ 2 * (s : ℝ)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) s.coe_nonneg)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h1 he (Real.exp_pos _).le hK0.le) hB0
      have hF : ∀ᵐ y ∂volume, ‖(P ωG s (g b)) y‖ ≤
          K * Real.exp (K * ‖ζ‖ ^ 2 * (s : ℝ)) * B := by
        filter_upwards [hfwd b.1 hbS5 (firstDir hd) ζ hζ (P ωG) (Pdag ωG) hPb hPdb s B hB0
          (g b) hgbound] with y hy
        exact hy.trans (hmono CF hCF (le_max_left _ _))
      have hT : ∀ᵐ y ∂volume, ‖(Pdag ωG s (g b)) y‖ ≤
          K * Real.exp (K * ‖ζ‖ ^ 2 * (s : ℝ)) * B := by
        filter_upwards [htr b.1 hbS5 (firstDir hd) ζ hζ (P ωG) (Pdag ωG) hPdb s B hB0
          (g b) hgbound] with y hy
        exact hy.trans (hmono CT hCT (le_max_right _ _))
      rcases ν with i | q
      · exact hF
      · cases q
        · exact hF
        · exact hT
    filter_upwards [hwb] with y hy
    refine (norm_add_le _ _).trans ((add_le_add hc4 hy).trans ?_)
    have hz : 0 ≤ ‖ζ‖ ^ 2 * (s : ℝ) := mul_nonneg (sq_nonneg _) s.coe_nonneg
    have hKC : K ≤ C := by
      rw [hC]
      have := mul_nonneg hK0.le hB0
      linarith
    have he : Real.exp (K * ‖ζ‖ ^ 2 * (s : ℝ)) ≤ Real.exp (C * ‖ζ‖ ^ 2 * (s : ℝ)) := by
      rw [mul_assoc, mul_assoc]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hKC hz)
    have h1 : 1 ≤ Real.exp (C * ‖ζ‖ ^ 2 * (s : ℝ)) := by
      refine Real.one_le_exp ?_
      rw [mul_assoc]
      exact mul_nonneg hC0.le hz
    have h2 : K * Real.exp (K * ‖ζ‖ ^ 2 * (s : ℝ)) * B ≤
        K * B * Real.exp (C * ‖ζ‖ ^ 2 * (s : ℝ)) := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left he (mul_nonneg hK0.le hB0)
    have h3 : (4 + K * B) * Real.exp (C * ‖ζ‖ ^ 2 * (s : ℝ)) ≤
        C * Real.exp (C * ‖ζ‖ ^ 2 * (s : ℝ)) :=
      mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (Real.exp_pos _).le
    linarith
  -- the continuous representative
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
  have hpoint : HasPointValue (fun y => c + w t y) x (v x) :=
    hasPointValue_of_ae_continuous hvc hvae x
  have hVw : V ω = w t := by
    simp only [V, dif_pos hmem]
    rfl
  have hlim : Tendsto (fun n => A n ω) atTop (𝓝 (v x)) := by
    have h0 : Tendsto rad atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall hrad0⟩
    have h1 := Tendsto.comp hpoint h0
    simp only [hA, hVw]
    exact h1
  have hval : value ω = v x := by
    have hre := ((Complex.continuous_re.tendsto _).comp hlim).limsup_eq
    have him := ((Complex.continuous_im.tendsto _).comp hlim).limsup_eq
    simp only [Function.comp_def] at hre him
    simp only [hvalue, hre, him]
    exact Complex.re_add_im _
  refine ⟨w, hspat, hval ▸ hpoint, hbound, ?_⟩
  rw [hval]
  have hae' : ∀ᵐ y ∂(volume : Measure (Vec d)),
      ‖v y‖ ≤ C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) := by
    filter_upwards [hvae, hbound t] with y hy hyb
    rwa [← hy]
  have hclosed : IsClosed {y | ‖v y‖ ≤ C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ))} :=
    isClosed_le hvc.norm continuous_const
  have hall : {y | ‖v y‖ ≤ C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ))} = Set.univ := by
    rw [← hclosed.closure_eq]
    exact (Measure.dense_of_ae hae').closure_eq
  exact hall.symm.subset (Set.mem_univ x)

end EinsteinFull.Dec19

#print axioms EinsteinFull.Dec19.localized_point_value
