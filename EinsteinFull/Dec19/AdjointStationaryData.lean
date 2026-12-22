import EinsteinFull.Dec19.AdjointBoundedData
import EinsteinFull.Dec19.AdjointForwardData
import EinsteinFull.Calculus.C1CrudeEnergyLargeTime
import EinsteinFull.Calculus.C4PhysicalLocalEnergy

/-! From `L²` data on the whole space to bounded stationary data. A bound for
the evolution of each fixed field, applied to cut-offs of a bounded function on
the environment, passes to the semigroup of the environment. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace EinsteinFull
open EinsteinRelation Blueprint

variable {d : ℕ}

/-- If the spatial realizations of `u` are Gaussian weighted `L²` limits of
functions bounded by `K`, then `u` is bounded by `K`. -/
theorem adj_stationary_bound {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (u : Lp ℂ 2 (reducedLaw Q))
    (v : FieldPair d → ℕ → Lp ℂ 2 (volume : Measure (Vec d))) (L K : ℝ)
    (h : ∀ᵐ ω ∂reducedLaw Q,
      (∀ n, Integrable (fun x => Real.exp (-euclideanSq x / L) ^ 2 *
        ‖u (translate x ω) - (v ω n) x‖ ^ 2) volume) ∧
      Tendsto (fun n => ∫ x, Real.exp (-euclideanSq x / L) ^ 2 *
        ‖u (translate x ω) - (v ω n) x‖ ^ 2) atTop (𝓝 0) ∧
      ∀ n, ∀ᵐ x ∂volume, ‖(v ω n) x‖ ≤ K) :
    ∀ᵐ ω ∂reducedLaw Q, ‖u ω‖ ≤ K := by
  let : IsProbabilityMeasure (reducedLaw Q) := reducedLaw_probability Q
  have hum : Measurable fun ω => u ω := (Lp.stronglyMeasurable u).measurable
  have htr : Measurable (fun p : Vec d × FieldPair d => translate p.1 p.2) :=
    Probability.continuous_translate.measurable
  have h1 : ∀ᵐ ω ∂reducedLaw Q, ∀ᵐ x ∂(volume : Measure (Vec d)),
      ‖u (translate x ω)‖ ≤ K := by
    filter_upwards [h] with ω ⟨hint, hlim, hbd⟩
    set w : Vec d → ℝ := fun x => Real.exp (-euclideanSq x / L) ^ 2 with hw
    have hw0 : ∀ x, 0 < w x := fun x => pow_pos (Real.exp_pos _) 2
    set φ : Vec d → ℝ := fun x => max (‖u (translate x ω)‖ - K) 0 with hφ
    have hle : ∀ n, ∀ᵐ x ∂(volume : Measure (Vec d)),
        w x * φ x ^ 2 ≤ w x * ‖u (translate x ω) - (v ω n) x‖ ^ 2 := by
      intro n
      filter_upwards [hbd n] with x hx
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) ?_ 2) (hw0 x).le
      refine max_le ?_ (norm_nonneg _)
      have h2 := norm_sub_norm_le (u (translate x ω)) ((v ω n) x)
      linarith
    have hφm : AEStronglyMeasurable (fun x => w x * φ x ^ 2) volume := by
      have hwc : Continuous w := by
        unfold w euclideanSq dot
        fun_prop
      have hφm' : Measurable φ :=
        (((hum.comp (htr.comp (measurable_id.prodMk measurable_const))).norm.sub_const
          K).max measurable_const)
      exact (hwc.measurable.mul (hφm'.pow_const 2)).aestronglyMeasurable
    have hφ0 : ∀ x, 0 ≤ w x * φ x ^ 2 := fun x => mul_nonneg (hw0 x).le (sq_nonneg _)
    have hφi : Integrable (fun x => w x * φ x ^ 2) volume := by
      refine (hint 0).mono' hφm ?_
      filter_upwards [hle 0] with x hx
      rwa [Real.norm_of_nonneg (hφ0 x)]
    have hz : (∫ x, w x * φ x ^ 2) = 0 :=
      le_antisymm (ge_of_tendsto' hlim fun n => integral_mono_ae hφi (hint n) (hle n))
        (integral_nonneg hφ0)
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => hφ0 x) hφi).mp hz
    filter_upwards [hae] with x hx
    have h2 : φ x ^ 2 = 0 := (mul_eq_zero.mp hx).resolve_left (hw0 x).ne'
    have h3 : φ x = 0 := pow_eq_zero_iff two_ne_zero |>.mp h2
    have h4 := le_max_left (‖u (translate x ω)‖ - K) 0
    change _ ≤ φ x at h4
    linarith
  have h2 : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ᵐ ω ∂reducedLaw Q,
      ‖u (translate x ω)‖ ≤ K := by
    refine (Measure.ae_ae_comm (μ := reducedLaw Q) (ν := (volume : Measure (Vec d)))
      (p := fun ω x => ‖u (translate x ω)‖ ≤ K) ?_).mp h1
    exact measurableSet_le
      ((hum.comp (htr.comp (measurable_snd.prodMk measurable_fst))).norm) measurable_const
  obtain ⟨x, hx⟩ := h2.exists
  have h3 : ∀ᵐ ω ∂(reducedLaw Q).map (translate x), ‖u ω‖ ≤ K :=
    (ae_map_iff (Probability.measurable_translate x).aemeasurable
      (measurableSet_le hum.norm measurable_const)).mpr hx
  rwa [reducedLaw_stationary Q x] at h3

/-- The transpose semigroup of the environment is bounded on bounded data, at
every positive time, with no power of the time. -/
theorem adj_stationary_transpose (d : ℕ) (hd : 2 ≤ d) (Λ₀ : ℝ) (hΛ₀ : 1 ≤ Λ₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (r₀ : ℝ) (Q : EnvironmentLaw d Λ₀ r₀) (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 4 →
    ∀ P0 P : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsComplexEnvironmentSemigroup Q i ζ P0 → IsComplexTransposeSemigroup Q P0 P →
    ∀ t : ℝ≥0, 0 < (t : ℝ) → ∀ (f : Lp ℂ 2 (reducedLaw Q)) (M : ℝ), 0 ≤ M →
      (∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ M) →
      ∀ᵐ ω ∂reducedLaw Q, ‖(P t f) ω‖ ≤ C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * M := by
  set Λa : ℝ := Real.exp (2 * Λ₀) * Λ₀ with hΛadef
  have hΛa : 1 ≤ Λa :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by linarith)) hΛ₀
  obtain ⟨C, hC, hbound⟩ := transpose_bounded_data d hd Λa hΛa
  refine ⟨C, hC, ?_⟩
  intro r₀ Q i ζ hζ P0 P hP0 hP t ht f M hM hf
  let : Fact (2 ≤ d) := ⟨hd⟩
  let : IsProbabilityMeasure (reducedLaw Q) := reducedLaw_probability Q
  let : MeasurableSpace (Lp ℂ 2 (volume : Measure (Vec d))) := borel _
  obtain ⟨S0, S, hpair, _, _, hSm⟩ := crudeEnergy_ae_exists_measurable_physical_pair Q i ζ
  have hS := hpair.mono fun _ h => h.2
  obtain ⟨F, _, hF, hconv⟩ :=
    crudeEnergy_exists_transpose_cutoff_gaussian_approximation_allLp hP0 hP f S0 S hS hSm
  set L : ℝ := 64 * Λa ^ 3 with hLdef
  have happ := hconv (t : ℝ) L ht (le_refl _)
  have horbit := ae_ae_stationary_orbit_le (reducedLaw_stationary Q)
    (Lp.stronglyMeasurable f).measurable.norm hf
  refine adj_stationary_bound Q (P t f) (fun ω n => S ω t (F n ω)) L _ ?_
  filter_upwards [c4_ae_reduced_physical_elliptic Q, hS, hF, happ, horbit]
    with ω hell hSω hFω haω hfω
  rw [Real.toNNReal_coe] at haω
  refine ⟨haω.1, haω.2, fun n => ?_⟩
  refine hbound ω.1 (s5Elliptic_of_isElliptic hΛa hell) i ζ hζ (S0 ω) (S ω) hSω t M hM
    (F n ω) ?_
  filter_upwards [hFω n, hfω] with x h1 h2
  rw [h1]
  exact (norm_indicator_le_norm_self _ _).trans h2

/-- The forward semigroup of the environment is bounded on bounded data, at
every positive time, with no power of the time. -/
theorem adj_stationary_forward (d : ℕ) (hd : 2 ≤ d) (Λ₀ : ℝ) (hΛ₀ : 1 ≤ Λ₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (r₀ : ℝ) (Q : EnvironmentLaw d Λ₀ r₀) (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 4 →
    ∀ P : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsComplexEnvironmentSemigroup Q i ζ P →
    ∀ t : ℝ≥0, 0 < (t : ℝ) → ∀ (f : Lp ℂ 2 (reducedLaw Q)) (M : ℝ), 0 ≤ M →
      (∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ M) →
      ∀ᵐ ω ∂reducedLaw Q, ‖(P t f) ω‖ ≤ C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * M := by
  set Λa : ℝ := Real.exp (2 * Λ₀) * Λ₀ with hΛadef
  have hΛa : 1 ≤ Λa :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by linarith)) hΛ₀
  obtain ⟨C, hC, hbound⟩ := forward_bounded_data d hd Λa hΛa
  refine ⟨C, hC, ?_⟩
  intro r₀ Q i ζ hζ P hP t ht f M hM hf
  let : Fact (2 ≤ d) := ⟨hd⟩
  let : IsProbabilityMeasure (reducedLaw Q) := reducedLaw_probability Q
  let : MeasurableSpace (Lp ℂ 2 (volume : Measure (Vec d))) := borel _
  obtain ⟨S, Sdag, hpair, _, hSm, _⟩ := crudeEnergy_ae_exists_measurable_physical_pair Q i ζ
  have hS := hpair.mono fun _ h => h.1
  obtain ⟨F, _, hF, hconv⟩ :=
    crudeEnergy_exists_forward_cutoff_gaussian_approximation_allLp hP f S hS hSm
  set L : ℝ := 64 * Λa ^ 3 with hLdef
  have happ := hconv (t : ℝ) L ht (le_refl _)
  have horbit := ae_ae_stationary_orbit_le (reducedLaw_stationary Q)
    (Lp.stronglyMeasurable f).measurable.norm hf
  refine adj_stationary_bound Q (P t f) (fun ω n => S ω t (F n ω)) L _ ?_
  filter_upwards [c4_ae_reduced_physical_elliptic Q, hpair, hF, happ, horbit]
    with ω hell hω hFω haω hfω
  rw [Real.toNNReal_coe] at haω
  refine ⟨haω.1, haω.2, fun n => ?_⟩
  refine hbound ω.1 (s5Elliptic_of_isElliptic hΛa hell) i ζ hζ (S ω) (Sdag ω) hω.1 hω.2 t M hM
    (F n ω) ?_
  filter_upwards [hFω n, hfω] with x h1 h2
  rw [h1]
  exact (norm_indicator_le_norm_self _ _).trans h2

end EinsteinFull

#print axioms EinsteinFull.adj_stationary_transpose
#print axioms EinsteinFull.adj_stationary_forward
