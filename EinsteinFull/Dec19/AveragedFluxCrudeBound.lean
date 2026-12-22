import EinsteinFull.Dec19.WeakFluxExistence
import EinsteinFull.Dec19.ProductDerivative
import EinsteinFull.Dec19.AverageDerivative
import EinsteinFull.Dec19.LocalApproximantAverage
import EinsteinFull.Dec19.HalfTimeFormula
import EinsteinFull.Frozen.ForcedLocalEstimates
import EinsteinFull.Calculus.C7UnitInitializationSupport
import EinsteinFull.Calculus.C25EndpointLocalObservation
import EinsteinFull.Calculus.C7EndpointUniformProjection
import EinsteinFull.Calculus.C3EndpointLocalizationSupport
import EinsteinFull.Work.W4.ActualHomogeneousGaussianSemigroupProof
import EinsteinFull.Work.W7.ClockFiniteRangeSupport

/-!
# A crude bound for the Gaussian averages of the fluxes

For every index, force of absolute value at most two, time and scale the average of the
centered flux is bounded in `Lᵖ` by a power of the time, an exponential of the force and
`min 1 (s ^ (-d/4))`.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace EinsteinFull

open EinsteinRelation EinsteinFull.Blueprint

variable {d : ℕ}

/-! ## Multipliers that depend only on the environment near the origin -/

/-- A bounded multiplier that depends only on the environment near the origin. -/
def IsLocalMultiplier {Λ r : ℝ} (Q : EnvironmentLaw d Λ r) (K : ℝ)
    (m : FieldPair d → ℂ) : Prop :=
  AEStronglyMeasurable m (reducedLaw Q) ∧ (∀ᵐ ω ∂reducedLaw Q, ‖m ω‖ ≤ K) ∧
    ∀ ρ : ℝ, 0 < ρ → ∃ f : FieldPair d → ℂ,
      Measurable[localSigma {x : Vec d | euclideanNorm x < ρ}] f ∧ f =ᵐ[reducedLaw Q] m

theorem IsLocalMultiplier.add {Λ r : ℝ} {Q : EnvironmentLaw d Λ r} {K K' : ℝ}
    {m m' : FieldPair d → ℂ} (h : IsLocalMultiplier Q K m) (h' : IsLocalMultiplier Q K' m') :
    IsLocalMultiplier Q (K + K') (fun ω => m ω + m' ω) := by
  refine ⟨h.1.add h'.1, ?_, fun ρ hρ => ?_⟩
  · filter_upwards [h.2.1, h'.2.1] with ω h1 h2
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  · obtain ⟨f, hf, he⟩ := h.2.2 ρ hρ
    obtain ⟨f', hf', he'⟩ := h'.2.2 ρ hρ
    refine ⟨fun ω => f ω + f' ω, hf.add hf', ?_⟩
    filter_upwards [he, he'] with ω h1 h2
    rw [h1, h2]

theorem IsLocalMultiplier.mul_const {Λ r : ℝ} {Q : EnvironmentLaw d Λ r} {K : ℝ}
    {m : FieldPair d → ℂ} (h : IsLocalMultiplier Q K m) (c : ℂ) :
    IsLocalMultiplier Q (K * ‖c‖) (fun ω => m ω * c) := by
  refine ⟨h.1.mul_const c, ?_, fun ρ hρ => ?_⟩
  · filter_upwards [h.2.1] with ω h1
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · obtain ⟨f, hf, he⟩ := h.2.2 ρ hρ
    refine ⟨fun ω => f ω * c, hf.mul_const c, ?_⟩
    filter_upwards [he] with ω h1
    rw [h1]

theorem IsLocalMultiplier.finsetSum {Λ r : ℝ} {Q : EnvironmentLaw d Λ r} {ι : Type*}
    (s : Finset ι) {K : ι → ℝ} {m : ι → FieldPair d → ℂ}
    (h : ∀ i ∈ s, IsLocalMultiplier Q (K i) (m i)) :
    IsLocalMultiplier Q (∑ i ∈ s, K i) (fun ω => ∑ i ∈ s, m i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨aestronglyMeasurable_const, Eventually.of_forall (by simp), fun ρ _ => ?_⟩
      exact ⟨fun _ => 0, measurable_const, by simp [EventuallyEq]⟩
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The product of a bounded multiplier and an `L²` class is an `L²` class. -/
theorem memLp_two_multiplier_mul {Λ r : ℝ} {Q : EnvironmentLaw d Λ r} {K : ℝ}
    {m : FieldPair d → ℂ} (h : IsLocalMultiplier Q K m) (U : Lp ℂ 2 (reducedLaw Q)) :
    MemLp (fun ω => m ω * U ω) 2 (reducedLaw Q) := by
  refine (Lp.memLp U).of_le_mul (c := K) (h.1.mul (Lp.aestronglyMeasurable U)) ?_
  filter_upwards [h.2.1] with ω h1
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-! ## The coefficient and its first derivatives -/

/-- The centered coefficient entry at the origin. -/
noncomputable def fluxCoefficient {Λ r : ℝ} (Q : EnvironmentLaw d Λ r) (j k : Fin d) :
    FieldPair d → ℂ :=
  fun ω => (ω.1 0 j k : ℂ) - (homogenizedCoefficient Q j k : ℂ)

/-- The horizontal derivative of a coefficient entry. -/
noncomputable def fluxCoefficientDerivative (l j k : Fin d) : FieldPair d → ℂ :=
  fun ω => (iteratedHorizontalDerivative [l] (fun η : FieldPair d => η.1 0 j k) ω : ℂ)

private theorem measurable_matrix_localSigma {U : Set (Vec d)} {x : Vec d} (hx : x ∈ U)
    (j k : Fin d) : Measurable[localSigma U] fun ω : FieldPair d => ω.1 x j k := by
  have hp : Measurable[localSigma U] fun ω : FieldPair d => (ω.1 x, ω.2 x) := by
    refine Measurable.of_comap_le ?_
    unfold localSigma
    exact le_iSup_of_le (⟨x, hx⟩ : U) le_rfl
  have h1 : Measurable[localSigma U] fun ω : FieldPair d => ω.1 x := measurable_fst.comp hp
  have h2 : Measurable fun A : Mat d => A j k :=
    (continuous_id.matrix_elem j k).measurable
  exact h2.comp h1

private theorem euclideanNorm_smul_unit (h : ℝ) (k : Fin d) :
    euclideanNorm (h • unitVector k) = |h| := by
  change Real.sqrt (dotProduct (h • Pi.single k (1 : ℝ)) (h • Pi.single k 1)) = |h|
  simp [Real.sqrt_mul_self_eq_abs]

private theorem derivative_orbit {ω : FieldPair d} {M : ℕ → ℝ}
    (_hω : IsSmoothWithBounds M ω) (l j k : Fin d) (x : Vec d) :
    iteratedHorizontalDerivative [l] (fun η : FieldPair d => η.1 0 j k) (translate x ω) =
      fderiv ℝ (fun y => ω.1 y j k) x (unitVector l) := by
  have he := congrFun (orbit_iteratedHorizontalDerivative [l]
    (fun η : FieldPair d => η.1 0 j k) ω) x
  have ho : orbit (fun η : FieldPair d => η.1 0 j k) ω = fun y => ω.1 y j k := by
    funext y
    simp only [orbit, translate_matrix, add_zero]
  rw [ho] at he
  exact he

private theorem hasDerivAt_entry_line {ω : FieldPair d} {M : ℕ → ℝ}
    (hω : IsSmoothWithBounds M ω) (l j k : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ω.1 (s • unitVector l) j k)
      (fderiv ℝ (fun y => ω.1 y j k) (t • unitVector l) (unitVector l)) t := by
  have h := ((hω.1.1 j k).differentiable (by simp) (t • unitVector l)).hasFDerivAt
  have hl := (hasDerivAt_id' t).smul_const (unitVector l)
  rw [one_smul] at hl
  exact h.comp_hasDerivAt t hl

/-- Uniform bounds for the coefficient multipliers, their locality and their derivatives
along the orbits. -/
theorem exists_fluxCoefficient_bounds (d : ℕ) (D : StructuralData d) :
    ∃ K : ℝ, ∃ M : ℕ → ℝ, 0 ≤ K ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange), HasSmoothBounds D Q →
      (∀ᵐ ω ∂reducedLaw Q, IsSmoothWithBounds M ω) ∧
      (∀ j k : Fin d, IsLocalMultiplier Q K (fluxCoefficient Q j k)) ∧
      (∀ l j k : Fin d, IsLocalMultiplier Q K (fluxCoefficientDerivative l j k)) ∧
      (∀ l j k : Fin d, ∀ᵐ ω ∂reducedLaw Q, ∀ t : ℝ,
        HasDerivAt (fun s : ℝ => fluxCoefficient Q j k (translate (s • unitVector l) ω))
          (fluxCoefficientDerivative l j k (translate (t • unitVector l) ω)) t ∧
        ‖fluxCoefficient Q j k (translate (t • unitVector l) ω)‖ ≤ K ∧
        ‖fluxCoefficientDerivative l j k (translate (t • unitVector l) ω)‖ ≤ K) := by
  obtain ⟨K₀, _, _, hK₀, _, _, _, hb⟩ :=
    node_eq_u2E_reduced_u2D_bounds_of_deps D.ellipticity D.one_le_ellipticity
  obtain ⟨M, _, hM⟩ := node_eq_u2E_reduced_u2D_bounds_u23_derivatives_of_deps
    node_eq_u2E_reduced_u2D_bounds_of_deps d D
  obtain ⟨_, C, _, hC, hhom⟩ := exists_homogenizedCoefficient_bounds D
  refine ⟨K₀ + C + |M 1|, M, by positivity, fun Q hQ => ?_⟩
  have hsm := hM Q hQ
  have hent : ∀ᵐ ω ∂reducedLaw Q, ∀ x : Vec d, ∀ j k : Fin d, |ω.1 x j k| ≤ K₀ := by
    filter_upwards [(hb d D.dependenceRange Q).2.2] with ω he x j k
    apply abs_entry_le_of_quadratic_bounds (zero_le_one.trans hK₀) (ω.1 x) (he.1 x).1
    · intro ξ
      exact (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hK₀))
        (euclideanSq_nonneg_coords ξ)).trans (((he.1 x).2 ξ).1)
    · exact fun ξ => ((he.1 x).2 ξ).2
  have hcoef (j k : Fin d) (ω : FieldPair d)
      (he : ∀ x : Vec d, ∀ j k : Fin d, |ω.1 x j k| ≤ K₀) (x : Vec d) :
      ‖(ω.1 x j k : ℂ) - (homogenizedCoefficient Q j k : ℂ)‖ ≤ K₀ + C + |M 1| := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (add_le_add (he x j k) ((hhom Q).1 j k)).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  have hder (l j k : Fin d) (ω : FieldPair d) (hω : IsSmoothWithBounds M ω) (x : Vec d) :
      ‖(fderiv ℝ (fun y => ω.1 y j k) x (unitVector l) : ℂ)‖ ≤ K₀ + C + |M 1| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h : |fderiv ℝ (fun y => ω.1 y j k) x (unitVector l)| ≤ M 1 :=
      abs_coordinateIterate_coefficient_le hω [l] (by simp) j k x
    have h0 : 0 ≤ K₀ := zero_le_one.trans hK₀
    exact h.trans ((le_abs_self _).trans (le_add_of_nonneg_left (by positivity)))
  have horigin (l j k : Fin d) (ω : FieldPair d) (hω : IsSmoothWithBounds M ω) :
      fluxCoefficientDerivative l j k ω =
        (fderiv ℝ (fun y => ω.1 y j k) 0 (unitVector l) : ℂ) := by
    have h := derivative_orbit hω l j k 0
    rw [EinsteinRelation.translate_zero] at h
    exact congrArg Complex.ofReal h
  have hmeas (j k : Fin d) : Measurable fun ω : FieldPair d => ω.1 0 j k := by fun_prop
  refine ⟨hsm, fun j k => ?_, fun l j k => ?_, fun l j k => ?_⟩
  · refine ⟨((Complex.measurable_ofReal.comp (hmeas j k)).sub_const _).aestronglyMeasurable,
      ?_, fun ρ hρ => ?_⟩
    · filter_upwards [hent] with ω he
      exact hcoef j k ω he 0
    · have h0 : (0 : Vec d) ∈ {x : Vec d | euclideanNorm x < ρ} := by
        have := euclideanNorm_smul_unit (0 : ℝ) j
        rw [zero_smul, abs_zero] at this
        simpa [this] using hρ
      exact ⟨fluxCoefficient Q j k,
        (Complex.measurable_ofReal.comp (measurable_matrix_localSigma h0 j k)).sub_const _,
        EventuallyEq.rfl⟩
  · -- difference quotients at points of norm smaller than the radius
    have hquot (ρ : ℝ) (hρ : 0 < ρ) : ∃ f : FieldPair d → ℂ,
        Measurable[localSigma {x : Vec d | euclideanNorm x < ρ}] f ∧
          f =ᵐ[reducedLaw Q] fluxCoefficientDerivative l j k := by
      set h : ℕ → ℝ := fun n => ρ / ((n : ℝ) + 2) with hh
      have hpos (n : ℕ) : 0 < h n := by positivity
      have hlt (n : ℕ) : h n < ρ := by
        rw [hh]
        refine div_lt_self hρ ?_
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith
      have h0 : (0 : Vec d) ∈ {x : Vec d | euclideanNorm x < ρ} := by
        have := euclideanNorm_smul_unit (0 : ℝ) j
        rw [zero_smul, abs_zero] at this
        simpa [this] using hρ
      have hx (n : ℕ) : h n • unitVector l ∈ {x : Vec d | euclideanNorm x < ρ} := by
        change euclideanNorm (h n • unitVector l) < ρ
        rw [euclideanNorm_smul_unit, abs_of_pos (hpos n)]
        exact hlt n
      set q : ℕ → FieldPair d → ℝ :=
        fun n ω => (h n)⁻¹ * (ω.1 (h n • unitVector l) j k - ω.1 0 j k) with hq
      refine ⟨fun ω => ((liminf (fun n => q n ω) atTop : ℝ) : ℂ), ?_, ?_⟩
      · let : MeasurableSpace (FieldPair d) := localSigma {x : Vec d | euclideanNorm x < ρ}
        refine Complex.measurable_ofReal.comp (Measurable.liminf fun n => ?_)
        exact ((measurable_matrix_localSigma (hx n) j k).sub
          (measurable_matrix_localSigma h0 j k)).const_mul _
      · filter_upwards [hsm] with ω hω
        have hlim : Tendsto (fun n => q n ω) atTop
            (𝓝 (fderiv ℝ (fun y => ω.1 y j k) 0 (unitVector l))) := by
          have hd := hasDerivAt_entry_line hω l j k 0
          rw [zero_smul] at hd
          have hs := hd.tendsto_slope_zero
          have hn : Tendsto h atTop (𝓝[≠] (0 : ℝ)) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (hpos n).ne'⟩
            have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            exact Tendsto.div_atTop tendsto_const_nhds h2
          refine (hs.comp hn).congr fun n => ?_
          simp only [Function.comp_apply, zero_add, zero_smul, smul_eq_mul, hq]
        rw [horigin l j k ω hω, hlim.liminf_eq]
    refine ⟨?_, ?_, hquot⟩
    · obtain ⟨f, hf, he⟩ := hquot 1 one_pos
      have hle := EinsteinRelation.Probability.localSigma_le_borel
        {x : Vec d | euclideanNorm x < 1}
      exact ((hf.mono hle le_rfl).aestronglyMeasurable).congr he
    · filter_upwards [hsm] with ω hω
      rw [horigin l j k ω hω]
      exact hder l j k ω hω 0
  · filter_upwards [hsm, hent] with ω hω he t
    have hf : (fun s : ℝ => fluxCoefficient Q j k (translate (s • unitVector l) ω)) =
        fun s : ℝ => (ω.1 (s • unitVector l) j k : ℂ) - (homogenizedCoefficient Q j k : ℂ) := by
      funext s
      simp only [fluxCoefficient, translate_matrix, add_zero]
    have hg : fluxCoefficientDerivative l j k (translate (t • unitVector l) ω) =
        (fderiv ℝ (fun y => ω.1 y j k) (t • unitVector l) (unitVector l) : ℂ) :=
      congrArg Complex.ofReal (derivative_orbit hω l j k _)
    refine ⟨?_, ?_, ?_⟩
    · rw [hf, hg]
      exact (hasDerivAt_entry_line hω l j k t).ofReal_comp.sub_const _
    · rw [congrFun hf t]
      exact hcoef j k ω he _
    · rw [hg]
      exact hder l j k ω hω _

/-! ## The values, their gradients and their local approximants -/

private theorem norm_sub_le_of_ae {Λ r C : ℝ} {Q : EnvironmentLaw d Λ r}
    {U V : Lp ℂ 2 (reducedLaw Q)} (hC : 0 ≤ C)
    (h : ∀ᵐ ω ∂reducedLaw Q, ‖U ω - V ω‖ ≤ C) : ‖U - V‖ ≤ C := by
  have := reducedLaw_probability Q
  have h' : ∀ᵐ ω ∂reducedLaw Q, ‖(U - V : Lp ℂ 2 (reducedLaw Q)) ω‖ ≤ C := by
    filter_upwards [h, Lp.coeFn_sub U V] with ω h1 h2
    rwa [h2]
  exact (Lp.norm_le_of_ae_bound hC h').trans (by simp [measureUnivNNReal])

/-- Deterministic bounds for the evolved fields and their gradients, and local approximants
of the fields. -/
theorem exists_endpoint_value_data (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ R b C₀ C : ℝ, ∃ N : ℕ, 0 < R ∧ 0 < b ∧ 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)), Dec19.IsObservationTriple Q hQ β a μ →
    ∀ (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)),
      Dec19.IsEvolutionPair hd Q P Pdag →
    ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 2 → ∀ t : ℝ≥0,
      let U := indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t
      let E := C * (2 + (t : ℝ)) ^ N * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ))
      (∀ᵐ ω ∂reducedLaw Q, ‖U ω‖ ≤ E) ∧
      (∀ G : Fin d → Lp ℂ 2 (reducedLaw Q),
        HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) U G →
        ∀ᵐ ω ∂reducedLaw Q, ∀ k, ‖G k ω‖ ≤ E) ∧
      (∀ n : ℕ, C₀ * √(t : ℝ) ≤ n → ∃ W : Lp ℂ 2 (reducedLaw Q),
        IsComplexLocalObservation Q (R + 1 * n) W ∧
        ‖U - W‖ ≤ E * Real.exp (-(b * (n : ℝ) ^ 2 / (1 + (t : ℝ))))) := by
  obtain ⟨_, Cdet, c, N, _, hCdet, hc, hlocal⟩ := Frozen.forced_local_estimates d hd D
  obtain ⟨_, _, _, _, hlocal⟩ := hlocal 2 le_rfl
  obtain ⟨Cz, hCz, hzero⟩ := UnitInitialization.zero_time_bound d hd D
  obtain ⟨Kf, cf, hKf, hcf, hforward⟩ :=
    short_time_forward_clock_actual_local_observation d hd D 2 two_pos
  obtain ⟨Rt, Kt, ct, _, hKt, hct, htranspose⟩ :=
    short_time_transpose_local_observation_of_graph_deps d hd D 2 two_pos
  obtain ⟨_, M, _, hcoef⟩ := exists_fluxCoefficient_bounds d D
  set C : ℝ := 2 * Cdet + Cz + 2 * (Kf + Kt) + ((d : ℝ) * |M 2| + 2 * |M 1|) with hCdef
  have hMnn : 0 ≤ (d : ℝ) * |M 2| + 2 * |M 1| := by positivity
  have hC : 0 < C := by linarith
  set R₀ : ℝ := max 4 Rt with hR₀def
  have hR₀ : (0 : ℝ) < R₀ := lt_of_lt_of_le four_pos (le_max_left _ _)
  set b : ℝ := min c (min cf ct) with hbdef
  have hb : 0 < b := lt_min hc (lt_min hcf hct)
  refine ⟨R₀, b, Cdet, C, N, hR₀, hb, hC, ?_⟩
  intro Q hQ β a μ hobs P Pdag hP ν ζ hζ t U E
  have := reducedLaw_probability Q
  have hPζ : IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ (P ζ) := hP.forward ζ
  have hTζ := hP.transpose ζ
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  have hpow : (1 : ℝ) ≤ (2 + (t : ℝ)) ^ N := one_le_pow₀ (by linarith)
  have hexp : (1 : ℝ) ≤ Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) :=
    Real.one_le_exp (by positivity)
  have hCE : C ≤ E := by
    have h1 : (1 : ℝ) ≤ (2 + (t : ℝ)) ^ N * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) :=
      one_le_mul_of_one_le_of_one_le hpow hexp
    calc C = C * 1 := (mul_one _).symm
      _ ≤ C * ((2 + (t : ℝ)) ^ N * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 hC.le
      _ = E := by ring
  have hE0 : 0 ≤ E := hC.le.trans hCE
  -- the deterministic size in the local estimates
  have hdet : 2 * (Cdet * (2 + (t : ℝ)) ^ N * Real.exp (Cdet * ‖ζ‖ ^ 2 * (t : ℝ))) ≤ E := by
    have hle : Cdet ≤ C := by linarith
    have h2 : 2 * Cdet ≤ C := by linarith
    have hz : (0 : ℝ) ≤ ‖ζ‖ ^ 2 * (t : ℝ) := by positivity
    have he : Real.exp (Cdet * ‖ζ‖ ^ 2 * (t : ℝ)) ≤ Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) := by
      apply Real.exp_le_exp.mpr
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hle hz
    calc _ = (2 * Cdet) * (2 + (t : ℝ)) ^ N * Real.exp (Cdet * ‖ζ‖ ^ 2 * (t : ℝ)) := by ring
      _ ≤ E := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity)) he
          (Real.exp_pos _).le ?_
        exact mul_nonneg hC.le (by positivity)
  obtain ⟨G₀, _, hder, _, hloc, hbd⟩ := hlocal Q hQ β a μ hobs.drift hobs.coefficient
    hobs.clock ζ (P ζ) (Pdag ζ) hPζ hTζ ν
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | ht
    · have h := hzero Q hQ β a μ hobs.drift hobs.coefficient hobs.clock ζ (P ζ) (Pdag ζ)
        hPζ hTζ ν hζ
      filter_upwards [h] with ω hω
      change ‖indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t ω‖ ≤ E
      rw [← h0]
      exact hω.trans (le_trans (by linarith) hCE)
    · have h := hbd t (by exact_mod_cast ht) (hζ.trans (by norm_num))
      have hu : ∀ᵐ ω ∂reducedLaw Q, ‖uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t ω‖ ≤
          Cdet * (2 + (t : ℝ)) ^ N * Real.exp (Cdet * ‖ζ‖ ^ 2 * (t : ℝ)) := by
        filter_upwards [h] with ω hω
        exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hω
      filter_upwards [UnitInitialization.ae_norm_indexed_le hd Q ν ζ (P ζ) (Pdag ζ) β a μ t
        (by positivity) hu] with ω hω
      exact hω.trans hdet
  · intro G hG
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | ht
    · obtain ⟨G', hG', hbound⟩ := exists_gradient_indexedEndpoint_zero hd D Q hQ β a μ
        hobs.drift hobs.coefficient hobs.clock ν ζ (P ζ) (Pdag ζ) hPζ hTζ
      have heq (k : Fin d) : G k = G' k := by
        have hGk := hG k
        change HasComplexHorizontalDerivative _ _ k
          (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) (G k) at hGk
        rw [← h0] at hGk
        exact hGk.unique (hG' k)
      filter_upwards [hbound M (hcoef Q hQ).1 hζ] with ω hω k
      rw [heq k]
      exact (hω k).trans (le_trans (by linarith) hCE)
    · have htr : 0 < (t : ℝ) := by exact_mod_cast ht
      have heq (k : Fin d) : G k = G₀ t k := (hG k).unique ((hder t htr).1 k)
      filter_upwards [hbd t htr (hζ.trans (by norm_num))] with ω hω k
      rw [heq k]
      have h1 : ‖G₀ t k ω‖ ≤ √(∑ j : Fin d, ‖G₀ t j ω‖ ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        exact Finset.single_le_sum (f := fun j => ‖G₀ t j ω‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      refine h1.trans (le_trans ?_ hdet)
      refine le_trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hω) ?_
      exact le_mul_of_one_le_left (by positivity) one_le_two
  · intro n hn
    have hρ4 : (4 : ℝ) ≤ R₀ + n :=
      (le_max_left _ _).trans (le_add_of_nonneg_right n.cast_nonneg)
    have hρt : Rt ≤ R₀ + n :=
      (le_max_right _ _).trans (le_add_of_nonneg_right n.cast_nonneg)
    have hnρ : (n : ℝ) ^ 2 ≤ (R₀ + n) ^ 2 :=
      pow_le_pow_left₀ n.cast_nonneg (le_add_of_nonneg_left hR₀.le) 2
    have h1t : (0 : ℝ) < 1 + t := by linarith
    have hbn : 0 ≤ b * (n : ℝ) ^ 2 := mul_nonneg hb.le (sq_nonneg _)
    set e := Real.exp (-(b * (n : ℝ) ^ 2 / (1 + (t : ℝ)))) with he
    have he0 : 0 < e := Real.exp_pos _
    -- a local approximant of the uncentered field with half the error
    obtain ⟨V, hV, herr⟩ : ∃ V : Lp ℂ 2 (reducedLaw Q),
        IsComplexLocalObservation Q (R₀ + n) V ∧ ∀ᵐ ω ∂reducedLaw Q,
          ‖uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t ω - V ω‖ ≤ E / 2 * e := by
      rcases le_total (t : ℝ) 1 with ht1 | ht1
      · have hshort (K c' : ℝ) (hK : 0 ≤ K) (hKE : 2 * K ≤ E) (hbc : b ≤ c') (hc' : 0 ≤ c') :
            K * Real.exp (-c' * (R₀ + n) ^ 2) ≤ E / 2 * e := by
          refine mul_le_mul (by linarith) ?_ (Real.exp_pos _).le (by linarith)
          rw [he]
          apply Real.exp_le_exp.mpr
          rw [neg_mul, neg_le_neg_iff]
          calc b * (n : ℝ) ^ 2 / (1 + t) ≤ b * (n : ℝ) ^ 2 := div_le_self hbn (by linarith)
            _ ≤ c' * (R₀ + n) ^ 2 := mul_le_mul hbc hnρ (sq_nonneg _) hc'
        have hKfE : 2 * Kf ≤ E := le_trans (by linarith) hCE
        have hKtE : 2 * Kt ≤ E := le_trans (by linarith) hCE
        have hf := hshort Kf cf hKf.le hKfE ((min_le_right _ _).trans (min_le_left _ _)) hcf.le
        rcases ν with i | flag
        · obtain ⟨V, hV, h⟩ := hforward Q hQ β a μ hobs.drift hobs.coefficient hobs.clock ζ hζ
            (P ζ) hPζ (.inl i) t ht1 (R₀ + n) hρ4
          exact ⟨V, hV, h.mono fun ω hω => hω.trans hf⟩
        · cases flag
          · obtain ⟨V, hV, h⟩ := hforward Q hQ β a μ hobs.drift hobs.coefficient hobs.clock ζ hζ
              (P ζ) hPζ (.inr ()) t ht1 (R₀ + n) hρ4
            refine ⟨V, hV, h.mono fun ω hω => ?_⟩
            have hu : uncenteredEndpoint hd Q (.inr false) ζ (P ζ) (Pdag ζ) β a μ t =
                P ζ t (ζ • μ) := (map_smul (P ζ t) ζ μ).symm
            rw [hu]
            exact hω.trans hf
          · obtain ⟨V, hV, h⟩ := htranspose Q hQ β hobs.drift ζ hζ (P ζ) (Pdag ζ) hPζ hTζ
              t ht1 (R₀ + n) hρt
            exact ⟨V, hV, h.mono fun ω hω => hω.trans
              (hshort Kt ct hKt.le hKtE ((min_le_right _ _).trans (min_le_right _ _)) hct.le)⟩
      · have htr : (0 : ℝ) < t := by linarith
        obtain ⟨Uloc, _, hUl, _, hfull, _⟩ := hloc t ht1 (R₀ + n)
          (hn.trans (le_add_of_nonneg_left hR₀.le))
        refine ⟨Uloc, hUl, hfull.mono fun ω hω => ?_⟩
        refine (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hω.trans ?_)
        have hdecay : Real.exp (Cdet * ‖ζ‖ ^ 2 * (t : ℝ) - c * (R₀ + n) ^ 2 / (t : ℝ)) ≤
            Real.exp (Cdet * ‖ζ‖ ^ 2 * (t : ℝ)) * e := by
          rw [he, ← Real.exp_add, ← sub_eq_add_neg]
          refine Real.exp_le_exp.mpr (sub_le_sub_left ?_ _)
          calc b * (n : ℝ) ^ 2 / (1 + t) ≤ b * (n : ℝ) ^ 2 / t :=
                div_le_div_of_nonneg_left hbn htr (by linarith)
            _ ≤ c * (R₀ + n) ^ 2 / t := by
              refine div_le_div_of_nonneg_right ?_ htr.le
              exact mul_le_mul (min_le_left _ _) hnρ (sq_nonneg _) hc.le
        calc _ ≤ Cdet * (2 + (t : ℝ)) ^ N * (Real.exp (Cdet * ‖ζ‖ ^ 2 * (t : ℝ)) * e) :=
              mul_le_mul_of_nonneg_left hdecay (by positivity)
          _ = (Cdet * (2 + (t : ℝ)) ^ N * Real.exp (Cdet * ‖ζ‖ ^ 2 * (t : ℝ))) * e := by ring
          _ ≤ E / 2 * e := mul_le_mul_of_nonneg_right (by linarith) he0.le
    obtain ⟨W, hW, hUW⟩ := EndpointLocalization.indexed_approximation hd Q ν ζ (P ζ) (Pdag ζ)
      β a μ t (R₀ + n) V hV (mul_nonneg (by linarith) he0.le) herr
    have hR : R₀ + 1 * (n : ℝ) = R₀ + n := by rw [one_mul]
    rw [hR]
    refine ⟨W, hW, norm_sub_le_of_ae (mul_nonneg hE0 he0.le) (hUW.mono fun ω hω => ?_)⟩
    exact hω.trans_eq (by ring)

/-! ## The averages -/

/-- The `Lᵖ` norm of a class is at most `c`. -/
private def LpAtMost {Λ r : ℝ} (Q : EnvironmentLaw d Λ r) (p : ℝ)
    (x : Lp ℂ 2 (reducedLaw Q)) (c : ℝ) : Prop :=
  eLpNorm (x : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤ ENNReal.ofReal c

private theorem LpAtMost.mono {Λ r p c c' : ℝ} {Q : EnvironmentLaw d Λ r}
    {x : Lp ℂ 2 (reducedLaw Q)} (h : LpAtMost Q p x c) (hc : c ≤ c') : LpAtMost Q p x c' :=
  le_trans h (ENNReal.ofReal_le_ofReal hc)

private theorem LpAtMost.sub {Λ r p c c' : ℝ} {Q : EnvironmentLaw d Λ r}
    {x y : Lp ℂ 2 (reducedLaw Q)} (hp : 1 ≤ p) (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (h : LpAtMost Q p x c) (h' : LpAtMost Q p y c') : LpAtMost Q p (x - y) (c + c') := by
  unfold LpAtMost at *
  rw [eLpNorm_congr_ae (Lp.coeFn_sub x y), ENNReal.ofReal_add hc hc']
  refine (eLpNorm_sub_le ?_).trans (add_le_add h h')
  simpa using ENNReal.ofReal_le_ofReal hp

private theorem LpAtMost.finsetSum {Λ r p : ℝ} {Q : EnvironmentLaw d Λ r} {ι : Type*}
    (t : Finset ι) {x : ι → Lp ℂ 2 (reducedLaw Q)} {c : ι → ℝ} (hp : 1 ≤ p)
    (hc : ∀ i ∈ t, 0 ≤ c i) (h : ∀ i ∈ t, LpAtMost Q p (x i) (c i)) :
    LpAtMost Q p (∑ i ∈ t, x i) (∑ i ∈ t, c i) := by
  unfold LpAtMost at *
  have he : ((∑ i ∈ t, x i : Lp ℂ 2 (reducedLaw Q)) : FieldPair d → ℂ) =ᵐ[reducedLaw Q]
      ∑ i ∈ t, (x i : FieldPair d → ℂ) := by
    filter_upwards [Lp.coeFn_finsetSum t x] with ω hω
    exact hω
  rw [eLpNorm_congr_ae he, ENNReal.ofReal_sum_of_nonneg hc]
  refine (eLpNorm_sum_le ?_).trans (Finset.sum_le_sum h)
  simpa using ENNReal.ofReal_le_ofReal hp

private theorem LpAtMost.of_ae_bound {Λ r p c : ℝ} {Q : EnvironmentLaw d Λ r}
    {x : Lp ℂ 2 (reducedLaw Q)} (h : ∀ᵐ ω ∂reducedLaw Q, ‖x ω‖ ≤ c) : LpAtMost Q p x c := by
  have := reducedLaw_probability Q
  exact (eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable x) h).trans (by simp)

/-- The average of a centered bounded field with local approximants. -/
private theorem lpAtMost_average_of_local_approximants {Λ r₀ r R b p C₀ CB : ℝ}
    (hd : 2 ≤ d) (Q : EnvironmentLaw d Λ r₀) (hp : 2 ≤ p) (hCB : 0 ≤ CB)
    (hfr : HasFiniteRange r (reducedLaw Q))
    (hB : ∀ (hd : 2 ≤ d) {r₀ : ℝ} (Q : EnvironmentLaw d Λ r₀),
      HasFiniteRange r (reducedLaw Q) →
      ∀ t B L : ℝ, 0 ≤ t → 0 ≤ B → 0 ≤ L →
      ∀ H : Lp ℂ 2 (reducedLaw Q), (∀ᵐ ω ∂reducedLaw Q, ‖H ω‖ ≤ B) →
      (∀ n : ℕ, C₀ * √t ≤ n → ∃ U : Lp ℂ 2 (reducedLaw Q),
        IsComplexLocalObservation Q (R + 1 * n) U ∧
        ‖H - U‖ ≤ L * Real.exp (-(b * (n : ℝ) ^ 2 / (1 + t)))) →
      ∀ s : ℝ, ∀ hs : 0 < s,
      MemLp (gaussianAverage hd Q s hs (centeredComplexLp Q H) : FieldPair d → ℂ)
        (ENNReal.ofReal p) (reducedLaw Q) ∧
      (eLpNorm (gaussianAverage hd Q s hs (centeredComplexLp Q H) : FieldPair d → ℂ)
        (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤
          CB * (1 + t) ^ (((d : ℝ) + 1) / 2) * (B + L) * s ^ (-(d : ℝ) / 4))
    {t Bd : ℝ} (ht : 0 ≤ t) (hBd : 0 ≤ Bd) (H : Lp ℂ 2 (reducedLaw Q))
    (hH : ∀ᵐ ω ∂reducedLaw Q, ‖H ω‖ ≤ Bd)
    (happ : ∀ n : ℕ, C₀ * √t ≤ n → ∃ U : Lp ℂ 2 (reducedLaw Q),
      IsComplexLocalObservation Q (R + 1 * n) U ∧
      ‖H - U‖ ≤ Bd * Real.exp (-(b * (n : ℝ) ^ 2 / (1 + t))))
    (s : ℝ) (hs : 0 < s) :
    LpAtMost Q p (gaussianAverage hd Q s hs (centeredComplexLp Q H))
      ((CB + 2) * (2 + t) ^ (d + 1) * (2 * Bd) * min 1 (s ^ (-((d : ℝ) / 4)))) := by
  have := reducedLaw_probability Q
  have hpow : (1 : ℝ) ≤ (2 + t) ^ (d + 1) := one_le_pow₀ (by linarith)
  have hsd : 0 < s ^ (-((d : ℝ) / 4)) := Real.rpow_pos_of_pos hs _
  rcases le_total s 1 with hs1 | hs1
  · have hmin : min 1 (s ^ (-((d : ℝ) / 4))) = 1 :=
      min_eq_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs1
        (neg_nonpos.mpr (by positivity)))
    have hmean : ‖∫ ω, H ω ∂reducedLaw Q‖ ≤ Bd := by
      simpa using norm_integral_le_of_norm_le_const hH
    have hc : ∀ᵐ ω ∂reducedLaw Q, ‖centeredComplexLp Q H ω‖ ≤ 2 * Bd := by
      unfold centeredComplexLp
      filter_upwards [hH, Lp.coeFn_sub H (Lp.const 2 (reducedLaw Q) (∫ ω, H ω ∂reducedLaw Q)),
        Lp.coeFn_const (p := 2) (μ := reducedLaw Q) (∫ ω, H ω ∂reducedLaw Q)] with ω h1 h2 h3
      rw [h2, Pi.sub_apply, h3, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add h1 hmean)
    have hf : MemLp (centeredComplexLp Q H : FieldPair d → ℂ) (ENNReal.ofReal p)
        (reducedLaw Q) := MemLp.of_bound (Lp.aestronglyMeasurable _) _ hc
    have h := UnitInitialization.gaussian_average_bound hd Q p hp _ hf s hs
    have hn : (eLpNorm (centeredComplexLp Q H : FieldPair d → ℂ) (ENNReal.ofReal p)
        (reducedLaw Q)).toReal ≤ 2 * Bd := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      exact LpAtMost.of_ae_bound hc
    unfold LpAtMost
    rw [← ENNReal.ofReal_toReal h.1.ne, hmin, mul_one]
    refine ENNReal.ofReal_le_ofReal ((h.2.trans hn).trans ?_)
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (by linarith) hpow)
  · have hmin : min 1 (s ^ (-((d : ℝ) / 4))) = s ^ (-((d : ℝ) / 4)) :=
      min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos hs1 (neg_nonpos.mpr (by positivity)))
    have h := hB hd Q hfr t Bd Bd ht hBd hBd H hH happ s hs
    have ht2 : (1 + t) ^ (((d : ℝ) + 1) / 2) ≤ (2 + t) ^ (d + 1) := by
      refine (Real.rpow_le_rpow (by linarith) (by linarith : 1 + t ≤ 2 + t)
        (by positivity)).trans ?_
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      push_cast
      linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    unfold LpAtMost
    rw [← ENNReal.ofReal_toReal h.1.ne, hmin]
    refine ENNReal.ofReal_le_ofReal (h.2.trans ?_)
    rw [neg_div, two_mul]
    refine mul_le_mul_of_nonneg_right ?_ hsd.le
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (by linarith) ht2 (Real.rpow_nonneg (by linarith) _) (by linarith)

/-- The product of a local multiplier and a field with value data is bounded and has local
approximants. -/
private theorem multiplier_value_data {Λ r R b C₀ K E t : ℝ} {Q : EnvironmentLaw d Λ r}
    (hR : 0 < R) (hK : 0 ≤ K) {m : FieldPair d → ℂ} (hm : IsLocalMultiplier Q K m)
    (U : Lp ℂ 2 (reducedLaw Q)) (hU : ∀ᵐ ω ∂reducedLaw Q, ‖U ω‖ ≤ E)
    (happ : ∀ n : ℕ, C₀ * √t ≤ n → ∃ W : Lp ℂ 2 (reducedLaw Q),
      IsComplexLocalObservation Q (R + 1 * n) W ∧
      ‖U - W‖ ≤ E * Real.exp (-(b * (n : ℝ) ^ 2 / (1 + t)))) :
    let H := (memLp_two_multiplier_mul hm U).toLp _
    (∀ᵐ ω ∂reducedLaw Q, ‖H ω‖ ≤ K * E) ∧
    ∀ n : ℕ, C₀ * √t ≤ n → ∃ V : Lp ℂ 2 (reducedLaw Q),
      IsComplexLocalObservation Q (R + 1 * n) V ∧
      ‖H - V‖ ≤ K * E * Real.exp (-(b * (n : ℝ) ^ 2 / (1 + t))) := by
  intro H
  have hHc := (memLp_two_multiplier_mul hm U).coeFn_toLp
  refine ⟨?_, fun n hn => ?_⟩
  · filter_upwards [hHc, hm.2.1, hU] with ω h1 h2 h3
    rw [h1, norm_mul]
    exact mul_le_mul h2 h3 (norm_nonneg _) hK
  · obtain ⟨W, hW, hUW⟩ := happ n hn
    have hρ : 0 < R + 1 * (n : ℝ) := by
      rw [one_mul]
      exact add_pos_of_pos_of_nonneg hR n.cast_nonneg
    obtain ⟨f, hf, hfe⟩ := hm.2.2 _ hρ
    obtain ⟨g, hg, hge⟩ := hW
    have hV := memLp_two_multiplier_mul hm W
    refine ⟨hV.toLp _, ⟨fun ω => f ω * g ω, hf.mul hg, ?_⟩, ?_⟩
    · filter_upwards [hfe, hge, hV.coeFn_toLp] with ω h1 h2 h3
      rw [h1, h2, h3]
    · have h : ‖H - hV.toLp _‖ ≤ K * ‖U - W‖ := by
        refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
        filter_upwards [hHc, hV.coeFn_toLp, hm.2.1, Lp.coeFn_sub H (hV.toLp _),
          Lp.coeFn_sub U W] with ω h1 h2 h3 h4 h5
        rw [h4, h5, Pi.sub_apply, Pi.sub_apply, h1, h2, ← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      refine h.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hUW hK

namespace Dec19

/-- **Crude bound for the averaged fluxes.**  At every time and scale the average of the
centered flux is bounded in `Lᵖ` by a power of the time, an exponential of the force and
`min 1 (s ^ (-d/4))`. -/
theorem fluxAverage_crude_bound (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) (p : ℝ)
    (hp : 2 ≤ p) :
    ∃ C : ℝ, ∃ M : ℕ, 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
    ∀ (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)),
      IsEvolutionPair hd Q P Pdag →
    ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 2 → ∀ t : ℝ≥0,
    ∀ G J : Fin d → Lp ℂ 2 (reducedLaw Q),
      IsEndpointWeakFlux hd Q ν ζ a (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) G J →
    ∀ (s : ℝ) (hs : 0 < s) (j : Fin d),
      MemLp (gaussianAverage hd Q s hs (centeredComplexLp Q (J j)) : FieldPair d → ℂ)
        (ENNReal.ofReal p) (reducedLaw Q) ∧
      (eLpNorm (gaussianAverage hd Q s hs (centeredComplexLp Q (J j)) : FieldPair d → ℂ)
        (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤
        C * (2 + (t : ℝ)) ^ M * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) *
          min 1 (s ^ (-((d : ℝ) / 4))) := by
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)⟩
  obtain ⟨R, b, C₀, Cv, N, hR, hb, hCv, hval⟩ := exists_endpoint_value_data hd D
  obtain ⟨K, _, hK, hco⟩ := exists_fluxCoefficient_bounds d D
  obtain ⟨CB, hCB, hB⟩ := gaussian_average_centered_of_local_approximants d D.ellipticity
    D.dependenceRange R 1 b p C₀ hR.le zero_le_one hb hp
  set A : ℝ := |sourceReducedBound D.ellipticity + 1| with hA
  set T : ℝ := (2 : ℝ) ^ ((d : ℝ) / 4) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos two_pos _
  set c₁ : ℝ := A * 2 * ((CB + 2) * (2 * K) * T) + 2 * K with hc₁
  set c₂ : ℝ := (CB + 2) * (2 * ((d : ℝ) * (5 * K))) with hc₂
  have hA0 : 0 ≤ A := abs_nonneg _
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  set C : ℝ := max Cv (((d : ℝ) * c₁ + c₂) * Cv) + 1 with hC
  have hC0 : 0 < C := by
    have := le_max_left Cv (((d : ℝ) * c₁ + c₂) * Cv)
    linarith
  refine ⟨C, N + (d + 1), hC0, ?_⟩
  intro Q hQ β a μ hobs P Pdag hP ν ζ hζ t G J hflux s hs j
  have := reducedLaw_probability Q
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hsm : HasSmoothBounds D Q := hQ
  obtain ⟨_, hm, hm', hder⟩ := hco Q hsm
  have hfr := reducedLaw_hasFiniteRange Q
  set U := indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t with hUdef
  set E : ℝ := Cv * (2 + (t : ℝ)) ^ N * Real.exp (Cv * ‖ζ‖ ^ 2 * (t : ℝ)) with hE
  obtain ⟨hUb, hGb, happ⟩ := hval Q hQ β a μ hobs P Pdag hP ν ζ hζ t
  rw [← hUdef, ← hE] at hUb hGb happ
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  have hE0 : 0 ≤ E := by positivity
  have hGE := hGb G hflux.1
  set X : ℝ := (2 + (t : ℝ)) ^ (d + 1) * E * min 1 (s ^ (-((d : ℝ) / 4))) with hX
  have hsd : 0 < s ^ (-((d : ℝ) / 4)) := Real.rpow_pos_of_pos hs _
  have hmin0 : 0 ≤ min 1 (s ^ (-((d : ℝ) / 4))) := le_min zero_le_one hsd.le
  have hX0 : 0 ≤ X := by positivity
  -- the constant vector in the flux of the transpose index
  set c : Fin d → ℂ := fun k => match ν with
    | .inr true => 2 * ζ * (unitVector (⟨0, by omega⟩ : Fin d) k : ℂ)
    | _ => 0 with hcdef
  have hc4 (k : Fin d) : ‖c k‖ ≤ 4 := by
    have hu : ‖(unitVector (⟨0, by omega⟩ : Fin d) k : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real]
      by_cases h : k = ⟨0, by omega⟩
      · subst h
        simp [unitVector]
      · simp [unitVector, h]
    rcases ν with i | flag
    · simp [hcdef]
    · cases flag
      · simp [hcdef]
      · simp only [hcdef, norm_mul, RCLike.norm_ofNat]
        have h := mul_le_mul (mul_le_mul_of_nonneg_left hζ zero_le_two) hu (norm_nonneg _)
          (by norm_num : (0 : ℝ) ≤ 2 * 2)
        exact h.trans (by norm_num)
  -- the products and their derivatives
  set F : Fin d → Lp ℂ 2 (reducedLaw Q) :=
    fun k => (memLp_two_multiplier_mul (hm j k) U).toLp _ with hF
  have hv (k : Fin d) := memLp_two_multiplier_mul (hm j k) (G k)
  have hw (k : Fin d) := memLp_two_multiplier_mul (hm' k j k) U
  set dF : Fin d → Lp ℂ 2 (reducedLaw Q) := fun k => (hv k).toLp _ + (hw k).toLp _ with hdF
  have hderiv (k : Fin d) : HasComplexHorizontalDerivative (reducedLaw Q)
      (reducedLaw_stationary Q) k (F k) (dF k) :=
    hasComplexHorizontalDerivative_mul_bounded (hflux.1 k) (fluxCoefficient Q j k)
      (fluxCoefficientDerivative k j k) (hm j k).1 K K (hder k j k)
      (memLp_two_multiplier_mul (hm j k) U).coeFn_toLp (hv k).coeFn_toLp (hw k).coeFn_toLp
  set n : FieldPair d → ℂ := fun ω => ∑ k : Fin d,
    (fluxCoefficientDerivative k j k ω + fluxCoefficient Q j k ω * c k) with hndef
  have hn : IsLocalMultiplier Q (∑ k : Fin d, (K + K * ‖c k‖)) n :=
    IsLocalMultiplier.finsetSum Finset.univ fun k _ => (hm' k j k).add ((hm j k).mul_const (c k))
  have hKn0 : 0 ≤ ∑ k : Fin d, (K + K * ‖c k‖) :=
    Finset.sum_nonneg fun k _ => by positivity
  have hKn : (∑ k : Fin d, (K + K * ‖c k‖)) ≤ (d : ℝ) * (5 * K) := by
    have h : ∀ k ∈ (Finset.univ : Finset (Fin d)), K + K * ‖c k‖ ≤ 5 * K := fun k _ => by
      nlinarith [hc4 k, norm_nonneg (c k)]
    simpa using Finset.sum_le_sum h
  set H : Lp ℂ 2 (reducedLaw Q) := (memLp_two_multiplier_mul hn U).toLp _ with hH
  -- the decomposition of the flux
  have hJ : J j = (∑ k : Fin d, dF k) - H := by
    refine Lp.ext ?_
    have h1 : ∀ᵐ ω ∂reducedLaw Q, ∀ k : Fin d,
        dF k ω = fluxCoefficient Q j k ω * G k ω + fluxCoefficientDerivative k j k ω * U ω := by
      rw [ae_all_iff]
      intro k
      filter_upwards [Lp.coeFn_add ((hv k).toLp _) ((hw k).toLp _), (hv k).coeFn_toLp,
        (hw k).coeFn_toLp] with ω h2 h3 h4
      simp only [hdF]
      rw [h2, Pi.add_apply, h3, h4]
    have h5 : ∀ᵐ ω ∂reducedLaw Q, ∀ k : Fin d, a j k ω = (ω.1 0 j k : ℂ) := by
      rw [ae_all_iff]
      exact fun k => hobs.coefficient j k
    filter_upwards [hflux.2 j, h1, h5, (memLp_two_multiplier_mul hn U).coeFn_toLp,
      Lp.coeFn_sub (∑ k : Fin d, dF k) H,
      Lp.coeFn_finsetSum Finset.univ dF] with ω h2 h3 h4 h6 h7 h8
    rw [h2, h7, Pi.sub_apply, h8, hH, h6]
    simp only [Finset.sum_apply, h3, hndef, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h4 k]
    simp only [fluxCoefficient, hcdef]
    rcases ν with i | flag
    · dsimp only
      ring
    · cases flag <;> dsimp only <;> ring
  -- the centered flux
  have hcent : centeredComplexLp Q (J j) = (∑ k : Fin d, dF k) - centeredComplexLp Q H := by
    have hz (k : Fin d) : centeredComplexLp Q (dF k) = dF k := by
      unfold centeredComplexLp
      rw [(hderiv k).integral_eq_zero]
      have h0 : Lp.const 2 (reducedLaw Q) (0 : ℂ) = 0 := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_const (p := 2) (μ := reducedLaw Q) (0 : ℂ),
          Lp.coeFn_zero ℂ 2 (reducedLaw Q)] with ω h1 h2
        rw [h1, h2]
        rfl
      rw [h0, sub_zero]
    rw [hJ, ← centeredComplexLpCLM_apply, map_sub, map_sum]
    simp only [centeredComplexLpCLM_apply, hz]
  have hav : gaussianAverage hd Q s hs (centeredComplexLp Q (J j)) =
      (∑ k : Fin d, gaussianAverage hd Q s hs (dF k)) -
        gaussianAverage hd Q s hs (centeredComplexLp Q H) := by
    change homogeneousAverageCLM Q ⟨0, by omega⟩ s hs 0 (centeredComplexLp Q (J j)) =
      (∑ k : Fin d, homogeneousAverageCLM Q ⟨0, by omega⟩ s hs 0 (dF k)) -
        homogeneousAverageCLM Q ⟨0, by omega⟩ s hs 0 (centeredComplexLp Q H)
    rw [hcent, map_sub, map_sum]
  -- the bound for each derivative term
  have hterm (k : Fin d) : LpAtMost Q p (gaussianAverage hd Q s hs (dF k)) (c₁ * X) := by
    have hpow : (1 : ℝ) ≤ (2 + (t : ℝ)) ^ (d + 1) := one_le_pow₀ (by linarith)
    rcases le_total s 1 with hs1 | hs1
    · have hmin : min 1 (s ^ (-((d : ℝ) / 4))) = 1 :=
        min_eq_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs1
          (neg_nonpos.mpr (by positivity)))
      have hb' : ∀ᵐ ω ∂reducedLaw Q, ‖dF k ω‖ ≤ 2 * K * E := by
        filter_upwards [Lp.coeFn_add ((hv k).toLp _) ((hw k).toLp _), (hv k).coeFn_toLp,
          (hw k).coeFn_toLp, (hm j k).2.1, (hm' k j k).2.1, hGE, hUb] with ω h1 h2 h3 h4 h5 h6 h7
        simp only [hdF]
        rw [h1, Pi.add_apply, h2, h3, two_mul, add_mul]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
          exact mul_le_mul h4 (h6 k) (norm_nonneg _) hK
        · rw [norm_mul]
          exact mul_le_mul h5 h7 (norm_nonneg _) hK
      have hf : MemLp (dF k : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) :=
        MemLp.of_bound (Lp.aestronglyMeasurable _) _ hb'
      have h := UnitInitialization.gaussian_average_bound hd Q p hp _ hf s hs
      have hn' : (eLpNorm (dF k : FieldPair d → ℂ) (ENNReal.ofReal p)
          (reducedLaw Q)).toReal ≤ 2 * K * E :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (LpAtMost.of_ae_bound hb')
      unfold LpAtMost
      rw [← ENNReal.ofReal_toReal h.1.ne]
      refine ENNReal.ofReal_le_ofReal ((h.2.trans hn').trans ?_)
      have hEX : E ≤ X := by
        rw [hX, hmin, mul_one]
        exact le_mul_of_one_le_left hE0 hpow
      refine mul_le_mul ?_ hEX hE0 hc₁0
      exact le_add_of_nonneg_left (by positivity)
    · have hmin : min 1 (s ^ (-((d : ℝ) / 4))) = s ^ (-((d : ℝ) / 4)) :=
        min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos hs1
          (neg_nonpos.mpr (by positivity)))
      obtain ⟨hFb, hFa⟩ := multiplier_value_data hR hK (hm j k) U hUb happ
      have hF2 := lpAtMost_average_of_local_approximants hd Q hp hCB hfr hB ht0
        (mul_nonneg hK hE0) (F k) hFb hFa (s / 2) (half_pos hs)
      have hmem : MemLp (gaussianAverage hd Q (s / 2) (half_pos hs)
          (centeredComplexLp Q (F k)) : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) :=
        lt_of_le_of_lt hF2 ENNReal.ofReal_lt_top
      have h := eLpNorm_gaussianAverage_horizontalDerivative_le hd Q p hp s hs k (F k) (dF k)
        (hderiv k) hmem
      set Y := (CB + 2) * (2 + (t : ℝ)) ^ (d + 1) * (2 * (K * E)) *
        min 1 ((s / 2) ^ (-((d : ℝ) / 4))) with hY
      have hY0 : 0 ≤ Y :=
        mul_nonneg (by positivity)
          (le_min zero_le_one (Real.rpow_nonneg (half_pos hs).le _))
      have hn' := ENNReal.toReal_le_of_le_ofReal hY0 hF2
      have hhalf : (s / 2) ^ (-(1 : ℝ) / 2) ≤ 2 := by
        refine (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2)
          (by linarith) (by norm_num)).trans ?_
        refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num) (by norm_num : (-1 : ℝ) ≤ -1 / 2)).trans ?_
        rw [Real.rpow_neg_one]
        norm_num
      have hscale : (s / 2) ^ (-((d : ℝ) / 4)) = T * s ^ (-((d : ℝ) / 4)) := by
        rw [div_eq_inv_mul, Real.mul_rpow (by norm_num) hs.le, Real.inv_rpow zero_le_two,
          Real.rpow_neg zero_le_two, inv_inv]
      have hYX : Y ≤ (CB + 2) * (2 * K) * T * X := by
        have h1 : min 1 ((s / 2) ^ (-((d : ℝ) / 4))) ≤ T * s ^ (-((d : ℝ) / 4)) :=
          (min_le_right _ _).trans hscale.le
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
        rw [hX, hmin]
        ring
      unfold LpAtMost
      rw [← ENNReal.ofReal_toReal h.1.ne]
      refine ENNReal.ofReal_le_ofReal (h.2.trans ?_)
      have h2 : (sourceReducedBound D.ellipticity + 1) * (s / 2) ^ (-(1 : ℝ) / 2) ≤ A * 2 :=
        (mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg (half_pos hs).le _)).trans
            (mul_le_mul_of_nonneg_left hhalf hA0)
      refine (mul_le_mul h2 (hn'.trans hYX) ENNReal.toReal_nonneg (by positivity)).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hX0
      exact le_add_of_nonneg_right (by positivity)
  have hrest : LpAtMost Q p (gaussianAverage hd Q s hs (centeredComplexLp Q H)) (c₂ * X) := by
    obtain ⟨hHb, hHa⟩ := multiplier_value_data hR hKn0 hn U hUb happ
    refine (lpAtMost_average_of_local_approximants hd Q hp hCB hfr hB ht0
      (mul_nonneg hKn0 hE0) H hHb hHa s hs).mono ?_
    have h : (∑ k : Fin d, (K + K * ‖c k‖)) * E ≤ (d : ℝ) * (5 * K) * E :=
      mul_le_mul_of_nonneg_right hKn hE0
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h zero_le_two) (by positivity))
      hmin0).trans (le_of_eq ?_)
    rw [hc₂, hX]
    ring
  have hsum := LpAtMost.finsetSum Finset.univ hp1 (fun _ _ => mul_nonneg hc₁0 hX0)
    (fun k _ => hterm k)
  have htot := hsum.sub hp1 (Finset.sum_nonneg fun _ _ => mul_nonneg hc₁0 hX0)
    (mul_nonneg hc₂0 hX0) hrest
  rw [← hav] at htot
  have hfinal : (∑ _k : Fin d, c₁ * X) + c₂ * X ≤
      C * (2 + (t : ℝ)) ^ (N + (d + 1)) * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) *
        min 1 (s ^ (-((d : ℝ) / 4))) := by
    have hsum' : (∑ _k : Fin d, c₁ * X) + c₂ * X = ((d : ℝ) * c₁ + c₂) * X := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hCle : ((d : ℝ) * c₁ + c₂) * Cv ≤ C := by
      have := le_max_right Cv (((d : ℝ) * c₁ + c₂) * Cv)
      linarith
    have hCvC : Cv ≤ C := by
      have := le_max_left Cv (((d : ℝ) * c₁ + c₂) * Cv)
      linarith
    have hexp : Real.exp (Cv * ‖ζ‖ ^ 2 * (t : ℝ)) ≤ Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) := by
      apply Real.exp_le_exp.mpr
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hCvC (by positivity)
    rw [hsum']
    calc ((d : ℝ) * c₁ + c₂) * X
        = (((d : ℝ) * c₁ + c₂) * Cv) * (2 + (t : ℝ)) ^ (N + (d + 1)) *
            Real.exp (Cv * ‖ζ‖ ^ 2 * (t : ℝ)) * min 1 (s ^ (-((d : ℝ) / 4))) := by
          rw [hX, hE, pow_add]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hmin0
          exact mul_le_mul (mul_le_mul_of_nonneg_right hCle (by positivity)) hexp
            (Real.exp_pos _).le (mul_nonneg hC0.le (by positivity))
  have hbound := htot.mono hfinal
  refine ⟨lt_of_le_of_lt hbound ENNReal.ofReal_lt_top, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg (mul_nonneg hC0.le (by positivity)) (Real.exp_pos _).le) hmin0)
    hbound

end Dec19

end EinsteinFull
