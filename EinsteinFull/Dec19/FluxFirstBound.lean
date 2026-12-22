import EinsteinFull.Dec19.Definitions
import EinsteinFull.Dec19.HalfTimeFormula
import EinsteinFull.Dec19.LocalApproximantAverage
import EinsteinFull.Closures.RootClosuresS3
import EinsteinFull.Frozen.ForcedScalarDecay
import EinsteinFull.Frozen.EndpointWeakFlux
import EinsteinFull.Calculus.C1EndpointFiniteP
import EinsteinFull.Calculus.CarverSFluxBlockGain
import EinsteinFull.Calculus.ComplexGeneratorUniquenessSupport
import EinsteinFull.Calculus.ComplexHorizontalClosedGraphSupport
import EinsteinFull.Calculus.ComplexLpSupport
import EinsteinFull.Blueprint.Foundation.Proofs.W2CenteredEquations

/-!
# The first bound for the flux of an evolved field

For forces with `|ζ| ≤ 2` the `L²` norm of every component of the flux is at most
`C exp (C |ζ|² t) (1 + t) ^ (-1 - d / 4)`. For large times and `|ζ| √t < t ^ η` the gradient is
controlled by the local energy estimate, and the size of the field by the forced scalar estimate.
In the remaining cases a bound with a polynomial factor in time suffices, since either the time is
bounded or `exp (|ζ|² t)` exceeds every power of the time. At time zero the gradient bound is the
limit of the bounds at small positive times.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology InnerProductSpace

noncomputable section

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- A weak limit, as `t` decreases to zero, of vectors of norm at most `M` has norm at most `M`. -/
private theorem norm_le_of_tendsto_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x : ℝ≥0 → E} {x₀ : E} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ g : E, Tendsto (fun t => ⟪g, x t⟫_ℂ) (𝓝[>] (0 : ℝ≥0)) (𝓝 ⟪g, x₀⟫_ℂ))
    (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), ‖x t‖ ≤ M) : ‖x₀‖ ≤ M := by
  have h1 : ‖⟪x₀, x₀⟫_ℂ‖ ≤ ‖x₀‖ * M := by
    refine le_of_tendsto (hw x₀).norm ?_
    filter_upwards [hb] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖x₀‖ ^ 2 ≤ ‖x₀‖ * M := by simpa using h1
  rcases (norm_nonneg x₀).eq_or_lt with h0 | h0
  · rw [← h0]; exact hM
  · rw [sq] at h2
    exact le_of_mul_le_mul_left h2 h0

/-- A gradient bound at positive times passes to time zero when the field is weakly continuous
there. -/
private theorem norm_le_at_zero {d : ℕ} {Q : Measure (FieldPair d)} [IsProbabilityMeasure Q]
    {hQ : IsStationary Q} {U : ℝ≥0 → Lp ℂ 2 Q} {G : Fin d → Lp ℂ 2 Q} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ g : Lp ℂ 2 Q,
      Tendsto (fun t => ⟪g, U t⟫_ℂ) (𝓝[>] (0 : ℝ≥0)) (𝓝 ⟪g, U 0⟫_ℂ))
    (hG : HasComplexHorizontalGradient Q hQ (U 0) G)
    (hb : ∀ t : ℝ≥0, 0 < (t : ℝ) → (t : ℝ) ≤ 1 → ‖U t‖ ≤ M ∧
      ∃ Gt : Fin d → Lp ℂ 2 Q, HasComplexHorizontalGradient Q hQ (U t) Gt ∧ ∀ k, ‖Gt k‖ ≤ M) :
    ‖U 0‖ ≤ M ∧ ∀ k, ‖G k‖ ≤ M := by
  have hev : ∀ᶠ t : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), 0 < (t : ℝ) ∧ (t : ℝ) ≤ 1 := by
    have h1 : ∀ᶠ t : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), t ≤ 1 :=
      nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
    filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
    exact ⟨by exact_mod_cast (Set.mem_Ioi.1 ht0), by exact_mod_cast ht⟩
  refine ⟨norm_le_of_tendsto_inner hM hw (hev.mono fun t ht => (hb t ht.1 ht.2).1), fun k => ?_⟩
  -- The increments of the translation orbit.
  have hinc : ∀ s : ℝ,
      ‖complexTranslation Q hQ (s • unitVector k) (U 0) - U 0‖ ≤ M * |s| := by
    intro s
    set T := complexTranslation Q hQ (s • unitVector k) with hT
    have hadj : ∀ g y : Lp ℂ 2 Q,
        ⟪g, T y - y⟫_ℂ = ⟪complexTranslation Q hQ (-(s • unitVector k)) g, y⟫_ℂ - ⟪g, y⟫_ℂ := by
      intro g y
      have hg : T (complexTranslation Q hQ (-(s • unitVector k)) g) = g := by
        have h := complexTranslation_neg_cancel Q hQ (-(s • unitVector k)) g
        rwa [neg_neg] at h
      have h1 : ⟪g, T y⟫_ℂ = ⟪complexTranslation Q hQ (-(s • unitVector k)) g, y⟫_ℂ :=
        (congrArg (fun u => ⟪u, T y⟫_ℂ) hg).symm.trans (T.inner_map_map _ _)
      rw [inner_sub_right, h1]
    refine norm_le_of_tendsto_inner (x := fun t => T (U t) - U t)
      (mul_nonneg hM (abs_nonneg _)) (fun g => ?_) (hev.mono fun t ht => ?_)
    · simp only [hadj]
      exact (hw _).sub (hw g)
    · obtain ⟨_, Gt, hGt, hGtM⟩ := hb t ht.1 ht.2
      rw [hT, ← (hGt k).integral_orbit s]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (C := M) (f := fun r => complexTranslation Q hQ (r • unitVector k) (Gt k))
        (fun r _ => by rw [norm_complexTranslation]; exact hGtM k)
      simpa using h
  refine le_of_tendsto (hG k).norm ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := hs
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_mul_eq_div,
    div_le_iff₀ (abs_pos.2 hs0)]
  exact hinc s

/-- The evolved fields are weakly continuous at time zero. -/
private theorem tendsto_inner_indexedEndpoint {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (β : Fin d → Lp ℂ 2 (reducedLaw Q))
    (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q)) (μ : Lp ℂ 2 (reducedLaw Q)) {ζ : ℂ}
    {P Pdag : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)}
    (hP : IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ P)
    (hPdag : IsComplexTransposeSemigroup Q P Pdag) (ν : EndpointIndex d)
    (g : Lp ℂ 2 (reducedLaw Q)) :
    Tendsto (fun t => ⟪g, indexedEndpoint hd Q ν ζ P Pdag β a μ t⟫_ℂ) (𝓝[>] (0 : ℝ≥0))
      (𝓝 ⟪g, indexedEndpoint hd Q ν ζ P Pdag β a μ 0⟫_ℂ) := by
  have hcont : Continuous (fun t => ⟪g, indexedEndpoint hd Q ν ζ P Pdag β a μ t⟫_ℂ) := by
    have hcen : ∀ f : Lp ℂ 2 (reducedLaw Q),
        Continuous (fun t => centeredComplexLp Q (P t f)) := by
      intro f
      simp only [← centeredComplexLpCLM_apply]
      exact (centeredComplexLpCLM Q).continuous.comp (hP.2.2.1 f)
    rcases ν with i | b
    · exact continuous_const.inner (hcen _)
    · cases b
      · exact continuous_const.inner ((hcen μ).const_smul ζ)
      · set f := β ⟨0, by omega⟩ with hf
        have hpair : ∀ u h : Lp ℂ 2 (reducedLaw Q),
            ⟪u, h⟫_ℂ = ∫ ω, (star u : Lp ℂ 2 (reducedLaw Q)) ω * h ω ∂reducedLaw Q := by
          intro u h
          rw [L2.inner_def]
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_star u] with ω hω
          rw [hω, Pi.star_apply, RCLike.inner_apply, mul_comm]
          rfl
        have he : (fun t => ⟪g, Pdag t f⟫_ℂ) = fun t => ⟪star f, P t (star g)⟫_ℂ := by
          funext t
          rw [hpair, hpair, ← hPdag t (star g) f, star_star]
          exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
        change Continuous (fun t => ⟪g, Pdag t f⟫_ℂ)
        rw [he]
        exact continuous_const.inner (hP.2.2.1 (star g))
  exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- At positive times the evolved field has a gradient, and both are bounded in `L²` with a
polynomial factor in time. -/
private theorem exists_crude_bound {d : ℕ} (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ Cdet : ℝ, ∃ N : ℕ, 1 ≤ Cdet ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)),
      IsReducedDriftObservation Q hQ β → IsReducedCoefficientObservation Q a →
      IsReducedClockObservation Q μ → ∀ ζ : ℂ,
    ∀ P Pdag : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ P →
      IsComplexTransposeSemigroup Q P Pdag → ∀ ν : EndpointIndex d,
      ‖ζ‖ ≤ 2 → ∀ t : ℝ≥0, 0 < (t : ℝ) →
      ‖indexedEndpoint hd Q ν ζ P Pdag β a μ t‖ ≤
          2 * (Cdet * (2 + (t : ℝ)) ^ N * Real.exp (Cdet * ‖ζ‖ ^ 2 * t)) ∧
      ∃ G : Fin d → Lp ℂ 2 (reducedLaw Q),
        HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q)
          (indexedEndpoint hd Q ν ζ P Pdag β a μ t) G ∧
        ∀ k, ‖G k‖ ≤ Cdet * (2 + (t : ℝ)) ^ N * Real.exp (Cdet * ‖ζ‖ ^ 2 * t) := by
  obtain ⟨Cdet, c, N, hCdet, _, hloc⟩ :=
    Blueprint.cls3_cl_node_e_u3A_forced_u2D_locality d hd D
  refine ⟨Cdet, N, hCdet, ?_⟩
  intro Q hQ β a μ hβ ha hμ ζ P Pdag hP hPdag ν hζ t ht
  have := reducedLaw_probability Q
  have hCdet0 : 0 < Cdet := by linarith
  obtain ⟨G, hG, _, hbound⟩ := hloc Q hQ β a μ hβ ha hμ ζ P Pdag hP hPdag ν
  set E : ℝ := Cdet * (2 + (t : ℝ)) ^ N * Real.exp (Cdet * ‖ζ‖ ^ 2 * t) with hE
  have hE0 : 0 < E := by positivity
  have hae := hbound t ht (hζ.trans (by norm_num))
  have hLp : ∀ (f : Lp ℂ 2 (reducedLaw Q)) (B : ℝ), 0 ≤ B →
      (∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ B) → ‖f‖ ≤ B := by
    intro f B hB hf
    have h := Lp.norm_le_of_ae_bound hB hf
    simpa [measureUnivNNReal] using h
  refine ⟨?_, G t, (hG t ht).1, fun k => hLp _ _ hE0.le ?_⟩
  · set X := uncenteredEndpoint hd Q ν ζ P Pdag β a μ t with hX
    have hXU : centeredComplexLp Q X = indexedEndpoint hd Q ν ζ P Pdag β a μ t := by
      rw [hX]
      rcases ν with i | b
      · rfl
      · cases b
        · change centeredComplexLp Q (ζ • P t μ) = ζ • centeredComplexLp Q (P t μ)
          rw [← centeredComplexLpCLM_apply, ← centeredComplexLpCLM_apply, map_smul]
        · have h0 := Blueprint.centeredEquations_endpoint_mean_zero hd hβ a μ hP hPdag
            (Sum.inr true) t
          change centeredComplexLp Q (indexedEndpoint hd Q (Sum.inr true) ζ P Pdag β a μ t) =
            indexedEndpoint hd Q (Sum.inr true) ζ P Pdag β a μ t
          unfold centeredComplexLp
          rw [h0, map_zero, sub_zero]
    have hXae : ∀ᵐ ω ∂reducedLaw Q, ‖X ω‖ ≤ E := by
      filter_upwards [hae] with ω hω
      exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hω
    have hint : ‖∫ ω, X ω ∂reducedLaw Q‖ ≤ E := by
      have := norm_integral_le_of_norm_le_const hXae
      simpa using this
    refine hLp _ _ (by positivity) ?_
    rw [← hXU]
    filter_upwards [hXae, coeFn_centeredComplexLp Q X] with ω h1 h2
    rw [h2]
    exact (norm_sub_le _ _).trans (by linarith)
  · filter_upwards [hae] with ω hω
    have h1 : ‖G t k ω‖ ≤ Real.sqrt (∑ j : Fin d, ‖G t j ω‖ ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      exact Finset.single_le_sum (f := fun j => ‖G t j ω‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ k)
    exact h1.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hω)

-- The two old estimates are instantiated in one long proof.
set_option maxHeartbeats 1000000 in
/-- The bound for large times and `|ζ| √t < t ^ η`, from the local energy estimate and the forced
scalar estimate. -/
private theorem exists_window_bound {d : ℕ} (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ η T M E : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 1 ≤ T ∧ 0 < M ∧ 0 < E ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)),
      IsReducedDriftObservation Q hQ β → IsReducedCoefficientObservation Q a →
      IsReducedClockObservation Q μ → ∀ ζ : ℂ,
    ∀ P Pdag : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ P →
      IsComplexTransposeSemigroup Q P Pdag → ∀ ν : EndpointIndex d,
      ∀ t : ℝ≥0, T ≤ (t : ℝ) → ‖ζ‖ * Real.sqrt t < (t : ℝ) ^ η →
      ∀ G : Fin d → Lp ℂ 2 (reducedLaw Q),
        HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q)
          (indexedEndpoint hd Q ν ζ P Pdag β a μ t) G →
      ∀ k, ‖G k‖ + 2 * ‖ζ‖ * ‖indexedEndpoint hd Q ν ζ P Pdag β a μ t‖ ≤
        M * Real.exp (E * ‖ζ‖ ^ 2 * t) * (1 + (t : ℝ)) ^ (-1 - (d : ℝ) / 4) := by
  obtain ⟨_, η₀, _, _, hη₀, hdec⟩ := Frozen.forced_scalar_decay d hd D
  obtain ⟨C, Dp, t₀, _, hC, hDp, ht₀, _, hsc⟩ := hdec 2 le_rfl
  obtain ⟨Cl, Cp, hCl, hCp, hloc⟩ :=
    Blueprint.cls3_cl_node_e_u3A_local_u2D_time d hd D 2 le_rfl
  set h : ℝ := 1 / 2 + (d : ℝ) / 4 with hh
  have hh0 : 0 ≤ h := by positivity
  set K : ℝ := C * (8 : ℝ) ^ h with hK
  have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ h := Real.one_le_rpow (by norm_num) hh0
  have hK0 : 0 < K := by positivity
  set η : ℝ := min η₀ (1 / 4) with hη
  have hη0 : 0 < η := lt_min hη₀ (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  set M₀ : ℝ := Cl * Real.exp Cl * K * Real.exp 1 + 2 * C * Real.exp 2 with hM₀
  have hM₀0 : 0 < M₀ := by positivity
  set E : ℝ := Cl + Cp + Dp + 2 with hE
  have hE0 : 0 < E := by positivity
  set W : ℝ := (2 : ℝ) ^ (1 + (d : ℝ) / 4) with hW
  have hW0 : 0 < W := by positivity
  refine ⟨η, 8 * t₀, M₀ * W, E, hη0, hη4, by linarith, mul_pos hM₀0 hW0, hE0, ?_⟩
  intro Q hQ β a μ hβ ha hμ ζ P Pdag hP hPdag ν t ht hwin G hG k
  have := reducedLaw_probability Q
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  set z : ℝ := ‖ζ‖ * Real.sqrt t with hz
  have hz0 : 0 ≤ z := by positivity
  have hz2 : z ^ 2 = ‖ζ‖ ^ 2 * t := by rw [hz, mul_pow, Real.sq_sqrt ht0.le]
  have hsq0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hζ1 : ‖ζ‖ ≤ 1 := by
    have h1 : (t : ℝ) ^ η ≤ Real.sqrt t := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have h2 : ‖ζ‖ * Real.sqrt t ≤ 1 * Real.sqrt t := by
      rw [one_mul]; exact (hwin.trans_le h1).le
    exact le_of_mul_le_mul_right h2 hsq0
  -- The size of the field at the times `t` and `t / 8`.
  have hmem : ∀ τ : ℝ≥0, indexedEndpoint hd Q ν ζ P Pdag β a μ τ ∈
      endpointCollection Q ⟨0, by omega⟩ ζ P Pdag β a μ τ := by
    intro τ
    rcases ν with i | b
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · cases b
      · exact Or.inr rfl
      · exact Or.inl (Or.inl rfl)
  have hsize : ∀ τ : ℝ≥0, t₀ ≤ (τ : ℝ) → ‖ζ‖ * Real.sqrt τ ≤ (τ : ℝ) ^ η₀ →
      ‖indexedEndpoint hd Q ν ζ P Pdag β a μ τ‖ ≤
        C * Real.exp (Dp * ‖ζ‖ ^ 2 * τ) *
          ((τ : ℝ) ^ (-h) + ‖ζ‖ * (τ : ℝ) ^ (-(d : ℝ) / 4)) := by
    intro τ hτ hτw
    obtain ⟨_, hB⟩ := hsc Q hQ β a μ hβ ha hμ ζ P Pdag hP hPdag
    have h1 := ((hB τ hτ hζ1 hτw _ (hmem τ)).1).2
    rw [ENNReal.ofReal_ofNat] at h1
    rw [Lp.norm_def]
    exact h1
  set Φ : ℝ := (t : ℝ) ^ (-h) + ‖ζ‖ * (t : ℝ) ^ (-(d : ℝ) / 4) with hΦ
  have hΦ0 : 0 ≤ Φ := by positivity
  have hUt : ‖indexedEndpoint hd Q ν ζ P Pdag β a μ t‖ ≤
      C * Real.exp (Dp * ‖ζ‖ ^ 2 * t) * Φ := by
    refine hsize t (by linarith) (hwin.le.trans ?_)
    exact Real.rpow_le_rpow_of_exponent_le ht1 (min_le_left _ _)
  have h8t : (((t / 8 : ℝ≥0)) : ℝ) = (t : ℝ) / 8 := by push_cast; ring
  have hτ1 : (1 : ℝ) ≤ (t : ℝ) / 8 := by linarith
  have hUt8 : ‖indexedEndpoint hd Q ν ζ P Pdag β a μ (t / 8)‖ ≤
      K * Real.exp (Dp * ‖ζ‖ ^ 2 * t) * Φ := by
    have hw8 : ‖ζ‖ * Real.sqrt ((t : ℝ) / 8) ≤ ((t : ℝ) / 8) ^ η₀ := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hτ1 (min_le_left η₀ (1 / 4)))
      rw [← hη, Real.sqrt_div ht0.le, ← mul_div_assoc, ← hz,
        Real.div_rpow ht0.le (by norm_num : (0 : ℝ) ≤ 8)]
      have h1 : (8 : ℝ) ^ η ≤ Real.sqrt 8 := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact div_le_div₀ (by positivity) hwin.le (by positivity) h1
    have h1 := hsize (t / 8) (by rw [h8t]; linarith) (by rw [h8t]; exact hw8)
    rw [h8t] at h1
    have h2 : ((t : ℝ) / 8) ^ (-h) = (8 : ℝ) ^ h * (t : ℝ) ^ (-h) := by
      rw [Real.div_rpow ht0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8),
        div_inv_eq_mul, mul_comm]
    have h3 : ((t : ℝ) / 8) ^ (-(d : ℝ) / 4) ≤ (8 : ℝ) ^ h * (t : ℝ) ^ (-(d : ℝ) / 4) := by
      rw [Real.div_rpow ht0.le (by norm_num), neg_div,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), div_inv_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hh]; linarith)
    have h4 : ((t : ℝ) / 8) ^ (-h) + ‖ζ‖ * ((t : ℝ) / 8) ^ (-(d : ℝ) / 4) ≤
        (8 : ℝ) ^ h * Φ := by
      rw [h2, hΦ, mul_add]
      refine add_le_add le_rfl ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    have h5 : Real.exp (Dp * ‖ζ‖ ^ 2 * ((t : ℝ) / 8)) ≤ Real.exp (Dp * ‖ζ‖ ^ 2 * t) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    refine h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h5 hC.le) h4 (by positivity)
      (by positivity)).trans_eq ?_)
    rw [hK]; ring
  -- The gradient, from the local energy on the ball of radius `√t`.
  obtain ⟨G', V, hGV, hen⟩ := hloc Q hQ β a μ hβ ha hμ ζ P Pdag hP hPdag ν
  have hGG : G = G' t := hG.unique (hGV t ht0).1
  have hGk : ‖G k‖ ≤ Cl * (1 + z) ^ Cl * (t : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.exp (Cp * ‖ζ‖ ^ 2 * t) *
        ‖indexedEndpoint hd Q ν ζ P Pdag β a μ (t / 8)‖ := by
    obtain ⟨_, hball⟩ := hen t ht0
    obtain ⟨hm, hb⟩ := hball (Real.sqrt t) 0 le_rfl
    rw [ENNReal.ofReal_ofNat] at hm hb
    have h1 := Blueprint.carverS_flux_block_global_gradient_l2_le_energy Q t (Real.sqrt t) hsq0 0
      (G' t) (V t) k
    rw [Calculus.S1.l2Size_eq_norm_toLp hm, Lp.norm_toLp] at h1
    rw [hGG, Lp.norm_def (indexedEndpoint hd Q ν ζ P Pdag β a μ (t / 8))]
    exact h1.trans hb
  -- Collect the powers of `t` and absorb the powers of `z` into the exponential.
  set w : ℝ := (t : ℝ) ^ (-1 - (d : ℝ) / 4) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos ht0 _
  have hhalf : (t : ℝ) ^ (-(1 / 2 : ℝ)) * Φ = w * (1 + z) := by
    have h1 : (t : ℝ) ^ (-(1 / 2 : ℝ)) * (t : ℝ) ^ (-h) = w := by
      rw [hw, ← Real.rpow_add ht0]; congr 1; rw [hh]; ring
    have h2 : (t : ℝ) ^ (-(1 / 2 : ℝ)) * (t : ℝ) ^ (-(d : ℝ) / 4) = w * Real.sqrt t := by
      rw [hw, Real.sqrt_eq_rpow, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 1; ring
    rw [hΦ, mul_add, h1, mul_left_comm, h2, hz]; ring
  have hfull : ‖ζ‖ * Φ = w * (z + z ^ 2) := by
    have h1 : (t : ℝ) ^ (-h) = w * Real.sqrt t := by
      rw [hw, Real.sqrt_eq_rpow, ← Real.rpow_add ht0]; congr 1; rw [hh]; ring
    have h2 : (t : ℝ) ^ (-(d : ℝ) / 4) = w * t := by
      conv_rhs => arg 2; rw [← Real.rpow_one (t : ℝ)]
      rw [hw, ← Real.rpow_add ht0]; congr 1; ring
    rw [hz2, hΦ, h1, h2, hz]; ring
  have hexp1 : (1 + z) ^ Cl ≤ Real.exp Cl * Real.exp (Cl * z ^ 2) := by
    have h1 : 1 + z ≤ Real.exp (1 + z ^ 2) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      nlinarith [sq_nonneg (z - 1)]
    refine (Real.rpow_le_rpow (by positivity) h1 (by linarith)).trans_eq ?_
    rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  have hexp2 : 1 + z ≤ Real.exp 1 * Real.exp (z ^ 2) := by
    rw [← Real.exp_add]
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [sq_nonneg (z - 1)]
  have hexp3 : z + z ^ 2 ≤ Real.exp 2 * Real.exp (2 * z ^ 2) := by
    rw [← Real.exp_add]
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [sq_nonneg (z - 1), sq_nonneg z]
  have hfirst : ‖G k‖ ≤ Cl * Real.exp Cl * K * Real.exp 1 * Real.exp (E * z ^ 2) * w := by
    have h1 : ‖G k‖ ≤ Cl * (1 + z) ^ Cl * (t : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (Cp * z ^ 2) * (K * Real.exp (Dp * z ^ 2) * Φ) := by
      have e1 : Cp * ‖ζ‖ ^ 2 * (t : ℝ) = Cp * z ^ 2 := by rw [hz2]; ring
      have e2 : Dp * ‖ζ‖ ^ 2 * (t : ℝ) = Dp * z ^ 2 := by rw [hz2]; ring
      rw [e1] at hGk
      rw [e2] at hUt8
      exact hGk.trans (mul_le_mul_of_nonneg_left hUt8 (by positivity))
    have h2 : Cl * (1 + z) ^ Cl * (t : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (Cp * z ^ 2) * (K * Real.exp (Dp * z ^ 2) * Φ) =
        Cl * K * Real.exp (Cp * z ^ 2) * Real.exp (Dp * z ^ 2) * w *
          ((1 + z) ^ Cl * (1 + z)) := by
      have := hhalf
      linear_combination
        (Cl * (1 + z) ^ Cl * Real.exp (Cp * z ^ 2) * K * Real.exp (Dp * z ^ 2)) * this
    have h3 : (1 + z) ^ Cl * (1 + z) ≤
        (Real.exp Cl * Real.exp (Cl * z ^ 2)) * (Real.exp 1 * Real.exp (z ^ 2)) :=
      mul_le_mul hexp1 hexp2 (by positivity) (by positivity)
    have h4 : Real.exp (Cp * z ^ 2) * Real.exp (Dp * z ^ 2) * Real.exp (Cl * z ^ 2) *
        Real.exp (z ^ 2) ≤ Real.exp (E * z ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [hE]; nlinarith [sq_nonneg z]
    refine h1.trans (h2.le.trans ?_)
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    have h5 := mul_le_mul_of_nonneg_left h4
      (show 0 ≤ Cl * Real.exp Cl * K * Real.exp 1 * w by positivity)
    linear_combination h5
  have hsecond : 2 * ‖ζ‖ * ‖indexedEndpoint hd Q ν ζ P Pdag β a μ t‖ ≤
      2 * C * Real.exp 2 * Real.exp (E * z ^ 2) * w := by
    have e2 : Dp * ‖ζ‖ ^ 2 * (t : ℝ) = Dp * z ^ 2 := by rw [hz2]; ring
    rw [e2] at hUt
    have h1 : 2 * ‖ζ‖ * ‖indexedEndpoint hd Q ν ζ P Pdag β a μ t‖ ≤
        2 * C * Real.exp (Dp * z ^ 2) * w * (z + z ^ 2) := by
      refine (mul_le_mul_of_nonneg_left hUt (by positivity)).trans_eq ?_
      linear_combination (2 * C * Real.exp (Dp * z ^ 2)) * hfull
    have h4 : Real.exp (Dp * z ^ 2) * Real.exp (2 * z ^ 2) ≤ Real.exp (E * z ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [hE]; nlinarith [sq_nonneg z]
    refine h1.trans ((mul_le_mul_of_nonneg_left hexp3 (by positivity)).trans ?_)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * C * Real.exp 2 * w by positivity)
    linear_combination h5
  have hwW : w ≤ W * (1 + (t : ℝ)) ^ (-1 - (d : ℝ) / 4) := by
    have he : -1 - (d : ℝ) / 4 = -(1 + (d : ℝ) / 4) := by ring
    have h1 : (2 * (t : ℝ)) ^ (-(1 + (d : ℝ) / 4)) ≤ (1 + (t : ℝ)) ^ (-(1 + (d : ℝ) / 4)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
        (neg_nonpos.2 (by positivity))
    have h2 : w = W * (2 * (t : ℝ)) ^ (-(1 + (d : ℝ) / 4)) := by
      rw [hw, hW, he, Real.mul_rpow (by norm_num) ht0.le, ← mul_assoc,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
    rw [h2, he]
    exact mul_le_mul_of_nonneg_left h1 hW0.le
  have hexpz : Real.exp (E * ‖ζ‖ ^ 2 * t) = Real.exp (E * z ^ 2) := by
    rw [hz2, mul_assoc]
  rw [hexpz]
  calc ‖G k‖ + 2 * ‖ζ‖ * ‖indexedEndpoint hd Q ν ζ P Pdag β a μ t‖
      ≤ M₀ * Real.exp (E * z ^ 2) * w := by
        refine (add_le_add hfirst hsecond).trans_eq ?_
        rw [hM₀]; ring
    _ ≤ M₀ * Real.exp (E * z ^ 2) * (W * (1 + (t : ℝ)) ^ (-1 - (d : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hwW (by positivity)
    _ = M₀ * W * Real.exp (E * z ^ 2) * (1 + (t : ℝ)) ^ (-1 - (d : ℝ) / 4) := by ring

/-- At every time the gradient, and `2 |ζ|` times the field, are bounded with the decay
`(1 + t) ^ (-1 - d / 4)`. -/
private theorem exists_gradient_bound {d : ℕ} (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ M E : ℝ, 0 < M ∧ 0 < E ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)),
      IsReducedDriftObservation Q hQ β → IsReducedCoefficientObservation Q a →
      IsReducedClockObservation Q μ → ∀ ζ : ℂ,
    ∀ P Pdag : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ P →
      IsComplexTransposeSemigroup Q P Pdag → ∀ ν : EndpointIndex d,
      ‖ζ‖ ≤ 2 → ∀ t : ℝ≥0, ∀ G : Fin d → Lp ℂ 2 (reducedLaw Q),
        HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q)
          (indexedEndpoint hd Q ν ζ P Pdag β a μ t) G →
      ∀ k, ‖G k‖ + 2 * ‖ζ‖ * ‖indexedEndpoint hd Q ν ζ P Pdag β a μ t‖ ≤
        M * Real.exp (E * ‖ζ‖ ^ 2 * t) * (1 + (t : ℝ)) ^ (-1 - (d : ℝ) / 4) := by
  obtain ⟨Cdet, N, hCdet, hcrude⟩ := exists_crude_bound hd D
  obtain ⟨η, T, Mw, Ew, hη, _, hT, hMw, hEw, hwin⟩ := exists_window_bound hd D
  have hCdet0 : 0 < Cdet := by linarith
  set q : ℝ := 1 + (d : ℝ) / 4 with hq
  have hq0 : 0 ≤ q := by positivity
  obtain ⟨Co, hCo, hout⟩ := power_le_exp_outside_window η ((N : ℝ) + q) hη (by positivity)
  set K : ℝ := Co + (1 + T) ^ ((N : ℝ) + q) with hK
  have hK0 : 0 < K := by
    have : 0 < (1 + T) ^ ((N : ℝ) + q) := Real.rpow_pos_of_pos (by linarith) _
    rw [hK]; linarith
  -- The bound at time zero.
  set M₀ : ℝ := 2 * (Cdet * 3 ^ N * Real.exp (Cdet * 4)) with hM₀
  have hM₀0 : 0 < M₀ := by positivity
  set M₁ : ℝ := 9 * (Cdet * 2 ^ N * K) with hM₁
  have hM₁0 : 0 < M₁ := by positivity
  refine ⟨5 * M₀ + M₁ + Mw, Cdet + 1 + Ew, by positivity, by positivity, ?_⟩
  intro Q hQ β a μ hβ ha hμ ζ P Pdag hP hPdag ν hζ t G hG k
  have := reducedLaw_probability Q
  set U : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) :=
    fun τ => indexedEndpoint hd Q ν ζ P Pdag β a μ τ with hU
  change ‖G k‖ + 2 * ‖ζ‖ * ‖U t‖ ≤ _
  change HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) (U t) G at hG
  set w : ℝ := (1 + (t : ℝ)) ^ (-q) with hw
  have hwe : (1 + (t : ℝ)) ^ (-1 - (d : ℝ) / 4) = w := by
    rw [hw, hq]; congr 1; ring
  rw [hwe]
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  have hfour : 2 * ‖ζ‖ ≤ 4 := by linarith
  have hmono : ∀ F : ℝ, F ≤ Cdet + 1 + Ew →
      Real.exp (F * ‖ζ‖ ^ 2 * t) ≤ Real.exp ((Cdet + 1 + Ew) * ‖ζ‖ ^ 2 * t) := by
    intro F hF
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hF (sq_nonneg _)) t.coe_nonneg)
  have hfinish : ∀ M F : ℝ, 0 ≤ M → M ≤ 5 * M₀ + M₁ + Mw → F ≤ Cdet + 1 + Ew →
      ‖G k‖ + 2 * ‖ζ‖ * ‖U t‖ ≤ M * Real.exp (F * ‖ζ‖ ^ 2 * t) * w →
      ‖G k‖ + 2 * ‖ζ‖ * ‖U t‖ ≤
        (5 * M₀ + M₁ + Mw) * Real.exp ((Cdet + 1 + Ew) * ‖ζ‖ ^ 2 * t) * w := by
    intro M F hM0 hM hF h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hM (hmono F hF) (Real.exp_pos _).le (by positivity)) hw0.le)
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h0 | h0
  · -- Time zero.
    subst h0
    have hb : ∀ τ : ℝ≥0, 0 < (τ : ℝ) → (τ : ℝ) ≤ 1 → ‖U τ‖ ≤ M₀ ∧
        ∃ Gt : Fin d → Lp ℂ 2 (reducedLaw Q),
          HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) (U τ) Gt ∧
          ∀ k, ‖Gt k‖ ≤ M₀ := by
      intro τ hτ hτ1
      obtain ⟨hUτ, Gt, hGt, hGtb⟩ := hcrude Q hQ β a μ hβ ha hμ ζ P Pdag hP hPdag ν hζ τ hτ
      have hE : Cdet * (2 + (τ : ℝ)) ^ N * Real.exp (Cdet * ‖ζ‖ ^ 2 * τ) ≤
          Cdet * 3 ^ N * Real.exp (Cdet * 4) := by
        have h1 : (2 + (τ : ℝ)) ^ N ≤ 3 ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        have h2 : Cdet * ‖ζ‖ ^ 2 * (τ : ℝ) ≤ Cdet * 4 := by
          have h3 : ‖ζ‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg ζ]
          have h4 := mul_le_mul h3 hτ1 hτ.le (by norm_num : (0 : ℝ) ≤ 4)
          rw [mul_one] at h4
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h4 hCdet0.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCdet0.le) (Real.exp_le_exp.2 h2)
          (Real.exp_pos _).le (by positivity)
      refine ⟨hUτ.trans (mul_le_mul_of_nonneg_left hE (by norm_num)), Gt, hGt, fun k => ?_⟩
      refine ((hGtb k).trans hE).trans ?_
      rw [hM₀]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    obtain ⟨hU0, hG0⟩ := norm_le_at_zero (U := U) hM₀0.le
      (fun g => tendsto_inner_indexedEndpoint hd Q β a μ hP hPdag ν g) hG hb
    refine hfinish (5 * M₀) 0 (by positivity) (by linarith) (by positivity) ?_
    have h1 : w = 1 := by rw [hw]; simp
    rw [h1, zero_mul, zero_mul, Real.exp_zero, mul_one, mul_one]
    have h2 := mul_le_mul hfour hU0 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    linarith [hG0 k]
  have ht0 : (0 : ℝ) < t := by exact_mod_cast h0
  by_cases hcase : T ≤ (t : ℝ) ∧ ‖ζ‖ * Real.sqrt t < (t : ℝ) ^ η
  · exact hfinish Mw Ew hMw.le (by linarith) (by linarith)
      (by
        have h := hwin Q hQ β a μ hβ ha hμ ζ P Pdag hP hPdag ν t hcase.1 hcase.2 G hG k
        rwa [hwe] at h)
  -- Bounded times, and forces for which the exponential absorbs every power of the time.
  have habs : (1 + (t : ℝ)) ^ ((N : ℝ) + q) ≤ K * Real.exp (‖ζ‖ ^ 2 * t) := by
    have hexp : 1 ≤ Real.exp (‖ζ‖ ^ 2 * t) := Real.one_le_exp (by positivity)
    have hT0 : 0 ≤ (1 + T) ^ ((N : ℝ) + q) := Real.rpow_nonneg (by linarith) _
    by_cases hbig : T ≤ (t : ℝ)
    · have hz : (t : ℝ) ^ η ≤ ‖ζ‖ * Real.sqrt t := le_of_not_gt fun h => hcase ⟨hbig, h⟩
      refine (hout t ‖ζ‖ (hT.trans hbig) (norm_nonneg _) hz).trans ?_
      exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (Real.exp_pos _).le
    · have h1 : (1 + (t : ℝ)) ^ ((N : ℝ) + q) ≤ (1 + T) ^ ((N : ℝ) + q) :=
        Real.rpow_le_rpow (by positivity) (by linarith [le_of_lt (not_le.1 hbig)])
          (by positivity)
      refine h1.trans ((show (1 + T) ^ ((N : ℝ) + q) ≤ K by rw [hK]; linarith).trans ?_)
      exact le_mul_of_one_le_right hK0.le hexp
  obtain ⟨hUt, Gt, hGt, hGtb⟩ := hcrude Q hQ β a μ hβ ha hμ ζ P Pdag hP hPdag ν hζ t ht0
  have hGG : G = Gt := hG.unique hGt
  set B : ℝ := Cdet * (2 + (t : ℝ)) ^ N * Real.exp (Cdet * ‖ζ‖ ^ 2 * t) with hB
  have hB0 : 0 ≤ B := by positivity
  have h5 : ‖G k‖ + 2 * ‖ζ‖ * ‖U t‖ ≤ 9 * B := by
    have h1 : ‖G k‖ ≤ B := by rw [hGG]; exact hGtb k
    have h2 := mul_le_mul hfour hUt (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have hpoly : (2 + (t : ℝ)) ^ N ≤ 2 ^ N * (K * Real.exp (‖ζ‖ ^ 2 * t)) * w := by
    have h1 : (2 + (t : ℝ)) ^ N ≤ 2 ^ N * (1 + (t : ℝ)) ^ N := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : (1 + (t : ℝ)) ^ N = (1 + (t : ℝ)) ^ ((N : ℝ) + q) * w := by
      rw [hw, ← Real.rpow_add (by positivity), add_neg_cancel_right, Real.rpow_natCast]
    refine h1.trans ?_
    rw [h2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by positivity)) hw0.le
  refine hfinish M₁ (Cdet + 1) hM₁0.le (by linarith) (by linarith) (h5.trans ?_)
  have hsplit : Real.exp ((Cdet + 1) * ‖ζ‖ ^ 2 * t) =
      Real.exp (Cdet * ‖ζ‖ ^ 2 * t) * Real.exp (‖ζ‖ ^ 2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h6 := mul_le_mul_of_nonneg_left hpoly
    (show 0 ≤ 9 * Cdet * Real.exp (Cdet * ‖ζ‖ ^ 2 * t) by positivity)
  rw [hsplit, hM₁, hB]
  linear_combination h6

/-- The `L²` norm of every component of a weak flux of an evolved field decays like
`(1 + t) ^ (-1 - d / 4)`, with a factor `exp (C |ζ|² t)`. -/
theorem smoothedFlux_first_bound (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
    ∀ P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsEvolutionPair hd Q P Pdag →
    ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 2 → ∀ t : ℝ≥0,
    ∀ G J : Fin d → Lp ℂ 2 (reducedLaw Q),
      IsEndpointWeakFlux hd Q ν ζ a
        (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) G J →
    ∀ j : Fin d, ‖J j‖ ≤
      C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * (1 + (t : ℝ)) ^ (-1 - (d : ℝ) / 4) := by
  obtain ⟨M, E, hM, hE, hgrad⟩ := exists_gradient_bound hd D
  obtain ⟨Ka, hKa, hobs⟩ := EinsteinFull.EndpointFiniteP.observation_bounds d D
  obtain ⟨_, Kh, _, hKh, hhom⟩ := exists_homogenizedCoefficient_bounds D
  set C : ℝ := (Ka + Kh) * (d * M) + E with hC
  have hsum0 : 0 ≤ (Ka + Kh) * (d * M) := by positivity
  have hC0 : 0 < C := by rw [hC]; linarith
  refine ⟨C, hC0, ?_⟩
  intro Q hQ β a μ hobsT P Pdag hPP ν ζ hζ t G J hflux j
  have := reducedLaw_probability Q
  set U := indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t with hU
  set c : Fin d → ℂ := fun k => match ν with
    | .inr true => 2 * ζ * (unitVector (⟨0, by omega⟩ : Fin d) k : ℂ)
    | _ => 0 with hc
  set g : Fin d → Lp ℂ 2 (reducedLaw Q) := fun k => G k - c k • U with hg
  have hcle : ∀ k, ‖c k‖ ≤ 2 * ‖ζ‖ := by
    intro k
    rcases ν with i | b
    · simp [hc]
    · cases b
      · simp [hc]
      · have h1 : ‖((unitVector (⟨0, by omega⟩ : Fin d) k : ℝ) : ℂ)‖ ≤ 1 := by
          unfold unitVector
          rw [Pi.single_apply]
          split <;> simp
        simp only [hc, norm_mul, Complex.norm_ofNat]
        exact mul_le_of_le_one_right (by positivity) h1
  have hJ : ∀ᵐ ω ∂reducedLaw Q, ‖J j ω‖ ≤ (Ka + Kh) * ‖∑ k : Fin d, ‖g k ω‖‖ := by
    have ha : ∀ᵐ ω ∂reducedLaw Q, ∀ k, ‖a j k ω‖ ≤ Ka :=
      ae_all_iff.2 fun k => (hobs Q hQ β a μ hobsT.drift hobsT.coefficient hobsT.clock).2.1 j k
    have hge : ∀ᵐ ω ∂reducedLaw Q, ∀ k, g k ω = G k ω - c k * U ω := by
      refine ae_all_iff.2 fun k => ?_
      filter_upwards [Lp.coeFn_sub (G k) (c k • U), Lp.coeFn_smul (c k) U] with ω h1 h2
      simp only [hg]
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
    filter_upwards [hflux.2 j, ha, hge] with ω h1 h2 h3
    have h4 : J j ω = ∑ k : Fin d, (a j k ω - (homogenizedCoefficient Q j k : ℂ)) * g k ω := by
      rw [h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h3 k]
      rcases ν with i | b
      · simp [hc]
      · cases b <;> simp [hc]
    rw [h4, Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _), Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (h2 k) ?_))
      (norm_nonneg _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hhom Q).1 j k
  have hJnorm : ‖J j‖ ≤ (Ka + Kh) * ∑ k : Fin d, ‖g k‖ := by
    have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable (J j)) hJ 2
    have h2 : eLpNorm (fun ω => ∑ k : Fin d, ‖g k ω‖) 2 (reducedLaw Q) ≤
        ∑ k : Fin d, eLpNorm (g k : FieldPair d → ℂ) 2 (reducedLaw Q) := by
      have h := eLpNorm_sum_le (μ := reducedLaw Q) (p := 2)
        (f := fun k ω => ‖g k ω‖) (s := Finset.univ) one_le_two
      have he : (∑ k : Fin d, fun ω => ‖g k ω‖) = fun ω => ∑ k : Fin d, ‖g k ω‖ := by
        funext ω; rw [Finset.sum_apply]
      rw [he] at h
      refine h.trans (Finset.sum_le_sum fun k _ => ?_)
      exact (eLpNorm_norm _ (Lp.aestronglyMeasurable (g k))).le
    have h3 := h1.trans (mul_le_mul_right h2 _)
    have htop : ∀ k ∈ (Finset.univ : Finset (Fin d)),
        eLpNorm (g k : FieldPair d → ℂ) 2 (reducedLaw Q) ≠ ∞ :=
      fun k _ => Lp.eLpNorm_ne_top (g k)
    have h4 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 htop)) h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sum htop] at h4
    simp only [Lp.norm_def]
    exact h4
  set X : ℝ := Real.exp (E * ‖ζ‖ ^ 2 * t) * (1 + (t : ℝ)) ^ (-1 - (d : ℝ) / 4) with hX
  have hX0 : 0 ≤ X := by
    have : 0 ≤ (1 + (t : ℝ)) ^ (-1 - (d : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
    positivity
  have hgk : ∀ k, ‖g k‖ ≤ M * X := by
    intro k
    have h1 := hgrad Q hQ β a μ hobsT.drift hobsT.coefficient hobsT.clock ζ (P ζ) (Pdag ζ)
      (hPP.forward ζ) (hPP.transpose ζ) ν hζ t G hflux.1 k
    rw [← hU, mul_assoc M, ← hX] at h1
    refine (norm_sub_le _ _).trans (le_trans (add_le_add le_rfl ?_) h1)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hcle k) (norm_nonneg _)
  have hsum : ∑ k : Fin d, ‖g k‖ ≤ d * (M * X) := by
    refine (Finset.sum_le_sum fun k _ => hgk k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hCE : Real.exp (E * ‖ζ‖ ^ 2 * t) ≤ Real.exp (C * ‖ζ‖ ^ 2 * t) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) t.coe_nonneg)
    rw [hC]; linarith
  calc ‖J j‖ ≤ (Ka + Kh) * (d * (M * X)) :=
        hJnorm.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = ((Ka + Kh) * (d * M)) * X := by ring
    _ ≤ C * X := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hX0
    _ ≤ C * Real.exp (C * ‖ζ‖ ^ 2 * t) * (1 + (t : ℝ)) ^ (-1 - (d : ℝ) / 4) := by
        rw [hX, mul_assoc C (Real.exp _)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCE ?_) hC0.le
        exact Real.rpow_nonneg (by positivity) _

end EinsteinFull.Dec19
