/-
The uncentered evolved observables and their horizontal gradients, for every time.

A generator pair (or a pair for the bilinear transpose) with bounded values has a
horizontal gradient whose energy on a unit ball is bounded along almost every orbit, by
the deterministic gradient estimate on balls. The three local observables have bounded
generator images, the semigroups propagate generator pairs, and bounded data evolve to
functions with at most exponential growth in time.
-/
import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.BoundedGeneratorImages
import EinsteinFull.Dec19.AdjointStationaryData
import EinsteinFull.Calculus.C1LocalTimeGradientMoment
import EinsteinFull.Calculus.ComplexSemigroupUniquenessSupport
import EinsteinFull.Calculus.ComplexTransposeResolventSupport
import EinsteinRelation.Correctors.P53SourceSkewHeatSmoothedDivergence

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

noncomputable section
namespace EinsteinFull.Dec19
open EinsteinRelation EinsteinFull.Blueprint

variable {d : ℕ}

/-- The deterministic estimate on the balls of radius one and two gives the local bound of a
function and of its gradient along almost every orbit. -/
private theorem unit_ball_bound_of_estimate {Λ r : ℝ} (Q : EnvironmentLaw d Λ r)
    (f g : Lp ℂ 2 (reducedLaw Q)) (G : Fin d → Lp ℂ 2 (reducedLaw Q))
    {M L A : ℝ} (hM : 0 ≤ M) (hL : 0 < L) (hA : 0 ≤ A)
    (hf : ∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ M) (hg : ∀ᵐ ω ∂reducedLaw Q, ‖g ω‖ ≤ M)
    (hest : ∀ᵐ ω ∂reducedLaw Q, ∀ z : Vec d,
      (L⁻¹ / 4) * (∫ x in {x | euclideanNorm (x - z) ≤ 1},
          ∑ j, ‖G j (translate x ω)‖ ^ 2) ≤
        A * (∫ x in {x | euclideanNorm (x - z) ≤ 2}, ‖f (translate x ω)‖ ^ 2) +
        (1 / 2) * (∫ x in {x | euclideanNorm (x - z) ≤ 2}, ‖g (translate x ω)‖ ^ 2))
    (x : Vec d) :
    ∀ᵐ ω ∂reducedLaw Q,
      IntegrableOn (fun y => ∑ j, ‖G j (translate y ω)‖ ^ 2) (openBall x 1) ∧
      ‖f (translate x ω)‖ +
          Real.sqrt (∫ y in openBall x 1, ∑ j, ‖G j (translate y ω)‖ ^ 2) ≤
        (1 + Real.sqrt (4 * L * (A + 1 / 2) *
          volume.real {y : Vec d | euclideanNorm (y - 0) ≤ 2})) * M := by
  have := reducedLaw_probability Q
  set V : ℝ := volume.real {y : Vec d | euclideanNorm (y - 0) ≤ 2} with hVdef
  have hV : 0 ≤ V := measureReal_nonneg
  have hvol : volume.real {y : Vec d | euclideanNorm (y - x) ≤ 2} = V := by
    have he : {y : Vec d | euclideanNorm (y - x) ≤ 2} =
        (fun y => y + -x) ⁻¹' {y : Vec d | euclideanNorm (y - 0) ≤ 2} := by
      ext y
      simp [sub_eq_add_neg]
    rw [hVdef, he, measureReal_def, measureReal_def, measure_preimage_add_right]
  have hcompact (R : ℝ) : IsCompact {y : Vec d | euclideanNorm (y - x) ≤ R} :=
    isCompact_physical_euclidean_closedBall x R
  have hfx : ∀ᵐ ω ∂reducedLaw Q, ‖f (translate x ω)‖ ≤ M := by
    have h : ∀ᵐ ω ∂Measure.map (translate x) (reducedLaw Q), ‖f ω‖ ≤ M := by
      rw [reducedLaw_stationary Q x]
      exact hf
    exact ae_of_ae_map (Probability.measurable_translate x).aemeasurable h
  filter_upwards [hest, hfx,
    Correctors.ae_ae_translate_of_ae (reducedLaw Q) (reducedLaw_stationary Q) hf,
    Correctors.ae_ae_translate_of_ae (reducedLaw Q) (reducedLaw_stationary Q) hg,
    ae_all_iff.mpr (fun j => ae_complex_orbit_memLp_on_all_compacts
      (reducedLaw Q) (reducedLaw_stationary Q) (G j))] with ω he hfω hfo hgo hG
  have hsq (h : Lp ℂ 2 (reducedLaw Q))
      (hh : ∀ᵐ y ∂(volume : Measure (Vec d)), ‖h (translate y ω)‖ ≤ M) :
      (∫ y in {y | euclideanNorm (y - x) ≤ 2}, ‖h (translate y ω)‖ ^ 2) ≤ M ^ 2 * V := by
    have hfin : volume {y : Vec d | euclideanNorm (y - x) ≤ 2} ≠ ∞ :=
      (hcompact 2).measure_lt_top.ne
    refine (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
      (integrableOn_const (C := M ^ 2) hfin) (ae_restrict_of_ae ?_)).trans (le_of_eq ?_)
    · filter_upwards [hh] with y hy
      exact pow_le_pow_left₀ (norm_nonneg _) hy 2
    · rw [setIntegral_const, smul_eq_mul, hvol, mul_comm]
  have hint : IntegrableOn (fun y => ∑ j, ‖G j (translate y ω)‖ ^ 2)
      {y : Vec d | euclideanNorm (y - x) ≤ 1} := by
    refine integrable_finsetSum _ (fun j _ => ?_)
    have h := hG j _ (hcompact 1)
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hsub : openBall x 1 ⊆ {y : Vec d | euclideanNorm (y - x) ≤ 1} :=
    fun y (hy : euclideanNorm (y - x) < 1) => hy.le
  refine ⟨hint.mono_set hsub, ?_⟩
  have hopen : (∫ y in openBall x 1, ∑ j, ‖G j (translate y ω)‖ ^ 2) ≤
      ∫ y in {y | euclideanNorm (y - x) ≤ 1}, ∑ j, ‖G j (translate y ω)‖ ^ 2 :=
    setIntegral_mono_set hint
      (ae_of_all _ fun y => Finset.sum_nonneg fun j _ => sq_nonneg _)
      (LE.le.eventuallySubset hsub)
  have henergy : (∫ y in openBall x 1, ∑ j, ‖G j (translate y ω)‖ ^ 2) ≤
      (4 * L * (A + 1 / 2) * V) * M ^ 2 := by
    refine hopen.trans ?_
    have h1 := (he x).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hsq f hfo) hA)
      (mul_le_mul_of_nonneg_left (hsq g hgo) (by norm_num : (0 : ℝ) ≤ 1 / 2)))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * L)
    have h3 : 4 * L * (L⁻¹ / 4) = 1 := by field_simp
    rw [← mul_assoc, h3, one_mul] at h2
    exact h2.trans (le_of_eq (by ring))
  have hroot : Real.sqrt (∫ y in openBall x 1, ∑ j, ‖G j (translate y ω)‖ ^ 2) ≤
      Real.sqrt (4 * L * (A + 1 / 2) * V) * M := by
    refine (Real.sqrt_le_sqrt henergy).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM]
  calc
    _ ≤ M + Real.sqrt (4 * L * (A + 1 / 2) * V) * M := add_le_add hfω hroot
    _ = _ := by ring

/-- A generator pair, or a pair for the bilinear transpose, with bounded values: the function
and the energy of its horizontal gradient are bounded on unit balls along almost every
orbit. -/
theorem bounded_pair_unit_ball_bound (d : ℕ) (hd : 2 ≤ d) (Λ₀ : ℝ) (hΛ₀ : 1 ≤ Λ₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (r₀ : ℝ) (Q : EnvironmentLaw d Λ₀ r₀) (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 4 →
    ∀ (f g : Lp ℂ 2 (reducedLaw Q)) (M : ℝ), 0 ≤ M →
      (∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ M) → (∀ᵐ ω ∂reducedLaw Q, ‖g ω‖ ≤ M) →
      IsComplexGeneratorPair Q i ζ f g ∨ IsComplexTransposeGeneratorPair Q i ζ f g →
    ∀ G : Fin d → Lp ℂ 2 (reducedLaw Q),
      HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) f G →
    ∀ x : Vec d, ∀ᵐ ω ∂reducedLaw Q,
      IntegrableOn (fun y => ∑ j, ‖G j (translate y ω)‖ ^ 2) (openBall x 1) ∧
      ‖f (translate x ω)‖ +
          Real.sqrt (∫ y in openBall x 1, ∑ j, ‖G j (translate y ω)‖ ^ 2) ≤ C * M := by
  have : Fact (2 ≤ d) := ⟨hd⟩
  set L : ℝ := Real.exp (2 * Λ₀) * Λ₀ with hLdef
  set B : ℝ := Classical.choose (exists_physical_gap_euclidean_cutoff d) with hBdef
  have hL : 0 < L := mul_pos (Real.exp_pos _) (zero_lt_one.trans_le hΛ₀)
  set A : ℝ := 1 / 2 + (2 * (d : ℝ) * ((d : ℝ) + 1) * L ^ 3 + 10 * L ^ 3) *
    (16 + (d : ℝ) * B ^ 2) with hAdef
  have hA : 0 ≤ A := by positivity
  set V : ℝ := volume.real {y : Vec d | euclideanNorm (y - 0) ≤ 2}
  refine ⟨1 + Real.sqrt (4 * L * (A + 1 / 2) * V), by positivity, ?_⟩
  intro r₀ Q i ζ hζ f g M hM hf hg hpair G hG x
  refine unit_ball_bound_of_estimate Q f g G hM hL hA hf hg ?_ x
  have hζ2 : ‖ζ‖ ^ 2 ≤ 16 :=
    (pow_le_pow_left₀ (norm_nonneg _) hζ 2).trans (by norm_num)
  have hfactor : ‖ζ‖ ^ 2 + (d : ℝ) * B ^ 2 / (2 - 1) ^ 2 ≤ 16 + (d : ℝ) * B ^ 2 := by
    norm_num
    linarith
  have hfactor0 : 0 ≤ ‖ζ‖ ^ 2 + (d : ℝ) * B ^ 2 / (2 - 1) ^ 2 := by positivity
  have hcoef (c : ℝ) (hc : 0 ≤ c)
      (hcle : c ≤ 2 * (d : ℝ) * ((d : ℝ) + 1) * L ^ 3 + 10 * L ^ 3) :
      1 / (2 * 1) + c * (‖ζ‖ ^ 2 + (d : ℝ) * B ^ 2 / (2 - 1) ^ 2) ≤ A := by
    rw [hAdef, mul_one]
    exact add_le_add le_rfl (mul_le_mul hcle hfactor hfactor0 (hc.trans hcle))
  have hd3 : 0 ≤ 2 * (d : ℝ) * ((d : ℝ) + 1) * L ^ 3 := by positivity
  have h10 : 0 ≤ 10 * L ^ 3 := by positivity
  rcases hpair with hpair | hpair
  · filter_upwards [local_time_physical_ball_gradient hpair hG] with ω hω z
    refine (hω z 1 2 one_pos one_lt_two 1 one_pos).trans
      (add_le_add (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _)) le_rfl)
    exact hcoef _ hd3 (le_add_of_nonneg_right h10)
  · filter_upwards [local_time_transpose_physical_ball_gradient hpair hG] with ω hω z
    refine (hω z 1 2 one_pos one_lt_two 1 one_pos).trans
      (add_le_add (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _)) le_rfl)
    exact hcoef _ h10 (le_add_of_nonneg_left hd3)

/-- For every time, the uncentered evolved observables have a horizontal gradient, and value
and unit ball energy are bounded by `C exp (C ‖ζ‖² t)`. The two hypotheses say that the forward
and the transpose semigroup grow at most exponentially on bounded data. -/
theorem uncenteredEndpoint_local_bound_of_bounded_data (d : ℕ) (hd : 2 ≤ d)
    (D : StructuralData d)
    (hForward : ∃ C : ℝ, 0 < C ∧
      ∀ (r₀ : ℝ) (Q : EnvironmentLaw d D.ellipticity r₀) (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 4 →
      ∀ P : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
        IsComplexEnvironmentSemigroup Q i ζ P →
      ∀ t : ℝ≥0, 0 < (t : ℝ) → ∀ (f : Lp ℂ 2 (reducedLaw Q)) (M : ℝ), 0 ≤ M →
        (∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ M) →
        ∀ᵐ ω ∂reducedLaw Q, ‖(P t f) ω‖ ≤ C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * M)
    (hTranspose : ∃ C : ℝ, 0 < C ∧
      ∀ (r₀ : ℝ) (Q : EnvironmentLaw d D.ellipticity r₀) (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 4 →
      ∀ P0 P : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
        IsComplexEnvironmentSemigroup Q i ζ P0 → IsComplexTransposeSemigroup Q P0 P →
      ∀ t : ℝ≥0, 0 < (t : ℝ) → ∀ (f : Lp ℂ 2 (reducedLaw Q)) (M : ℝ), 0 ≤ M →
        (∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ M) →
        ∀ᵐ ω ∂reducedLaw Q, ‖(P t f) ω‖ ≤ C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * M) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
    ∀ P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsEvolutionPair hd Q P Pdag →
    ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 4 → ∀ t : ℝ≥0,
    ∃ G : Fin d → Lp ℂ 2 (reducedLaw Q),
      HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q)
        (uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) G ∧
      ∀ x : Vec d, ∀ᵐ ω ∂reducedLaw Q,
        IntegrableOn (fun y => ∑ j, ‖G j (translate y ω)‖ ^ 2) (openBall x 1) ∧
        ‖uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t (translate x ω)‖ +
            Real.sqrt (∫ y in openBall x 1, ∑ j, ‖G j (translate y ω)‖ ^ 2) ≤
          C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) := by
  obtain ⟨N, hN, hgen⟩ := observation_generators d D
  obtain ⟨Cb, hCb, hball⟩ :=
    bounded_pair_unit_ball_bound d hd D.ellipticity D.one_le_ellipticity
  obtain ⟨Cf, hCf, hfwd⟩ := hForward
  obtain ⟨Ct, hCt, htr⟩ := hTranspose
  set Cw : ℝ := Cf + Ct with hCw
  have hCw0 : 0 < Cw := add_pos hCf hCt
  refine ⟨Cb * (Cw + 1) * (5 * N) + Cw, by positivity, ?_⟩
  intro Q hQ β a μ hobs P Pdag hpair ν ζ hζ t
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  have hS : IsComplexEnvironmentSemigroup Q i0 ζ (P ζ) := hpair.forward ζ
  have hT : IsComplexTransposeSemigroup Q (P ζ) (Pdag ζ) := hpair.transpose ζ
  set E : ℝ := Real.exp (Cw * ‖ζ‖ ^ 2 * (t : ℝ)) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  set M : ℝ := (Cw + 1) * E * (5 * N) with hM
  have hM0 : 0 ≤ M := by positivity
  have h5N : 0 ≤ 5 * N := by positivity
  have hsmall : 5 * N ≤ M :=
    le_mul_of_one_le_left h5N (one_le_mul_of_one_le_of_one_le (by linarith) hE1)
  have hgrow (C' : ℝ) (h0 : 0 ≤ C') (hC' : C' ≤ Cw) :
      C' * Real.exp (C' * ‖ζ‖ ^ 2 * (t : ℝ)) * (5 * N) ≤ M := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) ?_ (Real.exp_pos _).le
      (by positivity)) h5N
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC' (sq_nonneg _)) t.2)
  have hPb (f : Lp ℂ 2 (reducedLaw Q)) (hf : ∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ 5 * N) :
      ∀ᵐ ω ∂reducedLaw Q, ‖(P ζ t f) ω‖ ≤ M := by
    rcases eq_or_lt_of_le t.2 with h0 | h0
    · have ht0 : t = 0 := NNReal.coe_injective h0.symm
      rw [ht0, hS.1]
      exact hf.mono fun ω h => h.trans hsmall
    · exact (hfwd _ Q i0 ζ hζ _ hS t h0 f _ h5N hf).mono fun ω h =>
        h.trans (hgrow Cf hCf.le (by linarith))
  have hDb (f : Lp ℂ 2 (reducedLaw Q)) (hf : ∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ 5 * N) :
      ∀ᵐ ω ∂reducedLaw Q, ‖(Pdag ζ t f) ω‖ ≤ M := by
    rcases eq_or_lt_of_le t.2 with h0 | h0
    · have ht0 : t = 0 := NNReal.coe_injective h0.symm
      rw [ht0, hT.zero hS]
      exact hf.mono fun ω h => h.trans hsmall
    · exact (htr _ Q i0 ζ hζ _ _ hS hT t h0 f _ h5N hf).mono fun ω h =>
        h.trans (hgrow Ct hCt.le (by linarith))
  -- it suffices to find a bounded pair made of the endpoint and its generator image
  suffices h : ∃ v : Lp ℂ 2 (reducedLaw Q),
      (IsComplexGeneratorPair Q i0 ζ (uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) v ∨
        IsComplexTransposeGeneratorPair Q i0 ζ
          (uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) v) ∧
      (∀ᵐ ω ∂reducedLaw Q,
        ‖uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t ω‖ ≤ M) ∧
      ∀ᵐ ω ∂reducedLaw Q, ‖v ω‖ ≤ M by
    obtain ⟨v, hv, hu, hvb⟩ := h
    obtain ⟨G, hG⟩ : ∃ G : Fin d → Lp ℂ 2 (reducedLaw Q),
        HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q)
          (uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) G := by
      rcases hv with hv | hv
      · obtain ⟨G, hG, _⟩ := hv
        exact ⟨G, hG⟩
      · obtain ⟨G, hG, _⟩ := hv
        exact ⟨G, hG⟩
    refine ⟨G, hG, fun x => ?_⟩
    filter_upwards [hball _ Q i0 ζ hζ _ v M hM0 hu hvb hv G hG x] with ω h
    refine ⟨h.1, h.2.trans ?_⟩
    have hexp : E ≤ Real.exp ((Cb * (Cw + 1) * (5 * N) + Cw) * ‖ζ‖ ^ 2 * (t : ℝ)) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) t.2)
      exact le_add_of_nonneg_left (by positivity)
    calc Cb * M = Cb * (Cw + 1) * (5 * N) * E := by rw [hM]; ring
      _ ≤ (Cb * (Cw + 1) * (5 * N) + Cw) *
          Real.exp ((Cb * (Cw + 1) * (5 * N) + Cw) * ‖ζ‖ ^ 2 * (t : ℝ)) :=
        mul_le_mul (le_add_of_nonneg_right hCw0.le) hexp (by positivity) (by positivity)
  have hdata := hgen Q hQ β a μ hobs i0 ζ hζ
  have hNN : N ≤ 5 * N := by linarith
  have hsum (f h : Lp ℂ 2 (reducedLaw Q)) (hf : ∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ N)
      (hh : ∀ᵐ ω ∂reducedLaw Q, ‖h ω‖ ≤ N) :
      ∀ᵐ ω ∂reducedLaw Q, ‖(f + ζ • h) ω‖ ≤ 5 * N := by
    filter_upwards [Lp.coeFn_add f (ζ • h), Lp.coeFn_smul ζ h, hf, hh] with ω h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul hζ h4 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have hsmul (h : Lp ℂ 2 (reducedLaw Q)) (hh : ∀ᵐ ω ∂reducedLaw Q, ‖h ω‖ ≤ N) :
      ∀ᵐ ω ∂reducedLaw Q, ‖(ζ • h) ω‖ ≤ 5 * N := by
    filter_upwards [Lp.coeFn_smul ζ h, hh] with ω h2 h4
    rw [h2, Pi.smul_apply, smul_eq_mul, norm_mul]
    have := mul_le_mul hζ h4 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  rcases ν with j | b
  · obtain ⟨hβ, ⟨gβ, hgβ, hgβb⟩, _⟩ := hdata.1 j
    obtain ⟨hab, gA, hgA, hgAb⟩ := hdata.2.1 i0 j
    refine ⟨P ζ t (gβ + ζ • gA), Or.inl ?_, hPb _ (hsum _ _ hβ hab), hPb _ (hsum _ _ hgβb hgAb)⟩
    exact hS.map_generator (hgβ.add (hgA.smul ζ)) t
  · cases b
    · obtain ⟨hμ, gμ, hgμ, hgμb⟩ := hdata.2.2
      have hu : uncenteredEndpoint hd Q (.inr false) ζ (P ζ) (Pdag ζ) β a μ t =
          P ζ t (ζ • μ) := (map_smul (P ζ t) ζ μ).symm
      rw [hu]
      exact ⟨P ζ t (ζ • gμ), Or.inl (hS.map_generator (hgμ.smul ζ) t),
        hPb _ (hsmul _ hμ), hPb _ (hsmul _ hgμb)⟩
    · obtain ⟨hβ, _, gβ, hgβ, hgβb⟩ := hdata.1 i0
      exact ⟨Pdag ζ t gβ, Or.inr (IsComplexTransposeSemigroup.map_generator hS hT hgβ t),
        hDb _ (hβ.mono fun ω h => h.trans hNN), hDb _ (hgβb.mono fun ω h => h.trans hNN)⟩

/-- The uncentered evolved observables are bounded together with their unit ball energy by
`C exp (C ‖ζ‖² t)`, at every time, with a constant depending on the dimension and the
structural data only. -/
theorem uncenteredEndpoint_local_bound (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
    ∀ P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsEvolutionPair hd Q P Pdag →
    ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 4 → ∀ t : ℝ≥0,
    ∃ G : Fin d → Lp ℂ 2 (reducedLaw Q),
      HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q)
        (uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) G ∧
      ∀ x : Vec d, ∀ᵐ ω ∂reducedLaw Q,
        IntegrableOn (fun y => ∑ j, ‖G j (translate y ω)‖ ^ 2) (openBall x 1) ∧
        ‖uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t (translate x ω)‖ +
            Real.sqrt (∫ y in openBall x 1, ∑ j, ‖G j (translate y ω)‖ ^ 2) ≤
          C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) :=
  uncenteredEndpoint_local_bound_of_bounded_data d hd D
    (EinsteinFull.adj_stationary_forward d hd D.ellipticity D.one_le_ellipticity)
    (EinsteinFull.adj_stationary_transpose d hd D.ellipticity D.one_le_ellipticity)

end EinsteinFull.Dec19
