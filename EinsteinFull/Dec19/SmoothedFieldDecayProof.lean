import EinsteinFull.Dec19.Statements
import EinsteinFull.Frozen.ForcedScalarDecay
import EinsteinFull.Closures.RootClosuresS3
import EinsteinFull.Calculus.C7UnitInitializationSupport
import EinsteinFull.Calculus.S1FiniteRangeSupport
import EinsteinFull.Calculus.ComplexOperatorAnalyticSupport
import EinsteinFull.Blueprint.Foundation.Proofs.W2CenteredEquations
import EinsteinFull.Blueprint.G3.Proofs.W1Queue0420_2
import EinsteinFull.Work.W7.ClockFiniteRangeSupport

/-!
# Decay of the Gaussian averages of the evolved fields

Bounded times follow from the initialization at unit times and the contraction property of the
Gaussian average. For large times and forces with `|ζ| ≤ 1`, `|ζ| √t ≤ t ^ η₀` the decay is that of
the forced scalar estimate. For the remaining forces `exp (|ζ|² t)` is larger than every power of
`t`, so that a bound with a polynomial factor suffices; it follows from the local approximations of
the fields and the finite range of dependence.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- Every power of `t ≥ 1` is bounded by a multiple of `exp (t ^ κ)`. -/
private theorem exists_rpow_le_exp_rpow (m κ : ℝ) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 1 ≤ t → t ^ m ≤ K * Real.exp (t ^ κ) := by
  set n : ℕ := ⌈m / κ⌉₊ with hn
  refine ⟨(n.factorial : ℝ), by exact_mod_cast n.factorial_pos, fun t ht => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := by linarith
  set x : ℝ := t ^ κ with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow ht hκ.le
  have h1 : t ^ m = x ^ (m / κ) := by
    rw [hx, ← Real.rpow_mul ht0, mul_div_cancel₀ _ hκ.ne']
  have h2 : x ^ (m / κ) ≤ x ^ (n : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil _)
  have h3 := Real.pow_div_factorial_le_exp x (zero_le_one.trans hx1) n
  rw [div_le_iff₀' (by exact_mod_cast n.factorial_pos)] at h3
  rw [h1]
  exact h2.trans h3

/-- A difference of two local observations is a local observation. -/
private theorem isComplexLocalObservation_sub {d : ℕ} {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (R : ℝ) {F G : Lp ℂ 2 (reducedLaw Q)}
    (hF : IsComplexLocalObservation Q R F) (hG : IsComplexLocalObservation Q R G) :
    IsComplexLocalObservation Q R (F - G) := by
  obtain ⟨f, hf, hfe⟩ := hF
  obtain ⟨g, hg, hge⟩ := hG
  refine ⟨fun ω => f ω - g ω, hf.sub hg, ?_⟩
  filter_upwards [hfe, hge, Lp.coeFn_sub F G] with ω h1 h2 h3
  rw [h3, Pi.sub_apply, h1, h2]

/-- A local observation stays local on a larger ball. -/
private theorem isComplexLocalObservation_mono {d : ℕ} {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) {R R' : ℝ} (h : R ≤ R') {F : Lp ℂ 2 (reducedLaw Q)}
    (hF : IsComplexLocalObservation Q R F) : IsComplexLocalObservation Q R' F := by
  obtain ⟨f, hf, hfe⟩ := hF
  exact ⟨f, hf.mono (EinsteinFull.Calculus.S1.localSigma_mono
    fun x (hx : euclideanNorm x < R) => lt_of_lt_of_le hx h) le_rfl, hfe⟩

/-- The centering of the uncentered field is the evolved field. -/
private theorem centered_uncenteredEndpoint {d : ℕ} (hd : 2 ≤ d) {D : StructuralData d}
    {Q : EnvironmentLaw d D.ellipticity D.dependenceRange} {hQ : HasSmoothBounds D Q}
    {β : Fin d → Lp ℂ 2 (reducedLaw Q)} (hβ : IsReducedDriftObservation Q hQ β)
    (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q)) (μ : Lp ℂ 2 (reducedLaw Q))
    {ζ : ℂ} {P Pdag : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)}
    (hP : IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ P)
    (hPdag : IsComplexTransposeSemigroup Q P Pdag) (ν : EndpointIndex d) (t : ℝ≥0) :
    centeredComplexLp Q (uncenteredEndpoint hd Q ν ζ P Pdag β a μ t) =
      indexedEndpoint hd Q ν ζ P Pdag β a μ t := by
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

/-- For every force of absolute value at most two and every time at least one the evolved fields
and their Gaussian averages are bounded in `L^p` with a polynomial factor in time. -/
private theorem exists_polynomial_bounds {d : ℕ} (hd : 2 ≤ d) (D : StructuralData d) (p : ℝ)
    (hp : 2 ≤ p) :
    ∃ A B m : ℝ, 0 < A ∧ 0 < B ∧ 0 ≤ m ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)),
      IsReducedDriftObservation Q hQ β → IsReducedCoefficientObservation Q a →
      IsReducedClockObservation Q μ → ∀ ζ : ℂ,
    ∀ P Pdag : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ P →
      IsComplexTransposeSemigroup Q P Pdag → ∀ ν : EndpointIndex d,
      ‖ζ‖ ≤ 2 → ∀ t : ℝ≥0, 1 ≤ (t : ℝ) →
      let U := indexedEndpoint hd Q ν ζ P Pdag β a μ t
      (MemLp (U : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ∧
        (eLpNorm (U : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤
          A * (t : ℝ) ^ m * Real.exp (B * ‖ζ‖ ^ 2 * t)) ∧
      ∀ s : ℝ, ∀ hs : 0 < s,
        MemLp (gaussianAverage hd Q s hs U : FieldPair d → ℂ)
          (ENNReal.ofReal p) (reducedLaw Q) ∧
        (eLpNorm (gaussianAverage hd Q s hs U : FieldPair d → ℂ)
          (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤
            A * (t : ℝ) ^ m * Real.exp (B * ‖ζ‖ ^ 2 * t) * s ^ (-(d : ℝ) / 4) := by
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨ENNReal.one_le_ofReal.2 (by linarith)⟩
  obtain ⟨Cdet, c, N₀, hCdet, hc, hloc⟩ :=
    Blueprint.cls3_cl_node_e_u3A_forced_u2D_locality d hd D
  obtain ⟨Cs, hCs, hseries⟩ :=
    UnitInitialization.exists_gaussian_average_local_series_bound d D.ellipticity
      D.dependenceRange p hp
  set b : ℝ := c * Cdet ^ 2 with hb
  have hCdet0 : 0 < Cdet := by linarith
  have hb0 : 0 < b := mul_pos hc (pow_pos hCdet0 2)
  have hsum : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ d * Real.exp (-b * (n : ℝ) ^ 2)) := by
    have h1 := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul d hb0)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (h1.mul_left (Real.exp b))
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    have h2 : Real.exp (-b * (n : ℝ) ^ 2) ≤ Real.exp b * Real.exp (-b * ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hn hb0.le]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    push_cast
    ring
  set S : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ d * Real.exp (-b * (n : ℝ) ^ 2) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  set K₀ : ℝ := |D.dependenceRange| + 3 + 2 * Cdet with hK₀
  have hK₀0 : 0 < K₀ := by
    have := abs_nonneg D.dependenceRange
    rw [hK₀]; linarith
  set A : ℝ := 2 * Cdet * 3 ^ N₀ + Cs * (4 * Cdet * 3 ^ N₀ * K₀ ^ d * S) + 1 with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A, Cdet, (N₀ : ℝ) + d, hA0, hCdet0, by positivity, ?_⟩
  intro Q hQ β a μ hβ ha hμ ζ P Pdag hP hPdag ν hζ t ht U
  have ht0 : (0 : ℝ) < t := by linarith
  have htpos : (0 : ℝ≥0) < t := by exact_mod_cast ht0
  have hsq : 1 ≤ Real.sqrt t := Real.one_le_sqrt.2 ht
  have := reducedLaw_probability Q
  obtain ⟨G, _, happ, hbound⟩ := hloc Q hQ β a μ hβ ha hμ ζ P Pdag hP hPdag ν
  set E : ℝ := Cdet * (2 + (t : ℝ)) ^ N₀ * Real.exp (Cdet * ‖ζ‖ ^ 2 * t) with hE
  have hE0 : 0 < E := by positivity
  set X := uncenteredEndpoint hd Q ν ζ P Pdag β a μ t with hX
  have hXU : centeredComplexLp Q X = U :=
    centered_uncenteredEndpoint hd hβ a μ hP hPdag ν t
  -- The bound for the field itself.
  have hXae : ∀ᵐ ω ∂reducedLaw Q, ‖X ω‖ ≤ E := by
    filter_upwards [hbound t htpos (hζ.trans (by norm_num))] with ω hω
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hω
  have hUae : ∀ᵐ ω ∂reducedLaw Q, ‖U ω‖ ≤ 2 * E := by
    have hint : ‖∫ ω, X ω ∂reducedLaw Q‖ ≤ E := by
      have := norm_integral_le_of_norm_le_const hXae
      simpa using this
    rw [← hXU]
    filter_upwards [hXae, coeFn_centeredComplexLp Q X] with ω h1 h2
    rw [h2]
    exact (norm_sub_le _ _).trans (by linarith)
  have hUmem : MemLp (U : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) :=
    MemLp.of_bound (Lp.aestronglyMeasurable U) (2 * E) hUae
  have hUnorm : (eLpNorm (U : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤
      2 * E := by
    have h := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p)
      (Lp.aestronglyMeasurable U) hUae
    rw [measure_univ, ENNReal.one_rpow, one_mul] at h
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  -- Size of the polynomial factors.
  have h3t : (2 + (t : ℝ)) ^ N₀ ≤ 3 ^ N₀ * (t : ℝ) ^ N₀ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hpowm : (t : ℝ) ^ ((N₀ : ℝ) + d) = (t : ℝ) ^ N₀ * (t : ℝ) ^ d := by
    rw [Real.rpow_add ht0, Real.rpow_natCast, Real.rpow_natCast]
  have htd : (1 : ℝ) ≤ (t : ℝ) ^ d := one_le_pow₀ ht
  have hEle : E ≤ Cdet * 3 ^ N₀ * (t : ℝ) ^ N₀ * Real.exp (Cdet * ‖ζ‖ ^ 2 * t) := by
    rw [hE, mul_assoc Cdet (3 ^ N₀)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3t hCdet0.le)
      (Real.exp_pos _).le
  -- The local approximations.
  set ρ : ℕ → ℝ := fun n => Cdet * Real.sqrt t * ((n : ℝ) + 1) with hρ
  have hρge : ∀ n, Cdet * Real.sqrt t ≤ ρ n := by
    intro n
    exact le_mul_of_one_le_right (by positivity) (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
  have hρmono : ∀ n, ρ n ≤ ρ (n + 1) := by
    intro n
    simp only [hρ]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hex : ∀ n : ℕ, ∃ V : Lp ℂ 2 (reducedLaw Q), IsComplexLocalObservation Q (ρ n) V ∧
      (∫ ω, V ω ∂reducedLaw Q) = 0 ∧
      ∀ᵐ ω ∂reducedLaw Q, ‖U ω - V ω‖ ≤ 2 * E * Real.exp (-b * ((n : ℝ) + 1) ^ 2) := by
    intro n
    obtain ⟨Uloc, _, hUl, _, _, hcen, _⟩ := happ t ht (ρ n) (hρge n)
    refine ⟨centeredComplexLp Q Uloc, Blueprint.isComplexLocalObservation_centered Q _ _ hUl,
      integral_centeredComplexLp Q _, ?_⟩
    rw [hXU] at hcen
    refine hcen.mono fun ω h => h.trans (le_of_eq ?_)
    have h1 : c * ρ n ^ 2 / (t : ℝ) = b * ((n : ℝ) + 1) ^ 2 := by
      simp only [hρ, hb]
      rw [mul_pow, mul_pow, Real.sq_sqrt ht0.le]
      field_simp
    rw [h1, hE, show Cdet * ‖ζ‖ ^ 2 * (t : ℝ) - b * ((n : ℝ) + 1) ^ 2 =
      Cdet * ‖ζ‖ ^ 2 * (t : ℝ) + -b * ((n : ℝ) + 1) ^ 2 by ring, Real.exp_add]
    ring
  choose V hVloc hVmean hVerr using hex
  set W : ℕ → Lp ℂ 2 (reducedLaw Q) := fun n => Nat.casesOn n 0 V with hW
  set f : ℕ → Lp ℂ 2 (reducedLaw Q) := fun n => W (n + 1) - W n with hf
  set Bn : ℕ → ℝ := fun n => 4 * E * Real.exp (-b * (n : ℝ) ^ 2) with hBn
  have hBn0 : ∀ n, 0 ≤ Bn n := fun n => by positivity
  have hflocal : ∀ n, IsComplexLocalObservation Q (ρ n) (f n) := by
    intro n
    refine isComplexLocalObservation_sub Q _ (hVloc n) ?_
    cases n with
    | zero =>
      exact ⟨fun _ => 0, measurable_const, (Lp.coeFn_zero ℂ 2 (reducedLaw Q)).symm⟩
    | succ k => exact isComplexLocalObservation_mono Q (hρmono k) (hVloc k)
  have hexpmono : ∀ x y : ℝ, x ≤ y → Real.exp (-b * y) ≤ Real.exp (-b * x) := by
    intro x y hxy
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hxy (by linarith))
  have hfae : ∀ n, ∀ᵐ ω ∂reducedLaw Q, ‖f n ω‖ ≤ Bn n := by
    intro n
    cases n with
    | zero =>
      have h0 : f 0 = V 0 := sub_zero (V 0)
      rw [h0]
      filter_upwards [hUae, hVerr 0] with ω h1 h2
      have h3 : Real.exp (-b * (((0 : ℕ) : ℝ) + 1) ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        push_cast
        linarith
      have h4 : ‖V 0 ω‖ ≤ ‖U ω‖ + ‖U ω - V 0 ω‖ := by
        have := norm_sub_le (U ω) (U ω - V 0 ω)
        rwa [sub_sub_cancel] at this
      have h5 : Bn 0 = 4 * E := by simp [hBn]
      rw [h5]
      have h6 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * E))
      linarith
    | succ k =>
      have h0 : f (k + 1) = V (k + 1) - V k := rfl
      rw [h0]
      filter_upwards [hVerr k, hVerr (k + 1), Lp.coeFn_sub (V (k + 1)) (V k)] with ω h1 h2 h3
      rw [h3, Pi.sub_apply]
      have h4 : ‖V (k + 1) ω - V k ω‖ ≤ ‖U ω - V k ω‖ + ‖U ω - V (k + 1) ω‖ := by
        have := norm_sub_le (U ω - V k ω) (U ω - V (k + 1) ω)
        rwa [sub_sub_sub_cancel_left] at this
      have h5 : Real.exp (-b * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
          Real.exp (-b * (((k + 1 : ℕ) : ℝ)) ^ 2) :=
        hexpmono _ _ (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      have h6 : Real.exp (-b * ((k : ℝ) + 1) ^ 2) =
          Real.exp (-b * (((k + 1 : ℕ) : ℝ)) ^ 2) := by push_cast; rfl
      rw [h6] at h1
      have h7 := h2.trans (mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 * E))
      simp only [hBn]
      linarith
  have hfmean : ∀ n, (∫ ω, f n ω ∂reducedLaw Q) = 0 := by
    intro n
    have hWm : ∀ k, (∫ ω, W k ω ∂reducedLaw Q) = 0 := by
      intro k
      cases k with
      | zero =>
        exact integral_eq_zero_of_ae (Lp.coeFn_zero ℂ 2 (reducedLaw Q))
      | succ j => exact hVmean j
    rw [integral_congr_ae (Lp.coeFn_sub (W (n + 1)) (W n))]
    simp only [Pi.sub_apply]
    rw [integral_sub ((Lp.memLp _).integrable one_le_two)
      ((Lp.memLp _).integrable one_le_two)]
    exact sub_eq_zero.2 ((hWm (n + 1)).trans (hWm n).symm)
  -- The series of the differences converges to the field.
  have hfsum : Summable f := by
    have hBs : Summable (fun n : ℕ => 4 * E * Real.exp (-b * (n : ℝ) ^ 2)) := by
      refine Summable.mul_left _ (Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le)
        (fun n => ?_) hsum)
      exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith))
    refine Summable.of_norm_bounded hBs fun n => ?_
    have h := Lp.norm_le_of_ae_bound (hBn0 n) (hfae n)
    rwa [measureUnivNNReal, measure_univ, ENNReal.toNNReal_one, NNReal.coe_one,
      Real.one_rpow, one_mul] at h
  have hVtend : Tendsto V atTop (𝓝 U) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ n : ℕ, ‖V n - U‖ ≤ 2 * E * Real.exp (-b * (n : ℝ)) := by
      intro n
      have h : ∀ᵐ ω ∂reducedLaw Q, ‖(V n - U) ω‖ ≤ 2 * E * Real.exp (-b * (n : ℝ)) := by
        filter_upwards [hVerr n, Lp.coeFn_sub (V n) U] with ω h1 h2
        rw [h2, Pi.sub_apply, norm_sub_rev]
        refine h1.trans (mul_le_mul_of_nonneg_left (hexpmono _ _ ?_) (by positivity))
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      have h' := Lp.norm_le_of_ae_bound (by positivity) h
      rwa [measureUnivNNReal, measure_univ, ENNReal.toNNReal_one, NNReal.coe_one,
        Real.one_rpow, one_mul] at h'
    refine squeeze_zero (fun n => norm_nonneg _) hle ?_
    have h1 : Tendsto (fun n : ℕ => Real.exp (-b * (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hb0))
    simpa using h1.const_mul (2 * E)
  have hfhas : HasSum f U := by
    have h1 : Tendsto (fun m => ∑ i ∈ Finset.range m, f i) atTop (𝓝 U) := by
      have h2 : (fun m => ∑ i ∈ Finset.range m, f i) = W := by
        funext m
        simp only [hf]
        rw [Finset.sum_range_sub]
        exact sub_zero _
      rw [h2, ← tendsto_add_atTop_iff_nat 1]
      exact hVtend
    have h3 := tendsto_nhds_unique hfsum.hasSum.tendsto_sum_nat h1
    exact h3 ▸ hfsum.hasSum
  -- The sizes of the boxes.
  set Nn : ℕ → ℕ := fun n => ⌈|D.dependenceRange| + 2 + 2 * ρ n⌉₊ with hNn
  have hρ0 : ∀ n, 0 ≤ ρ n := fun n => le_trans (by positivity) (hρge n)
  have hNnpos : ∀ n, NeZero (Nn n) := by
    intro n
    refine ⟨(Nat.ceil_pos.2 ?_).ne'⟩
    have := hρ0 n
    have := abs_nonneg D.dependenceRange
    linarith
  have hNr : ∀ n, D.dependenceRange < (Nn n : ℝ) - 1 - 2 * ρ n := by
    intro n
    have h1 : |D.dependenceRange| + 2 + 2 * ρ n ≤ (Nn n : ℝ) := Nat.le_ceil _
    linarith [le_abs_self D.dependenceRange]
  have hNle : ∀ n, (Nn n : ℝ) ≤ K₀ * (t : ℝ) * ((n : ℝ) + 1) := by
    intro n
    have h0 : 0 ≤ |D.dependenceRange| + 2 + 2 * ρ n := by
      have := hρ0 n
      have := abs_nonneg D.dependenceRange
      linarith
    have h1 : (Nn n : ℝ) < |D.dependenceRange| + 2 + 2 * ρ n + 1 := Nat.ceil_lt_add_one h0
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hsqt : Real.sqrt t ≤ t := by
      refine (Real.sqrt_le_left ht0.le).2 ?_
      nlinarith
    have h2 : |D.dependenceRange| + 3 ≤ (|D.dependenceRange| + 3) * (t : ℝ) * ((n : ℝ) + 1) := by
      have := abs_nonneg D.dependenceRange
      rw [mul_assoc]
      exact le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le ht hn1)
    have h3 : 2 * ρ n ≤ 2 * Cdet * (t : ℝ) * ((n : ℝ) + 1) := by
      simp only [hρ]
      have h4 : Cdet * Real.sqrt t * ((n : ℝ) + 1) ≤ Cdet * (t : ℝ) * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqt hCdet0.le) (by positivity)
      linarith
    rw [hK₀]
    nlinarith
  have hterm : ∀ n, (Nn n : ℝ) ^ d * Bn n ≤
      4 * E * K₀ ^ d * (t : ℝ) ^ d * (((n : ℝ) + 1) ^ d * Real.exp (-b * (n : ℝ) ^ 2)) := by
    intro n
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (hNle n) d
    refine (mul_le_mul_of_nonneg_right h (hBn0 n)).trans_eq ?_
    simp only [hBn]
    rw [mul_pow, mul_pow]
    ring
  have hNsum : Summable (fun n => (Nn n : ℝ) ^ d * Bn n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hBn0 n)) hterm
      (hsum.mul_left _)
  have htsum : ∑' n, (Nn n : ℝ) ^ d * Bn n ≤ 4 * E * K₀ ^ d * (t : ℝ) ^ d * S := by
    rw [hS, ← tsum_mul_left]
    exact hNsum.tsum_le_tsum hterm (hsum.mul_left _)
  have hmain := @hseries hd _ Q (reducedLaw_hasFiniteRange Q) f U hfhas ρ Nn hNnpos hNr Bn hBn0
    hflocal hfae hfmean hNsum
  have hexp0 := (Real.exp_pos (Cdet * ‖ζ‖ ^ 2 * t)).le
  refine ⟨⟨hUmem, ?_⟩, fun s hs => ⟨(hmain s hs).1, ?_⟩⟩
  · refine hUnorm.trans ?_
    have h1 : 2 * E ≤ 2 * Cdet * 3 ^ N₀ * ((t : ℝ) ^ N₀ * (t : ℝ) ^ d) *
        Real.exp (Cdet * ‖ζ‖ ^ 2 * t) := by
      refine (mul_le_mul_of_nonneg_left hEle zero_le_two).trans ?_
      have h2 : (t : ℝ) ^ N₀ ≤ (t : ℝ) ^ N₀ * (t : ℝ) ^ d :=
        le_mul_of_one_le_right (by positivity) htd
      have h3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * Cdet * 3 ^ N₀ by positivity)) hexp0
      refine le_trans (le_of_eq ?_) h3
      ring
    refine h1.trans ?_
    rw [hpowm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hexp0
    have : 0 ≤ Cs * (4 * Cdet * 3 ^ N₀ * K₀ ^ d * S) := by positivity
    rw [hA]
    linarith
  · refine (hmain s hs).2.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs.le _)
    have h1 : Cs * ∑' n, (Nn n : ℝ) ^ d * Bn n ≤
        Cs * (4 * Cdet * 3 ^ N₀ * K₀ ^ d * S) * ((t : ℝ) ^ N₀ * (t : ℝ) ^ d) *
          Real.exp (Cdet * ‖ζ‖ ^ 2 * t) := by
      refine (mul_le_mul_of_nonneg_left htsum hCs).trans ?_
      have h2 := mul_le_mul_of_nonneg_left hEle
        (show (0 : ℝ) ≤ Cs * (4 * K₀ ^ d * (t : ℝ) ^ d * S) by positivity)
      refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
      · ring
      · ring
    refine h1.trans ?_
    rw [hpowm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hexp0
    have : 0 ≤ 2 * Cdet * 3 ^ N₀ := by positivity
    rw [hA]
    linarith

set_option maxHeartbeats 800000 in
-- One statement covers all ranges of times, forces and averaging times.
/-- Decay of the Gaussian averages of the evolved fields in `L^p`. -/
theorem smoothedFieldDecay : SmoothedFieldDecayStatement := by
  intro d hd D p hp
  obtain ⟨a₀, η₀, ha₀, ha₀1, hη, hdec⟩ := Frozen.forced_scalar_decay d hd D
  obtain ⟨C₁, Dp, t₀, _, hC₁, hDp, ht₀, _, hdec⟩ := hdec p hp
  obtain ⟨Cu, hCu, hunit⟩ :=
    Blueprint.cls3_cl_node_p_u3A_scalar_u23_unit_u2D_initialization d hd D a₀ ha₀ ha₀1 p hp t₀ ht₀
  obtain ⟨A, B, m, hA, hB, hm, hpoly⟩ := exists_polynomial_bounds hd D p hp
  set h : ℝ := 1 / 2 + (d : ℝ) / 4 with hh
  have hh0 : 0 ≤ h := by positivity
  set κ : ℝ := min 1 (2 * η₀) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by linarith)
  obtain ⟨Ke, hKe, habs⟩ := exists_rpow_le_exp_rpow (m + h + 1 / 2) κ hκ0
  -- The constants of the three ranges.
  set A₁ : ℝ := Cu * (2 + t₀) ^ h + Cu * (1 + 2 * t₀) ^ h with hA₁
  set A₂ : ℝ := C₁ * (2 / a₀ + 1) ^ h + 2 * C₁ * 3 ^ h with hA₂
  set A₃ : ℝ := A * 3 ^ h * Ke with hA₃
  have hA₁0 : 0 ≤ A₁ := by
    have : 0 ≤ Cu := by linarith
    have : (0 : ℝ) ≤ 2 + t₀ := by linarith
    have : (0 : ℝ) ≤ 1 + 2 * t₀ := by linarith
    positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  have hA₃0 : 0 ≤ A₃ := by positivity
  set C : ℝ := A₁ + A₂ + A₃ + Dp + B + 1 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, ?_⟩
  intro Q hQ β a μ hobs P Pdag hpair ν ζ hζ t s
  have hP := hpair.forward ζ
  have hPdag := hpair.transpose ζ
  set U := indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t with hU
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
  have hT0 : (0 : ℝ) < 1 + (t : ℝ) + s := by linarith
  set F : ℝ := 1 + ‖ζ‖ * Real.sqrt s with hF
  have hF1 : 1 ≤ F := le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  set Dec : ℝ := (1 + (t : ℝ) + s) ^ (-h) with hDec
  have hDec0 : 0 ≤ Dec := Real.rpow_nonneg hT0.le _
  have hexpo : -(1 / 2 : ℝ) - (d : ℝ) / 4 = -h := by rw [hh]; ring
  rw [hexpo]
  -- A power of a quantity comparable to the time is compensated by the decay.
  have hcomp : ∀ x k : ℝ, 0 ≤ k → 1 + (t : ℝ) + s ≤ k * x → 0 < x → x ^ (-h) ≤ k ^ h * Dec := by
    intro x k hk hle hx
    have hk0 : 0 < k := by
      rcases hk.lt_or_eq with hk' | hk'
      · exact hk'
      · rw [← hk', zero_mul] at hle
        linarith
    have h1 : (k * x) ^ (-h) ≤ Dec := Real.rpow_le_rpow_of_nonpos hT0 hle (neg_nonpos.2 hh0)
    have h2 : x ^ (-h) = k ^ h * (k * x) ^ (-h) := by
      rw [Real.mul_rpow hk hx.le, ← mul_assoc, ← Real.rpow_add hk0, add_neg_cancel,
        Real.rpow_zero, one_mul]
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hk _)
  have hone : ∀ k : ℝ, 0 ≤ k → 1 + (t : ℝ) + s ≤ k → 1 ≤ k ^ h * Dec := by
    intro k hk hle
    have := hcomp 1 k hk (by rwa [mul_one]) one_pos
    rwa [Real.one_rpow] at this
  -- It is enough to bound by one of the three constants.
  have hfin : ∀ (Y A' B' : ℝ), 0 ≤ A' → A' ≤ C → B' ≤ C →
      Y ≤ A' * Real.exp (B' * ‖ζ‖ ^ 2 * t) * F * Dec →
      Y ≤ C * Real.exp (C * ‖ζ‖ ^ 2 * t) * F * Dec := by
    intro Y A' B' hA' hAC hBC hY
    refine hY.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (zero_le_one.trans hF1)) hDec0)
    exact mul_le_mul hAC (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBC (sq_nonneg _)) ht0)) (Real.exp_pos _).le hC0.le
  have hA₁C : A₁ ≤ C := by rw [hC]; linarith
  have hA₂C : A₂ ≤ C := by rw [hC]; linarith
  have hA₃C : A₃ ≤ C := by rw [hC]; linarith
  have hDpC : Dp + 1 ≤ C := by rw [hC]; linarith
  have hBC : B + 1 ≤ C := by rw [hC]; linarith
  -- The Gaussian average is a contraction.
  have hcontr : ∀ Y : ℝ, MemLp (U : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) →
      (eLpNorm (U : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤ Y →
      eLpNorm (gaussianSemigroup hd Q s U : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal Y := by
    intro Y hmem hY
    have h1 : eLpNorm (U : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal Y := by
      rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal hY
    unfold gaussianSemigroup
    split
    · exact (UnitInitialization.gaussian_average_eLpNorm_le hd Q p hp U hmem _ _).trans h1
    · exact h1
  -- A bound for the average at positive times.
  have hsmooth : ∀ (Y : ℝ) (hs : 0 < (s : ℝ)),
      MemLp (gaussianAverage hd Q s hs U : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) →
      (eLpNorm (gaussianAverage hd Q s hs U : FieldPair d → ℂ) (ENNReal.ofReal p)
        (reducedLaw Q)).toReal ≤ Y →
      eLpNorm (gaussianSemigroup hd Q s U : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal Y := by
    intro Y hs hmem hY
    have h1 : gaussianSemigroup hd Q s U = gaussianAverage hd Q s hs U := by
      unfold gaussianSemigroup
      exact dite_eq_left hs
    rw [h1, ← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hY
  -- The sum of the two rates of decay is the decay times the factor of the statement.
  have hsplit : ∀ x : ℝ, 0 < x →
      x ^ (-h) + ‖ζ‖ * x ^ (-(d : ℝ) / 4) = x ^ (-h) * (1 + ‖ζ‖ * Real.sqrt x) := by
    intro x hx
    have h1 : x ^ (-(d : ℝ) / 4) = x ^ (-h) * Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, hh]
      congr 1
      ring
    rw [h1]
    ring
  by_cases htt : (t : ℝ) ≤ t₀
  · -- Bounded times.
    obtain ⟨⟨hmem, hnorm⟩, hav⟩ := hunit Q hQ β a μ hobs.drift hobs.coefficient hobs.clock ζ
      (P ζ) (Pdag ζ) hP hPdag ν hζ t htt
    have hCu0 : 0 ≤ Cu := by linarith
    by_cases hbig : 1 ≤ (s : ℝ) ∧ a₀ * (t : ℝ) ≤ s
    · have hs : 0 < (s : ℝ) := by linarith [hbig.1]
      obtain ⟨hm1, hn1⟩ := hav s hbig.2 hs
      refine hsmooth _ hs hm1 (hfin _ A₁ 0 hA₁0 hA₁C hC0.le (hn1.trans ?_))
      rw [zero_mul, zero_mul, Real.exp_zero, mul_one, hsplit _ hs]
      have h1 : (s : ℝ) ^ (-h) ≤ (2 + t₀) ^ h * Dec := by
        refine hcomp s (2 + t₀) (by linarith) ?_ hs
        have h2 : (t : ℝ) ≤ t₀ * s :=
          htt.trans (le_mul_of_one_le_right (by linarith) hbig.1)
        nlinarith [hbig.1]
      calc Cu * ((s : ℝ) ^ (-h) * F) ≤ Cu * (((2 + t₀) ^ h * Dec) * F) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hF1)) hCu0
        _ = Cu * (2 + t₀) ^ h * F * Dec := by ring
        _ ≤ A₁ * F * Dec := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
            (zero_le_one.trans hF1)) hDec0
          rw [hA₁]
          exact le_add_of_nonneg_right (mul_nonneg hCu0 (Real.rpow_nonneg (by linarith) _))
    · have hsle : (s : ℝ) ≤ t₀ := by
        rcases not_and_or.1 hbig with h1 | h1
        · exact (not_le.1 h1).le.trans ht₀
        · exact ((not_le.1 h1).le.trans (mul_le_of_le_one_left ht0 ha₀1.le)).trans htt
      refine hcontr _ hmem (hfin _ A₁ 0 hA₁0 hA₁C hC0.le (hnorm.trans ?_))
      rw [zero_mul, zero_mul, Real.exp_zero, mul_one]
      have h1 : 1 ≤ (1 + 2 * t₀) ^ h * Dec := hone _ (by linarith) (by linarith)
      calc Cu ≤ Cu * ((1 + 2 * t₀) ^ h * Dec) := le_mul_of_one_le_right hCu0 h1
        _ = Cu * (1 + 2 * t₀) ^ h * Dec := by ring
        _ ≤ A₁ * F * Dec := by
          refine mul_le_mul_of_nonneg_right ?_ hDec0
          refine le_trans ?_ (le_mul_of_one_le_right hA₁0 hF1)
          rw [hA₁]
          exact le_add_of_nonneg_left (mul_nonneg hCu0 (Real.rpow_nonneg (by linarith) _))
  have htt₀ : t₀ ≤ (t : ℝ) := (not_le.1 htt).le
  have ht1 : (1 : ℝ) ≤ t := ht₀.trans htt₀
  have htpos : (0 : ℝ) < t := by linarith
  by_cases hwin : ‖ζ‖ ≤ 1 ∧ ‖ζ‖ * Real.sqrt t ≤ (t : ℝ) ^ η₀
  · -- Large times, forces in the window of the forced scalar estimate.
    have hmemU : U ∈ endpointCollection Q ⟨0, by omega⟩ ζ (P ζ) (Pdag ζ) β a μ t := by
      rw [hU]
      rcases ν with i | b
      · exact Or.inl (Or.inr ⟨i, rfl⟩)
      · cases b
        · exact Or.inr rfl
        · exact Or.inl (Or.inl rfl)
    have hkey := (hdec Q hQ β a μ hobs.drift hobs.coefficient hobs.clock ζ (P ζ) (Pdag ζ)
      hP hPdag).2 t htt₀ hwin.1 hwin.2 U hmemU
    obtain ⟨⟨hmem, hnorm⟩, hav, _⟩ := hkey
    by_cases hbig : a₀ * (t : ℝ) ≤ s
    · have hs : 0 < (s : ℝ) := lt_of_lt_of_le (mul_pos ha₀ htpos) hbig
      obtain ⟨hm1, hn1⟩ := hav s hbig hs
      refine hsmooth _ hs hm1 (hfin _ A₂ Dp hA₂0 hA₂C (by linarith) (hn1.trans ?_))
      rw [hsplit _ hs]
      have h1 : (s : ℝ) ^ (-h) ≤ (2 / a₀ + 1) ^ h * Dec := by
        refine hcomp s _ (by positivity) ?_ hs
        have h2 : (t : ℝ) ≤ s / a₀ := by
          rw [le_div_iff₀' ha₀]
          exact hbig
        have h3 : (2 / a₀ + 1) * (s : ℝ) = 2 * (s / a₀) + s := by ring
        rw [h3]
        linarith
      have h4 : C₁ * (2 / a₀ + 1) ^ h ≤ A₂ := by
        rw [hA₂]
        exact le_add_of_nonneg_right (by positivity)
      have hF0 := zero_le_one.trans hF1
      calc C₁ * Real.exp (Dp * ‖ζ‖ ^ 2 * t) * ((s : ℝ) ^ (-h) * F)
          ≤ C₁ * Real.exp (Dp * ‖ζ‖ ^ 2 * t) * (((2 / a₀ + 1) ^ h * Dec) * F) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hF0) (by positivity)
        _ = C₁ * (2 / a₀ + 1) ^ h * Real.exp (Dp * ‖ζ‖ ^ 2 * t) * F * Dec := by ring
        _ ≤ A₂ * Real.exp (Dp * ‖ζ‖ ^ 2 * t) * F * Dec :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le) hF0) hDec0
    · have hslt : (s : ℝ) ≤ t :=
        (not_le.1 hbig).le.trans (mul_le_of_le_one_left ht0 ha₀1.le)
      refine hcontr _ hmem (hfin _ A₂ (Dp + 1) hA₂0 hA₂C hDpC (hnorm.trans ?_))
      rw [hsplit _ htpos]
      have h1 : (t : ℝ) ^ (-h) ≤ 3 ^ h * Dec :=
        hcomp t 3 (by norm_num) (by linarith) htpos
      have h2 : 1 + ‖ζ‖ * Real.sqrt t ≤ 2 * Real.exp (‖ζ‖ ^ 2 * t) := by
        set y : ℝ := ‖ζ‖ * Real.sqrt t with hy
        have hy2 : ‖ζ‖ ^ 2 * (t : ℝ) = y ^ 2 := by
          rw [hy, mul_pow, Real.sq_sqrt ht0]
        rw [hy2]
        have h3 := Real.add_one_le_exp (y ^ 2)
        linarith only [h3, sq_nonneg (y - 1), sq_nonneg y]
      have hexp : Real.exp (Dp * ‖ζ‖ ^ 2 * t) * Real.exp (‖ζ‖ ^ 2 * t) =
          Real.exp ((Dp + 1) * ‖ζ‖ ^ 2 * t) := by
        rw [← Real.exp_add]
        ring_nf
      have h4 : 2 * C₁ * 3 ^ h ≤ A₂ := by
        rw [hA₂]
        exact le_add_of_nonneg_left (mul_nonneg hC₁.le (Real.rpow_nonneg (by positivity) _))
      have h5 : (t : ℝ) ^ (-h) * (1 + ‖ζ‖ * Real.sqrt t) ≤
          (3 ^ h * Dec) * (2 * Real.exp (‖ζ‖ ^ 2 * t)) :=
        mul_le_mul h1 h2 (by positivity) (mul_nonneg (by positivity) hDec0)
      calc C₁ * Real.exp (Dp * ‖ζ‖ ^ 2 * t) * ((t : ℝ) ^ (-h) * (1 + ‖ζ‖ * Real.sqrt t))
          ≤ C₁ * Real.exp (Dp * ‖ζ‖ ^ 2 * t) *
              ((3 ^ h * Dec) * (2 * Real.exp (‖ζ‖ ^ 2 * t))) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 2 * C₁ * 3 ^ h * (Real.exp (Dp * ‖ζ‖ ^ 2 * t) * Real.exp (‖ζ‖ ^ 2 * t)) * Dec := by
            ring
        _ = 2 * C₁ * 3 ^ h * Real.exp ((Dp + 1) * ‖ζ‖ ^ 2 * t) * Dec := by rw [hexp]
        _ ≤ A₂ * Real.exp ((Dp + 1) * ‖ζ‖ ^ 2 * t) * F * Dec := by
          refine mul_le_mul_of_nonneg_right ?_ hDec0
          refine le_trans (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le) ?_
          exact le_mul_of_one_le_right (mul_nonneg hA₂0 (Real.exp_pos _).le) hF1
  · -- Large times, the remaining forces.
    have hsq1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.2 ht1
    have hfar : 1 ≤ ‖ζ‖ * Real.sqrt t ∧ (t : ℝ) ^ κ ≤ ‖ζ‖ ^ 2 * t := by
      rcases not_and_or.1 hwin with h1 | h1
      · have h2 : 1 ≤ ‖ζ‖ := (not_le.1 h1).le
        refine ⟨one_le_mul_of_one_le_of_one_le h2 hsq1, ?_⟩
        calc (t : ℝ) ^ κ ≤ (t : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le ht1 (min_le_left _ _)
          _ = t := Real.rpow_one _
          _ ≤ ‖ζ‖ ^ 2 * t := le_mul_of_one_le_left ht0 (one_le_pow₀ h2)
      · have h2 := not_le.1 h1
        have h3 : 1 ≤ (t : ℝ) ^ η₀ := Real.one_le_rpow ht1 hη.le
        refine ⟨h3.trans h2.le, ?_⟩
        calc (t : ℝ) ^ κ ≤ (t : ℝ) ^ (η₀ * 2) :=
              Real.rpow_le_rpow_of_exponent_le ht1 (by rw [mul_comm]; exact min_le_right _ _)
          _ = ((t : ℝ) ^ η₀) ^ 2 := by rw [Real.rpow_mul ht0, Real.rpow_two]
          _ ≤ (‖ζ‖ * Real.sqrt t) ^ 2 :=
              pow_le_pow_left₀ (zero_le_one.trans h3) h2.le 2
          _ = ‖ζ‖ ^ 2 * t := by rw [mul_pow, Real.sq_sqrt ht0]
    have hpowle : ∀ k : ℝ, k ≤ m + h + 1 / 2 → (t : ℝ) ^ k ≤ Ke * Real.exp (‖ζ‖ ^ 2 * t) := by
      intro k hk
      refine (Real.rpow_le_rpow_of_exponent_le ht1 hk).trans ((habs t ht1).trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hfar.2) hKe.le
    have hexp : Real.exp (B * ‖ζ‖ ^ 2 * t) * Real.exp (‖ζ‖ ^ 2 * t) =
        Real.exp ((B + 1) * ‖ζ‖ ^ 2 * t) := by
      rw [← Real.exp_add]
      ring_nf
    obtain ⟨⟨hmem, hnorm⟩, hav⟩ := hpoly Q hQ β a μ hobs.drift hobs.coefficient hobs.clock ζ
      (P ζ) (Pdag ζ) hP hPdag ν hζ t ht1
    -- A product of the power of the time with the constants is absorbed in the exponential.
    have habsorb : ∀ k : ℝ, k ≤ m + h + 1 / 2 →
        A * (t : ℝ) ^ k * Real.exp (B * ‖ζ‖ ^ 2 * t) * 3 ^ h ≤
          A₃ * Real.exp ((B + 1) * ‖ζ‖ ^ 2 * t) := by
      intro k hk
      have h1 := mul_le_mul_of_nonneg_left (hpowle k hk)
        (show (0 : ℝ) ≤ A * Real.exp (B * ‖ζ‖ ^ 2 * t) * 3 ^ h by positivity)
      refine le_trans (le_of_eq (by ring)) (h1.trans (le_of_eq ?_))
      rw [hA₃, ← hexp]
      ring
    by_cases hbig : (t : ℝ) ≤ s
    · have hs : 0 < (s : ℝ) := lt_of_lt_of_le htpos hbig
      obtain ⟨hm1, hn1⟩ := hav s hs
      refine hsmooth _ hs hm1 (hfin _ A₃ (B + 1) hA₃0 hA₃C hBC (hn1.trans ?_))
      have h1 : (s : ℝ) ^ (-(d : ℝ) / 4) ≤ (t : ℝ) ^ (1 / 2 : ℝ) * F * (3 ^ h * Dec) := by
        have h2 : (s : ℝ) ^ (-(d : ℝ) / 4) = Real.sqrt s * (s : ℝ) ^ (-h) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs, hh]
          congr 1
          ring
        have h3 : Real.sqrt s ≤ (t : ℝ) ^ (1 / 2 : ℝ) * F := by
          rw [← Real.sqrt_eq_rpow]
          have h4 : Real.sqrt s ≤ (‖ζ‖ * Real.sqrt t) * Real.sqrt s :=
            le_mul_of_one_le_left (Real.sqrt_nonneg _) hfar.1
          refine h4.trans (le_trans (le_of_eq
            (show ‖ζ‖ * Real.sqrt t * Real.sqrt s = Real.sqrt t * (‖ζ‖ * Real.sqrt s) by ring)) ?_)
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _)
        have h5 : (s : ℝ) ^ (-h) ≤ 3 ^ h * Dec :=
          hcomp s 3 (by norm_num) (by linarith) hs
        rw [h2]
        exact mul_le_mul h3 h5 (Real.rpow_nonneg hs0 _)
          (mul_nonneg (Real.rpow_nonneg ht0 _) (zero_le_one.trans hF1))
      have h6 := mul_le_mul_of_nonneg_left h1
        (show (0 : ℝ) ≤ A * (t : ℝ) ^ m * Real.exp (B * ‖ζ‖ ^ 2 * t) by
          have := Real.rpow_nonneg ht0 m
          positivity)
      refine h6.trans ?_
      have h7 := habsorb (m + 1 / 2) (by linarith)
      have h8 : A * (t : ℝ) ^ m * Real.exp (B * ‖ζ‖ ^ 2 * t) *
            ((t : ℝ) ^ (1 / 2 : ℝ) * F * (3 ^ h * Dec)) =
          (A * (t : ℝ) ^ (m + 1 / 2) * Real.exp (B * ‖ζ‖ ^ 2 * t) * 3 ^ h) * F * Dec := by
        rw [Real.rpow_add htpos]
        ring
      rw [h8]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h7 (zero_le_one.trans hF1)) hDec0
    · have hslt : (s : ℝ) ≤ t := (not_le.1 hbig).le
      refine hcontr _ hmem (hfin _ A₃ (B + 1) hA₃0 hA₃C hBC (hnorm.trans ?_))
      have h1 : 1 ≤ (3 * (t : ℝ)) ^ h * Dec := hone _ (by positivity) (by linarith)
      have h2 := le_mul_of_one_le_right
        (show (0 : ℝ) ≤ A * (t : ℝ) ^ m * Real.exp (B * ‖ζ‖ ^ 2 * t) by
          have := Real.rpow_nonneg ht0 m
          positivity) h1
      refine h2.trans ?_
      have h3 := habsorb (m + h) (by linarith)
      have h4 : A * (t : ℝ) ^ m * Real.exp (B * ‖ζ‖ ^ 2 * t) * ((3 * (t : ℝ)) ^ h * Dec) =
          (A * (t : ℝ) ^ (m + h) * Real.exp (B * ‖ζ‖ ^ 2 * t) * 3 ^ h) * Dec := by
        rw [Real.rpow_add htpos, Real.mul_rpow (by norm_num) ht0]
        ring
      rw [h4]
      refine mul_le_mul_of_nonneg_right (h3.trans ?_) hDec0
      exact le_mul_of_one_le_right (mul_nonneg hA₃0 (Real.exp_pos _).le) hF1

end EinsteinFull.Dec19
