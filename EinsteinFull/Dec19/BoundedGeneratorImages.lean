/-
Generator images of smooth bounded observables of the environment.

If the orbit of a real observable is twice continuously differentiable and the observable
and its first two derivatives are bounded, then its class lies in the domain of the
perturbed generator and in the domain of the bilinear transpose, and both images are
bounded by a constant depending only on the bounds for the observable and for the
coefficient field. The three local observables (drift, coefficient, clock) are of this
kind, with constants depending only on the dimension and the structural data.
-/
import EinsteinFull.Dec19.Definitions
import EinsteinFull.Blueprint.G3.Proofs.W3Queue0400_1
import EinsteinFull.Calculus.CLDiffusivityIdentification
import EinsteinFull.Calculus.ComplexGeneratorOperatorSupport
import EinsteinFull.Calculus.ComplexHorizontalIntegrationSupport
import EinsteinFull.Calculus.ComplexForceDriftSupport
import EinsteinFull.Calculus.ComplexRadialTransposeSupport

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

noncomputable section
namespace EinsteinFull.Dec19
open EinsteinRelation EinsteinFull.Blueprint

variable {d : ℕ}

/-- A bounded orbit derivative gives the horizontal derivative of the class. -/
theorem orbit_derivative_complex {μ : Measure (FieldPair d)} [IsProbabilityMeasure μ]
    (hμ : IsStationary μ) (k : Fin d) {F : FieldPair d → ℝ} (hF : MemLp F 2 μ) {C : ℝ}
    (h : ∀ᵐ ω ∂μ, Differentiable ℝ (orbit F ω) ∧
      ∀ x, |coordinateDerivative k (orbit F ω) x| ≤ C)
    {f : Lp ℂ 2 μ} (hf : (f : FieldPair d → ℂ) =ᵐ[μ] fun ω => (F ω : ℂ)) :
    MemLp (horizontalDerivative k F) 2 μ ∧
      ∃ g : Lp ℂ 2 μ, HasComplexHorizontalDerivative μ hμ k f g ∧
        (g : FieldPair d → ℂ) =ᵐ[μ] fun ω => (horizontalDerivative k F ω : ℂ) := by
  have hd : ∀ᵐ ω ∂μ, ∀ s : ℝ, HasDerivAt (fun t : ℝ => F (translate (t • unitVector k) ω))
      (horizontalDerivative k F (translate (s • unitVector k) ω)) s := by
    filter_upwards [h] with ω hω s
    have h1 := hasDerivAt_orbit_line k F ω s (hω.1 _)
    rw [horizontalDerivative_translate]
    exact h1
  have hb : ∀ᵐ ω ∂μ, ∀ s : ℝ,
      |horizontalDerivative k F (translate (s • unitVector k) ω)| ≤ C := by
    filter_upwards [h] with ω hω s
    rw [horizontalDerivative_translate]
    exact hω.2 _
  obtain ⟨hg, hD⟩ := timeFlux_horizontal_derivative_of_bounded_orbit hμ k hF C hd hb
  refine ⟨hg, Complex.ofRealCLM.compLpL 2 μ (hg.toLp _), ?_, ?_⟩
  · have hfeq : f = Complex.ofRealCLM.compLpL 2 μ (hF.toLp F) := by
      apply Lp.ext
      filter_upwards [hf, Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := μ) (hF.toLp F),
        hF.coeFn_toLp] with ω h1 h2 h3
      rw [h1, h2, h3]
      rfl
    rw [hfeq]
    exact hasComplexHorizontalDerivative_ofReal hD
  · filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := μ) (hg.toLp _),
      hg.coeFn_toLp] with ω h2 h3
    rw [h2, h3]
    rfl

private def pairingWith {Λ r : ℝ} (Q : EnvironmentLaw d Λ r) (v : Lp ℂ 2 (reducedLaw Q)) :
    Lp ℂ 2 (reducedLaw Q) →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing (reducedLaw Q) 2 2 v

private theorem pairingWith_apply {Λ r : ℝ} (Q : EnvironmentLaw d Λ r)
    (v g : Lp ℂ 2 (reducedLaw Q)) :
    pairingWith Q v g = ∫ ω, v ω * g ω ∂reducedLaw Q := by
  rw [pairingWith, ContinuousLinearMap.lpPairing_eq_integral]
  rfl

private theorem integral_eq_pairingWith {Λ r : ℝ} (Q : EnvironmentLaw d Λ r)
    (v g : Lp ℂ 2 (reducedLaw Q)) :
    ∫ ω, g ω * v ω ∂reducedLaw Q = pairingWith Q v g := by
  rw [pairingWith_apply]
  simp only [mul_comm]

private theorem coeFn_sum_apply {μ : Measure (FieldPair d)} (s : Finset (Fin d))
    (F : Fin d → Lp ℂ 2 μ) :
    ∀ᵐ ω ∂μ, (↑(∑ j ∈ s, F j) : FieldPair d → ℂ) ω = ∑ j ∈ s, F j ω := by
  filter_upwards [Lp.coeFn_finsetSum s F] with ω h
  rw [h, Finset.sum_apply]

/-- Membership in the two generator domains, from the flux derivatives. -/
theorem generator_pairs_of_flux {Λ r : ℝ} (Q : EnvironmentLaw d Λ r) (i : Fin d) (ζ : ℂ)
    {f : Lp ℂ 2 (reducedLaw Q)} {G : Fin d → Lp ℂ 2 (reducedLaw Q)}
    (hG : HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) f G)
    {H : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q)}
    (hH : ∀ j k, HasComplexHorizontalDerivative (reducedLaw Q) (reducedLaw_stationary Q) j
      (complexCoefficientMul Q j k (G k)) (H j k))
    {H' : Fin d → Lp ℂ 2 (reducedLaw Q)}
    (hH' : ∀ j, HasComplexHorizontalDerivative (reducedLaw Q) (reducedLaw_stationary Q) j
      (complexCoefficientMul Q j i f) (H' j)) :
    IsComplexGeneratorPair Q i ζ f
        ((1 / 2 : ℂ) • (∑ j, ∑ k, H j k) + ζ • ∑ j, complexCoefficientMul Q j i (G j)) ∧
      IsComplexTransposeGeneratorPair Q i ζ f
        ((1 / 2 : ℂ) • (∑ j, ∑ k, H j k) - ζ • ∑ j, H' j) := by
  classical
  have := reducedLaw_probability Q
  have hmain : ∀ (v : Lp ℂ 2 (reducedLaw Q)) (V : Fin d → Lp ℂ 2 (reducedLaw Q)),
      HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) v V →
      pairingWith Q v (∑ j, ∑ k, H j k) =
        -(∫ ω, ∑ j, ∑ k, (ω.1 0 j k : ℂ) * G k ω * V j ω ∂reducedLaw Q) := by
    intro v V hV
    have hp (j k : Fin d) : pairingWith Q v (H j k) =
        -(∫ ω, (ω.1 0 j k : ℂ) * G k ω * V j ω ∂reducedLaw Q) := by
      rw [← integral_eq_pairingWith,
        (complexHorizontalDerivatives_integration_by_parts (hH j k) (hV j)).2.2]
      congr 1
      apply integral_congr_ae
      filter_upwards [complexCoefficientMul_coe Q j k (G k)] with ω hω
      rw [hω]
    have hi (j k : Fin d) : Integrable
        (fun ω => (ω.1 0 j k : ℂ) * G k ω * V j ω) (reducedLaw Q) := by
      have hm := (Lp.memLp (complexCoefficientMul Q j k (G k))).integrable_mul (Lp.memLp (V j))
      apply hm.congr
      filter_upwards [complexCoefficientMul_coe Q j k (G k)] with ω hω
      simp only [Pi.mul_apply, hω]
    simp only [map_sum, hp, Finset.sum_neg_distrib]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
    simp_rw [integral_finsetSum _ (fun k _ => hi _ k)]
  constructor
  · refine ⟨G, hG, fun v V hV => ?_⟩
    have hd : pairingWith Q v (∑ j, complexCoefficientMul Q j i (G j)) =
        ∫ ω, (∑ j, (ω.1 0 j i : ℂ) * G j ω) * v ω ∂reducedLaw Q := by
      rw [← integral_eq_pairingWith]
      apply integral_congr_ae
      filter_upwards [coeFn_sum_apply Finset.univ
          (fun j => complexCoefficientMul Q j i (G j)),
        ae_all_iff.mpr (fun j => complexCoefficientMul_coe Q j i (G j))] with ω h1 h2
      simp only [h1, h2]
    rw [integral_eq_pairingWith, map_add, map_smul, map_smul, hmain v V hV, hd]
    simp only [smul_eq_mul]
    ring
  · refine ⟨G, hG, fun v V hV => ?_⟩
    have hp (j : Fin d) : pairingWith Q v (H' j) =
        -(∫ ω, f ω * ((ω.1 0 j i : ℂ) * V j ω) ∂reducedLaw Q) := by
      rw [← integral_eq_pairingWith,
        (complexHorizontalDerivatives_integration_by_parts (hH' j) (hV j)).2.2]
      congr 1
      apply integral_congr_ae
      filter_upwards [complexCoefficientMul_coe Q j i f] with ω hω
      rw [hω]
      ring
    have hi (j : Fin d) : Integrable
        (fun ω => f ω * ((ω.1 0 j i : ℂ) * V j ω)) (reducedLaw Q) := by
      have hm := (Lp.memLp (complexCoefficientMul Q j i f)).integrable_mul (Lp.memLp (V j))
      apply hm.congr
      filter_upwards [complexCoefficientMul_coe Q j i f] with ω hω
      simp only [Pi.mul_apply, hω]
      ring
    have hd : pairingWith Q v (∑ j, H' j) =
        -(∫ ω, f ω * ∑ j, (ω.1 0 j i : ℂ) * V j ω ∂reducedLaw Q) := by
      simp only [map_sum, hp, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [integral_finsetSum _ (fun j _ => hi j)]
    rw [integral_eq_pairingWith, map_sub, map_smul, map_smul, hmain v V hV, hd]
    simp only [smul_eq_mul]
    ring

private theorem measurable_coefficient_entry {Λ r : ℝ} (Q : EnvironmentLaw d Λ r)
    (j k : Fin d) : MemLp (fun ω : FieldPair d => ω.1 0 j k) ∞ (reducedLaw Q) := by
  simpa using (memLp_reduced_coefficient_complex Q j k).re

/-- The derivative of a coefficient entry times a bounded observable. -/
theorem coefficient_flux_derivative {Λ r : ℝ} (Q : EnvironmentLaw d Λ r) (j' j k : Fin d)
    {K A B : ℝ} (hK : 0 ≤ K)
    (ha : ∀ᵐ ω ∂reducedLaw Q, (∀ x j k, |ω.1 x j k| ≤ K) ∧
      (∀ j k, Differentiable ℝ (fun x => ω.1 x j k)) ∧
      (∀ l j k x, |coordinateDerivative l (fun y => ω.1 y j k) x| ≤ A))
    {F : FieldPair d → ℝ} (hF : MemLp F 2 (reducedLaw Q))
    (h : ∀ᵐ ω ∂reducedLaw Q, Differentiable ℝ (orbit F ω) ∧ (∀ x, |orbit F ω x| ≤ B) ∧
      ∀ l x, |coordinateDerivative l (orbit F ω) x| ≤ B)
    {f : Lp ℂ 2 (reducedLaw Q)}
    (hf : (f : FieldPair d → ℂ) =ᵐ[reducedLaw Q] fun ω => (F ω : ℂ)) :
    ∃ H : Lp ℂ 2 (reducedLaw Q),
      HasComplexHorizontalDerivative (reducedLaw Q) (reducedLaw_stationary Q) j'
        (complexCoefficientMul Q j k f) H ∧
      ∀ᵐ ω ∂reducedLaw Q, ‖H ω‖ ≤ A * B + K * B := by
  have := reducedLaw_probability Q
  set P : FieldPair d → ℝ := fun ω => ω.1 0 j k * F ω with hPdef
  have horb (ω : FieldPair d) : orbit P ω = fun x => ω.1 x j k * orbit F ω x := by
    funext x
    simp only [orbit, hPdef, translate_matrix, add_zero]
  have hP : MemLp P 2 (reducedLaw Q) := by
    have := (measurable_coefficient_entry Q j k).fun_mul hF (r := 2)
    exact this
  have hPd : ∀ᵐ ω ∂reducedLaw Q, Differentiable ℝ (orbit P ω) ∧
      ∀ x, |coordinateDerivative j' (orbit P ω) x| ≤ A * B + K * B := by
    filter_upwards [ha, h] with ω haω hω
    rw [horb]
    refine ⟨(haω.2.1 j k).mul hω.1, fun x => ?_⟩
    have he : coordinateDerivative j' (fun x => ω.1 x j k * orbit F ω x) x =
        ω.1 x j k * coordinateDerivative j' (orbit F ω) x +
          orbit F ω x * coordinateDerivative j' (fun y => ω.1 y j k) x := by
      unfold coordinateDerivative
      rw [fderiv_fun_mul ((haω.2.1 j k) x) (hω.1 x)]
      simp
    rw [he]
    calc
      _ ≤ |ω.1 x j k * coordinateDerivative j' (orbit F ω) x| +
          |orbit F ω x * coordinateDerivative j' (fun y => ω.1 y j k) x| := abs_add_le _ _
      _ ≤ K * B + B * A := by
        rw [abs_mul, abs_mul]
        have hB : 0 ≤ B := (abs_nonneg _).trans (hω.2.1 x)
        exact add_le_add (mul_le_mul (haω.1 x j k) (hω.2.2 j' x) (abs_nonneg _) hK)
          (mul_le_mul (hω.2.1 x) (haω.2.2 j' j k x) (abs_nonneg _) hB)
      _ = A * B + K * B := by ring
  have hfP : (complexCoefficientMul Q j k f : FieldPair d → ℂ) =ᵐ[reducedLaw Q]
      fun ω => (P ω : ℂ) := by
    filter_upwards [complexCoefficientMul_coe Q j k f, hf] with ω h1 h2
    rw [h1, h2, hPdef]
    push_cast
    ring
  obtain ⟨_, H, hH, hHae⟩ := orbit_derivative_complex (reducedLaw_stationary Q) j' hP hPd hfP
  refine ⟨H, hH, ?_⟩
  filter_upwards [hHae, hPd] with ω h1 h2
  rw [h1, Complex.norm_real, Real.norm_eq_abs]
  exact h2.2 0

private theorem ae_norm_sum_le {μ : Measure (FieldPair d)} (F : Fin d → Lp ℂ 2 μ) (b : ℝ)
    (hb : ∀ j, ∀ᵐ ω ∂μ, ‖F j ω‖ ≤ b) :
    ∀ᵐ ω ∂μ, ‖(∑ j, F j : Lp ℂ 2 μ) ω‖ ≤ d * b := by
  filter_upwards [coeFn_sum_apply Finset.univ F, ae_all_iff.mpr hb] with ω he hω
  rw [he]
  calc
    ‖∑ j, F j ω‖ ≤ ∑ j, ‖F j ω‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, b := Finset.sum_le_sum (fun j _ => hω j)
    _ = d * b := by simp

/-- Both generator images of a smooth bounded observable are bounded. -/
theorem bounded_observable_generators {Λ r : ℝ} (Q : EnvironmentLaw d Λ r)
    {K A B : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ᵐ ω ∂reducedLaw Q, (∀ x j k, |ω.1 x j k| ≤ K) ∧
      (∀ j k, Differentiable ℝ (fun x => ω.1 x j k)) ∧
      (∀ l j k x, |coordinateDerivative l (fun y => ω.1 y j k) x| ≤ A))
    {φ : FieldPair d → ℝ} (hφm : AEStronglyMeasurable φ (reducedLaw Q))
    (h : ∀ᵐ ω ∂reducedLaw Q, ContDiff ℝ 2 (orbit φ ω) ∧ (∀ x, |orbit φ ω x| ≤ B) ∧
      (∀ k x, |coordinateDerivative k (orbit φ ω) x| ≤ B) ∧
      (∀ l k x, |coordinateDerivative l (coordinateDerivative k (orbit φ ω)) x| ≤ B))
    {f : Lp ℂ 2 (reducedLaw Q)}
    (hf : (f : FieldPair d → ℂ) =ᵐ[reducedLaw Q] fun ω => (φ ω : ℂ))
    (i : Fin d) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 4) :
    (∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ B) ∧
    (∃ g, IsComplexGeneratorPair Q i ζ f g ∧ ∀ᵐ ω ∂reducedLaw Q,
      ‖g ω‖ ≤ d * d * (A * B + K * B) + 4 * d * (A * B + K * B)) ∧
    (∃ g, IsComplexTransposeGeneratorPair Q i ζ f g ∧ ∀ᵐ ω ∂reducedLaw Q,
      ‖g ω‖ ≤ d * d * (A * B + K * B) + 4 * d * (A * B + K * B)) := by
  classical
  have := reducedLaw_probability Q
  have hφb : ∀ᵐ ω ∂reducedLaw Q, ‖φ ω‖ ≤ B := by
    filter_upwards [h] with ω hω
    have h0 := hω.2.1 0
    rwa [orbit_zero] at h0
  have hfb : ∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ B := by
    filter_upwards [hf, hφb] with ω h1 h2
    rwa [h1, Complex.norm_real]
  have hφ2 : MemLp φ 2 (reducedLaw Q) := MemLp.of_bound hφm B hφb
  have hdiff : ∀ᵐ ω ∂reducedLaw Q, Differentiable ℝ (orbit φ ω) := by
    filter_upwards [h] with ω hω
    exact hω.1.differentiable (by norm_num)
  have h1 (k : Fin d) := orbit_derivative_complex (reducedLaw_stationary Q) k hφ2
    (C := B) (by
      filter_upwards [h, hdiff] with ω hω hd
      exact ⟨hd, hω.2.2.1 k⟩) hf
  choose hFm G hG hGae using h1
  have hGb (k : Fin d) : ∀ᵐ ω ∂reducedLaw Q, ‖G k ω‖ ≤ B := by
    filter_upwards [hGae k, h] with ω h1 hω
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
    exact hω.2.2.1 k 0
  have hFk (k : Fin d) : ∀ᵐ ω ∂reducedLaw Q,
      Differentiable ℝ (orbit (horizontalDerivative k φ) ω) ∧
      (∀ x, |orbit (horizontalDerivative k φ) ω x| ≤ B) ∧
      ∀ l x, |coordinateDerivative l (orbit (horizontalDerivative k φ) ω) x| ≤ B := by
    filter_upwards [h] with ω hω
    rw [orbit_horizontalDerivative]
    refine ⟨?_, hω.2.2.1 k, fun l => hω.2.2.2 l k⟩
    have hc : ContDiff ℝ 1 (fderiv ℝ (orbit φ ω)) := hω.1.fderiv_right (by norm_num)
    exact (hc.clm_apply contDiff_const).differentiable one_ne_zero
  have h2 (j k : Fin d) := coefficient_flux_derivative Q j j k hK ha (hFm k) (hFk k)
    (hGae k)
  choose H hH hHb using h2
  have h3 (j : Fin d) := coefficient_flux_derivative Q j j i hK ha hφ2 (B := B) (by
    filter_upwards [h, hdiff] with ω hω hd
    exact ⟨hd, hω.2.1, hω.2.2.1⟩) hf
  choose H' hH' hHb' using h3
  obtain ⟨hfw, htr⟩ := generator_pairs_of_flux Q i ζ hG hH hH'
  set E : ℝ := A * B + K * B with hE
  have hE0 : 0 ≤ E := by positivity
  have hKB : K * B ≤ E := by
    have : 0 ≤ A * B := mul_nonneg hA hB
    linarith
  have hsum2 : ∀ᵐ ω ∂reducedLaw Q,
      ‖(∑ j, ∑ k, H j k : Lp ℂ 2 (reducedLaw Q)) ω‖ ≤ d * (d * E) :=
    ae_norm_sum_le _ _ (fun j => ae_norm_sum_le _ _ (hHb j))
  have hsumG : ∀ᵐ ω ∂reducedLaw Q,
      ‖(∑ j, complexCoefficientMul Q j i (G j) : Lp ℂ 2 (reducedLaw Q)) ω‖ ≤ d * E := by
    refine ae_norm_sum_le _ _ (fun j => ?_)
    filter_upwards [complexCoefficientMul_coe Q j i (G j), ha, hGb j] with ω h1 h2 h3
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (h2.1 0 j i) h3 (norm_nonneg _) hK).trans hKB
  have hsumH' : ∀ᵐ ω ∂reducedLaw Q,
      ‖(∑ j, H' j : Lp ℂ 2 (reducedLaw Q)) ω‖ ≤ d * E :=
    ae_norm_sum_le _ _ hHb'
  have hbound (S T : Lp ℂ 2 (reducedLaw Q))
      (hS : ∀ᵐ ω ∂reducedLaw Q, ‖S ω‖ ≤ d * (d * E))
      (hT : ∀ᵐ ω ∂reducedLaw Q, ‖T ω‖ ≤ d * E) :
      ∀ᵐ ω ∂reducedLaw Q, ‖((1 / 2 : ℂ) • S) ω‖ + ‖(ζ • T) ω‖ ≤
        d * d * E + 4 * d * E := by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) S, Lp.coeFn_smul ζ T, hS, hT] with ω h1 h2 h3 h4
    have hn : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul, hn]
    have h5 : ‖ζ‖ * ‖T ω‖ ≤ 4 * (d * E) := mul_le_mul hζ h4 (norm_nonneg _) (by norm_num)
    have h6 : (0 : ℝ) ≤ d * (d * E) := by positivity
    nlinarith [norm_nonneg (S ω)]
  refine ⟨hfb, ⟨_, hfw, ?_⟩, ⟨_, htr, ?_⟩⟩
  · filter_upwards [Lp.coeFn_add ((1 / 2 : ℂ) • ∑ j, ∑ k, H j k)
        (ζ • ∑ j, complexCoefficientMul Q j i (G j)),
      hbound _ _ hsum2 hsumG] with ω h1 h2
    rw [h1, Pi.add_apply]
    exact (norm_add_le _ _).trans h2
  · filter_upwards [Lp.coeFn_sub ((1 / 2 : ℂ) • ∑ j, ∑ k, H j k) (ζ • ∑ j, H' j),
      hbound _ _ hsum2 hsumH'] with ω h1 h2
    rw [h1, Pi.sub_apply]
    exact (norm_sub_le _ _).trans h2

private def jetDirections : (cs : List (Fin d)) → Fin cs.length → Vec d
  | [] => Fin.elim0
  | k :: cs => Fin.cons (unitVector k) (jetDirections cs)

private theorem coordinateIterate_eq_jet {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (cs : List (Fin d)) (x : Vec d) :
    coordinateIterate cs f x = iteratedFDeriv ℝ cs.length f x (jetDirections cs) := by
  induction cs generalizing x with
  | nil => simp [coordinateIterate, iteratedFDeriv_zero_apply]
  | cons k cs ih =>
    have he : coordinateIterate cs f = fun y =>
        iteratedFDeriv ℝ cs.length f y (jetDirections cs) := funext ih
    simp only [coordinateIterate, List.length_cons, jetDirections,
      iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
    rw [he]
    exact fderiv_continuousMultilinear_apply_const_apply
      (hf.differentiable_iteratedFDeriv (m := cs.length) (by
        exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)) x) _ _

private theorem euclideanNorm_unit (k : Fin d) : euclideanNorm (unitVector k) = 1 := by
  change Real.sqrt (dotProduct (Pi.single k (1 : ℝ)) (Pi.single k 1)) = 1
  rw [single_dotProduct, Pi.single_eq_same, one_mul, Real.sqrt_one]

private theorem jetDirections_norm (cs : List (Fin d)) (k : Fin cs.length) :
    euclideanNorm (jetDirections cs k) = 1 := by
  induction cs with
  | nil => exact Fin.elim0 k
  | cons j cs ih =>
    refine Fin.cases ?_ (fun l => ?_) k
    · exact euclideanNorm_unit j
    · exact ih l

private theorem abs_coordinateIterate_coefficient {M : ℕ → ℝ} {ω : FieldPair d}
    (hω : IsSmoothWithBounds M ω) (cs : List (Fin d)) (hcs : 1 ≤ cs.length)
    (j k : Fin d) (x : Vec d) :
    |coordinateIterate cs (fun y => ω.1 y j k) x| ≤ M cs.length := by
  obtain ⟨A, B, _, hB, hAB, hA, _⟩ := hω.2 cs.length hcs
  rw [coordinateIterate_eq_jet (hω.1.1 j k)]
  have hc := Regeneration.coordinate_abs_le_euclideanNorm
    (Matrix.mulVec (fun j k => iteratedFDeriv ℝ cs.length
      (fun y => ω.1 y j k) x (jetDirections cs)) (unitVector k)) j
  have hb := hA x (jetDirections cs) (unitVector k)
  have he (N : Mat d) : (N.mulVec (unitVector k)) j = N j k := by
    change dotProduct (fun l => N j l) (Pi.single k 1) = _
    rw [dotProduct_single, mul_one]
  erw [he] at hc
  simp only [jetDirections_norm, Finset.prod_const_one, euclideanNorm_unit, mul_one] at hb
  exact (hc.trans hb).trans (by linarith)

private theorem abs_coordinateIterate_clock {M : ℕ → ℝ} {ω : FieldPair d}
    (hω : IsSmoothWithBounds M ω) (cs : List (Fin d)) (hcs : 1 ≤ cs.length)
    (x : Vec d) : |coordinateIterate cs (fun y => ω.2 y) x| ≤ M cs.length := by
  obtain ⟨A, B, hA, _, hAB, _, hB⟩ := hω.2 cs.length hcs
  rw [coordinateIterate_eq_jet hω.1.2]
  have hb := hB x (jetDirections cs)
  simp only [jetDirections_norm, Finset.prod_const_one, mul_one] at hb
  exact hb.trans (by linarith)

private theorem coordinateDerivative_half_sum {g : Fin d → Vec d → ℝ}
    (hg : ∀ k, Differentiable ℝ (g k)) (l : Fin d) :
    coordinateDerivative l (fun x => (1 / 2 : ℝ) * ∑ k, g k x) =
      fun x => (1 / 2 : ℝ) * ∑ k, coordinateDerivative l (g k) x := by
  funext x
  unfold coordinateDerivative
  rw [fderiv_const_mul (DifferentiableAt.fun_sum (fun k _ => hg k x)),
    fderiv_fun_sum (fun k _ => hg k x)]
  simp

private theorem abs_half_sum_le (c : Fin d → ℝ) (b : ℝ) (hc : ∀ k, |c k| ≤ b)
    (hb : 0 ≤ b) : |(1 / 2 : ℝ) * ∑ k, c k| ≤ d * b := by
  have h : |∑ k, c k| ≤ d * b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun k _ => hc k)).trans (le_of_eq ?_)
    simp
  have h0 : (0 : ℝ) ≤ d * b := mul_nonneg (Nat.cast_nonneg _) hb
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-- The local observables and their generator images are bounded by one constant which
depends only on the dimension and the structural data. -/
theorem observation_generators (d : ℕ) (D : StructuralData d) :
    ∃ N : ℝ, 0 < N ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
    ∀ (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 4 →
      (∀ j, (∀ᵐ ω ∂reducedLaw Q, ‖β j ω‖ ≤ N) ∧
        (∃ g, IsComplexGeneratorPair Q i ζ (β j) g ∧ ∀ᵐ ω ∂reducedLaw Q, ‖g ω‖ ≤ N) ∧
        (∃ g, IsComplexTransposeGeneratorPair Q i ζ (β j) g ∧
          ∀ᵐ ω ∂reducedLaw Q, ‖g ω‖ ≤ N)) ∧
      (∀ j k, (∀ᵐ ω ∂reducedLaw Q, ‖a j k ω‖ ≤ N) ∧
        (∃ g, IsComplexGeneratorPair Q i ζ (a j k) g ∧ ∀ᵐ ω ∂reducedLaw Q, ‖g ω‖ ≤ N)) ∧
      ((∀ᵐ ω ∂reducedLaw Q, ‖μ ω‖ ≤ N) ∧
        (∃ g, IsComplexGeneratorPair Q i ζ μ g ∧ ∀ᵐ ω ∂reducedLaw Q, ‖g ω‖ ≤ N)) := by
  obtain ⟨M, _, hM⟩ := node_eq_u2E_reduced_u2D_bounds_u23_derivatives_of_deps
    node_eq_u2E_reduced_u2D_bounds_of_deps d D
  obtain ⟨Λ, _, _, hΛ, _, _, _, hred⟩ :=
    node_eq_u2E_reduced_u2D_bounds_of_deps D.ellipticity D.one_le_ellipticity
  have hΛ0 : (0 : ℝ) ≤ Λ := zero_le_one.trans hΛ
  set A : ℝ := |M 1| with hAdef
  set B : ℝ := Λ + (d + 1) * (|M 1| + |M 2| + |M 3|) with hBdef
  have hA : 0 ≤ A := abs_nonneg _
  have hB : 0 ≤ B := by positivity
  set E : ℝ := d * d * (A * B + Λ * B) + 4 * d * (A * B + Λ * B) with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨B + E + 1, by positivity, ?_⟩
  intro Q hQ β a μ hobs i ζ hζ
  have := reducedLaw_probability Q
  have hsm := hM Q hQ
  have hell := (hred d D.dependenceRange Q).2.2
  have hentry : ∀ᵐ ω ∂reducedLaw Q, (∀ x j k, |ω.1 x j k| ≤ Λ) := by
    filter_upwards [hell] with ω hω x j k
    have h := hω.1 x
    apply abs_entry_le_of_quadratic_bounds hΛ0 (ω.1 x) h.1
    · intro ξ
      exact (mul_nonneg (inv_nonneg.mpr hΛ0) (euclideanSq_nonneg_coords ξ)).trans (h.2 ξ).1
    · exact fun ξ => (h.2 ξ).2
  have hjet1 {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) : M m ≤ |M 1| + |M 2| + |M 3| := by
    have h1 := abs_nonneg (M 1)
    have h2 := abs_nonneg (M 2)
    have h3 := abs_nonneg (M 3)
    rcases hm with rfl | rfl | rfl
    · linarith [le_abs_self (M 1)]
    · linarith [le_abs_self (M 2)]
    · linarith [le_abs_self (M 3)]
  have hsB : |M 1| + |M 2| + |M 3| ≤ B := by
    have h0 : 0 ≤ |M 1| + |M 2| + |M 3| := by positivity
    have h1 : 0 ≤ (d : ℝ) * (|M 1| + |M 2| + |M 3|) :=
      mul_nonneg (Nat.cast_nonneg _) h0
    rw [hBdef]
    nlinarith
  have hdsB : (d : ℝ) * (|M 1| + |M 2| + |M 3|) ≤ B := by
    have h0 : 0 ≤ |M 1| + |M 2| + |M 3| := by positivity
    rw [hBdef]
    nlinarith
  have hΛB : Λ ≤ B := by
    rw [hBdef]
    have : 0 ≤ ((d : ℝ) + 1) * (|M 1| + |M 2| + |M 3|) := by positivity
    linarith
  have ha : ∀ᵐ ω ∂reducedLaw Q, (∀ x j k, |ω.1 x j k| ≤ Λ) ∧
      (∀ j k, Differentiable ℝ (fun x => ω.1 x j k)) ∧
      (∀ l j k x, |coordinateDerivative l (fun y => ω.1 y j k) x| ≤ A) := by
    filter_upwards [hentry, hsm] with ω he hω
    refine ⟨he, fun j k => (hω.1.1 j k).differentiable (by simp), fun l j k x => ?_⟩
    exact (abs_coordinateIterate_coefficient hω [l] (by simp) j k x).trans (le_abs_self _)
  have hconc : ∀ (φ : FieldPair d → ℝ), AEStronglyMeasurable φ (reducedLaw Q) →
      (∀ᵐ ω ∂reducedLaw Q, ContDiff ℝ 2 (orbit φ ω) ∧ (∀ x, |orbit φ ω x| ≤ B) ∧
        (∀ k x, |coordinateDerivative k (orbit φ ω) x| ≤ B) ∧
        (∀ l k x, |coordinateDerivative l (coordinateDerivative k (orbit φ ω)) x| ≤ B)) →
      ∀ f : Lp ℂ 2 (reducedLaw Q),
        (f : FieldPair d → ℂ) =ᵐ[reducedLaw Q] (fun ω => (φ ω : ℂ)) →
        (∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ B + E + 1) ∧
        (∃ g, IsComplexGeneratorPair Q i ζ f g ∧ ∀ᵐ ω ∂reducedLaw Q, ‖g ω‖ ≤ B + E + 1) ∧
        (∃ g, IsComplexTransposeGeneratorPair Q i ζ f g ∧
          ∀ᵐ ω ∂reducedLaw Q, ‖g ω‖ ≤ B + E + 1) := by
    intro φ hφm h f hf
    obtain ⟨h1, ⟨g, hg, hgb⟩, ⟨g', hg', hgb'⟩⟩ :=
      bounded_observable_generators Q hΛ0 hA hB ha hφm h hf i ζ hζ
    refine ⟨h1.mono (fun ω h => by linarith), ⟨g, hg, hgb.mono (fun ω h => ?_)⟩,
      ⟨g', hg', hgb'.mono (fun ω h => ?_)⟩⟩
    · exact h.trans (by rw [← hE]; linarith)
    · exact h.trans (by rw [← hE]; linarith)
  refine ⟨fun j => ?_, fun j k => ?_, ?_⟩
  · have horb (ω : FieldPair d) : orbit (reducedDriftFn j) ω =
        fun x => (1 / 2 : ℝ) * ∑ k, coordinateIterate [k] (fun y => ω.1 y k j) x := by
      funext x
      simp only [orbit, reducedDriftFn, coordinateIterate, translate_matrix]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      unfold coordinateDerivative
      rw [fderiv_comp_add_left (f := fun y => ω.1 y k j) x, add_zero]
    refine hconc (reducedDriftFn j) (measurable_reducedDriftFn j).aestronglyMeasurable ?_
      (β j) (hobs.drift j)
    filter_upwards [hsm] with ω hω
    rw [horb]
    have hsmk (cs : List (Fin d)) (k : Fin d) :
        ContDiff ℝ (⊤ : ℕ∞) (coordinateIterate cs (fun y => ω.1 y k j)) :=
      contDiff_coordinateIterate (hω.1.1 k j) cs
    have hD1 (l : Fin d) := coordinateDerivative_half_sum
      (g := fun k => coordinateIterate [k] (fun y => ω.1 y k j))
      (fun k => (hsmk [k] k).differentiable (by simp)) l
    have hD2 (m l : Fin d) := coordinateDerivative_half_sum
      (g := fun k => coordinateIterate [l, k] (fun y => ω.1 y k j))
      (fun k => (hsmk [l, k] k).differentiable (by simp)) m
    have hbd (cs : Fin d → List (Fin d)) (m : ℕ) (hm : m = 1 ∨ m = 2 ∨ m = 3)
        (hcs : ∀ k, (cs k).length = m) (x : Vec d) :
        |(1 / 2 : ℝ) * ∑ k, coordinateIterate (cs k) (fun y => ω.1 y k j) x| ≤ B := by
      refine (abs_half_sum_le _ (|M 1| + |M 2| + |M 3|) (fun k => ?_)
        (by positivity)).trans hdsB
      have h := abs_coordinateIterate_coefficient hω (cs k)
        (by rw [hcs k]; omega) k j x
      rw [hcs k] at h
      exact h.trans (hjet1 hm)
    refine ⟨?_, hbd (fun k => [k]) 1 (Or.inl rfl) (fun _ => rfl), fun l x => ?_,
      fun m l x => ?_⟩
    · exact contDiff_const.mul (ContDiff.sum fun k _ =>
        contDiff_infty.mp (hsmk [k] k) 2)
    · rw [hD1 l]
      exact hbd (fun k => [l, k]) 2 (Or.inr (Or.inl rfl)) (fun _ => rfl) x
    · rw [hD1 l]
      change |coordinateDerivative m (fun x => (1 / 2 : ℝ) *
        ∑ k, coordinateIterate [l, k] (fun y => ω.1 y k j) x) x| ≤ B
      rw [hD2 m l]
      exact hbd (fun k => [m, l, k]) 3 (Or.inr (Or.inr rfl)) (fun _ => rfl) x
  · have horb (ω : FieldPair d) : orbit (fun η : FieldPair d => η.1 0 j k) ω =
        fun x => ω.1 x j k := by
      funext x
      simp only [orbit, translate_matrix, add_zero]
    have h := hconc (fun η : FieldPair d => η.1 0 j k)
      (measurable_coefficient_entry Q j k).aestronglyMeasurable (by
        filter_upwards [hsm, hentry] with ω hω he
        rw [horb]
        refine ⟨contDiff_infty.mp (hω.1.1 j k) 2, fun x => (he x j k).trans hΛB,
          fun l x => ?_, fun m l x => ?_⟩
        · exact ((abs_coordinateIterate_coefficient hω [l] (by simp) j k x).trans
            (hjet1 (Or.inl rfl))).trans hsB
        · exact ((abs_coordinateIterate_coefficient hω [m, l] (by simp) j k x).trans
            (hjet1 (Or.inr (Or.inl rfl)))).trans hsB)
      (a j k) (hobs.coefficient j k)
    exact ⟨h.1, h.2.1⟩
  · have horb (ω : FieldPair d) : orbit (fun η : FieldPair d => η.2 0) ω =
        fun x => ω.2 x := by
      funext x
      simp only [orbit, translate_scalar, add_zero]
    have hclock : Continuous (fun η : FieldPair d => η.2 0) :=
      (continuous_eval_const (0 : Vec d)).comp continuous_snd
    have h := hconc (fun η : FieldPair d => η.2 0) hclock.aestronglyMeasurable (by
        filter_upwards [hsm, hell] with ω hω he
        rw [horb]
        refine ⟨contDiff_infty.mp hω.1.2 2, fun x => ?_, fun l x => ?_, fun m l x => ?_⟩
        · have h := he.2.1 x
          rw [abs_of_nonneg ((inv_nonneg.mpr hΛ0).trans h.1)]
          exact h.2.trans hΛB
        · exact ((abs_coordinateIterate_clock hω [l] (by simp) x).trans
            (hjet1 (Or.inl rfl))).trans hsB
        · exact ((abs_coordinateIterate_clock hω [m, l] (by simp) x).trans
            (hjet1 (Or.inr (Or.inl rfl)))).trans hsB)
      μ hobs.clock
    exact ⟨h.1, h.2.1⟩

end EinsteinFull.Dec19
