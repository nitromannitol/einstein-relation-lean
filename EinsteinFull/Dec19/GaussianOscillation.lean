import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.EvolutionOperatorBound
import EinsteinFull.Work.W4.ActualLateForceHomogeneousPropagationProof

/-!
# The difference between the evolved field and its Gaussian average

The evolved field at time `t` is the evolution over the time `7t/8` of the field at time `t/8`,
followed for the forward equation by the removal of the mean. The Gaussian average keeps the
constants, so the mean plays no role, and the bound of `I - Ḡ_{bt}` composed with the evolution
gives the statement.
-/

open MeasureTheory
open scoped NNReal ENNReal Topology

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull.Blueprint

/-- A Gaussian average does not change when the mean of the field is removed first. -/
theorem centeredComplexLp_sub_gaussianAverage {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (s : ℝ) (hs : 0 < s) (F : Lp ℂ 2 (reducedLaw Q)) :
    centeredComplexLp Q F - gaussianAverage hd Q s hs (centeredComplexLp Q F) =
      F - gaussianAverage hd Q s hs F := by
  have := reducedLaw_probability Q
  let G := homogeneousAverageCLM Q (⟨0, by omega⟩ : Fin d) s hs 0
  have hG : ∀ H, G H = gaussianAverage hd Q s hs H := fun H => rfl
  have hmass : (∫ x : Vec d,
      homogenizedGaussianKernel Q (⟨0, by omega⟩ : Fin d) s hs 0 x) = 1 := by
    simp_rw [homogenizedGaussianKernel_zero_eq_ofReal]
    rw [integral_complex_ofReal, integral_anisotropicGaussian _
      (posDef_homogenizedCoefficient Q) s hs, Complex.ofReal_one]
  have hconst : ∀ c : ℂ, G (Lp.const 2 (reducedLaw Q) c) = Lp.const 2 (reducedLaw Q) c := by
    intro c
    rw [hG]
    unfold gaussianAverage
    simp_rw [complexTranslation_const]
    rw [integral_smul_const, hmass, one_smul]
  have hc : centeredComplexLp Q F =
      F - Lp.const 2 (reducedLaw Q) (∫ ω, F ω ∂reducedLaw Q) := rfl
  rw [← hG, ← hG, hc, map_sub, hconst]
  abel

/-- The `L^p` norm of the difference between the evolved field and its Gaussian average, for every
complex force. -/
theorem gaussianOscillation_proved : GaussianOscillationStatement := by
  intro d hd D p hp
  obtain ⟨C, hC, h⟩ := evolution_sub_gaussianAverage_operator_bound d hd D p hp
  refine ⟨2 * C, by positivity, ?_⟩
  intro Q hQ β a μ _ P Pdag hPair ν ζ t b ht hb _
  have hP : IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ (P ζ) := hPair.forward ζ
  have hT := hPair.transpose ζ
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  by_cases hf : MemLp (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ (t / 8) : FieldPair d → ℂ)
      (ENNReal.ofReal p) (reducedLaw Q)
  swap
  · have htop : eLpNorm (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ (t / 8) :
        FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) = ⊤ := by
      simpa only [MemLp, not_lt, top_le_iff] using hf
    have hpos : 0 < 2 * C * (b : ℝ) ^ (1 / p) * Real.exp (2 * C * ‖ζ‖ ^ 2 * (t : ℝ)) :=
      mul_pos (mul_pos (mul_pos two_pos hC) (Real.rpow_pos_of_pos hb _)) (Real.exp_pos _)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
    exact le_top
  set t' : ℝ≥0 := 7 * t / 8 with ht'
  have hsum : t / 8 + t' = t := by
    apply NNReal.coe_injective
    rw [ht']
    push_cast
    ring
  have ht'0 : 0 < (t' : ℝ) := by
    rw [ht']
    push_cast
    positivity
  set b' : ℝ := 8 / 7 * (b : ℝ) with hb'
  have hb'0 : 0 < b' := by
    rw [hb']
    positivity
  have hbt' : 0 < b' * (t' : ℝ) := mul_pos hb'0 ht'0
  have hvar : b' * (t' : ℝ) = ((b * t : ℝ≥0) : ℝ) := by
    rw [hb', ht']
    push_cast
    ring
  have hs : 0 < ((b * t : ℝ≥0) : ℝ) := hvar ▸ hbt'
  have hcongr : ∀ (s s' : ℝ) (_ : s = s') (h₁ : 0 < s) (h₂ : 0 < s')
      (F : Lp ℂ 2 (reducedLaw Q)), gaussianAverage hd Q s h₁ F = gaussianAverage hd Q s' h₂ F := by
    intro s s' he
    subst he
    intros
    rfl
  have hrestart := hP.indexedEndpoint_add hd hT β a μ ν (t / 8) t'
  rw [hsum] at hrestart
  have hbound := h Q hQ ζ (P ζ) (Pdag ζ) hP hT
    (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ (t / 8)) hf t' ht'0 b' hb'0 hbt'
  have hconstant : ENNReal.ofReal (C * b' ^ p⁻¹ * Real.exp (C * ‖ζ‖ ^ 2 * (t' : ℝ))) ≤
      ENNReal.ofReal (2 * C * (b : ℝ) ^ (1 / p) * Real.exp (2 * C * ‖ζ‖ ^ 2 * (t : ℝ))) := by
    apply ENNReal.ofReal_le_ofReal
    have hpow : b' ^ p⁻¹ ≤ 2 * (b : ℝ) ^ (1 / p) := by
      rw [hb', Real.mul_rpow (by norm_num) b.coe_nonneg, one_div]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg b.coe_nonneg _)
      have h1 : (8 / 7 : ℝ) ^ p⁻¹ ≤ (8 / 7 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (inv_le_one_of_one_le₀ (by linarith))
      rw [Real.rpow_one] at h1
      exact h1.trans (by norm_num)
    have hexp : Real.exp (C * ‖ζ‖ ^ 2 * (t' : ℝ)) ≤
        Real.exp (2 * C * ‖ζ‖ ^ 2 * (t : ℝ)) := by
      apply Real.exp_le_exp.2
      have htt : (t' : ℝ) ≤ 2 * (t : ℝ) := by
        rw [ht']
        push_cast
        linarith [t.coe_nonneg]
      have := mul_le_mul_of_nonneg_left htt (mul_nonneg hC.le (sq_nonneg ‖ζ‖))
      linarith
    calc C * b' ^ p⁻¹ * Real.exp (C * ‖ζ‖ ^ 2 * (t' : ℝ))
        ≤ C * (2 * (b : ℝ) ^ (1 / p)) * Real.exp (2 * C * ‖ζ‖ ^ 2 * (t : ℝ)) := by
          gcongr
      _ = _ := by ring
  have hgauss : gaussianSemigroup hd Q (b * t)
      (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) =
      gaussianAverage hd Q ((b * t : ℝ≥0) : ℝ) hs
        (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) := by
    unfold gaussianSemigroup
    exact dite_eq_left hs
  rw [hgauss, hrestart]
  -- the early field enters only as an arbitrary element
  generalize indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ (t / 8) = g at hbound ⊢
  have hcentered : ∀ F : Lp ℂ 2 (reducedLaw Q),
      eLpNorm ((F - gaussianAverage hd Q (b' * (t' : ℝ)) hbt' F : Lp ℂ 2 (reducedLaw Q)) :
          FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal (C * b' ^ p⁻¹ * Real.exp (C * ‖ζ‖ ^ 2 * (t' : ℝ))) *
          eLpNorm (g : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) →
      eLpNorm ((centeredComplexLp Q F -
          gaussianAverage hd Q ((b * t : ℝ≥0) : ℝ) hs (centeredComplexLp Q F) :
            Lp ℂ 2 (reducedLaw Q)) : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal (2 * C * (b : ℝ) ^ (1 / p) * Real.exp (2 * C * ‖ζ‖ ^ 2 * (t : ℝ))) *
          eLpNorm (g : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) := by
    intro F hF
    rw [centeredComplexLp_sub_gaussianAverage, hcongr _ _ hvar.symm hs hbt']
    exact hF.trans (mul_le_mul_left hconstant _)
  rcases ν with j | c
  · have he : lateEndpointEvolution Q (.inl j) (P ζ) (Pdag ζ) t' g =
        centeredComplexLp Q (P ζ t' g) := by
      simp only [lateEndpointEvolution, ContinuousLinearMap.comp_apply, centeredComplexLpCLM_apply]
    rw [he]
    exact hcentered (P ζ t' g) hbound.1
  · cases c
    · have he : lateEndpointEvolution Q (.inr false) (P ζ) (Pdag ζ) t' g =
          centeredComplexLp Q (P ζ t' g) := by
        simp only [lateEndpointEvolution, ContinuousLinearMap.comp_apply,
          centeredComplexLpCLM_apply]
      rw [he]
      exact hcentered (P ζ t' g) hbound.1
    · change eLpNorm ((Pdag ζ t' g -
          gaussianAverage hd Q ((b * t : ℝ≥0) : ℝ) hs (Pdag ζ t' g) :
            Lp ℂ 2 (reducedLaw Q)) : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤ _
      rw [hcongr _ _ hvar.symm hs hbt']
      exact hbound.2.trans (mul_le_mul_left hconstant _)

end EinsteinFull.Dec19
