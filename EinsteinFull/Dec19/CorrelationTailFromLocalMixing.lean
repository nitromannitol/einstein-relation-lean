import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.HalfTimeFormula
import EinsteinFull.Calculus.ComplexOperatorAnalyticSupport
import EinsteinFull.Calculus.ComplexSemigroupCenteringSupport
import EinsteinRelation.Probability.LocalSigma

/-!
# Decay of the correlations at long times from the mixing of local observables

The statement on the decay of the correlation kernels at long times follows from the statement on
the decay of the Gaussian averages of the evolved fields, the statement on the comparison with the
localized solutions, and the statement on the mixing of local observables.

The correlation at time `t` is the pairing of the transposed field at time `Δ = lam⁻²` with the
semigroup at time `t - 2Δ` applied to the velocity or clock field at time `Δ`. Both fields have
`L^p` norm of order `|lam| ^ (1 + d / 2)`. Each of them is replaced by a centered local observable,
with an error that is exponentially small in the square of the localization radius.
-/

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- There is a unit cut-off in every dimension. -/
theorem exists_isUnitCutoff (d : ℕ) : ∃ χ : C(Vec d, ℝ), IsUnitCutoff χ := by
  let e : Vec d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  have hnorm (y : Vec d) : ‖e y‖ = euclideanNorm y := by
    rw [EuclideanSpace.norm_eq]
    unfold euclideanNorm euclideanSq dot
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change ‖y j‖ ^ 2 = y j * y j
    rw [Real.norm_eq_abs, sq_abs, pow_two]
  refine ⟨⟨fun y => b (e y), b.continuous.comp e.continuous⟩, ?_, ?_, ?_, ?_⟩
  · exact (b.contDiff (n := (⊤ : ℕ∞))).comp e.contDiff
  · have hsub : Function.support (fun y => b (e y)) ⊆ {y | ‖e y‖ ≤ 3 / 2} := by
      intro y hy
      have hy' : e y ∈ Function.support (b : EuclideanSpace ℝ (Fin d) → ℝ) := hy
      rw [b.support_eq, Metric.mem_ball, dist_zero_right] at hy'
      exact hy'.le
    refine (closure_minimal hsub (isClosed_le e.continuous.norm continuous_const)).trans ?_
    intro y hy
    change euclideanNorm y < 2
    rw [← hnorm]
    exact lt_of_le_of_lt hy (by norm_num)
  · exact fun y => ⟨b.nonneg, b.le_one⟩
  · intro y hy
    exact b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]
      exact hy)

/-- The correlation at a time `Δ + (s + Δ)` as the pairing of the transposed field at time `Δ`
with the semigroup at time `s` applied to the centered field at time `Δ`. -/
theorem integral_mul_semigroup_eq_split {d : ℕ} {Λ₀ r₀ : ℝ} {Q : EnvironmentLaw d Λ₀ r₀}
    {i : Fin d} {ζ : ℂ} {P Pdag : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)}
    (hP : IsComplexEnvironmentSemigroup Q i ζ P) (hT : IsComplexTransposeSemigroup Q P Pdag)
    (β₀ g : Lp ℂ 2 (reducedLaw Q)) (Δ s : ℝ≥0)
    (hmean : (∫ ω, Pdag Δ β₀ ω ∂reducedLaw Q) = 0) :
    (∫ ω, β₀ ω * P (Δ + (s + Δ)) g ω ∂reducedLaw Q) =
      ∫ ω, Pdag Δ β₀ ω * P s (centeredComplexLp Q (P Δ g)) ω ∂reducedLaw Q := by
  have := reducedLaw_probability Q
  set h : Lp ℂ 2 (reducedLaw Q) := P Δ g with hh
  set m : ℂ := ∫ ω, h ω ∂reducedLaw Q with hm
  have hsplit : P s h = P s (centeredComplexLp Q h) + Lp.const 2 (reducedLaw Q) m := by
    have he : h = centeredComplexLp Q h + Lp.const 2 (reducedLaw Q) m := by
      change h = h - Lp.const 2 (reducedLaw Q) m + Lp.const 2 (reducedLaw Q) m
      rw [sub_add_cancel]
    conv_lhs => rw [he]
    rw [map_add, hP.map_const]
  have hcomp : P (Δ + (s + Δ)) g = P Δ (P s h) := by
    rw [hP.2.1 Δ (s + Δ), ContinuousLinearMap.comp_apply, hP.2.1 s Δ,
      ContinuousLinearMap.comp_apply]
  have h1 : (∫ ω, β₀ ω * P (Δ + (s + Δ)) g ω ∂reducedLaw Q) =
      ∫ ω, Pdag Δ β₀ ω * P s h ω ∂reducedLaw Q := by
    rw [hcomp]
    calc (∫ ω, β₀ ω * P Δ (P s h) ω ∂reducedLaw Q)
        = ∫ ω, P Δ (P s h) ω * β₀ ω ∂reducedLaw Q := by simp only [mul_comm]
      _ = ∫ ω, P s h ω * Pdag Δ β₀ ω ∂reducedLaw Q := hT Δ (P s h) β₀
      _ = ∫ ω, Pdag Δ β₀ ω * P s h ω ∂reducedLaw Q := by simp only [mul_comm]
  rw [h1, hsplit]
  have hae : (fun ω => Pdag Δ β₀ ω *
        (P s (centeredComplexLp Q h) + Lp.const 2 (reducedLaw Q) m :
          Lp ℂ 2 (reducedLaw Q)) ω) =ᵐ[reducedLaw Q]
      fun ω => Pdag Δ β₀ ω * P s (centeredComplexLp Q h) ω + Pdag Δ β₀ ω * m := by
    filter_upwards [Lp.coeFn_add (P s (centeredComplexLp Q h)) (Lp.const 2 (reducedLaw Q) m),
      Lp.coeFn_const 2 (reducedLaw Q) m] with ω h₁ h₂
    rw [h₁, Pi.add_apply, h₂, Function.const_apply, mul_add]
  rw [integral_congr_ae hae, integral_add (integrable_complexLp_mul Q _ _)
    ((integrable_complexLp Q _).mul_const m), integral_mul_const, hmean, zero_mul, add_zero]

/-- A bounded function that is measurable in the open ball of radius `R` and close to a given
field gives a centered local observable close to the centered field. -/
theorem exists_centered_local_observation {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (u : Lp ℂ 2 (reducedLaw Q)) (value : FieldPair d → ℂ) (R M ε : ℝ)
    (hmeas : Measurable[localSigma {x : Vec d | euclideanNorm x < R}] value)
    (hbound : ∀ᵐ ω ∂reducedLaw Q, ‖u ω‖ ≤ M)
    (herror : ∀ᵐ ω ∂reducedLaw Q, ‖u ω - value ω‖ ≤ ε) :
    ∃ F : Lp ℂ 2 (reducedLaw Q), IsComplexLocalObservation Q R F ∧
      (∫ ω, F ω ∂reducedLaw Q) = 0 ∧
      ∀ᵐ ω ∂reducedLaw Q, ‖centeredComplexLp Q u ω - F ω‖ ≤ 2 * ε := by
  have := reducedLaw_probability Q
  have hmeas' : Measurable value :=
    hmeas.mono (EinsteinRelation.Probability.localSigma_le_borel _) le_rfl
  have hvalue : ∀ᵐ ω ∂reducedLaw Q, ‖value ω‖ ≤ M + ε := by
    filter_upwards [hbound, herror] with ω h1 h2
    have h3 : ‖value ω‖ ≤ ‖u ω‖ + ‖u ω - value ω‖ := by
      have := norm_sub_le (u ω) (u ω - value ω)
      rwa [sub_sub_cancel] at this
    linarith
  have hmem : MemLp value 2 (reducedLaw Q) :=
    MemLp.of_bound hmeas'.aestronglyMeasurable (M + ε) hvalue
  set V : Lp ℂ 2 (reducedLaw Q) := hmem.toLp value with hV
  set m : ℂ := ∫ ω, V ω ∂reducedLaw Q with hm
  have hVae : (V : FieldPair d → ℂ) =ᵐ[reducedLaw Q] value := hmem.coeFn_toLp
  have hF : (centeredComplexLp Q V : FieldPair d → ℂ) =ᵐ[reducedLaw Q]
      fun ω => value ω - m := by
    change ((V - Lp.const 2 (reducedLaw Q) m : Lp ℂ 2 (reducedLaw Q)) :
      FieldPair d → ℂ) =ᵐ[reducedLaw Q] _
    filter_upwards [Lp.coeFn_sub V (Lp.const 2 (reducedLaw Q) m),
      Lp.coeFn_const 2 (reducedLaw Q) m, hVae] with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Function.const_apply]
  have hvint : Integrable value (reducedLaw Q) := hmem.integrable (by norm_num)
  have hmval : m = ∫ ω, value ω ∂reducedLaw Q := integral_congr_ae hVae
  refine ⟨centeredComplexLp Q V, ⟨fun ω => value ω - m, hmeas.sub_const m, hF.symm⟩, ?_, ?_⟩
  · rw [integral_congr_ae hF, integral_sub hvint (integrable_const m), integral_const,
      probReal_univ, one_smul, ← hmval, sub_self]
  · have humean : ‖(∫ ω, u ω ∂reducedLaw Q) - m‖ ≤ ε := by
      rw [hmval, ← integral_sub (integrable_complexLp Q u) hvint]
      have := norm_integral_le_of_norm_le_const herror
      simpa only [probReal_univ, mul_one] using this
    have hu : (centeredComplexLp Q u : FieldPair d → ℂ) =ᵐ[reducedLaw Q]
        fun ω => u ω - ∫ ω', u ω' ∂reducedLaw Q := by
      change ((u - Lp.const 2 (reducedLaw Q) (∫ ω, u ω ∂reducedLaw Q) :
        Lp ℂ 2 (reducedLaw Q)) : FieldPair d → ℂ) =ᵐ[reducedLaw Q] _
      filter_upwards [Lp.coeFn_sub u (Lp.const 2 (reducedLaw Q) (∫ ω, u ω ∂reducedLaw Q)),
        Lp.coeFn_const 2 (reducedLaw Q) (∫ ω, u ω ∂reducedLaw Q)] with ω h1 h2
      rw [h1, Pi.sub_apply, h2, Function.const_apply]
    filter_upwards [hu, hF, herror] with ω h1 h2 h3
    rw [h1, h2]
    have he : u ω - (∫ ω', u ω' ∂reducedLaw Q) - (value ω - m) =
        (u ω - value ω) - ((∫ ω', u ω' ∂reducedLaw Q) - m) := by ring
    rw [he, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h3 humean)

/-- Replacing both factors of a pairing through a bounded operator. -/
theorem norm_pairing_replace_le {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (T : Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)) (U F V G : Lp ℂ 2 (reducedLaw Q))
    {M η : ℝ} (hM : ‖T‖ ≤ M) (hη : 0 ≤ η) (hU : ‖U - F‖ ≤ η) (hV : ‖V - G‖ ≤ η) :
    ‖(∫ ω, U ω * T V ω ∂reducedLaw Q) - ∫ ω, F ω * T G ω ∂reducedLaw Q‖ ≤
      η * M * (‖V‖ + ‖F‖) := by
  have hM0 : 0 ≤ M := (norm_nonneg T).trans hM
  have hsplit : (∫ ω, U ω * T V ω ∂reducedLaw Q) - ∫ ω, F ω * T G ω ∂reducedLaw Q =
      (∫ ω, (U - F : Lp ℂ 2 (reducedLaw Q)) ω * T V ω ∂reducedLaw Q) +
        ∫ ω, F ω * T (V - G) ω ∂reducedLaw Q := by
    have h1 : (∫ ω, (U - F : Lp ℂ 2 (reducedLaw Q)) ω * T V ω ∂reducedLaw Q) =
        (∫ ω, U ω * T V ω ∂reducedLaw Q) - ∫ ω, F ω * T V ω ∂reducedLaw Q := by
      rw [← integral_sub (integrable_complexLp_mul Q _ _) (integrable_complexLp_mul Q _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub U F] with ω h
      rw [h, Pi.sub_apply, sub_mul]
    have h2 : (∫ ω, F ω * T (V - G) ω ∂reducedLaw Q) =
        (∫ ω, F ω * T V ω ∂reducedLaw Q) - ∫ ω, F ω * T G ω ∂reducedLaw Q := by
      rw [← integral_sub (integrable_complexLp_mul Q _ _) (integrable_complexLp_mul Q _ _),
        map_sub]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (T V) (T G)] with ω h
      rw [h, Pi.sub_apply, mul_sub]
    rw [h1, h2]
    ring
  rw [hsplit]
  have hTV : ‖T V‖ ≤ M * ‖V‖ :=
    (T.le_opNorm V).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hTd : ‖T (V - G)‖ ≤ M * η :=
    (T.le_opNorm _).trans (mul_le_mul hM hV (norm_nonneg _) hM0)
  have h1 := (Blueprint.w2Pairing_cauchy_schwarz Q (U - F) (T V)).trans
    (mul_le_mul hU hTV (norm_nonneg _) hη)
  have h2 := (Blueprint.w2Pairing_cauchy_schwarz Q F (T (V - G))).trans
    (mul_le_mul_of_nonneg_left hTd (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- The `L²` norm of a class is at most its `L^p` norm for `p ≥ 2`, and an almost everywhere
bound for the difference of two classes controls both norms of the second one. -/
theorem norms_of_eLpNorm_le {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀) {p X η : ℝ}
    (hp : 2 ≤ p) (hX : 0 ≤ X) (hη : 0 ≤ η) (U F : Lp ℂ 2 (reducedLaw Q))
    (hU : eLpNorm (U : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤ ENNReal.ofReal X)
    (hUF : ∀ᵐ ω ∂reducedLaw Q, ‖U ω - F ω‖ ≤ η) :
    ‖U‖ ≤ X ∧ ‖U - F‖ ≤ η ∧ ‖F‖ ≤ X + η ∧
      MemLp (F : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ∧
      (eLpNorm (F : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤ X + η := by
  have := reducedLaw_probability Q
  have h2p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp
  have hdiff : ∀ q : ℝ≥0∞, eLpNorm ((F : FieldPair d → ℂ) - (U : FieldPair d → ℂ)) q
      (reducedLaw Q) ≤ ENNReal.ofReal η := by
    intro q
    refine (eLpNorm_le_of_ae_bound (C := η)
      ((Lp.aestronglyMeasurable F).sub (Lp.aestronglyMeasurable U)) ?_).trans_eq
      (by rw [measure_univ, ENNReal.one_rpow, one_mul])
    filter_upwards [hUF] with ω h
    rwa [Pi.sub_apply, norm_sub_rev]
  have hFeq : (F : FieldPair d → ℂ) =
      (U : FieldPair d → ℂ) + ((F : FieldPair d → ℂ) - (U : FieldPair d → ℂ)) := by abel
  have hF : ∀ q : ℝ≥0∞, 1 ≤ q → eLpNorm (U : FieldPair d → ℂ) q (reducedLaw Q) ≤
      ENNReal.ofReal X → eLpNorm (F : FieldPair d → ℂ) q (reducedLaw Q) ≤
      ENNReal.ofReal (X + η) := by
    intro q hq h
    rw [hFeq, ENNReal.ofReal_add hX hη]
    exact (eLpNorm_add_le hq).trans (add_le_add h (hdiff q))
  have hU2 : eLpNorm (U : FieldPair d → ℂ) 2 (reducedLaw Q) ≤ ENNReal.ofReal X :=
    (eLpNorm_le_eLpNorm_of_exponent_le h2p).trans hU
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := one_le_two.trans h2p
  have hFp := hF _ h1p hU
  refine ⟨?_, ?_, ?_, hFp.trans_lt ENNReal.ofReal_lt_top,
    ENNReal.toReal_le_of_le_ofReal (add_nonneg hX hη) hFp⟩
  · rw [Lp.norm_def]
    exact ENNReal.toReal_le_of_le_ofReal hX hU2
  · have h : ∀ᵐ ω ∂reducedLaw Q, ‖(U - F : Lp ℂ 2 (reducedLaw Q)) ω‖ ≤ η := by
      filter_upwards [Lp.coeFn_sub U F, hUF] with ω h1 h2
      rwa [h1]
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hη h
  · rw [Lp.norm_def]
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg hX hη) (hF 2 one_le_two hU2)

set_option maxHeartbeats 800000 in
-- one long estimate, with many intermediate constants
/-- The decay of the correlation kernels at long times follows from the decay of the Gaussian
averages of the evolved fields, the comparison with the localized solutions and the mixing of local
observables. -/
theorem correlationTail_of_localMixing
    (hdecay : SmoothedFieldDecayStatement) (hlocal : LocalizedSolutionStatement)
    (hmix : LocalMixingStatement) : CorrelationTailStatement := by
  intro d hd D
  obtain ⟨p, cm, Cm, hp, hcm, hCm, hmix'⟩ := hmix d hd D
  obtain ⟨Cd, hCd, hdec⟩ := hdecay d hd D p hp
  obtain ⟨χ, hχ⟩ := exists_isUnitCutoff d
  obtain ⟨Cl, cl, hCl, hcl, hloc⟩ := hlocal d hd D χ hχ
  set M : ℝ := Real.exp (2 * D.ellipticity) * D.ellipticity with hM
  set K : ℝ := M * ((d : ℝ) * M) ^ 2 with hK
  have hM0 : 0 ≤ M :=
    mul_nonneg (Real.exp_pos _).le (zero_le_one.trans D.one_le_ellipticity)
  have hK0 : 0 ≤ K := mul_nonneg hM0 (sq_nonneg _)
  set A : ℝ := max 2 (Real.sqrt (8 * ((d : ℝ) + 3 + K) / cl)) with hA
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA0 : 0 ≤ A := zero_le_two.trans hA2
  have hAcl : (d : ℝ) + 3 + K ≤ cl * A ^ 2 / 8 := by
    have h0 : 0 ≤ 8 * ((d : ℝ) + 3 + K) / cl := div_nonneg (by positivity) hcl.le
    have h1 : 8 * ((d : ℝ) + 3 + K) / cl ≤ A ^ 2 := by
      rw [← Real.sq_sqrt h0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    rw [div_le_iff₀ hcl] at h1
    linarith
  set X : ℝ := Cd * Real.exp Cd with hX
  set E : ℝ := Cl * Real.exp Cl with hE
  have hX0 : 0 < X := mul_pos hCd (Real.exp_pos _)
  have hE0 : 0 < E := mul_pos hCl (Real.exp_pos _)
  set B : ℝ := X + 2 * E with hB
  have hB0 : 0 < B := by positivity
  set main : ℝ := Cm * B ^ 2 * Real.exp ((Cm * A) ^ 2 / (2 * cm) + 2 * cm) with hmain
  set err : ℝ := 2 * (X + B) * E with herr
  have hmain0 : 0 < main := by positivity
  have herr0 : 0 < err := by positivity
  set Cf : ℝ := max 3 (max (Cm * A) (((d : ℝ) + 1) * (main + err))) with hCf
  set c : ℝ := min (cm / 2) 1 with hc
  have hc0 : 0 < c := lt_min (by positivity) one_pos
  have hCf3 : 3 ≤ Cf := le_max_left _ _
  refine ⟨Cf, c, by linarith, hc0, ?_⟩
  intro Q hQ β a μ hobs P hP lam hlam hsmall t ht
  have := reducedLaw_probability Q
  have hlam1 : |lam| ≤ 1 := hsmall.trans (Real.exp_le_one_iff.2 (by norm_num))
  have hlam0 : lam ≠ 0 := abs_pos.1 hlam
  have hlam2 : 0 < lam ^ 2 := by
    rw [← sq_abs]
    exact pow_pos hlam 2
  have hlam21 : lam ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hlam1
  set ℓ : ℝ := Real.log (1 / |lam|) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, one_div, Real.log_inv, le_neg, Real.log_le_iff_le_exp hlam]
    exact hsmall
  set τ : ℝ := lam ^ 2 * t with hτ
  have htC : Cf * (lam ^ 2)⁻¹ ≤ t := by rwa [sq_abs, div_eq_mul_inv] at ht
  have hτ3 : 3 ≤ τ := by
    have h := mul_le_mul_of_nonneg_left htC hlam2.le
    rw [mul_left_comm, mul_inv_cancel₀ hlam2.ne', mul_one] at h
    exact hCf3.trans h
  have hinv0 : 0 ≤ (lam ^ 2)⁻¹ := (inv_pos.2 hlam2).le
  set Δ : ℝ≥0 := ⟨(lam ^ 2)⁻¹, hinv0⟩ with hΔ
  have hΔR : (Δ : ℝ) = (lam ^ 2)⁻¹ := rfl
  have h3Δ : 3 * (lam ^ 2)⁻¹ ≤ t := (mul_le_mul_of_nonneg_right hCf3 hinv0).trans htC
  have ht0 : 0 ≤ t := (mul_nonneg zero_le_three hinv0).trans h3Δ
  have h2Δ : Δ + Δ ≤ t.toNNReal := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal t ht0, hΔR]
    linarith
  set s : ℝ≥0 := t.toNNReal - (Δ + Δ) with hs
  have hts : t.toNNReal = Δ + (s + Δ) := by
    rw [add_left_comm, hs, tsub_add_cancel_of_le h2Δ]
  have hsR : (s : ℝ) = t - 2 * (lam ^ 2)⁻¹ := by
    rw [hs, NNReal.coe_sub h2Δ, NNReal.coe_add, Real.coe_toNNReal t ht0, hΔR]
    ring
  have hlams : lam ^ 2 * (s : ℝ) = τ - 2 := by
    rw [hsR, hτ, mul_sub, mul_left_comm, mul_inv_cancel₀ hlam2.ne', mul_one]
  choose Pdag hPdag using fun ζ : ℂ => exists_complexTransposeSemigroup Q (P ζ)
  have hpair : IsEvolutionPair hd Q P Pdag := ⟨hP, hPdag⟩
  have hPl : IsComplexEnvironmentSemigroup Q (firstDir hd) (lam : ℂ) (P (lam : ℂ)) := hP _
  have hζ : ‖(lam : ℂ)‖ = |lam| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hζ1 : ‖(lam : ℂ)‖ ≤ 1 := hζ.le.trans hlam1
  have hζΔ : ‖(lam : ℂ)‖ ^ 2 * (Δ : ℝ) = 1 := by
    rw [hζ, sq_abs, hΔR, mul_inv_cancel₀ hlam2.ne']
  -- the two fields at time `Δ`
  set g : Option (Fin d) → Lp ℂ 2 (reducedLaw Q) := fun κ =>
    κ.elim ((lam : ℂ) • μ) (fun i => β i + (lam : ℂ) • a (firstDir hd) i) with hg
  set ν : Option (Fin d) → EndpointIndex d := fun κ => κ.elim (.inr false) .inl with hν
  set Ustar : Lp ℂ 2 (reducedLaw Q) := Pdag (lam : ℂ) Δ (β (firstDir hd)) with hUstar
  set U : Option (Fin d) → Lp ℂ 2 (reducedLaw Q) := fun κ =>
    centeredComplexLp Q (P (lam : ℂ) Δ (g κ)) with hU
  have hmean : (∫ ω, Ustar ω ∂reducedLaw Q) = 0 := by
    have h := (EinsteinFull.correlation_half_time hd (hQ := hQ) hobs.drift a μ (lam : ℂ) hPl
      (hPdag _) (2 * Δ)).2.2
    rw [mul_div_cancel_left₀ Δ (two_ne_zero)] at h
    exact h
  have hker : ∀ κ, correlationKernel hd Q P β a μ κ t (lam : ℂ) =
      ∫ ω, Ustar ω * P (lam : ℂ) s (U κ) ω ∂reducedLaw Q := by
    intro κ
    have h := integral_mul_semigroup_eq_split hPl (hPdag _) (β (firstDir hd)) (g κ) Δ s hmean
    rw [← hts] at h
    cases κ with
    | none => exact h
    | some i => exact h
  have hunc : ∀ κ, uncenteredEndpoint hd Q (ν κ) (lam : ℂ) (P (lam : ℂ)) (Pdag (lam : ℂ))
      β a μ Δ = P (lam : ℂ) Δ (g κ) := by
    intro κ
    cases κ with
    | none =>
        change (lam : ℂ) • P (lam : ℂ) Δ μ = P (lam : ℂ) Δ ((lam : ℂ) • μ)
        rw [map_smul]
    | some i => rfl
  have hind : ∀ κ, indexedEndpoint hd Q (ν κ) (lam : ℂ) (P (lam : ℂ)) (Pdag (lam : ℂ))
      β a μ Δ = U κ := by
    intro κ
    cases κ with
    | none =>
        change (lam : ℂ) • centeredComplexLp Q (P (lam : ℂ) Δ μ) =
          centeredComplexLp Q (P (lam : ℂ) Δ ((lam : ℂ) • μ))
        rw [← centeredComplexLpCLM_apply, ← centeredComplexLpCLM_apply, map_smul, map_smul]
    | some i => rfl
  -- decay of the two fields
  set w : ℝ := |lam| ^ (1 + (d : ℝ) / 2) with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg (abs_nonneg _) _
  have hw1 : w ≤ 1 := Real.rpow_le_one (abs_nonneg _) hlam1 (by positivity)
  have hΔw : (1 + (Δ : ℝ)) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) ≤ w := by
    have hΔpos : 0 < (Δ : ℝ) := by
      rw [hΔR]
      exact inv_pos.2 hlam2
    have hexp : -(1 / 2 : ℝ) - (d : ℝ) / 4 ≤ 0 := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    refine (Real.rpow_le_rpow_of_nonpos hΔpos (by linarith) hexp).trans_eq ?_
    rw [hΔR, Real.inv_rpow hlam2.le, ← Real.rpow_neg hlam2.le, hw, ← sq_abs,
      ← Real.rpow_natCast |lam| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  have hdecU : ∀ ν₀ : EndpointIndex d,
      eLpNorm (indexedEndpoint hd Q ν₀ (lam : ℂ) (P (lam : ℂ)) (Pdag (lam : ℂ)) β a μ Δ :
        FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤ ENNReal.ofReal (X * w) := by
    intro ν₀
    have h := hdec Q hQ β a μ hobs P Pdag hpair ν₀ (lam : ℂ) (hζ1.trans one_le_two) Δ 0
    have h0 : ∀ F, gaussianSemigroup hd Q 0 F = F := fun F => by
      simp [gaussianSemigroup]
    rw [h0] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc Cd (‖(lam : ℂ)‖ ^ 2), hζΔ, mul_one, NNReal.coe_zero, Real.sqrt_zero,
      mul_zero, add_zero, mul_one, add_zero]
    exact mul_le_mul_of_nonneg_left hΔw hX0.le
  -- the local approximations
  set L : ℝ := A * Real.sqrt (ℓ + τ) with hL
  have hsqrt2 : 2 ≤ Real.sqrt (ℓ + τ) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hL1 : 1 ≤ L := by
    have := mul_le_mul hA2 hsqrt2 zero_le_two hA0
    linarith
  set ρ : ℝ := L / (2 * |lam|) with hρ
  have hρ1 : 1 ≤ ρ := by
    rw [hρ, le_div_iff₀ (by positivity), one_mul]
    have := mul_le_mul hA2 hsqrt2 zero_le_two hA0
    linarith
  have h2ρ : 2 * ρ = L / |lam| := by
    rw [hρ]
    field_simp
  set ε : ℝ := E * Real.exp (-(((d : ℝ) + 2) * ℓ) - (K + 1) * τ) with hε
  have hε0 : 0 ≤ ε := mul_nonneg hE0.le (Real.exp_pos _).le
  have hρε : Cl * Real.exp (Cl * ‖(lam : ℂ)‖ ^ 2 * (Δ : ℝ) - cl * ρ ^ 2 / (1 + (Δ : ℝ))) ≤
      ε := by
    have hquot : A ^ 2 * (ℓ + τ) / 8 ≤ ρ ^ 2 / (1 + (Δ : ℝ)) := by
      have he : ρ ^ 2 / (1 + (Δ : ℝ)) = A ^ 2 * (ℓ + τ) / (4 * (lam ^ 2 + 1)) := by
        rw [hρ, hL, div_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by linarith), hΔR]
        field_simp
        ring
      rw [he]
      exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (by linarith))
        (by positivity) (by linarith)
    have hbig : ((d : ℝ) + 2) * ℓ + (K + 1) * τ ≤ cl * ρ ^ 2 / (1 + (Δ : ℝ)) := by
      have h1 : ((d : ℝ) + 2) * ℓ + (K + 1) * τ ≤ ((d : ℝ) + 3 + K) * (ℓ + τ) := by
        have h2 : (0 : ℝ) ≤ (K + 1) * ℓ := mul_nonneg (by linarith) (by linarith)
        have h3 : (0 : ℝ) ≤ ((d : ℝ) + 2) * τ := mul_nonneg (by positivity) (by linarith)
        have he : ((d : ℝ) + 3 + K) * (ℓ + τ) =
            ((d : ℝ) + 2) * ℓ + (K + 1) * τ + ((K + 1) * ℓ + ((d : ℝ) + 2) * τ) := by ring
        linarith
      refine h1.trans ((mul_le_mul_of_nonneg_right hAcl (by linarith)).trans ?_)
      have h4 := mul_le_mul_of_nonneg_left hquot hcl.le
      rw [← mul_div_assoc cl (ρ ^ 2)] at h4
      linarith
    rw [mul_assoc Cl (‖(lam : ℂ)‖ ^ 2), hζΔ, mul_one, hε, hE, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hCl.le
  have happrox : ∀ ν₀ : EndpointIndex d,
      ∃ F : Lp ℂ 2 (reducedLaw Q), IsComplexLocalObservation Q (L / |lam|) F ∧
        (∫ ω, F ω ∂reducedLaw Q) = 0 ∧
        ∀ᵐ ω ∂reducedLaw Q, ‖centeredComplexLp Q (uncenteredEndpoint hd Q ν₀ (lam : ℂ)
          (P (lam : ℂ)) (Pdag (lam : ℂ)) β a μ Δ) ω - F ω‖ ≤ 2 * ε := by
    intro ν₀
    obtain ⟨G, _, hbound, happ⟩ := hloc Q hQ β a μ hobs P Pdag hpair ν₀ (lam : ℂ)
      (hζ1.trans (by norm_num)) Δ
    obtain ⟨value, hmeas, hae⟩ := happ ρ hρ1 0
    have hball : openBall (0 : Vec d) (2 * ρ) = {x : Vec d | euclideanNorm x < L / |lam|} := by
      unfold openBall
      simp only [sub_zero, h2ρ]
    rw [hball] at hmeas
    refine exists_centered_local_observation Q _ value _
      (Cl * Real.exp (Cl * ‖(lam : ℂ)‖ ^ 2 * (Δ : ℝ))) ε hmeas ?_ ?_
    · filter_upwards [hbound 0] with ω h
      have h2 := h.2
      rw [EinsteinRelation.translate_zero] at h2
      exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h2
    · filter_upwards [hae] with ω h
      obtain ⟨_, _, _, _, _, h5⟩ := h
      rw [EinsteinRelation.translate_zero] at h5
      exact ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h5).trans hρε
  -- the sizes of the fields and of their approximations
  have hεw : ε ≤ E * w := by
    refine mul_le_mul_of_nonneg_left ?_ hE0.le
    have h1 : Real.exp (-(((d : ℝ) + 2) * ℓ) - (K + 1) * τ) ≤ Real.exp (-(((d : ℝ) + 2) * ℓ)) :=
      Real.exp_le_exp.2 (sub_le_self _ (mul_nonneg (by linarith) (by linarith)))
    refine h1.trans ?_
    rw [hw, Real.rpow_def_of_pos hlam, hℓ, one_div, Real.log_inv]
    refine Real.exp_le_exp.2 ?_
    have hlog : Real.log |lam| ≤ 0 := Real.log_nonpos (abs_nonneg _) hlam1
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h2 := mul_le_mul_of_nonpos_right
      (show (1 + (d : ℝ) / 2) ≤ (d : ℝ) + 2 by linarith) hlog
    linarith
  have hXη : X * w + 2 * ε ≤ B * w := by
    rw [hB, add_mul]
    linarith
  have hstar : ∃ Fs : Lp ℂ 2 (reducedLaw Q), IsComplexLocalObservation Q (L / |lam|) Fs ∧
      (∫ ω, Fs ω ∂reducedLaw Q) = 0 ∧ ‖Ustar - Fs‖ ≤ 2 * ε ∧ ‖Fs‖ ≤ X * w + 2 * ε ∧
      MemLp (Fs : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ∧
      (eLpNorm (Fs : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤
        X * w + 2 * ε := by
    obtain ⟨Fs, hFloc, hF0, hFae⟩ := happrox (.inr true)
    have hcent : centeredComplexLp Q Ustar = Ustar := by
      unfold centeredComplexLp
      rw [hmean, map_zero, sub_zero]
    change ∀ᵐ ω ∂reducedLaw Q, ‖centeredComplexLp Q Ustar ω - Fs ω‖ ≤ 2 * ε at hFae
    rw [hcent] at hFae
    have h := norms_of_eLpNorm_le Q hp (mul_nonneg hX0.le hw0) (mul_nonneg zero_le_two hε0)
      Ustar Fs (hdecU (.inr true)) hFae
    exact ⟨Fs, hFloc, hF0, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  obtain ⟨Fs, hFsloc, hFs0, hFsd, hFs2, hFsmem, hFsp⟩ := hstar
  -- the bound for each component
  have hcomp : ∀ κ, ‖correlationKernel hd Q P β a μ κ t (lam : ℂ)‖ ≤
      (main + err) * (|lam| ^ (d + 2) * Real.exp (Cf * Real.sqrt ℓ - c * τ)) := by
    intro κ
    obtain ⟨F, hFloc, _, hFae⟩ := happrox (ν κ)
    rw [hunc κ] at hFae
    change ∀ᵐ ω ∂reducedLaw Q, ‖U κ ω - F ω‖ ≤ 2 * ε at hFae
    have hUp := hdecU (ν κ)
    rw [hind κ] at hUp
    obtain ⟨hU2, hUF, _, hFmem, hFp⟩ :=
      norms_of_eLpNorm_le Q hp (mul_nonneg hX0.le hw0) (mul_nonneg zero_le_two hε0)
        (U κ) F hUp hFae
    have hmixed := hmix' Q hQ lam hlam hlam1 (P (lam : ℂ)) hPl L hL1 Fs F hFsloc hFloc
      hFsmem hFmem hFs0 s
    have hop : ‖P (lam : ℂ) s‖ ≤ Real.exp (K * τ) := by
      refine (hPl.norm_le s).trans (Real.exp_le_exp.2 ?_)
      have hshift : complexForceShift d D.ellipticity (lam : ℂ) = K * lam ^ 2 := by
        unfold complexForceShift
        rw [hζ, ← sq_abs lam, hK, hM]
        ring
      rw [hshift, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hK0
      rw [hlams]
      linarith
    have hrep := norm_pairing_replace_le Q (P (lam : ℂ) s) Ustar Fs (U κ) F hop
      (mul_nonneg zero_le_two hε0) hFsd hUF
    have hpow : w * w = |lam| ^ (d + 2) := by
      rw [hw, ← Real.rpow_add hlam, ← Real.rpow_natCast |lam| (d + 2)]
      congr 1
      push_cast
      ring
    have hsqrtℓ : 0 ≤ Real.sqrt ℓ := Real.sqrt_nonneg _
    have hCfA : Cm * A ≤ Cf := (le_max_left _ _).trans (le_max_right _ _)
    have hmainbound : ‖∫ ω, Fs ω * P (lam : ℂ) s F ω ∂reducedLaw Q‖ ≤
        main * (|lam| ^ (d + 2) * Real.exp (Cf * Real.sqrt ℓ - c * τ)) := by
      have hexp : Cm * L - cm * lam ^ 2 * (s : ℝ) ≤
          ((Cm * A) ^ 2 / (2 * cm) + 2 * cm) + (Cf * Real.sqrt ℓ - c * τ) := by
        have hsub : Real.sqrt (ℓ + τ) ≤ Real.sqrt ℓ + Real.sqrt τ := by
          rw [Real.sqrt_le_left (add_nonneg hsqrtℓ (Real.sqrt_nonneg _))]
          have h1 := Real.sq_sqrt (show 0 ≤ ℓ by linarith)
          have h2 := Real.sq_sqrt (show 0 ≤ τ by linarith)
          rw [add_sq, h1, h2]
          linarith [mul_nonneg hsqrtℓ (Real.sqrt_nonneg τ)]
        have hLb : Cm * L ≤ Cm * A * Real.sqrt ℓ + Cm * A * Real.sqrt τ := by
          rw [hL, ← mul_assoc, ← mul_add]
          exact mul_le_mul_of_nonneg_left hsub (mul_nonneg hCm.le hA0)
        have hyoung : Cm * A * Real.sqrt τ ≤ cm / 2 * τ + (Cm * A) ^ 2 / (2 * cm) := by
          have h2 := Real.sq_sqrt (show 0 ≤ τ by linarith)
          have he : cm / 2 * τ + (Cm * A) ^ 2 / (2 * cm) - Cm * A * Real.sqrt τ =
              (cm * Real.sqrt τ - Cm * A) ^ 2 / (2 * cm) := by
            field_simp
            rw [← h2, Real.sqrt_sq (Real.sqrt_nonneg _)]
            ring
          have h3 : 0 ≤ (cm * Real.sqrt τ - Cm * A) ^ 2 / (2 * cm) := by positivity
          linarith
        have h4 : Cm * A * Real.sqrt ℓ ≤ Cf * Real.sqrt ℓ :=
          mul_le_mul_of_nonneg_right hCfA hsqrtℓ
        have h5 : c * τ ≤ cm / 2 * τ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
        rw [mul_assoc cm, hlams]
        linarith
      refine hmixed.trans ?_
      have h1 : (eLpNorm (Fs : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤
          B * w := hFsp.trans hXη
      have h2 : (eLpNorm (F : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤
          B * w := hFp.trans hXη
      refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hCm.le)
        h1 ENNReal.toReal_nonneg (by positivity)) h2 ENNReal.toReal_nonneg
        (mul_nonneg (by positivity) (mul_nonneg hB0.le hw0))).trans_eq ?_
      rw [Real.exp_add, hmain, ← hpow]
      ring
    have herrbound : 2 * ε * Real.exp (K * τ) * (‖U κ‖ + ‖Fs‖) ≤
        err * (|lam| ^ (d + 2) * Real.exp (Cf * Real.sqrt ℓ - c * τ)) := by
      have hsum : ‖U κ‖ + ‖Fs‖ ≤ X + B := by
        refine add_le_add (hU2.trans (mul_le_of_le_one_right hX0.le hw1))
          (hFs2.trans (hXη.trans (mul_le_of_le_one_right hB0.le hw1)))
      have hprod : ε * Real.exp (K * τ) = E * (|lam| ^ (d + 2) * Real.exp (-τ)) := by
        have hlp : Real.exp (-(((d : ℝ) + 2) * ℓ)) = |lam| ^ (d + 2) := by
          rw [hℓ, one_div, Real.log_inv,
            show -(((d : ℝ) + 2) * -Real.log |lam|) = ((d + 2 : ℕ) : ℝ) * Real.log |lam| by
              push_cast; ring,
            Real.exp_nat_mul, Real.exp_log hlam]
        rw [hε, ← hlp, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      have hτc : Real.exp (-τ) ≤ Real.exp (Cf * Real.sqrt ℓ - c * τ) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : c * τ ≤ 1 * τ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        have h2 : 0 ≤ Cf * Real.sqrt ℓ := mul_nonneg (by linarith) hsqrtℓ
        linarith
      calc 2 * ε * Real.exp (K * τ) * (‖U κ‖ + ‖Fs‖)
          = 2 * (ε * Real.exp (K * τ)) * (‖U κ‖ + ‖Fs‖) := by ring
        _ ≤ 2 * (E * (|lam| ^ (d + 2) * Real.exp (Cf * Real.sqrt ℓ - c * τ))) * (X + B) := by
            rw [hprod]
            refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hτc (pow_nonneg (abs_nonneg _) _)) hE0.le) zero_le_two)
              hsum (by positivity) (by positivity)
        _ = err * (|lam| ^ (d + 2) * Real.exp (Cf * Real.sqrt ℓ - c * τ)) := by
            rw [herr]
            ring
    rw [hker κ, add_mul]
    have htri := norm_le_norm_add_norm_sub' (∫ ω, Ustar ω * P (lam : ℂ) s (U κ) ω ∂reducedLaw Q)
      (∫ ω, Fs ω * P (lam : ℂ) s F ω ∂reducedLaw Q)
    exact htri.trans (add_le_add hmainbound (hrep.trans herrbound))
  -- the vector of all components
  set R : ℝ := |lam| ^ (d + 2) * Real.exp (Cf * Real.sqrt ℓ - c * τ) with hR
  have hR0 : 0 ≤ R := mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
  have hvec : ‖correlationVector hd Q P β a μ t (lam : ℂ)‖ ≤ ((d : ℝ) + 1) * (main + err) * R := by
    have hsum : ‖correlationVector hd Q P β a μ t (lam : ℂ)‖ ≤
        ∑ κ : Option (Fin d), ‖correlationKernel hd Q P β a μ κ t (lam : ℂ)‖ := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    refine hsum.trans ((Finset.sum_le_sum fun κ _ => hcomp κ).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hfinal : ((d : ℝ) + 1) * (main + err) ≤ Cf :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine hvec.trans ((mul_le_mul_of_nonneg_right hfinal hR0).trans_eq ?_)
  rw [hR, hτ, mul_assoc c, ← mul_assoc Cf]

end EinsteinFull.Dec19
