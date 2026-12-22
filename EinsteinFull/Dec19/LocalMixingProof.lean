import EinsteinFull.Dec19.Statements
import EinsteinFull.Frozen.LocalMixing

/-!
# Exponential mixing of local observables

The bound for real observables that are local in a radius `A / |lam|` with `A` large is already
proved. For complex observables one takes real and imaginary parts, and a radius `L / |lam|` with
`1 ≤ L` is enlarged to a radius to which the bound applies.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- The real part of a square integrable function: its coercion, locality, integrability, mean and
norm. -/
private lemma realPart_facts {d : ℕ} {Λ₀ r₀ : ℝ} {Q : EnvironmentLaw d Λ₀ r₀}
    (T : ℂ →L[ℝ] ℝ) (hT : ∀ z, |T z| ≤ ‖z‖) (F : Lp ℂ 2 (reducedLaw Q)) :
    ∃ G : Lp ℂ 2 (reducedLaw Q),
      (G : FieldPair d → ℂ) =ᵐ[reducedLaw Q] (fun ω => ((T (F ω) : ℝ) : ℂ)) ∧
      (∀ R R' : ℝ, R ≤ R' → IsComplexLocalObservation Q R F → IsRealLocalObservation Q R' G) ∧
      (∀ p : ℝ≥0∞, MemLp (F : FieldPair d → ℂ) p (reducedLaw Q) →
        MemLp (G : FieldPair d → ℂ) p (reducedLaw Q) ∧
        (eLpNorm (G : FieldPair d → ℂ) p (reducedLaw Q)).toReal ≤
          (eLpNorm (F : FieldPair d → ℂ) p (reducedLaw Q)).toReal) := by
  set S : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp T with hS
  have hco : (S.compLp F : FieldPair d → ℂ) =ᵐ[reducedLaw Q] fun ω => ((T (F ω) : ℝ) : ℂ) :=
    S.coeFn_compLp F
  refine ⟨S.compLp F, hco, ?_, ?_⟩
  · rintro R R' hR ⟨f, hf, hfF⟩
    refine ⟨fun ω => T (f ω), ?_, ?_⟩
    · refine (T.continuous.measurable.comp hf).mono (EinsteinRelation.Probability.localSigma_mono ?_) le_rfl
      intro x hx
      exact lt_of_lt_of_le (show euclideanNorm x < R from hx) hR
    · filter_upwards [hfF, hco] with ω h1 h2
      rw [h2, h1]
  · intro p hp
    have hle : ∀ᵐ ω ∂reducedLaw Q, ‖(S.compLp F : FieldPair d → ℂ) ω‖ ≤ ‖(F : FieldPair d → ℂ) ω‖ := by
      filter_upwards [hco] with ω h
      rw [h, Complex.norm_real, Real.norm_eq_abs]
      exact hT _
    have hmem : MemLp (S.compLp F : FieldPair d → ℂ) p (reducedLaw Q) :=
      hp.mono (Lp.aestronglyMeasurable _) hle
    exact ⟨hmem, ENNReal.toReal_mono hp.eLpNorm_ne_top (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hle)⟩

/-- Exponential decay of the correlations of two local observables on the time scale
`lam⁻²`. -/
theorem localMixing_proved : LocalMixingStatement := by
  intro d hd D
  obtain ⟨l, p, c, C, hl, -, hp, hc, hC, h⟩ := Frozen.local_mixing d hd D.ellipticity
    D.dependenceRange D.one_le_ellipticity D.one_le_dependenceRange
  set C' : ℝ := max (4 * C) (C * (l + 1)) with hC'
  have hC'0 : 0 < C' := lt_max_of_lt_left (by positivity)
  refine ⟨p, c, C', hp, hc, hC'0, ?_⟩
  intro Q hQ lam hlam0 hlam1 P hP L hL F G hF hG hFp hGp hmean s
  set A : ℝ := max L l with hA
  have hlA : l ≤ A := le_max_right _ _
  have hAL : A ≤ (l + 1) * L := by
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith
  have hrad : L / |lam| ≤ A / |lam| :=
    div_le_div_of_nonneg_right (le_max_left _ _) hlam0.le
  have hre : ∀ z : ℂ, |Complex.reCLM z| ≤ ‖z‖ := fun z => Complex.abs_re_le_norm z
  have him : ∀ z : ℂ, |Complex.imCLM z| ≤ ‖z‖ := fun z => Complex.abs_im_le_norm z
  obtain ⟨F₁, hF₁, hF₁loc, hF₁p⟩ := realPart_facts Complex.reCLM hre F
  obtain ⟨F₂, hF₂, hF₂loc, hF₂p⟩ := realPart_facts Complex.imCLM him F
  obtain ⟨G₂, hG₂, hG₂loc, hG₂p⟩ := realPart_facts Complex.imCLM him G
  obtain ⟨G₁', hG₁, hG₁'loc, hG₁'p⟩ := realPart_facts Complex.reCLM hre G
  have hint : Integrable (F : FieldPair d → ℂ) (reducedLaw Q) :=
    (Lp.memLp F).integrable (by norm_num)
  have hmean₁ : (∫ ω, F₁ ω ∂reducedLaw Q) = 0 := by
    rw [integral_congr_ae hF₁, integral_complex_ofReal]
    have := Complex.reCLM.integral_comp_comm hint
    rw [this, hmean, map_zero, Complex.ofReal_zero]
  have hmean₂ : (∫ ω, F₂ ω ∂reducedLaw Q) = 0 := by
    rw [integral_congr_ae hF₂, integral_complex_ofReal]
    have := Complex.imCLM.integral_comp_comm hint
    rw [this, hmean, map_zero, Complex.ofReal_zero]
  have hFsplit : (F : FieldPair d → ℂ) =ᵐ[reducedLaw Q]
      fun ω => F₁ ω + Complex.I * F₂ ω := by
    filter_upwards [hF₁, hF₂] with ω h1 h2
    rw [h1, h2, mul_comm]
    exact (Complex.re_add_im _).symm
  have hGsplit : G = G₁' + Complex.I • G₂ := by
    refine Lp.ext ?_
    filter_upwards [hG₁, hG₂, Lp.coeFn_add G₁' (Complex.I • G₂), Lp.coeFn_smul Complex.I G₂]
      with ω h1 h2 h3 h4
    rw [h3, Pi.add_apply, h4, Pi.smul_apply, h1, h2, smul_eq_mul, mul_comm]
    exact (Complex.re_add_im _).symm
  set B : ℝ := C * Real.exp (C * A - c * lam ^ 2 * (s : ℝ)) *
    (eLpNorm (F : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal *
    (eLpNorm (G : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal with hB
  have hterm : ∀ U V : Lp ℂ 2 (reducedLaw Q),
      IsRealLocalObservation Q (A / |lam|) U → IsRealLocalObservation Q (A / |lam|) V →
      MemLp (U : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) →
      MemLp (V : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) →
      (∫ ω, U ω ∂reducedLaw Q) = 0 →
      (eLpNorm (U : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤
        (eLpNorm (F : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal →
      (eLpNorm (V : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤
        (eLpNorm (G : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal →
      ‖∫ ω, U ω * P s V ω ∂reducedLaw Q‖ ≤ B := by
    intro U V hU hV hUp hVp hU0 hUn hVn
    refine (h D.derivativeBound D.derivativeBound_pos Q hQ lam hlam0 hlam1 P hP A hlA U V hU hV
      hUp hVp hU0 s).trans ?_
    rw [hB]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hUn (by positivity)) hVn ENNReal.toReal_nonneg
      (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
  have hF₁l := hF₁loc _ _ hrad hF
  have hF₂l := hF₂loc _ _ hrad hF
  have hG₁l := hG₁'loc _ _ hrad hG
  have hG₂l := hG₂loc _ _ hrad hG
  have h11 := hterm F₁ G₁' hF₁l hG₁l (hF₁p _ hFp).1 (hG₁'p _ hGp).1 hmean₁ (hF₁p _ hFp).2
    (hG₁'p _ hGp).2
  have h12 := hterm F₁ G₂ hF₁l hG₂l (hF₁p _ hFp).1 (hG₂p _ hGp).1 hmean₁ (hF₁p _ hFp).2
    (hG₂p _ hGp).2
  have h21 := hterm F₂ G₁' hF₂l hG₁l (hF₂p _ hFp).1 (hG₁'p _ hGp).1 hmean₂ (hF₂p _ hFp).2
    (hG₁'p _ hGp).2
  have h22 := hterm F₂ G₂ hF₂l hG₂l (hF₂p _ hFp).1 (hG₂p _ hGp).1 hmean₂ (hF₂p _ hFp).2
    (hG₂p _ hGp).2
  have hprod : ∀ U V : Lp ℂ 2 (reducedLaw Q),
      Integrable (fun ω => U ω * V ω) (reducedLaw Q) := fun U V =>
    (Lp.memLp U).integrable_mul (Lp.memLp V)
  have hexpand : (∫ ω, F ω * P s G ω ∂reducedLaw Q) =
      (∫ ω, F₁ ω * P s G₁' ω ∂reducedLaw Q) +
        Complex.I * (∫ ω, F₁ ω * P s G₂ ω ∂reducedLaw Q) +
        Complex.I * (∫ ω, F₂ ω * P s G₁' ω ∂reducedLaw Q) -
        (∫ ω, F₂ ω * P s G₂ ω ∂reducedLaw Q) := by
    have hPG : P s G = P s G₁' + Complex.I • P s G₂ := by
      rw [hGsplit, map_add, map_smul]
    have hae : (fun ω => F ω * P s G ω) =ᵐ[reducedLaw Q] fun ω =>
        F₁ ω * P s G₁' ω + Complex.I * (F₁ ω * P s G₂ ω) +
          Complex.I * (F₂ ω * P s G₁' ω) - F₂ ω * P s G₂ ω := by
      rw [hPG]
      filter_upwards [hFsplit, Lp.coeFn_add (P s G₁') (Complex.I • P s G₂),
        Lp.coeFn_smul Complex.I (P s G₂)] with ω h1 h2 h3
      rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul]
      linear_combination (F₂ ω * P s G₂ ω) * Complex.I_sq
    have i1 := hprod F₁ (P s G₁')
    have i2 := (hprod F₁ (P s G₂)).const_mul Complex.I
    have i3 := (hprod F₂ (P s G₁')).const_mul Complex.I
    have i4 := hprod F₂ (P s G₂)
    have i12 : Integrable (fun ω => F₁ ω * P s G₁' ω + Complex.I * (F₁ ω * P s G₂ ω))
        (reducedLaw Q) := i1.add i2
    have i123 : Integrable (fun ω => F₁ ω * P s G₁' ω + Complex.I * (F₁ ω * P s G₂ ω) +
        Complex.I * (F₂ ω * P s G₁' ω)) (reducedLaw Q) := i12.add i3
    rw [integral_congr_ae hae, integral_sub i123 i4, integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul]
  have hfour : ‖∫ ω, F ω * P s G ω ∂reducedLaw Q‖ ≤ 4 * B := by
    rw [hexpand]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
      le_rfl).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
    linarith
  refine hfour.trans ?_
  rw [hB]
  have hexp : Real.exp (C * A - c * lam ^ 2 * (s : ℝ)) ≤
      Real.exp (C' * L - c * lam ^ 2 * (s : ℝ)) := by
    refine Real.exp_le_exp.mpr (sub_le_sub_right ?_ _)
    calc C * A ≤ C * ((l + 1) * L) := mul_le_mul_of_nonneg_left hAL hC.le
      _ = (C * (l + 1)) * L := by ring
      _ ≤ C' * L := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hfac : 4 * C * Real.exp (C * A - c * lam ^ 2 * (s : ℝ)) ≤
      C' * Real.exp (C' * L - c * lam ^ 2 * (s : ℝ)) :=
    mul_le_mul (le_max_left _ _) hexp (Real.exp_pos _).le hC'0.le
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac
    (ENNReal.toReal_nonneg (a := eLpNorm (F : FieldPair d → ℂ) (ENNReal.ofReal p)
      (reducedLaw Q))))
    (ENNReal.toReal_nonneg (a := eLpNorm (G : FieldPair d → ℂ) (ENNReal.ofReal p)
      (reducedLaw Q)))
  refine le_trans (le_of_eq ?_) this
  ring

#print axioms localMixing_proved

end EinsteinFull.Dec19
