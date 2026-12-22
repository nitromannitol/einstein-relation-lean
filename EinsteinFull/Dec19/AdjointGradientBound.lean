import Mathlib.Analysis.Complex.ExponentialBounds
import EinsteinFull.Calculus.C9LocalTimeTransposeMomentAssembly
import EinsteinFull.Calculus.ComplexTransposeResolventSupport
import EinsteinFull.Work.W2.TransposeGraphGradientEnergySupport
import EinsteinFull.Work.W2.TransposeGeneratorClosedGraphSupport
import EinsteinFull.Work.W2.TransposeGeneratorCoreApproximationSupport

/-!
# Gradient of the transpose evolution at one time

For the transpose of the complex environment semigroup, at every positive time and for every
datum in `L²` of the reduced law, the horizontal gradient exists and has norm at most
`C t^(-1/2) exp (C |ζ|² t)` times the norm of the datum, with `C` depending only on the
dimension and the ellipticity.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

noncomputable section

namespace EinsteinFull

open EinsteinRelation EinsteinFull.Blueprint

/-- The squared norm in complex `L²` is the integral of the squared modulus. -/
theorem lp_two_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ ω, ‖u ω‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  apply integral_congr_ae
  filter_upwards with ω
  exact (norm_sq_eq_re_inner _).symm

/-- Under a stationary law, the integral over the law of a space-time integral of the squared
translates of a family is the total space mass times the time integral of the squared norm. -/
theorem integral_translated_sq_eq {d : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (FieldPair d)) [IsProbabilityMeasure μ] (hμ : IsStationary μ)
    (ν : Measure S) [SFinite ν] (κ : Measure (Vec d)) [IsFiniteMeasure κ]
    {u : S → Lp ℂ 2 μ} (hu : Integrable (fun s => ‖u s‖ ^ 2) ν)
    {U : S × FieldPair d → ℂ} (hU : Measurable U)
    (heU : ∀ s, (fun ω => U (s, ω)) =ᵐ[μ] u s) :
    Integrable (fun ω => ∫ s, ∫ x, ‖U (s, translate x ω)‖ ^ 2 ∂κ ∂ν) μ ∧
    (∫ ω, ∫ s, ∫ x, ‖U (s, translate x ω)‖ ^ 2 ∂κ ∂ν ∂μ) =
      κ.real univ * ∫ s, ‖u s‖ ^ 2 ∂ν := by
  have h := local_time_transpose_conditional_cylinder_fubini μ hμ ν κ hu hU heU
  refine ⟨h.1, ?_⟩
  have h₁ := h.2.2 univ
  simp only [Measure.restrict_univ] at h₁
  have h₂ (s : S) (x : Vec d) : (∫ ω, ‖(u s) (translate x ω)‖ ^ 2 ∂μ) = ‖u s‖ ^ 2 := by
    rw [← norm_complexTranslation μ hμ x (u s), lp_two_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [coeFn_complexTranslation μ hμ x (u s)] with ω hω
    rw [hω]
  rw [h₁]
  simp only [h₂, integral_const, smul_eq_mul]

/-- The generator value of the transpose evolution at a positive time, for a datum in the
generator domain, is bounded by the norm of the datum over the time. -/
theorem transpose_generator_value_bound (d : ℕ) [Fact (2 ≤ d)] (Λ₀ : ℝ) (hΛ : 1 ≤ Λ₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {r₀ : ℝ} {Q : EnvironmentLaw d Λ₀ r₀} {i : Fin d} {ζ : ℂ}
      {P T : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)},
      IsComplexEnvironmentSemigroup Q i ζ P → IsComplexTransposeSemigroup Q P T →
    ∀ {f g : Lp ℂ 2 (reducedLaw Q)}, IsComplexTransposeGeneratorPair Q i ζ f g →
    ∀ t : ℝ≥0, 0 < (t : ℝ) →
      ‖T t g‖ ≤ C * (1 + ‖ζ‖ * Real.sqrt (t : ℝ)) ^ 3 / (t : ℝ) *
        Real.exp (complexForceShift d Λ₀ ζ * (t : ℝ)) * ‖f‖ := by
  obtain ⟨C, hC, hcyl⟩ := local_time_transpose_derivative_terminal_cylinder_average d Λ₀ hΛ
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro r₀ Q i ζ P T hP hT f g hfg t ht
  obtain ⟨W, hW, heW, hbound⟩ := hcyl hP hT hfg
  let μ := reducedLaw Q
  let : IsProbabilityMeasure μ := reducedLaw_probability Q
  have hμ : IsStationary μ := reducedLaw_stationary Q
  set ρ := Real.sqrt (t : ℝ) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  let B := {x : Vec d | euclideanNorm (x - 0) ≤ ρ}
  let B' := {x : Vec d | euclideanNorm (x - 0) ≤ 4 * ρ}
  let I := Icc ((t : ℝ) / 4) (t : ℝ)
  let : IsFiniteMeasure (volume.restrict B) := ⟨by
    simpa only [Measure.restrict_apply_univ] using
      (isCompact_physical_euclidean_closedBall (0 : Vec d) ρ).measure_lt_top (μ := volume)⟩
  let : IsFiniteMeasure (volume.restrict B') := ⟨by
    simpa only [Measure.restrict_apply_univ] using
      (isCompact_physical_euclidean_closedBall (0 : Vec d) (4 * ρ)).measure_lt_top
        (μ := volume)⟩
  have hpos (a : ℝ) (ha : 0 < a) :
      0 < volume.real {x : Vec d | euclideanNorm (x - 0) ≤ a} := by
    apply ENNReal.toReal_pos _
      (isCompact_physical_euclidean_closedBall (0 : Vec d) a).measure_ne_top
    apply ne_of_gt
    have hball : {x : Vec d | euclideanNorm (x - 0) ≤ a} = PDE.euclideanClosedBall 0 a := by
      ext x
      change Real.sqrt (euclideanSq (x - 0)) ≤ a ↔ PDE.vecNormSq (x - 0) ≤ a ^ 2
      rw [Real.sqrt_le_iff]
      exact and_iff_right ha.le
    exact (PDE.volume_euclideanBall_pos (0 : Vec d) ha).trans_le
      (measure_mono (by
        rw [hball]
        exact PDE.euclideanBall_subset_euclideanClosedBall 0 a))
  have hB : 0 < volume.real B := hpos ρ hρ
  have hB' : 0 < volume.real B' := hpos (4 * ρ) (by positivity)
  have hI : volume.real I = 3 * (t : ℝ) / 4 := by
    rw [Real.volume_real_Icc, max_eq_left (by linarith)]
    ring
  have hTf : Integrable (fun s : ℝ => ‖T s.toNNReal f‖ ^ 2) (volume.restrict I) :=
    (((hT.continuous_apply hP f).comp continuous_real_toNNReal).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_Icc
  -- the left side of the cylinder estimate, averaged over the law
  have hg : Measurable (fun q : Unit × FieldPair d => (T t g) q.2) :=
    (Lp.stronglyMeasurable (T t g)).measurable.comp measurable_snd
  have hL := integral_translated_sq_eq μ hμ (Measure.dirac ()) (volume.restrict B)
    (u := fun _ => T t g) (integrable_const _) hg (fun _ => EventuallyEq.rfl)
  simp only [integral_dirac, measureReal_restrict_apply_univ] at hL
  -- the right side of the cylinder estimate, averaged over the law
  have hR := integral_translated_sq_eq μ hμ (volume.restrict I) (volume.restrict B') hTf hW heW
  simp only [measureReal_restrict_apply_univ] at hR
  let K := C * (1 + ‖ζ‖ * ρ) ^ 6 / (t : ℝ) ^ 2
  have hK : 0 ≤ K := by positivity
  have hae : ∀ᵐ ω ∂μ,
      (volume.real B)⁻¹ * (∫ x in B, ‖(T t g) (translate x ω)‖ ^ 2) ≤
        K * ((volume.real I)⁻¹ * (volume.real B')⁻¹ *
          (∫ s in I, ∫ x in B', ‖W (s, translate x ω)‖ ^ 2)) := by
    filter_upwards [hbound t ht ρ 0 le_rfl] with ω hω
    simp only [setAverage_eq, smul_eq_mul, integral_const_mul] at hω
    simpa only [K, B, B', I, mul_assoc] using hω
  have hint := integral_mono_ae (hL.1.const_mul _) ((hR.1.const_mul _).const_mul _) hae
  rw [integral_const_mul, integral_const_mul, integral_const_mul, hL.2, hR.2] at hint
  set M := Real.exp (complexForceShift d Λ₀ ζ * (t : ℝ)) * ‖f‖ with hM
  have htime : (∫ s in I, ‖T s.toNNReal f‖ ^ 2) ≤ volume.real I * M ^ 2 := by
    have hle : ∀ s ∈ I, ‖T s.toNNReal f‖ ^ 2 ≤ M ^ 2 := by
      intro s hs
      have hs0 : 0 ≤ s := le_trans (by positivity) hs.1
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine ((T s.toNNReal).le_opNorm f).trans ?_
      rw [hM]
      refine mul_le_mul_of_nonneg_right ((hT.norm_le hP _).trans (Real.exp_le_exp.mpr ?_))
        (norm_nonneg f)
      rw [Real.coe_toNNReal s hs0]
      exact mul_le_mul_of_nonneg_left hs.2 (complexForceShift_nonneg Q ζ)
    have h := setIntegral_mono_on hTf (integrableOn_const (C := M ^ 2)
      (by exact (isCompact_Icc (a := (t : ℝ) / 4) (b := (t : ℝ))).measure_ne_top))
      measurableSet_Icc hle
    rwa [setIntegral_const, smul_eq_mul] at h
  have hIpos : 0 < volume.real I := by rw [hI]; positivity
  have hsq : ‖T t g‖ ^ 2 ≤ K * M ^ 2 := by
    have h₁ : (volume.real B)⁻¹ * (volume.real B * ‖T t g‖ ^ 2) = ‖T t g‖ ^ 2 := by
      rw [inv_mul_cancel_left₀ hB.ne']
    have h₂ : (volume.real I)⁻¹ * (volume.real B')⁻¹ *
        (volume.real B' * ∫ s in I, ‖T s.toNNReal f‖ ^ 2) =
        (volume.real I)⁻¹ * ∫ s in I, ‖T s.toNNReal f‖ ^ 2 := by
      rw [mul_assoc, inv_mul_cancel_left₀ hB'.ne']
    rw [h₁, h₂] at hint
    refine hint.trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [inv_mul_le_iff₀ hIpos]
    exact htime
  have hM0 : 0 ≤ M := by positivity
  have hfinal : ‖T t g‖ ≤ Real.sqrt C * (1 + ‖ζ‖ * ρ) ^ 3 / (t : ℝ) * M := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    refine hsq.trans_eq ?_
    simp only [K]
    rw [mul_pow (_ / _) M, div_pow, mul_pow (Real.sqrt C), Real.sq_sqrt hC.le, ← pow_mul]
  simpa only [hM, mul_assoc] using hfinal

/-- The gradient estimate for data in the generator domain. -/
theorem transpose_gradient_bound_of_pair (d : ℕ) [Fact (2 ≤ d)] (Λ₀ : ℝ) (hΛ : 1 ≤ Λ₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {r₀ : ℝ} {Q : EnvironmentLaw d Λ₀ r₀} {i : Fin d} {ζ : ℂ}
      {P T : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)},
      IsComplexEnvironmentSemigroup Q i ζ P → IsComplexTransposeSemigroup Q P T →
    ∀ {f g : Lp ℂ 2 (reducedLaw Q)}, IsComplexTransposeGeneratorPair Q i ζ f g →
    ∀ t : ℝ≥0, 0 < (t : ℝ) → ∀ G : Fin d → Lp ℂ 2 (reducedLaw Q),
      HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) (T t f) G →
      ‖WithLp.toLp 2 G‖ ≤
        C / Real.sqrt (t : ℝ) * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * ‖f‖ := by
  obtain ⟨A, hA, hgen⟩ := transpose_generator_value_bound d Λ₀ hΛ
  set E := Real.exp (2 * Λ₀) * Λ₀ with hEdef
  have hE : 0 < E := mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one hΛ)
  set c := E * ((d : ℝ) * E) ^ 2 with hcdef
  have hc : 0 ≤ c := by positivity
  set C := Real.sqrt (4 * E * (3 * A + c)) + 2 + c with hCdef
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  intro r₀ Q i ζ P T hP hT f g hfg t ht G hG
  set a := ‖ζ‖ * Real.sqrt (t : ℝ) with hadef
  have ha : 0 ≤ a := by positivity
  have ha2 : a ^ 2 = ‖ζ‖ ^ 2 * (t : ℝ) := by
    rw [hadef, mul_pow, Real.sq_sqrt ht.le]
  have hshift : complexForceShift d Λ₀ ζ = c * ‖ζ‖ ^ 2 := by
    rw [complexForceShift, hcdef, hEdef]; ring
  have hshift0 : 0 ≤ complexForceShift d Λ₀ ζ := complexForceShift_nonneg Q ζ
  set M := Real.exp (complexForceShift d Λ₀ ζ * (t : ℝ)) * ‖f‖ with hM
  have hM0 : 0 ≤ M := by positivity
  have hTf : ‖T t f‖ ≤ M :=
    ((T t).le_opNorm f).trans (mul_le_mul_of_nonneg_right (hT.norm_le hP t) (norm_nonneg f))
  have hTg : ‖T t g‖ ≤ A * (1 + a) ^ 3 / (t : ℝ) * M := by
    simpa only [hM, mul_assoc] using hgen hP hT hfg t ht
  have hen := (hT.map_generator hP hfg t).gradient_energy_le hG
  rw [← hEdef] at hen
  have h1a : (1 + a) ^ 3 ≤ 3 * Real.exp (3 * a ^ 2) := by
    have h₁ : 1 + a ≤ Real.exp (a ^ 2 + 1 / 4) := by
      have h := Real.add_one_le_exp (a ^ 2 + 1 / 4)
      nlinarith only [h, sq_nonneg (a - 1 / 2)]
    have h₂ : Real.exp (3 / 4) ≤ 3 :=
      (Real.exp_le_exp.mpr (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans
        Real.exp_one_lt_three.le
    calc (1 + a) ^ 3 ≤ Real.exp (a ^ 2 + 1 / 4) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h₁ 3
      _ = Real.exp (3 / 4) * Real.exp (3 * a ^ 2) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ 3 * Real.exp (3 * a ^ 2) := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
  have h2a : a ^ 2 ≤ Real.exp (3 * a ^ 2) := by
    have h := Real.add_one_le_exp (3 * a ^ 2)
    nlinarith only [h, sq_nonneg a]
  have hsum : A * (1 + a) ^ 3 / (t : ℝ) + complexForceShift d Λ₀ ζ ≤
      (3 * A + c) * Real.exp (3 * a ^ 2) / (t : ℝ) := by
    have hs : complexForceShift d Λ₀ ζ = c * a ^ 2 / (t : ℝ) := by
      rw [hshift, ha2]; field_simp
    rw [hs, ← add_div]
    refine (div_le_div_iff_of_pos_right ht).mpr ?_
    have h₁ := mul_le_mul_of_nonneg_left h1a hA.le
    have h₂ := mul_le_mul_of_nonneg_left h2a hc
    linarith only [h₁, h₂]
  have hstep : ‖WithLp.toLp 2 G‖ ^ 2 ≤
      4 * E * (3 * A + c) / (t : ℝ) * Real.exp (3 * a ^ 2) * M ^ 2 := by
    refine hen.trans ?_
    have h₁ : ‖T t f‖ * ‖T t g‖ + complexForceShift d Λ₀ ζ * ‖T t f‖ ^ 2 ≤
        (A * (1 + a) ^ 3 / (t : ℝ) + complexForceShift d Λ₀ ζ) * M ^ 2 := by
      have h₂ := mul_le_mul hTf hTg (norm_nonneg _) hM0
      have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hTf 2) hshift0
      nlinarith only [h₂, h₃]
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hsum (sq_nonneg M))
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4 * E)).trans_eq ?_
    ring
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  refine hstep.trans ?_
  have hR : (C / Real.sqrt (t : ℝ) * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * ‖f‖) ^ 2 =
      C ^ 2 / (t : ℝ) * Real.exp (2 * C * a ^ 2) * ‖f‖ ^ 2 := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt ht.le, ← Real.exp_nat_mul, ha2]
    push_cast
    ring_nf
  have hL : 4 * E * (3 * A + c) / (t : ℝ) * Real.exp (3 * a ^ 2) * M ^ 2 =
      4 * E * (3 * A + c) / (t : ℝ) * Real.exp ((3 + 2 * c) * a ^ 2) * ‖f‖ ^ 2 := by
    have he : M ^ 2 = Real.exp (2 * c * a ^ 2) * ‖f‖ ^ 2 := by
      rw [hM, mul_pow, ← Real.exp_nat_mul, hshift, ha2]
      push_cast
      ring_nf
    rw [he, show (3 + 2 * c) * a ^ 2 = 3 * a ^ 2 + 2 * c * a ^ 2 by ring, Real.exp_add]
    ring
  rw [hL, hR]
  have hCsq : 4 * E * (3 * A + c) ≤ C ^ 2 := by
    have h₁ : Real.sqrt (4 * E * (3 * A + c)) ≤ C := by rw [hCdef]; linarith
    have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2
    rwa [Real.sq_sqrt (by positivity)] at h₂
  have hCexp : 3 + 2 * c ≤ 2 * C := by
    have h := Real.sqrt_nonneg (4 * E * (3 * A + c))
    rw [hCdef]; linarith
  gcongr

/-- **Gradient of the transpose evolution at one time.** For every positive time and every datum
in `L²` of the reduced law, the transpose evolution has a horizontal gradient, of norm at most
`C t^(-1/2) exp (C |ζ|² t)` times the norm of the datum. -/
theorem transpose_gradient_bound (d : ℕ) [Fact (2 ≤ d)] (Λ₀ : ℝ) (hΛ : 1 ≤ Λ₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {r₀ : ℝ} {Q : EnvironmentLaw d Λ₀ r₀} {i : Fin d} {ζ : ℂ}
      {P T : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)},
      IsComplexEnvironmentSemigroup Q i ζ P → IsComplexTransposeSemigroup Q P T →
    ∀ t : ℝ≥0, 0 < (t : ℝ) → ∀ f : Lp ℂ 2 (reducedLaw Q),
    ∃ G : Fin d → Lp ℂ 2 (reducedLaw Q),
      HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) (T t f) G ∧
      ‖WithLp.toLp 2 G‖ ≤
        C / Real.sqrt (t : ℝ) * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * ‖f‖ := by
  obtain ⟨C, hC, hpair⟩ := transpose_gradient_bound_of_pair d Λ₀ hΛ
  refine ⟨C, hC, ?_⟩
  intro r₀ Q i ζ P T hP hT t ht f
  let : IsProbabilityMeasure (reducedLaw Q) := reducedLaw_probability Q
  set B := C / Real.sqrt (t : ℝ) * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) with hBdef
  have hB : 0 < B := mul_pos (div_pos hC (Real.sqrt_pos.mpr ht)) (Real.exp_pos _)
  obtain ⟨u, hu, hlim⟩ :=
    mem_closure_iff_seq_limit.mp (dense_complexTransposeGenerator_domain Q i ζ f)
  choose v hv using hu
  have hgrad (n : ℕ) : ∃ G : Fin d → Lp ℂ 2 (reducedLaw Q),
      HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) (T t (u n)) G := by
    obtain ⟨G, hG, _⟩ := hT.map_generator hP (hv n) t
    exact ⟨G, hG⟩
  choose G hG using hgrad
  have hdiff (m n : ℕ) :
      ‖WithLp.toLp 2 (G m) - WithLp.toLp 2 (G n)‖ ≤ B * ‖u m - u n‖ := by
    have h := (hG m).sub (hG n)
    rw [← map_sub] at h
    exact hpair hP hT ((hv m).sub (hv n)) t ht _ h
  have hcauchy : CauchySeq (fun n => WithLp.toLp 2 (G n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / B) (div_pos hε hB)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_eq_norm, lt_div_iff₀' hB] at h
    rw [dist_eq_norm]
    exact (hdiff m n).trans_lt h
  obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hG' : Tendsto G atTop (𝓝 (WithLp.ofLp H)) :=
    ((PiLp.continuous_ofLp 2 (fun _ : Fin d => Lp ℂ 2 (reducedLaw Q))).tendsto H).comp hH
  have hmem : HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q)
      (T t f) (WithLp.ofLp H) :=
    complexHorizontalGradient_of_tendsto (p := fun n => (T t (u n), G n))
      (q := (T t f, WithLp.ofLp H)) (Eventually.of_forall hG)
      ((((T t).continuous.tendsto f).comp hlim).prodMk_nhds hG')
  refine ⟨WithLp.ofLp H, hmem, ?_⟩
  have hbound (n : ℕ) : ‖WithLp.toLp 2 (G n)‖ ≤ B * ‖u n‖ :=
    hpair hP hT (hv n) t ht _ (hG n)
  exact le_of_tendsto_of_tendsto' hH.norm (hlim.norm.const_mul B) hbound

end EinsteinFull
