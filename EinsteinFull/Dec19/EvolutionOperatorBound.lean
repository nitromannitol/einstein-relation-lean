import EinsteinFull.Dec19.EvolutionGaussianUnsmoothing
import EinsteinFull.Dec19.EvolutionHolderAllData
import EinsteinFull.Dec19.MarcinkiewiczInterpolation
import EinsteinFull.Calculus.C7UnitInitializationSupport
import EinsteinFull.Closures.RootClosuresS3

/-!
# The operator bound for the removal of the Gaussian average

The difference between the evolution at time `t` and its Gaussian average at variance `b t` has
operator norm at most `C b^{1/p} exp(C |ζ|² t)` on `L^p`, for every `p ≥ 2` and every datum.
It follows by interpolation between the `L²` bound, of order `b^{1/2}`, and an `L^{p₁}` bound of
order `b^{1/p₁}` with `p₁` large, obtained from the Hölder continuity of the evolution.
-/

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull.Blueprint

/-- Interpolation for a bounded operator on `L²` whose two endpoint constants are of order
`b^{1/2}` and `b^{1/p₁}`: on `L^q` the constant is of order `b^{1/q}`. -/
theorem exists_interpolation_power_constant (p₁ q A : ℝ) (hq : 2 < q) (hqp₁ : q < p₁)
    (hA : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ (d : ℕ) (Λ₀ r₀ : ℝ) (Q : EnvironmentLaw d Λ₀ r₀)
      (S : Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)) (b : ℝ), 0 < b →
      (∀ g, ‖S g‖ ≤ A * Real.sqrt b * ‖g‖) →
      (∀ g : Lp ℂ 2 (reducedLaw Q), MemLp g (ENNReal.ofReal p₁) (reducedLaw Q) →
        eLpNorm (S g : FieldPair d → ℂ) (ENNReal.ofReal p₁) (reducedLaw Q) ≤
          ENNReal.ofReal (A * b ^ p₁⁻¹) *
            eLpNorm (g : FieldPair d → ℂ) (ENNReal.ofReal p₁) (reducedLaw Q)) →
      ∀ f : Lp ℂ 2 (reducedLaw Q), MemLp f (ENNReal.ofReal q) (reducedLaw Q) →
        eLpNorm (S f : FieldPair d → ℂ) (ENNReal.ofReal q) (reducedLaw Q) ≤
          ENNReal.ofReal (M * b ^ q⁻¹) *
            eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal q) (reducedLaw Q) := by
  have hq0 : 0 < q := zero_lt_two.trans hq
  have hp0 : 0 < p₁ := hq0.trans hqp₁
  have hq2 : 0 < q - 2 := sub_pos.2 hq
  have hpq : 0 < p₁ - q := sub_pos.2 hqp₁
  set K : ℝ := q * ((2 : ℝ) ^ (2 : ℝ) * A ^ (2 : ℝ) * (q - 2)⁻¹ +
    (2 : ℝ) ^ p₁ * A ^ p₁ * (p₁ - q)⁻¹) with hK
  have hK0 : 0 < K := by
    have h1 : 0 < (q - 2)⁻¹ := inv_pos.2 hq2
    have h2 : 0 < (p₁ - q)⁻¹ := inv_pos.2 hpq
    positivity
  refine ⟨K ^ q⁻¹, Real.rpow_pos_of_pos hK0 _, ?_⟩
  intro d Λ₀ r₀ Q S b hb h2 h1 f hf
  have := reducedLaw_probability Q
  classical
  set T : (FieldPair d → ℂ) → FieldPair d → ℝ≥0∞ := fun g ω =>
    if h : MemLp g 2 (reducedLaw Q) then ‖(S (h.toLp g) : FieldPair d → ℂ) ω‖ₑ else 0 with hT
  have hTeq : ∀ (g : FieldPair d → ℂ) (h : MemLp g 2 (reducedLaw Q)),
      T g = fun ω => ‖(S (h.toLp g) : FieldPair d → ℂ) ω‖ₑ := by
    intro g h
    funext ω
    simp only [hT, dite_eq_left h]
  have hTnorm : ∀ (g : FieldPair d → ℂ) (h : MemLp g 2 (reducedLaw Q)) (r : ℝ≥0∞),
      eLpNorm (T g) r (reducedLaw Q) = eLpNorm (S (h.toLp g) : FieldPair d → ℂ) r (reducedLaw Q) := by
    intro g h r
    rw [hTeq g h, eLpNorm_enorm _ (Lp.aestronglyMeasurable _)]
  have h22 : ENNReal.ofReal 2 = 2 := by norm_num
  have h2p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p₁ := by
    rw [← h22]
    exact ENNReal.ofReal_le_ofReal (hq.trans hqp₁).le
  have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← h22]
    exact ENNReal.ofReal_le_ofReal hq.le
  have hf2 : MemLp (f : FieldPair d → ℂ) 2 (reducedLaw Q) := hf.mono_exponent h2q
  have hadd : ∀ g₀ g₁ : FieldPair d → ℂ, MemLp g₀ (ENNReal.ofReal 2) (reducedLaw Q) →
      MemLp g₁ (ENNReal.ofReal p₁) (reducedLaw Q) → T (g₀ + g₁) ≤ᵐ[(reducedLaw Q)] T g₀ + T g₁ := by
    intro g₀ g₁ hg₀ hg₁
    rw [h22] at hg₀
    have hg₁' : MemLp g₁ 2 (reducedLaw Q) := hg₁.mono_exponent h2p
    rw [hTeq _ (hg₀.add hg₁'), hTeq _ hg₀, hTeq _ hg₁', MemLp.toLp_add hg₀ hg₁', map_add]
    filter_upwards [Lp.coeFn_add (S (hg₀.toLp g₀)) (S (hg₁'.toLp g₁))] with ω h
    rw [h]
    exact enorm_add_le _ _
  have hT0 : ∀ g : FieldPair d → ℂ, MemLp g (ENNReal.ofReal 2) (reducedLaw Q) →
      eLpNorm (T g) (ENNReal.ofReal 2) (reducedLaw Q) ≤
        ENNReal.ofReal (A * Real.sqrt b) * eLpNorm g (ENNReal.ofReal 2) (reducedLaw Q) := by
    intro g hg
    rw [h22] at hg ⊢
    have hn : ∀ F : Lp ℂ 2 (reducedLaw Q), eLpNorm (F : FieldPair d → ℂ) 2 (reducedLaw Q) = ENNReal.ofReal ‖F‖ := by
      intro F
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp F).eLpNorm_ne_top]
    rw [hTnorm g hg, hn, ← eLpNorm_congr_ae hg.coeFn_toLp, hn,
      ← ENNReal.ofReal_mul (mul_nonneg hA.le (Real.sqrt_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (h2 _)
  have hT1 : ∀ g : FieldPair d → ℂ, MemLp g (ENNReal.ofReal p₁) (reducedLaw Q) →
      eLpNorm (T g) (ENNReal.ofReal p₁) (reducedLaw Q) ≤
        ENNReal.ofReal (A * b ^ p₁⁻¹) * eLpNorm g (ENNReal.ofReal p₁) (reducedLaw Q) := by
    intro g hg
    have hg2 : MemLp g 2 (reducedLaw Q) := hg.mono_exponent h2p
    have hae := hg2.coeFn_toLp
    rw [hTnorm g hg2, ← eLpNorm_congr_ae hae]
    refine h1 _ ?_
    change eLpNorm (hg2.toLp g : FieldPair d → ℂ) (ENNReal.ofReal p₁) (reducedLaw Q) < ∞
    rw [eLpNorm_congr_ae hae]
    exact hg
  have hmain := Interpolation.marcinkiewicz_interpolation_strong (μ := reducedLaw Q) (T := T) (p₀ := 2) (p₁ := p₁)
    (q := q) zero_lt_two hq hqp₁ hadd hT0 hT1 (f := (f : FieldPair d → ℂ)) hf
    (by
      rw [hTeq _ hf2]
      exact (Lp.aestronglyMeasurable _).enorm)
  rw [hTnorm _ hf2, Lp.toLp_coeFn] at hmain
  refine hmain.trans_eq (congrArg (· * _) ?_)
  have hsb : 0 ≤ A * Real.sqrt b := mul_nonneg hA.le (Real.sqrt_nonneg _)
  have hbp : 0 ≤ A * b ^ p₁⁻¹ := mul_nonneg hA.le (Real.rpow_nonneg hb.le _)
  have e0 : (A * Real.sqrt b) ^ (2 : ℝ) = A ^ (2 : ℝ) * b := by
    rw [Real.mul_rpow hA.le (Real.sqrt_nonneg _), Real.rpow_two (Real.sqrt b),
      Real.sq_sqrt hb.le]
  have e1 : (A * b ^ p₁⁻¹) ^ p₁ = A ^ p₁ * b := by
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg hb.le _), ← Real.rpow_mul hb.le,
      inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have hconst : Interpolation.marcinkiewiczConstant 2 p₁ q (ENNReal.ofReal (A * Real.sqrt b))
      (ENNReal.ofReal (A * b ^ p₁⁻¹)) = ENNReal.ofReal (K * b) := by
    have n1 : (0 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_nonneg zero_le_two _
    have n2 : (0 : ℝ) ≤ (2 : ℝ) ^ p₁ := Real.rpow_nonneg zero_le_two _
    have n3 : 0 ≤ A ^ (2 : ℝ) * b := mul_nonneg (Real.rpow_nonneg hA.le _) hb.le
    have n4 : 0 ≤ A ^ p₁ * b := mul_nonneg (Real.rpow_nonneg hA.le _) hb.le
    have n5 : 0 ≤ (q - 2)⁻¹ := (inv_pos.2 hq2).le
    have n6 : 0 ≤ (p₁ - q)⁻¹ := (inv_pos.2 hpq).le
    unfold Interpolation.marcinkiewiczConstant
    rw [ENNReal.ofReal_rpow_of_nonneg hsb zero_le_two,
      ENNReal.ofReal_rpow_of_nonneg hbp hp0.le, e0, e1, ← ENNReal.ofReal_mul n1,
      ← ENNReal.ofReal_mul (mul_nonneg n1 n3), ← ENNReal.ofReal_mul n2,
      ← ENNReal.ofReal_mul (mul_nonneg n2 n4),
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg n1 n3) n5) (mul_nonneg (mul_nonneg n2 n4) n6),
      ← ENNReal.ofReal_mul hq0.le]
    congr 1
    rw [hK]
    ring
  rw [hconst, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK0.le hb.le) (inv_nonneg.2 hq0.le),
    Real.mul_rpow hK0.le hb.le]

/-- The same with a common factor in the two endpoint bounds. -/
theorem exists_interpolation_power_constant_mul (p₁ q A : ℝ) (hq : 2 < q) (hqp₁ : q < p₁)
    (hA : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ (d : ℕ) (Λ₀ r₀ : ℝ) (Q : EnvironmentLaw d Λ₀ r₀)
      (S : Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)) (b E : ℝ), 0 < b → 0 < E →
      (∀ g, ‖S g‖ ≤ E * A * Real.sqrt b * ‖g‖) →
      (∀ g : Lp ℂ 2 (reducedLaw Q), MemLp g (ENNReal.ofReal p₁) (reducedLaw Q) →
        eLpNorm (S g : FieldPair d → ℂ) (ENNReal.ofReal p₁) (reducedLaw Q) ≤
          ENNReal.ofReal (E * A * b ^ p₁⁻¹) *
            eLpNorm (g : FieldPair d → ℂ) (ENNReal.ofReal p₁) (reducedLaw Q)) →
      ∀ f : Lp ℂ 2 (reducedLaw Q), MemLp f (ENNReal.ofReal q) (reducedLaw Q) →
        eLpNorm (S f : FieldPair d → ℂ) (ENNReal.ofReal q) (reducedLaw Q) ≤
          ENNReal.ofReal (E * M * b ^ q⁻¹) *
            eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal q) (reducedLaw Q) := by
  obtain ⟨M, hM, h⟩ := exists_interpolation_power_constant p₁ q A hq hqp₁ hA
  refine ⟨M, hM, ?_⟩
  intro d Λ₀ r₀ Q S b E hb hE h2 h1 f hf
  set S' : Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q) := ((E⁻¹ : ℝ) : ℂ) • S with hS'
  have hnorm : ‖((E⁻¹ : ℝ) : ℂ)‖ = E⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hE)]
  have henorm : ‖((E⁻¹ : ℝ) : ℂ)‖ₑ = ENNReal.ofReal E⁻¹ := by
    rw [← ofReal_norm, hnorm]
  have hscale : ∀ (g : Lp ℂ 2 (reducedLaw Q)) (r : ℝ≥0∞),
      eLpNorm (S' g : FieldPair d → ℂ) r (reducedLaw Q) =
        ENNReal.ofReal E⁻¹ * eLpNorm (S g : FieldPair d → ℂ) r (reducedLaw Q) := by
    intro g r
    rw [← henorm, ← eLpNorm_const_smul]
    refine eLpNorm_congr_ae ?_
    change ((((E⁻¹ : ℝ) : ℂ) • S g : Lp ℂ 2 (reducedLaw Q)) : FieldPair d → ℂ) =ᵐ[reducedLaw Q] _
    exact Lp.coeFn_smul _ _
  have hcancel : ∀ X : ℝ, ENNReal.ofReal E⁻¹ * ENNReal.ofReal (E * X) = ENNReal.ofReal X := by
    intro X
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hE.le), inv_mul_cancel_left₀ hE.ne']
  have h2' : ∀ g, ‖S' g‖ ≤ A * Real.sqrt b * ‖g‖ := by
    intro g
    change ‖((E⁻¹ : ℝ) : ℂ) • S g‖ ≤ _
    rw [norm_smul, hnorm]
    refine (mul_le_mul_of_nonneg_left (h2 g) (inv_nonneg.2 hE.le)).trans_eq ?_
    field_simp
  have h1' : ∀ g : Lp ℂ 2 (reducedLaw Q), MemLp g (ENNReal.ofReal p₁) (reducedLaw Q) →
      eLpNorm (S' g : FieldPair d → ℂ) (ENNReal.ofReal p₁) (reducedLaw Q) ≤
        ENNReal.ofReal (A * b ^ p₁⁻¹) *
          eLpNorm (g : FieldPair d → ℂ) (ENNReal.ofReal p₁) (reducedLaw Q) := by
    intro g hg
    rw [hscale, ← hcancel (A * b ^ p₁⁻¹), mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← mul_assoc E]
    exact h1 g hg
  have h3 := h d Λ₀ r₀ Q S' b hb h2' h1' f hf
  rw [hscale] at h3
  have h4 := mul_le_mul_right h3 (ENNReal.ofReal E)
  have hone : ENNReal.ofReal E * ENNReal.ofReal E⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hE.le, mul_inv_cancel₀ hE.ne', ENNReal.ofReal_one]
  rwa [← mul_assoc, hone, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul hE.le, ← mul_assoc E] at h4

private theorem gaussianAverage_congr_variance {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) {s s' : ℝ} (h : s = s') (hs : 0 < s) (hs' : 0 < s')
    (F : Lp ℂ 2 (reducedLaw Q)) : gaussianAverage hd Q s hs F = gaussianAverage hd Q s' hs' F := by
  subst h
  rfl

/-- The difference between the evolution at time `t` and its Gaussian average at variance `b t`
is bounded on `L^p` by `C b^{1/p} exp(C |ζ|² t)`, for the evolution and its transpose. -/
theorem evolution_sub_gaussianAverage_operator_bound (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d)
    (p : ℝ) (hp : 2 ≤ p) : ∃ C : ℝ, 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange), HasSmoothBounds D Q →
    ∀ (ζ : ℂ) (P T : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)),
      IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ P → IsComplexTransposeSemigroup Q P T →
    ∀ f : Lp ℂ 2 (reducedLaw Q), MemLp f (ENNReal.ofReal p) (reducedLaw Q) →
    ∀ t : ℝ≥0, 0 < (t : ℝ) → ∀ (b : ℝ) (_ : 0 < b) (hbt : 0 < b * (t : ℝ)),
      eLpNorm ((P t f - gaussianAverage hd Q (b * (t : ℝ)) hbt (P t f) :
          Lp ℂ 2 (reducedLaw Q)) : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal (C * b ^ p⁻¹ * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ))) *
          eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ∧
      eLpNorm ((T t f - gaussianAverage hd Q (b * (t : ℝ)) hbt (T t f) :
          Lp ℂ 2 (reducedLaw Q)) : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal (C * b ^ p⁻¹ * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ))) *
          eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  obtain ⟨α, hα, _, hholder⟩ := evolution_sub_gaussianAverage_lp_bound d hd D
  -- a large exponent at which the Hölder bound has the power `b^{1/p₁}`
  set α' : ℝ := min α p⁻¹ with hα'
  have hα'0 : 0 < α' := lt_min hα (inv_pos.2 hp0)
  set p₁ : ℝ := 2 / α' with hp₁
  have hp₁p : 2 * p ≤ p₁ := by
    rw [hp₁, le_div_iff₀ hα'0]
    have h := mul_le_mul_of_nonneg_left (min_le_right α p⁻¹ : α' ≤ p⁻¹)
      (show 0 ≤ 2 * p by linarith)
    rwa [mul_assoc 2 p p⁻¹, mul_inv_cancel₀ hp0.ne', mul_one] at h
  have hpp₁ : p < p₁ := by linarith
  have hp₁inv : p₁⁻¹ = α' / 2 := by rw [hp₁, inv_div]
  obtain ⟨C₁, hC₁, hholder⟩ := hholder p₁ (by linarith)
  obtain ⟨C₂, hC₂, hL2⟩ := evolution_sub_gaussianAverage_bound d hd D
  obtain ⟨Cg, hCg, hgrowth⟩ :=
    cls3_cl_node_e_u3A_lp_u2D_growth d D.ellipticity D.dependenceRange p hd hp
  set A : ℝ := max C₁ C₂ with hA
  have hA0 : 0 < A := lt_max_of_lt_left hC₁
  set C₀ : ℝ := C₁ + 2 * C₂ + Cg with hC₀
  -- the constant of the interpolated range
  have hinterp : ∃ M : ℝ, 0 < M ∧ ∀ (d : ℕ) (Λ₀ r₀ : ℝ) (Q : EnvironmentLaw d Λ₀ r₀)
      (S : Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)) (b E : ℝ), 0 < b → 0 < E →
      (∀ g, ‖S g‖ ≤ E * A * Real.sqrt b * ‖g‖) →
      (∀ g : Lp ℂ 2 (reducedLaw Q), MemLp g (ENNReal.ofReal p₁) (reducedLaw Q) →
        eLpNorm (S g : FieldPair d → ℂ) (ENNReal.ofReal p₁) (reducedLaw Q) ≤
          ENNReal.ofReal (E * A * b ^ p₁⁻¹) *
            eLpNorm (g : FieldPair d → ℂ) (ENNReal.ofReal p₁) (reducedLaw Q)) →
      ∀ f : Lp ℂ 2 (reducedLaw Q), MemLp f (ENNReal.ofReal p) (reducedLaw Q) →
        eLpNorm (S f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
          ENNReal.ofReal (E * M * b ^ p⁻¹) *
            eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) := by
    rcases hp.eq_or_lt with h | h
    · refine ⟨A, hA0, ?_⟩
      intro d Λ₀ r₀ Q S b E hb hE h2 _ f _
      have h22 : ENNReal.ofReal p = 2 := by rw [← h]; norm_num
      have hn : ∀ F : Lp ℂ 2 (reducedLaw Q),
          eLpNorm (F : FieldPair d → ℂ) 2 (reducedLaw Q) = ENNReal.ofReal ‖F‖ := by
        intro F
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp F).eLpNorm_ne_top]
      have hbp : b ^ p⁻¹ = Real.sqrt b := by
        rw [Real.sqrt_eq_rpow, ← h, one_div]
      have h0 : 0 ≤ E * A * Real.sqrt b :=
        mul_nonneg (mul_nonneg hE.le hA0.le) (Real.sqrt_nonneg _)
      rw [h22, hn, hn, hbp, ← ENNReal.ofReal_mul h0]
      exact ENNReal.ofReal_le_ofReal (h2 f)
    · exact exists_interpolation_power_constant_mul p₁ p A h hpp₁ hA0
  obtain ⟨M, hM, hinterp⟩ := hinterp
  set C : ℝ := M + 2 + C₀ with hC
  have hC₀0 : 0 < C₀ := by positivity
  refine ⟨C, by positivity, ?_⟩
  intro Q hQ ζ P T hP hT f hf t ht b hb hbt
  have := reducedLaw_probability Q
  set z : ℝ := ‖ζ‖ with hz
  set E : ℝ := Real.exp (C₀ * z ^ 2 * (t : ℝ)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hexp : ∀ c : ℝ, c ≤ C₀ → Real.exp (c * z ^ 2 * (t : ℝ)) ≤ E := fun c hc =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) t.coe_nonneg)
  have hEC : E ≤ Real.exp (C * z ^ 2 * (t : ℝ)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) t.coe_nonneg)
  set G : Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q) :=
    homogeneousAverageCLM Q ⟨0, by omega⟩ (b * (t : ℝ)) hbt 0 with hG
  have hGeq : ∀ F, G F = gaussianAverage hd Q (b * (t : ℝ)) hbt F := fun F => by
    have h : G F = homogeneousAverage Q ⟨0, by omega⟩ (b * (t : ℝ)) hbt 0 F := rfl
    rw [h]
    simp only [homogeneousAverage, gaussianAverage]
  -- the common argument for the evolution and its transpose
  have key : ∀ R : Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      (∀ g : Lp ℂ 2 (reducedLaw Q),
        ‖R g - gaussianAverage hd Q (b * (t : ℝ)) hbt (R g)‖ ≤
          E * A * Real.sqrt b * ‖g‖) →
      (b ≤ 1 → ∀ g : Lp ℂ 2 (reducedLaw Q), MemLp g (ENNReal.ofReal p₁) (reducedLaw Q) →
        eLpNorm ((R g - gaussianAverage hd Q (b * (t : ℝ)) hbt (R g) :
            Lp ℂ 2 (reducedLaw Q)) : FieldPair d → ℂ) (ENNReal.ofReal p₁) (reducedLaw Q) ≤
          ENNReal.ofReal (E * A * b ^ p₁⁻¹) *
            eLpNorm (g : FieldPair d → ℂ) (ENNReal.ofReal p₁) (reducedLaw Q)) →
      MemLp (R f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) →
      eLpNorm (R f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal E * eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) →
      eLpNorm ((R f - gaussianAverage hd Q (b * (t : ℝ)) hbt (R f) :
          Lp ℂ 2 (reducedLaw Q)) : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal (C * b ^ p⁻¹ * Real.exp (C * z ^ 2 * (t : ℝ))) *
          eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) := by
    intro R h2 h1 hRmem hRnorm
    have hbp : 0 ≤ b ^ p⁻¹ := Real.rpow_nonneg hb.le _
    have hfin : ∀ c : ℝ, c ≤ C → ENNReal.ofReal (E * c * b ^ p⁻¹) ≤
        ENNReal.ofReal (C * b ^ p⁻¹ * Real.exp (C * z ^ 2 * (t : ℝ))) := by
      intro c hc
      refine ENNReal.ofReal_le_ofReal ?_
      have h := mul_le_mul (mul_le_mul_of_nonneg_right hc hbp) hEC hE0.le
        (mul_nonneg (by positivity) hbp)
      exact le_trans (le_of_eq (by ring)) h
    rcases le_or_gt b 1 with hb1 | hb1
    · set S : Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q) := R - G.comp R with hS
      have hSg : ∀ g, S g = R g - gaussianAverage hd Q (b * (t : ℝ)) hbt (R g) := fun g => by
        rw [← hGeq]
        rfl
      have h := hinterp d D.ellipticity D.dependenceRange Q S b E hb hE0
        (fun g => by rw [hSg]; exact h2 g)
        (fun g hg => by rw [hSg]; exact h1 hb1 g hg) f hf
      rw [hSg] at h
      exact h.trans (mul_le_mul_left (hfin M (by linarith)) _)
    · have hbp1 : 1 ≤ b ^ p⁻¹ := Real.one_le_rpow hb1.le (inv_nonneg.2 hp0.le)
      have hae : ((R f - gaussianAverage hd Q (b * (t : ℝ)) hbt (R f) :
          Lp ℂ 2 (reducedLaw Q)) : FieldPair d → ℂ) =ᵐ[reducedLaw Q]
          ((R f : FieldPair d → ℂ) -
            (gaussianAverage hd Q (b * (t : ℝ)) hbt (R f) : FieldPair d → ℂ)) :=
        Lp.coeFn_sub _ _
      have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      rw [eLpNorm_congr_ae hae]
      have h3 := UnitInitialization.gaussian_average_eLpNorm_le hd Q p hp (R f) hRmem (b * (t : ℝ)) hbt
      refine (eLpNorm_sub_le h1p).trans ((add_le_add hRnorm (h3.trans hRnorm)).trans ?_)
      rw [← add_mul, ← ENNReal.ofReal_add hE0.le hE0.le]
      refine mul_le_mul_left (le_trans (ENNReal.ofReal_le_ofReal ?_) (hfin 2 (by linarith))) _
      have h4 := mul_le_mul_of_nonneg_left hbp1 (show 0 ≤ E * 2 by positivity)
      linarith
  -- the two `L²` bounds at time `t`
  have hL2t : ∀ g : Lp ℂ 2 (reducedLaw Q),
      ‖P t g - gaussianAverage hd Q (b * (t : ℝ)) hbt (P t g)‖ ≤
          E * A * Real.sqrt b * ‖g‖ ∧
      ‖T t g - gaussianAverage hd Q (b * (t : ℝ)) hbt (T t g)‖ ≤
          E * A * Real.sqrt b * ‖g‖ := by
    intro g
    set t' : ℝ≥0 := 8 * t / 7 with ht'
    have ht'R : (t' : ℝ) = 8 * (t : ℝ) / 7 := by rw [ht']; push_cast; ring
    have h7 : 7 * t' / 8 = t := by
      apply NNReal.coe_injective
      push_cast [ht'R]
      ring
    have hb' : 0 < 7 * b / 8 := by positivity
    have hbt' : 7 * b / 8 * (t' : ℝ) = b * (t : ℝ) := by rw [ht'R]; ring
    have h := hL2 Q ⟨0, by omega⟩ ζ P T hP hT t' (by rw [ht'R]; positivity) (7 * b / 8) hb'
      (hbt'.symm ▸ hbt) g
    rw [h7, gaussianAverage_congr_variance hd Q hbt' _ hbt,
      gaussianAverage_congr_variance hd Q hbt' _ hbt] at h
    have hsq : Real.sqrt (7 * b / 8) ≤ Real.sqrt b := Real.sqrt_le_sqrt (by linarith)
    have hex : Real.exp (C₂ * ‖ζ‖ ^ 2 * (t' : ℝ)) ≤ E := by
      refine Real.exp_le_exp.2 ?_
      rw [ht'R, ← hz]
      have h0 : 0 ≤ z ^ 2 * (t : ℝ) := mul_nonneg (sq_nonneg _) t.coe_nonneg
      have h5 : C₂ * (8 / 7) ≤ C₀ := by rw [hC₀]; linarith
      have h6 := mul_le_mul_of_nonneg_right h5 h0
      linarith
    have hbound : C₂ * Real.sqrt (7 * b / 8) * Real.exp (C₂ * ‖ζ‖ ^ 2 * (t' : ℝ)) * ‖g‖ ≤
        E * A * Real.sqrt b * ‖g‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h8 := mul_le_mul (mul_le_mul (le_max_right C₁ C₂ : C₂ ≤ A) hsq
        (Real.sqrt_nonneg _) hA0.le) hex (Real.exp_pos _).le
        (mul_nonneg hA0.le (Real.sqrt_nonneg _))
      exact h8.trans_eq (by ring)
    exact ⟨h.1.trans hbound, h.2.trans hbound⟩
  -- the two Hölder bounds at the large exponent
  have hH : b ≤ 1 → ∀ g : Lp ℂ 2 (reducedLaw Q),
      MemLp g (ENNReal.ofReal p₁) (reducedLaw Q) →
      eLpNorm ((P t g - gaussianAverage hd Q (b * (t : ℝ)) hbt (P t g) :
          Lp ℂ 2 (reducedLaw Q)) : FieldPair d → ℂ) (ENNReal.ofReal p₁) (reducedLaw Q) ≤
        ENNReal.ofReal (E * A * b ^ p₁⁻¹) *
          eLpNorm (g : FieldPair d → ℂ) (ENNReal.ofReal p₁) (reducedLaw Q) ∧
      eLpNorm ((T t g - gaussianAverage hd Q (b * (t : ℝ)) hbt (T t g) :
          Lp ℂ 2 (reducedLaw Q)) : FieldPair d → ℂ) (ENNReal.ofReal p₁) (reducedLaw Q) ≤
        ENNReal.ofReal (E * A * b ^ p₁⁻¹) *
          eLpNorm (g : FieldPair d → ℂ) (ENNReal.ofReal p₁) (reducedLaw Q) := by
    intro hb1 g hg
    have h := hholder Q hQ ζ P T hP hT g hg t ht b hb hbt
    have hle : ENNReal.ofReal (C₁ * b ^ (α / 2) * Real.exp (C₁ * ‖ζ‖ ^ 2 * (t : ℝ))) ≤
        ENNReal.ofReal (E * A * b ^ p₁⁻¹) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : b ^ (α / 2) ≤ b ^ p₁⁻¹ := by
        rw [hp₁inv]
        exact Real.rpow_le_rpow_of_exponent_ge hb hb1
          (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
      have hex : Real.exp (C₁ * ‖ζ‖ ^ 2 * (t : ℝ)) ≤ E := hexp C₁ (by rw [hC₀]; linarith)
      have h8 := mul_le_mul (mul_le_mul (le_max_left C₁ C₂ : C₁ ≤ A) hpow
        (Real.rpow_nonneg hb.le _) hA0.le) hex (Real.exp_pos _).le
        (mul_nonneg hA0.le (Real.rpow_nonneg hb.le _))
      exact h8.trans_eq (by ring)
    exact ⟨h.1.trans (mul_le_mul_left hle _), h.2.trans (mul_le_mul_left hle _)⟩
  -- the growth of the evolution on `L^p`
  have hg := (hgrowth Q ⟨0, by omega⟩ ζ P T hP hT).1 t f hf
  have hCgE : ENNReal.ofReal (Real.exp (Cg * ‖ζ‖ ^ 2 * (t : ℝ))) ≤ ENNReal.ofReal E :=
    ENNReal.ofReal_le_ofReal (hexp Cg (by rw [hC₀]; linarith))
  exact ⟨key (P t) (fun g => (hL2t g).1) (fun hb1 g hg' => (hH hb1 g hg').1) hg.1
      (hg.2.2.2.1.trans (mul_le_mul_left hCgE _)),
    key (T t) (fun g => (hL2t g).2) (fun hb1 g hg' => (hH hb1 g hg').2) hg.2.1
      (hg.2.2.2.2.1.trans (mul_le_mul_left hCgE _))⟩

end EinsteinFull.Dec19
