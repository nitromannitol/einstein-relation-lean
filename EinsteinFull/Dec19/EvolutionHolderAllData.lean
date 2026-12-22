import EinsteinFull.Calculus.C3HolderForwardClock
import EinsteinFull.Calculus.ComplexHighExponentContinuitySupport
import EinsteinFull.Closures.RootClosuresS3

/-!
# Hölder increments of the evolutions at one time, for every datum

Both the forward and the transpose evolution at a positive time `t` map `L²` data with finite
`L^p` norm, `p ≥ 2`, into functions whose translation increments are Hölder continuous in `L^p`
on the scale `√t / (1 + |ζ| √t)`, with an exponent that depends on the structural data only.
Consequently the Gaussian average at variance parameter `b t` changes them by at most
`C b^(α/2) exp (C |ζ|² t)` times the `L^p` norm of the datum.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

noncomputable section

namespace EinsteinFull

open EinsteinRelation EinsteinFull.Blueprint

/-- The product `|ζ| √t` is bounded by the exponential of `|ζ|² t`. -/
private theorem mul_sqrt_le_exp_sq {z t : ℝ} (ht : 0 ≤ t) :
    z * Real.sqrt t ≤ Real.exp (z ^ 2 * t) := by
  have h : (z * Real.sqrt t) ^ 2 = z ^ 2 * t := by rw [mul_pow, Real.sq_sqrt ht]
  rw [← h]
  have h₁ := Real.add_one_le_exp ((z * Real.sqrt t) ^ 2)
  nlinarith only [h₁, sq_nonneg (z * Real.sqrt t - 1)]

/-- **Forward evolution: translation increments at one time.** -/
theorem forward_translation_increments (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange), HasSmoothBounds D Q →
    ∀ (ζ : ℂ) (P T : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)),
      IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ P → IsComplexTransposeSemigroup Q P T →
    ∀ f : Lp ℂ 2 (reducedLaw Q), MemLp f (ENNReal.ofReal p) (reducedLaw Q) →
    ∀ t : ℝ≥0, 0 < (t : ℝ) → ∀ x : Vec d,
      euclideanNorm x ≤ Real.sqrt (t : ℝ) / (8 * (1 + ‖ζ‖ * Real.sqrt (t : ℝ))) →
      eLpNorm (fun ω => (P t f) (translate x ω) - (P t f) ω)
          (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal (C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) *
          (eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal *
          (euclideanNorm x /
            (Real.sqrt (t : ℝ) / (8 * (1 + ‖ζ‖ * Real.sqrt (t : ℝ))))) ^ α) := by
  obtain ⟨α, θ, K, Cs, hα, hα1, hθ, hθhalf, hK, hCs, hmean⟩ :=
    holder_forward_actual_mean_control cls3_cl_node_e_u3A_lp_u2D_growth
      cls3_cl_node_l_u3A_forced_u2D_local_u23_centered_u2D_source
      cls3_cl_node_e_u3A_holder_u2D_average_u23_unforced_u2D_interior d hd D
  refine ⟨α, hα, hα1, ?_⟩
  intro p hp
  obtain ⟨Cg, hCg, hmean⟩ := hmean p hp
  obtain ⟨Cl, hCl, hgrowth⟩ :=
    cls3_cl_node_e_u3A_lp_u2D_growth d D.ellipticity D.dependenceRange p hd hp
  have hθ1 : θ < 1 := by linarith only [hθhalf]
  have hκ : 0 ≤ θ ^ α := Real.rpow_nonneg hθ.le _
  have hκ1 : θ ^ α < 1 := Real.rpow_lt_one hθ.le hθ1 hα
  set W0 := Real.sqrt ((θ ^ (d + 2))⁻¹) with hW0
  set ρ := 1 / (2 * (θ * (1 - θ))) with hρdef
  have hθθ : 0 < θ * (1 - θ) := mul_pos hθ (by linarith)
  have hρ : 1 ≤ ρ := by
    rw [hρdef, le_div_iff₀ (by positivity)]
    nlinarith only [hθ, hθhalf]
  set E := 2 * θ ^ α / (1 - θ ^ α) + 2 with hEdef
  have hE : 0 < E := by
    have h : 0 ≤ 2 * θ ^ α / (1 - θ ^ α) := div_nonneg (by positivity) (by linarith)
    rw [hEdef]; linarith
  set B := E * (W0 * K * 2 * ((2 + Cs) * 2)) * ρ with hBdef
  have hB : 0 ≤ B := by positivity
  set C := B + (Cg + Cs + 1 + Cl) + 1 with hCdef
  refine ⟨C, by positivity, ?_⟩
  intro Q hQ ζ P T hP hT f hf t ht x hx
  have := reducedLaw_probability Q
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  set τ : ℝ := (t : ℝ) with hτ
  have hτt : τ.toNNReal = t := Real.toNNReal_coe
  set z := ‖ζ‖ with hz
  have hz0 : 0 ≤ z := norm_nonneg ζ
  set N := (eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal with hNdef
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  set R₀ := Real.sqrt τ / (4 * (1 + z * Real.sqrt τ)) with hR₀def
  obtain ⟨hR₀, htime, hforce, _, h1z⟩ := holder_forward_force_radius ht hz0
  rw [← hR₀def] at hR₀ htime hforce h1z
  have hRhalf : Real.sqrt τ / (8 * (1 + z * Real.sqrt τ)) = R₀ / 2 := by
    rw [hR₀def]
    have h4 : 1 + z * Real.sqrt τ ≠ 0 := by positivity
    field_simp
    ring
  rw [hRhalf] at hx ⊢
  have hm := hmean Q hQ ζ P T hP hT f hf τ ht
  dsimp only at hm
  obtain ⟨hu8, W, hW, heW, hmeans⟩ := hm
  -- the norm of the centered evolution at the earlier time
  have ht8 : (τ / 8).toNNReal = t / 8 := by
    change ((↑(t / 8) : ℝ)).toNNReal = t / 8
    exact Real.toNNReal_coe
  set N8 := (eLpNorm (centeredComplexLp Q (P (τ / 8).toNNReal (centeredComplexLp Q f)) :
    FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal with hN8def
  have hN8 : N8 ≤ 2 * Real.exp (Cl * z ^ 2 * τ) * N := by
    have hg := (hgrowth Q ⟨0, by omega⟩ ζ P T hP hT).1 (t / 8) f hf
    have h := hg.2.2.2.2.2
    rw [hN8def, ht8]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans ?_)
    have hle : Real.exp (Cl * ‖ζ‖ ^ 2 * ((t / 8 : ℝ≥0) : ℝ)) ≤
        Real.exp (Cl * z ^ 2 * τ) := by
      apply Real.exp_le_exp.mpr
      have h8 : ((t / 8 : ℝ≥0) : ℝ) = τ / 8 := by rw [hτ]; push_cast; ring
      rw [h8]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.exp (Cl * z ^ 2 * τ)),
      hNdef, ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hle (by norm_num))) _
  set M := (2 * Real.exp (Cg * z ^ 2 * τ) +
      Cs * z * Real.sqrt τ * Real.exp (Cs * z ^ 2 * τ)) * N8 with hMdef
  have hM0 : 0 ≤ M := by
    have : 0 ≤ N8 := ENNReal.toReal_nonneg
    positivity
  have hM : M ≤ (2 + Cs) * Real.exp ((Cg + Cs + 1) * z ^ 2 * τ) *
      (2 * Real.exp (Cl * z ^ 2 * τ) * N) := by
    refine mul_le_mul ?_ hN8 ENNReal.toReal_nonneg (by positivity)
    have h₁ : Real.exp (Cg * z ^ 2 * τ) ≤ Real.exp ((Cg + Cs + 1) * z ^ 2 * τ) := by
      apply Real.exp_le_exp.mpr
      have h : 0 ≤ (Cs + 1) * z ^ 2 * τ := by positivity
      linarith only [h]
    have h₂ : z * Real.sqrt τ * Real.exp (Cs * z ^ 2 * τ) ≤
        Real.exp ((Cg + Cs + 1) * z ^ 2 * τ) := by
      refine (mul_le_mul_of_nonneg_right (mul_sqrt_le_exp_sq ht.le)
        (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h : 0 ≤ Cg * z ^ 2 * τ := by positivity
      linarith only [h]
    have h₃ := mul_le_mul_of_nonneg_left h₂ hCs.le
    nlinarith only [h₁, h₃]
  set A := W0 * K * (1 + z * R₀) * M with hAdef
  have hA : 0 ≤ A := by positivity
  set g := P t f with hgdef
  let c : ℝ → ℂ := fun s => ∫ v in (τ / 4)..s, hP.centeringSource (centeredComplexLp Q f) v
  let e : ℝ → ℂ := fun s => ∫ ω, (P s.toNNReal f : FieldPair d → ℂ) ω ∂reducedLaw Q
  -- a continuous representative of the corrected evolution with values in `L^p`
  let F : ℝ → Lp ℂ (ENNReal.ofReal p) (reducedLaw Q) := fun s =>
    hP.lpRestriction hp s.toNNReal (hf.toLp f) +
      Lp.constL (ENNReal.ofReal p) (reducedLaw Q) ℂ (c s - e s)
  have he : Continuous e := by
    have heq : e = fun s : ℝ => inner ℂ (Lp.const 2 (reducedLaw Q) (1 : ℂ))
        (P s.toNNReal f) := by
      funext s
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 (reducedLaw Q) (1 : ℂ)] with ω hω
      rw [hω]
      simp
    rw [heq]
    exact continuous_const.inner ((hP.2.2.1 f).comp continuous_real_toNNReal)
  have hF : Continuous F := by
    refine (((hP.lpRestriction_c0 hp).2.2 _).comp continuous_real_toNNReal).add
      ((Lp.constL (ENNReal.ofReal p) (reducedLaw Q) ℂ).continuous.comp ?_)
    exact (continuous_centered_source_primitive hP (centeredComplexLp Q f) _).sub he
  have hp2 : 2 ≤ ENNReal.ofReal p := by exact_mod_cast ENNReal.ofReal_le_ofReal hp
  have hlift : complexLpToL2 (reducedLaw Q) hp2 (hf.toLp f) = f := by
    apply Lp.ext
    exact hf.coeFn_toLp
  have hFP (s : ℝ) : (F s : FieldPair d → ℂ) =ᵐ[reducedLaw Q]
      fun ω => (P s.toNNReal f) ω + (c s - e s) := by
    have hh := hP.lpRestriction_apply hp s.toNNReal (hf.toLp f)
    rw [hlift] at hh
    have hG : (hP.lpRestriction hp s.toNNReal (hf.toLp f) : FieldPair d → ℂ)
        =ᵐ[reducedLaw Q] P s.toNNReal f :=
      Filter.EventuallyEq.of_eq
        (congrArg (fun v : Lp ℂ 2 (reducedLaw Q) => (v : FieldPair d → ℂ)) hh)
    filter_upwards [Lp.coeFn_add (hP.lpRestriction hp s.toNNReal (hf.toLp f))
        (Lp.constL (ENNReal.ofReal p) (reducedLaw Q) ℂ (c s - e s)),
      Lp.coeFn_const (ENNReal.ofReal p) (reducedLaw Q) (c s - e s), hG] with ω h₁ h₂ h₃
    refine h₁.trans ?_
    rw [Pi.add_apply, h₃]
    exact congrArg _ h₂
  have hFW (s : ℝ) : (fun ω => W (s, ω)) =ᵐ[reducedLaw Q] F s := by
    have hcen : centeredComplexLp Q (P s.toNNReal (centeredComplexLp Q f)) =
        P s.toNNReal f - Lp.const 2 (reducedLaw Q) (e s) := hP.centered_apply _ _
    filter_upwards [heW s, hFP s, Lp.coeFn_sub (P s.toNNReal f)
      (Lp.const 2 (reducedLaw Q) (e s)), Lp.coeFn_const 2 (reducedLaw Q) (e s)]
      with ω h₁ h₂ h₃ h₄
    rw [h₁, h₂, hcen, h₃, Pi.sub_apply, h₄]
    simp only [Function.const_apply, c]
    ring
  let mean := fun (y : Vec d) (n : ℕ) (ω : FieldPair d) =>
    ⨍ w in Ioo (τ - (θ ^ n * R₀) ^ 2) τ ×ˢ PDE.euclideanBall y (θ ^ n * R₀),
      W (w.1, translate w.2 ω)
  let v := fun (y : Vec d) (ω : FieldPair d) => g (translate y ω) + (c τ - e τ)
  have hradii : Tendsto (fun n : ℕ => θ ^ n * R₀) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Filter.Eventually.of_forall (fun n => mul_pos (pow_pos hθ n) hR₀)⟩
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1).mul_const R₀
  have hlim (y : Vec d) : Tendsto (fun n =>
      eLpNorm (mean y n - v y) (ENNReal.ofReal p) (reducedLaw Q)) atTop (𝓝 0) := by
    have hh := (holder_transpose_physical_mean_tendsto Q p hp F hF W hW hFW τ y).comp hradii
    apply hh.congr'
    apply Filter.Eventually.of_forall
    intro n
    apply eLpNorm_congr_ae
    have hmp := measurePreserving_translate (reducedLaw Q) (reducedLaw_stationary Q) y
    filter_upwards [hmp.quasiMeasurePreserving.ae (hFP τ)] with ω hω
    rw [hτt] at hω
    change mean y n ω - (F τ) (translate y ω) = mean y n ω - v y ω
    rw [hω]
  have hstep (y : Vec d) (n : ℕ) :
      MemLp (mean y (n + 1) - mean y n) (ENNReal.ofReal p) (reducedLaw Q) ∧
      (eLpNorm (mean y (n + 1) - mean y n) (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤
        A * (θ ^ α) ^ n := by
    have hh := hmeans y R₀ hR₀ htime hforce n
    refine ⟨hh.1, hh.2.1.trans_eq ?_⟩
    rw [hAdef, hMdef, hN8def]
    ring
  set Y := 2 * A * (θ ^ α) / (1 - θ ^ α) + 2 * A with hYdef
  have hY : 0 ≤ Y := by
    have h : 0 ≤ 2 * A * (θ ^ α) / (1 - θ ^ α) := div_nonneg (by positivity) (by linarith)
    rw [hYdef]; positivity
  have hscale (n : ℕ) (hn : PDE.vecEuclideanNorm (x - 0) ≤ (1 - θ) * (θ ^ n * R₀)) :
      (eLpNorm (fun ω => g (translate x ω) - g ω)
        (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤ Y * (θ ^ α) ^ n := by
    have hnear : PDE.vecEuclideanNorm (x - 0) + θ * (θ ^ n * R₀) ≤ θ ^ n * R₀ := by
      nlinarith only [hn]
    have hcross := (hmeans 0 R₀ hR₀ htime hforce n).2.2 x hnear
    have hcrossbound : (eLpNorm (mean x (n + 1) - mean 0 (n + 1))
        (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤ (2 * A) * (θ ^ α) ^ n := by
      refine hcross.2.trans_eq ?_
      rw [hAdef, hMdef, hN8def]
      ring
    have hh := holder_forward_mean_limit_increment (reducedLaw Q) hp hA hκ hκ1
      (mean 0) (mean x) (v 0) (v x) (hlim 0) (hlim x)
      (fun n => (hstep 0 n).1) (fun n => (hstep x n).1)
      (fun n => (hstep 0 n).2) (fun n => (hstep x n).2) n hcross.1 hcrossbound
    have heq : v x - v 0 = fun ω => g (translate x ω) - g ω := by
      funext ω
      simp only [v, Pi.sub_apply, EinsteinRelation.translate_zero]
      ring
    rw [heq] at hh
    exact hh.2
  have hgmem : MemLp (g : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) :=
    ((hgrowth Q ⟨0, by omega⟩ ζ P T hP hT).1 t f hf).1
  have hdmem : MemLp (fun ω => g (translate x ω) - g ω)
      (ENNReal.ofReal p) (reducedLaw Q) :=
    (hgmem.comp_measurePreserving (measurePreserving_translate (reducedLaw Q)
      (reducedLaw_stationary Q) x)).sub hgmem
  have hx0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
  have hmain : (eLpNorm (fun ω => g (translate x ω) - g ω)
      (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤
      Y * ρ * (euclideanNorm x / (R₀ / 2)) ^ α := by
    have hratio : 0 ≤ euclideanNorm x / (R₀ / 2) := div_nonneg hx0 (by positivity)
    by_cases hxz : x = 0
    · subst x
      simp only [EinsteinRelation.translate_zero, sub_self]
      rw [eLpNorm_fun_zero, ENNReal.toReal_zero]
      exact mul_nonneg (mul_nonneg hY (by positivity)) (Real.rpow_nonneg hratio _)
    have hnorm : PDE.vecEuclideanNorm (x - 0) = euclideanNorm x := by rw [sub_zero]; rfl
    have hδ : 0 < euclideanNorm x := by
      rw [← hnorm, sub_zero]
      apply lt_of_le_of_ne (PDE.vecEuclideanNorm_nonneg _)
      intro h0
      exact hxz (PDE.vecEuclideanNorm_eq_zero_iff.mp h0.symm)
    have hδR : euclideanNorm x ≤ (1 - θ) * R₀ := by
      refine hx.trans ?_
      nlinarith only [hθhalf, hR₀]
    have hh := holder_forward_discrete_scale_bound hθ hθ1 hα.le
      (by linarith : 0 < 1 - θ) hR₀ hδ hδR hY (fun n hn => hscale n (hnorm ▸ hn))
    refine hh.trans ?_
    have heq : euclideanNorm x / (θ * ((1 - θ) * R₀)) = ρ * (euclideanNorm x / (R₀ / 2)) := by
      have h1θ : (1 - θ) ≠ 0 := by linarith
      rw [hρdef]
      field_simp
    rw [heq, Real.mul_rpow (by positivity) hratio, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg hratio _)) hY
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hρ hα1.le
  have hfinal : Y * ρ ≤ C * Real.exp (C * z ^ 2 * τ) * N := by
    have hY' : Y = E * A := by rw [hYdef, hEdef]; ring
    have hA' : A ≤ W0 * K * 2 * ((2 + Cs) * Real.exp ((Cg + Cs + 1) * z ^ 2 * τ) *
        (2 * Real.exp (Cl * z ^ 2 * τ) * N)) := by
      rw [hAdef]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1z (by positivity)) hM hM0 (by positivity)
    have hexp : Real.exp ((Cg + Cs + 1) * z ^ 2 * τ) * Real.exp (Cl * z ^ 2 * τ) ≤
        Real.exp (C * z ^ 2 * τ) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h : 0 ≤ (B + 1) * (z ^ 2 * τ) := by positivity
      rw [hCdef]
      linarith only [h]
    have hBC : B ≤ C := by
      rw [hCdef]
      linarith only [hCg, hCs, hCl]
    calc Y * ρ = E * A * ρ := by rw [hY']
      _ ≤ E * (W0 * K * 2 * ((2 + Cs) * Real.exp ((Cg + Cs + 1) * z ^ 2 * τ) *
          (2 * Real.exp (Cl * z ^ 2 * τ) * N))) * ρ := by
          gcongr
      _ = B * (Real.exp ((Cg + Cs + 1) * z ^ 2 * τ) * Real.exp (Cl * z ^ 2 * τ)) * N := by
          rw [hBdef]; ring
      _ ≤ C * Real.exp (C * z ^ 2 * τ) * N := by
          gcongr
  have hratio : 0 ≤ euclideanNorm x / (R₀ / 2) := div_nonneg hx0 (by positivity)
  have h := hmain.trans (mul_le_mul_of_nonneg_right hfinal (Real.rpow_nonneg hratio _))
  exact (ENNReal.le_ofReal_iff_toReal_le hdmem.eLpNorm_ne_top
    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ C)
      (Real.exp_pos _).le) hN) (Real.rpow_nonneg hratio _))).mpr h

/-- **Transpose evolution: translation increments at one time.** -/
theorem transpose_translation_increments (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange), HasSmoothBounds D Q →
    ∀ (i : Fin d) (ζ : ℂ) (P T : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)),
      IsComplexEnvironmentSemigroup Q i ζ P → IsComplexTransposeSemigroup Q P T →
    ∀ f : Lp ℂ 2 (reducedLaw Q), MemLp f (ENNReal.ofReal p) (reducedLaw Q) →
    ∀ t : ℝ≥0, 0 < (t : ℝ) → ∀ x : Vec d,
      euclideanNorm x ≤ Real.sqrt (t : ℝ) / (8 * (1 + ‖ζ‖ * Real.sqrt (t : ℝ))) →
      eLpNorm (fun ω => (T t f) (translate x ω) - (T t f) ω)
          (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal (C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) *
          (eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal *
          (euclideanNorm x /
            (Real.sqrt (t : ℝ) / (8 * (1 + ‖ζ‖ * Real.sqrt (t : ℝ))))) ^ α) := by
  obtain ⟨α, K, hα, hα1, hK, hinc⟩ := holder_transpose_fixed_time_increments
    cls3_cl_node_e_u3A_holder_u2D_average_u23_unforced_u2D_interior d hd D
  refine ⟨α, hα, hα1, ?_⟩
  intro p hp
  obtain ⟨Cl, hCl, hgrowth⟩ :=
    cls3_cl_node_e_u3A_lp_u2D_growth d D.ellipticity D.dependenceRange p hd hp
  set C := 2 * K + Cl with hCdef
  refine ⟨C, by positivity, ?_⟩
  intro Q hQ i ζ P T hP hT f hf t ht x hx
  have := reducedLaw_probability Q
  set τ : ℝ := (t : ℝ) with hτ
  have hτt : τ.toNNReal = t := Real.toNNReal_coe
  set z := ‖ζ‖ with hz
  have hz0 : 0 ≤ z := norm_nonneg ζ
  set N := (eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal with hNdef
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  set R₀ := Real.sqrt τ / (4 * (1 + z * Real.sqrt τ)) with hR₀def
  obtain ⟨hR₀, htime, _, _, h1z⟩ := holder_forward_force_radius ht hz0
  rw [← hR₀def] at hR₀ htime h1z
  have hRhalf : Real.sqrt τ / (8 * (1 + z * Real.sqrt τ)) = R₀ / 2 := by
    rw [hR₀def]
    have h4 : 1 + z * Real.sqrt τ ≠ 0 := by positivity
    field_simp
    ring
  rw [hRhalf] at hx ⊢
  set M := Real.exp (Cl * z ^ 2 * τ) * N with hMdef
  have hM : 0 ≤ M := by positivity
  have hwindow : ∀ s ∈ Icc (0 : ℝ) τ,
      MemLp (T s.toNNReal f) (ENNReal.ofReal p) (reducedLaw Q) ∧
      eLpNorm (T s.toNNReal f) (ENNReal.ofReal p) (reducedLaw Q) ≤ ENNReal.ofReal M := by
    intro s hs
    have hg := (hgrowth Q i ζ P T hP hT).1 s.toNNReal f hf
    refine ⟨hg.2.1, hg.2.2.2.2.1.trans ?_⟩
    have hle : Real.exp (Cl * ‖ζ‖ ^ 2 * (s.toNNReal : ℝ)) ≤ Real.exp (Cl * z ^ 2 * τ) := by
      apply Real.exp_le_exp.mpr
      rw [Real.coe_toNNReal _ hs.1]
      exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
    rw [hMdef, ENNReal.ofReal_mul (Real.exp_pos _).le, hNdef,
      ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _
  have hx0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
  have hnorm : PDE.vecEuclideanNorm (x - 0) = euclideanNorm x := by rw [sub_zero]; rfl
  have hR₀2 : 0 < τ - R₀ ^ 2 := by
    nlinarith only [htime, ht, sq_nonneg R₀]
  have h := hinc Q hQ i ζ P T hP hT f τ 0 p M hp hM hf hwindow R₀ hR₀ hR₀2 hR₀2.le 0 x
    (by rw [hnorm]; exact hx)
  rw [hτt, hnorm] at h
  simp only [EinsteinRelation.translate_zero] at h
  have hgmem : MemLp (T t f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) :=
    ((hgrowth Q i ζ P T hP hT).1 t f hf).2.1
  have hdmem : MemLp (fun ω => (T t f) (translate x ω) - (T t f) ω)
      (ENNReal.ofReal p) (reducedLaw Q) :=
    (hgmem.comp_measurePreserving (measurePreserving_translate (reducedLaw Q)
      (reducedLaw_stationary Q) x)).sub hgmem
  have hratio : 0 ≤ euclideanNorm x / (R₀ / 2) := div_nonneg hx0 (by positivity)
  refine (ENNReal.le_ofReal_iff_toReal_le hdmem.eLpNorm_ne_top
    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ C)
      (Real.exp_pos _).le) hN) (Real.rpow_nonneg hratio _))).mpr (h.trans ?_)
  have hr : (euclideanNorm x / R₀) ^ α ≤ (euclideanNorm x / (R₀ / 2)) ^ α :=
    Real.rpow_le_rpow (div_nonneg hx0 hR₀.le)
      (div_le_div_of_nonneg_left hx0 (by positivity) (by linarith)) hα.le
  have hexp : Real.exp (Cl * z ^ 2 * τ) ≤ Real.exp (C * z ^ 2 * τ) := by
    apply Real.exp_le_exp.mpr
    have h : 0 ≤ (2 * K) * (z ^ 2 * τ) := by positivity
    rw [hCdef]
    linarith only [h]
  have hKC : 2 * K ≤ C := by rw [hCdef]; linarith only [hCl]
  calc K * (euclideanNorm x / R₀) ^ α * (1 + z * R₀) * M
      ≤ K * (euclideanNorm x / (R₀ / 2)) ^ α * 2 * M := by
        have : 0 ≤ 1 + z * R₀ := by positivity
        gcongr
    _ = (2 * K) * Real.exp (Cl * z ^ 2 * τ) * N * (euclideanNorm x / (R₀ / 2)) ^ α := by
        rw [hMdef]; ring
    _ ≤ C * Real.exp (C * z ^ 2 * τ) * N * (euclideanNorm x / (R₀ / 2)) ^ α := by
        gcongr

/-- **Gaussian average of the evolutions at one time, in `L^p`, for every datum.** The exponent
depends on the structural data only. -/
theorem evolution_sub_gaussianAverage_lp_bound (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange), HasSmoothBounds D Q →
    ∀ (ζ : ℂ) (P T : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)),
      IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ P → IsComplexTransposeSemigroup Q P T →
    ∀ f : Lp ℂ 2 (reducedLaw Q), MemLp f (ENNReal.ofReal p) (reducedLaw Q) →
    ∀ t : ℝ≥0, 0 < (t : ℝ) → ∀ (b : ℝ) (_ : 0 < b) (hbt : 0 < b * (t : ℝ)),
      eLpNorm ((P t f - gaussianAverage hd Q (b * (t : ℝ)) hbt (P t f) :
          Lp ℂ 2 (reducedLaw Q)) : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal (C * b ^ (α / 2) * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ))) *
          eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ∧
      eLpNorm ((T t f - gaussianAverage hd Q (b * (t : ℝ)) hbt (T t f) :
          Lp ℂ 2 (reducedLaw Q)) : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal (C * b ^ (α / 2) * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ))) *
          eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) := by
  obtain ⟨α₁, hα₁, hα₁1, hfwd⟩ := forward_translation_increments d hd D
  obtain ⟨α₂, hα₂, _, htr⟩ := transpose_translation_increments d hd D
  set α := min α₁ α₂ with hαdef
  have hα : 0 < α := lt_min hα₁ hα₂
  have hα1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) hα₁1
  refine ⟨α, hα, hα1, ?_⟩
  intro p hp
  obtain ⟨C₁, hC₁, hfwd⟩ := hfwd p hp
  obtain ⟨C₂, hC₂, htr⟩ := htr p hp
  obtain ⟨Cl, hCl, hgrowth⟩ :=
    cls3_cl_node_e_u3A_lp_u2D_growth d D.ellipticity D.dependenceRange p hd hp
  obtain ⟨H, hH, hgauss⟩ :=
    holder_forward_gaussian_all_scales_of_local_increments d hd D p α hp hα hα1.le
  set C₀ := max C₁ C₂ + Cl with hC₀def
  have hC₀ : 0 < C₀ := by
    have : 0 < max C₁ C₂ := lt_max_of_lt_left hC₁
    positivity
  set C := H * (C₀ + 2) * 16 + C₀ + 1 with hCdef
  refine ⟨C, by positivity, ?_⟩
  intro Q hQ ζ P T hP hT f hf t ht b hb hbt
  have := reducedLaw_probability Q
  set τ : ℝ := (t : ℝ) with hτ
  set z := ‖ζ‖ with hz
  have hz0 : 0 ≤ z := norm_nonneg ζ
  set N := (eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal with hNdef
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  set R := Real.sqrt τ / (8 * (1 + z * Real.sqrt τ)) with hRdef
  have hsτ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hR : 0 < R := by positivity
  set E := Real.exp (C₀ * z ^ 2 * τ) with hEdef
  have hE : 0 < E := Real.exp_pos _
  -- the common last step for both evolutions
  have key : ∀ g : Lp ℂ 2 (reducedLaw Q),
      MemLp (g : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) →
      eLpNorm (g : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal (E * N) →
      (∀ x : Vec d, euclideanNorm x ≤ R →
        eLpNorm (fun ω => g (translate x ω) - g ω) (ENNReal.ofReal p) (reducedLaw Q) ≤
          ENNReal.ofReal (C₀ * E * N * (euclideanNorm x / R) ^ α)) →
      eLpNorm ((g - gaussianAverage hd Q (b * τ) hbt g : Lp ℂ 2 (reducedLaw Q)) :
          FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal (C * b ^ (α / 2) * Real.exp (C * z ^ 2 * τ)) *
          eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) := by
    intro g hg hgn hinc
    obtain ⟨hmem, hbound⟩ := hgauss Q g (C₀ * E * N) (E * N) R (by positivity)
      (by positivity) hR hg hgn hinc (b * τ) hbt
    have hae : ((g - gaussianAverage hd Q (b * τ) hbt g : Lp ℂ 2 (reducedLaw Q)) :
        FieldPair d → ℂ) =ᵐ[reducedLaw Q]
        ((g : FieldPair d → ℂ) - (gaussianAverage hd Q (b * τ) hbt g : FieldPair d → ℂ)) :=
      Lp.coeFn_sub _ _
    rw [eLpNorm_congr_ae hae]
    have hfN : eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) =
        ENNReal.ofReal N := (ENNReal.ofReal_toReal hf.eLpNorm_ne_top).symm
    rw [hfN, ← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.le_ofReal_iff_toReal_le hmem.eLpNorm_ne_top (by positivity)).mpr
      (hbound.trans ?_)
    -- the ratio of the variance parameter to the square of the radius
    have hw : 1 + z * Real.sqrt τ ≤ 2 * Real.exp (z ^ 2 * τ) := by
      have h₁ := mul_sqrt_le_exp_sq (z := z) ht.le
      have h₂ : 1 ≤ Real.exp (z ^ 2 * τ) := Real.one_le_exp (by positivity)
      linarith only [h₁, h₂]
    have hratio : (b * τ / R ^ 2) ^ (α / 2) ≤ 16 * Real.exp (z ^ 2 * τ) * b ^ (α / 2) := by
      have heq : b * τ / R ^ 2 = b * (8 * (1 + z * Real.sqrt τ)) ^ 2 := by
        rw [hRdef, div_pow, Real.sq_sqrt ht.le]
        have h1 : (8 * (1 + z * Real.sqrt τ)) ^ 2 ≠ 0 := by positivity
        have h2 : τ ≠ 0 := ht.ne'
        field_simp
      have hbase : 1 ≤ 8 * (1 + z * Real.sqrt τ) := by
        have : 0 ≤ z * Real.sqrt τ := by positivity
        linarith only [this]
      have hpow : ((8 * (1 + z * Real.sqrt τ)) ^ 2) ^ (α / 2) =
          (8 * (1 + z * Real.sqrt τ)) ^ α := by
        rw [← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ 8 * (1 + z * Real.sqrt τ))]
        congr 1
        push_cast
        ring
      have hle : (8 * (1 + z * Real.sqrt τ)) ^ α ≤ 8 * (1 + z * Real.sqrt τ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase hα1.le
      rw [heq, Real.mul_rpow hb.le (by positivity), hpow, mul_comm (16 * _)]
      exact mul_le_mul_of_nonneg_left (hle.trans (by linarith only [hw]))
        (Real.rpow_nonneg hb.le _)
    have hexp : E * Real.exp (z ^ 2 * τ) ≤ Real.exp (C * z ^ 2 * τ) := by
      rw [hEdef, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h : 0 ≤ (H * (C₀ + 2) * 16) * (z ^ 2 * τ) := by positivity
      rw [hCdef]
      linarith only [h]
    have hHC : H * (C₀ + 2) * 16 ≤ C := by rw [hCdef]; linarith only [hC₀]
    have hbα : 0 ≤ b ^ (α / 2) := Real.rpow_nonneg hb.le _
    calc H * (C₀ * E * N + 2 * (E * N)) * (b * τ / R ^ 2) ^ (α / 2)
        ≤ H * (C₀ * E * N + 2 * (E * N)) * (16 * Real.exp (z ^ 2 * τ) * b ^ (α / 2)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (H * (C₀ + 2) * 16) * b ^ (α / 2) * (E * Real.exp (z ^ 2 * τ)) * N := by ring
      _ ≤ C * b ^ (α / 2) * Real.exp (C * z ^ 2 * τ) * N := by
          gcongr
  have hC₁₀ : C₁ ≤ C₀ := by
    rw [hC₀def]; linarith only [le_max_left C₁ C₂, hCl]
  have hC₂₀ : C₂ ≤ C₀ := by
    rw [hC₀def]; linarith only [le_max_right C₁ C₂, hCl]
  have hCl₀ : Cl ≤ C₀ := by
    rw [hC₀def]; linarith only [le_max_left C₁ C₂, hC₁]
  have hexpmono : ∀ c : ℝ, c ≤ C₀ → Real.exp (c * z ^ 2 * τ) ≤ E := by
    intro c hc
    rw [hEdef]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ z ^ 2 * τ by positivity)
    linarith only [h]
  have hnorm : ∀ g : Lp ℂ 2 (reducedLaw Q),
      eLpNorm (g : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal (Real.exp (Cl * ‖ζ‖ ^ 2 * (t : ℝ))) *
          eLpNorm (f : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) →
      eLpNorm (g : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal (E * N) := by
    intro g hg
    refine hg.trans ?_
    rw [ENNReal.ofReal_mul hE.le, hNdef, ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hexpmono Cl hCl₀)) _
  have hweaken : ∀ (c β x : ℝ), 0 ≤ c → c ≤ C₀ → α ≤ β → 0 ≤ x → x ≤ R →
      ENNReal.ofReal (c * Real.exp (c * z ^ 2 * τ) * N * (x / R) ^ β) ≤
        ENNReal.ofReal (C₀ * E * N * (x / R) ^ α) := by
    intro c β x hc0 hc hβ hx0 hxR
    apply ENNReal.ofReal_le_ofReal
    have h₁ : (x / R) ^ β ≤ (x / R) ^ α :=
      Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hx0 hR.le) ((div_le_one hR).mpr hxR)
        hα.le hβ
    have h₂ := hexpmono c hc
    have h₃ : 0 ≤ (x / R) ^ β := Real.rpow_nonneg (div_nonneg hx0 hR.le) _
    gcongr
  have hgr := (hgrowth Q ⟨0, by omega⟩ ζ P T hP hT).1 t f hf
  constructor
  · refine key _ hgr.1 (hnorm _ hgr.2.2.2.1) (fun x hx => ?_)
    refine (hfwd Q hQ ζ P T hP hT f hf t ht x hx).trans ?_
    exact hweaken C₁ α₁ _ hC₁.le hC₁₀ (min_le_left _ _) (Real.sqrt_nonneg _) hx
  · refine key _ hgr.2.1 (hnorm _ hgr.2.2.2.2.1) (fun x hx => ?_)
    refine (htr Q hQ ⟨0, by omega⟩ ζ P T hP hT f hf t ht x hx).trans ?_
    exact hweaken C₂ α₂ _ hC₂.le hC₂₀ (min_le_right _ _) (Real.sqrt_nonneg _) hx

end EinsteinFull
