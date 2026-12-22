import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The three circles theorem

Hadamard's three circles theorem, obtained from the three lines theorem by composing with the
exponential, and the bound that it gives for an entire function which is small on a fixed circle
and grows moderately on a circle of radius a small multiple of `√(log t)`.
-/

open Set Filter Asymptotics
open scoped Topology

namespace EinsteinFull

/-- **Hadamard's three circles theorem** for a function with values in a complex normed space. -/
theorem norm_le_interp_of_annulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {r₁ r₂ M₁ M₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hc : ContinuousOn f {z | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂})
    (hd : DifferentiableOn ℂ f {z | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    (h₁ : ∀ z, ‖z‖ = r₁ → ‖f z‖ ≤ M₁) (h₂ : ∀ z, ‖z‖ = r₂ → ‖f z‖ ≤ M₂)
    {z : ℂ} (hz₁ : r₁ ≤ ‖z‖) (hz₂ : ‖z‖ ≤ r₂) :
    ‖f z‖ ≤ M₁ ^ (1 - Real.log (‖z‖ / r₁) / Real.log (r₂ / r₁)) *
      M₂ ^ (Real.log (‖z‖ / r₁) / Real.log (r₂ / r₁)) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hz0 : 0 < ‖z‖ := hr₁.trans_le hz₁
  have hzne : z ≠ 0 := norm_pos_iff.1 hz0
  have hlu : Real.log r₁ < Real.log r₂ := Real.log_lt_log hr₁ hr
  have hclosed : ∀ x : ℂ, x.re ∈ Icc (Real.log r₁) (Real.log r₂) →
      Complex.exp x ∈ {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂} := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_exp, ← Real.exp_log hr₁]
      exact Real.exp_le_exp.2 hx.1
    · rw [Complex.norm_exp, ← Real.exp_log hr₂]
      exact Real.exp_le_exp.2 hx.2
  have hopen : ∀ x : ℂ, x.re ∈ Ioo (Real.log r₁) (Real.log r₂) →
      Complex.exp x ∈ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_exp, ← Real.exp_log hr₁]
      exact Real.exp_lt_exp.2 hx.1
    · rw [Complex.norm_exp, ← Real.exp_log hr₂]
      exact Real.exp_lt_exp.2 hx.2
  have hU : IsOpen {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hcl : closure (Complex.HadamardThreeLines.verticalStrip (Real.log r₁) (Real.log r₂)) ⊆
      Complex.re ⁻¹' Icc (Real.log r₁) (Real.log r₂) :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hdiff : DiffContOnCl ℂ (fun x => f (Complex.exp x))
      (Complex.HadamardThreeLines.verticalStrip (Real.log r₁) (Real.log r₂)) := by
    refine ⟨fun x hx => ?_, ?_⟩
    · have h := hd.differentiableAt (hU.mem_nhds (hopen x hx))
      exact (h.comp x Complex.differentiableAt_exp).differentiableWithinAt
    · exact hc.comp Complex.continuous_exp.continuousOn fun x hx => hclosed x (hcl hx)
  have hcompact : IsCompact {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂} := by
    refine (isCompact_closedBall (0 : ℂ) r₂).of_isClosed_subset ?_ fun x hx => ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · simpa using hx.2
  have hbdd : BddAbove ((norm ∘ fun x => f (Complex.exp x)) ''
      Complex.HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₂)) := by
    refine (hcompact.image_of_continuousOn hc.norm).bddAbove.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Complex.exp x, hclosed x hx, rfl⟩
  have hmem : Complex.log z ∈
      Complex.HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₂) := by
    change (Complex.log z).re ∈ Icc (Real.log r₁) (Real.log r₂)
    rw [Complex.log_re]
    exact ⟨Real.log_le_log hr₁ hz₁, Real.log_le_log hz0 hz₂⟩
  have h := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := fun x => f (Complex.exp x)) (z := Complex.log z) (a := M₁) (b := M₂) hlu hmem hdiff hbdd
    (fun x hx => h₁ _ (by
      rw [Complex.norm_exp, show x.re = Real.log r₁ from hx, Real.exp_log hr₁]))
    (fun x hx => h₂ _ (by
      rw [Complex.norm_exp, show x.re = Real.log r₂ from hx, Real.exp_log hr₂]))
  rw [Complex.exp_log hzne, Complex.log_re] at h
  rwa [Real.log_div hz0.ne' hr₁.ne', Real.log_div hr₂.ne' hr₁.ne']

/-- An entire function which is at most `C * t ^ (-α)` on the circle of radius `2` and at most
`C * (1 + ε * √(log t)) ^ 2 * t ^ (C * ε ^ 2)` on the circle of radius `ε * √(log t)` is at most
`t ^ (-(α / 4))` on the disc of radius `M * (log (2 + t)) ^ (1 / 4)`, for all large `t`. The
number `ε` depends only on `C` and `α`, so the exponent does not depend on `M`. -/
theorem entire_bound_between_circles {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (C α : ℝ) (hC : 0 < C) (hα : 0 < α) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ M : ℝ, 0 < M → ∃ T : ℝ, 1 < T ∧ ∀ t : ℝ, T ≤ t →
    ∀ g : ℂ → E, Differentiable ℂ g →
      (∀ z, ‖z‖ = 2 → ‖g z‖ ≤ C * t ^ (-α)) →
      (∀ z, ‖z‖ = ε * √(Real.log t) →
        ‖g z‖ ≤ C * (1 + ε * √(Real.log t)) ^ 2 * t ^ (C * ε ^ 2)) →
      ∀ z, ‖z‖ ≤ M * (Real.log (2 + t)) ^ (1 / 4 : ℝ) → ‖g z‖ ≤ t ^ (-(α / 4)) := by
  obtain ⟨ε, hε, hCε⟩ : ∃ ε : ℝ, 0 < ε ∧ C * ε ^ 2 = α / 8 := by
    refine ⟨√(α / (8 * C)), Real.sqrt_pos.2 (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨ε, hε, fun M hM => ?_⟩
  set s : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos two_pos _
  -- the four conditions on `t`, each of which holds for all large `t`
  have hsqrt : ∀ᶠ t : ℝ in atTop, 3 ≤ ε * √(Real.log t) :=
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hε).eventually_ge_atTop 3
  have hquart : ∀ᶠ t : ℝ in atTop,
      M ^ 5 * s ^ 5 / 4 / ε ^ 3 ≤ (Real.log t) ^ (1 / 4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      Real.tendsto_log_atTop).eventually_ge_atTop _
  have hr : 0 < 3 * α / 40 := by positivity
  have hconst : ∀ᶠ t : ℝ in atTop, 4 * C ≤ t ^ (3 * α / 40) :=
    (tendsto_rpow_atTop hr).eventually_ge_atTop _
  have hlog : ∀ᶠ t : ℝ in atTop,
      ‖Real.log t‖ ≤ (1 / (4 * C * ε ^ 2)) * ‖t ^ (3 * α / 40)‖ :=
    (isLittleO_log_rpow_atTop hr).bound (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (hsqrt.and (hquart.and (hconst.and (hlog.and (eventually_ge_atTop (2 : ℝ))))))
  refine ⟨max T 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), ?_⟩
  intro t ht g hg h2 hR z hz
  obtain ⟨hR3, hq, h4C, hlogt, ht2⟩ := hT t ((le_max_left _ _).trans ht)
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  set L : ℝ := Real.log t with hL
  have hL0 : 0 ≤ L := Real.log_nonneg ht1
  set R : ℝ := ε * √L with hRdef
  -- the factor in front of the power of `t` is absorbed
  have habs : C * (1 + R) ^ 2 ≤ t ^ (3 * α / 40) := by
    have hpow : 0 ≤ t ^ (3 * α / 40) := Real.rpow_nonneg ht0.le _
    rw [Real.norm_of_nonneg hL0, Real.norm_of_nonneg hpow] at hlogt
    have hlin : 4 * C * ε ^ 2 * L ≤ t ^ (3 * α / 40) := by
      have h := mul_le_mul_of_nonneg_left hlogt (show 0 ≤ 4 * C * ε ^ 2 by positivity)
      rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h
    have hsq : (1 + R) ^ 2 ≤ 2 + 2 * (ε ^ 2 * L) := by
      have hR2 : R ^ 2 = ε ^ 2 * L := by rw [hRdef, mul_pow, Real.sq_sqrt hL0]
      nlinarith [sq_nonneg (R - 1)]
    nlinarith [mul_le_mul_of_nonneg_left hsq hC.le]
  have hfinal : C * (1 + R) ^ 2 * t ^ (-(13 * α / 40)) ≤ t ^ (-(α / 4)) := by
    refine (mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg ht0.le _)).trans_eq ?_
    rw [← Real.rpow_add ht0]
    congr 1
    ring
  have hone : 1 ≤ (1 + R) ^ 2 := one_le_pow₀ (by linarith)
  rcases le_or_gt ‖z‖ 2 with hz2 | hz2
  · -- the maximum principle in the disc of radius `2`
    have hmax : ‖g z‖ ≤ C * t ^ (-α) := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 2)
        Metric.isBounded_ball hg.diffContOnCl (fun w hw => ?_) ?_
      · rw [frontier_ball (0 : ℂ) two_ne_zero] at hw
        exact h2 w (by simpa using hw)
      · rw [closure_ball (0 : ℂ) two_ne_zero]
        simpa using hz2
    refine hmax.trans (le_trans ?_ hfinal)
    refine mul_le_mul (le_mul_of_one_le_right hC.le hone) ?_ (Real.rpow_nonneg ht0.le _)
      (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  · -- the three circles theorem between the radii `2` and `R`
    set q : ℝ := L ^ (1 / 4 : ℝ) with hqdef
    have hq0 : 0 ≤ q := Real.rpow_nonneg hL0 _
    have hq4 : q ^ 4 = L := by
      rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0]
      norm_num
    have hsqrtL : √L = q ^ 2 := by
      rw [← hq4, show q ^ 4 = (q ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg q)]
    have hzq : ‖z‖ ≤ M * (s * q) := by
      refine hz.trans (mul_le_mul_of_nonneg_left ?_ hM.le)
      have h2t : Real.log (2 + t) ≤ 2 * L := by
        have h : Real.log (2 + t) ≤ Real.log (t ^ 2) :=
          Real.log_le_log (by linarith) (by nlinarith)
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      rw [hs, hqdef, ← Real.mul_rpow two_pos.le hL0]
      exact Real.rpow_le_rpow (Real.log_nonneg (by linarith)) h2t (by norm_num)
    have hpow : (‖z‖ / 2) ^ 5 ≤ (R / 2) ^ 3 := by
      have h5 : (‖z‖ / 2) ^ 5 ≤ (M * (s * q) / 2) ^ 5 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 5
      have hq' : M ^ 5 * s ^ 5 / 4 ≤ q * ε ^ 3 := (div_le_iff₀ (pow_pos hε 3)).1 hq
      have h6 := mul_le_mul_of_nonneg_right hq' (show 0 ≤ q ^ 5 / 8 by positivity)
      refine h5.trans ?_
      rw [hRdef, hsqrtL]
      calc (M * (s * q) / 2) ^ 5 = M ^ 5 * s ^ 5 / 4 * (q ^ 5 / 8) := by ring
        _ ≤ q * ε ^ 3 * (q ^ 5 / 8) := h6
        _ = (ε * q ^ 2 / 2) ^ 3 := by ring
    have hR2 : 2 < R := by linarith
    have hzR : ‖z‖ ≤ R := by
      have h : (‖z‖ / 2) ^ 5 ≤ (R / 2) ^ 5 :=
        hpow.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      have h' := le_of_pow_le_pow_left₀ (by norm_num : (5 : ℕ) ≠ 0) (by linarith) h
      linarith
    set θ : ℝ := Real.log (‖z‖ / 2) / Real.log (R / 2) with hθ
    have hlogR : 0 < Real.log (R / 2) := Real.log_pos (by linarith)
    have hθ0 : 0 ≤ θ := div_nonneg (Real.log_nonneg (by linarith)) hlogR.le
    have hθ35 : θ ≤ 3 / 5 := by
      have h := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at h
      push_cast at h
      rw [hθ, div_le_iff₀ hlogR]
      linarith
    have h := norm_le_interp_of_annulus (f := g) two_pos hR2 hg.continuous.continuousOn
      hg.differentiableOn h2 hR hz2.le hzR
    rw [← hθ, hCε] at h
    refine h.trans (le_trans ?_ hfinal)
    have hB : 0 ≤ (1 + R) ^ 2 := sq_nonneg _
    have hsplit : (C * t ^ (-α)) ^ (1 - θ) * (C * (1 + R) ^ 2 * t ^ (α / 8)) ^ θ =
        C * ((1 + R) ^ 2) ^ θ * t ^ (-α * (1 - θ) + α / 8 * θ) := by
      have hCC : C ^ (1 - θ) * C ^ θ = C := by
        rw [← Real.rpow_add hC, sub_add_cancel, Real.rpow_one]
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg ht0.le _),
        Real.mul_rpow (mul_nonneg hC.le hB) (Real.rpow_nonneg ht0.le _),
        Real.mul_rpow hC.le hB, ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le,
        Real.rpow_add ht0]
      linear_combination (((1 + R) ^ 2) ^ θ * t ^ (-α * (1 - θ)) * t ^ (α / 8 * θ)) * hCC
    rw [hsplit]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC.le) ?_ (Real.rpow_nonneg ht0.le _)
      (by positivity)
    · calc ((1 + R) ^ 2) ^ θ ≤ ((1 + R) ^ 2) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hone (by linarith)
        _ = (1 + R) ^ 2 := Real.rpow_one _
    · refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
      nlinarith [mul_le_mul_of_nonneg_left hθ35 hα.le]

end EinsteinFull

