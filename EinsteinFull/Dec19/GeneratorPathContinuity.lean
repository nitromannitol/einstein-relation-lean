import EinsteinFull.Calculus.C18PhysicalEvolutionSmoothing

/-!
# Continuity in time of generator images and gradients along physical orbits

At positive times the orbit of a physical evolution lies in the generator domain. Any choice
of generator images and weak gradients along the orbit is then continuous in `L²`: the generator
image at time `s` is the evolution of a fixed generator image at an earlier time, and the weak
gradient of a difference of two orbit points is controlled by the energy estimate.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace EinsteinFull
open EinsteinRelation

section Abstract

variable {d : ℕ}

/-- Weak gradients of a difference are the differences of the weak gradients. -/
private theorem gpc_physicalH1_sub
    {u v : Lp ℂ 2 (volume : Measure (Vec d))}
    {G H : Fin d → Lp ℂ 2 (volume : Measure (Vec d))}
    (hu : IsPhysicalH1Graph volume (Or.inl rfl) u G)
    (hv : IsPhysicalH1Graph volume (Or.inl rfl) v H) :
    IsPhysicalH1Graph volume (Or.inl rfl) (u - v) (fun j => G j - H j) := by
  have hneg {j : Fin d} {f g : Vec d → ℝ}
      (h : HasWeakPartialDerivative Set.univ j f g) :
      HasWeakPartialDerivative Set.univ j (fun x => -f x) (fun x => -g x) := by
    refine ⟨fun x hx => (h.1 x hx).neg, fun x hx => (h.2.1 x hx).neg, ?_⟩
    intro φ hφ
    simp only [neg_mul, integral_neg, h.2.2 φ hφ]
  apply (isPhysicalH1Graph_iff_representatives volume (Or.inl rfl) _ _
    (fun x => u x - v x) (fun j x => G j x - H j x)
    (Lp.coeFn_sub _ _) (fun _ => Lp.coeFn_sub _ _)).mpr
  constructor
  · intro j
    simpa only [sub_eq_add_neg, Complex.add_re, Complex.neg_re] using
      Correctors.hasWeakPartialDerivative_add (hu.1 j) (hneg (hv.1 j))
  · intro j
    simpa only [sub_eq_add_neg, Complex.add_im, Complex.neg_im] using
      Correctors.hasWeakPartialDerivative_add (hu.2 j) (hneg (hv.2 j))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ℝ≥0 → E →L[ℂ] E} {Gen : E → E → Prop}

/-- The generator graph of a semigroup is closed under differences. -/
private theorem gpc_gen_sub (hP : S5Semigroup P Gen) {f g u v : E}
    (hfg : Gen f g) (huv : Gen u v) : Gen (f - u) (g - v) := by
  apply (hP.gen _ _).mp
  have h := ((hP.gen _ _).mpr hfg).sub ((hP.gen _ _).mpr huv)
  convert h using 1
  ext t
  simp only [map_sub, smul_sub]
  module

/-- The generator of a semigroup is single valued. -/
private theorem gpc_gen_unique (hP : S5Semigroup P Gen) {f g h : E}
    (hg : Gen f g) (hh : Gen f h) : g = h :=
  tendsto_nhds_unique ((hP.gen _ _).mpr hg) ((hP.gen _ _).mpr hh)

/-- Any choice of generator images along a positive-time orbit is continuous. -/
private theorem gpc_gen_continuousOn (hP : S5Semigroup P Gen) (f : E) (g : ℝ → E)
    (hg : ∀ s : ℝ, 0 < s → Gen (P s.toNNReal f) (g s)) :
    ContinuousOn g (Ioi 0) := by
  intro s₀ hs₀
  have hs₀ : (0 : ℝ) < s₀ := hs₀
  apply ContinuousAt.continuousWithinAt
  set h : ℝ := s₀ / 2 with hh
  have hh0 : 0 < h := by positivity
  have hcont : Continuous (fun s : ℝ => P (s - h).toNNReal (g h)) :=
    (hP.cont (g h)).comp (continuous_real_toNNReal.comp (continuous_sub_right h))
  apply hcont.continuousAt.congr
  have hmem : Ioi h ∈ 𝓝 s₀ := Ioi_mem_nhds (by rw [hh]; linarith)
  filter_upwards [hmem] with s hs
  have hs : h < s := hs
  have hgen := hP.map_gen (hg h hh0) (s - h).toNNReal
  have hadd : (s - h).toNNReal + h.toNNReal = s.toNNReal := by
    rw [← Real.toNNReal_add (by linarith) hh0.le]
    congr 1
    ring
  have horbit : P (s - h).toNNReal (P h.toNNReal f) = P s.toNNReal f := by
    rw [← ContinuousLinearMap.comp_apply, ← hP.add, hadd]
  rw [horbit] at hgen
  exact gpc_gen_unique hP hgen (hg s (by linarith))

end Abstract

/-- For a semigroup on physical `L²` whose generator pairs satisfy a quadratic gradient bound,
any choice of generator images and of weak gradients along a positive-time orbit is
continuous in time. -/
theorem generator_paths_continuous_of_gradient_bound {d : ℕ}
    {P : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Vec d))}
    {Gen : Lp ℂ 2 (volume : Measure (Vec d)) → Lp ℂ 2 (volume : Measure (Vec d)) → Prop}
    (hP : S5Semigroup P Gen) (C₁ C₂ : ℝ)
    (hbound : ∀ u g, Gen u g → ∃ H : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
      IsPhysicalH1Graph volume (Or.inl rfl) u H ∧
      (∑ j, ‖H j‖ ^ 2) ≤ C₁ * ‖u‖ * ‖g‖ + C₂ * ‖u‖ ^ 2)
    (f : Lp ℂ 2 (volume : Measure (Vec d)))
    (g : ℝ → Lp ℂ 2 (volume : Measure (Vec d)))
    (G : ℝ → Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hg : ∀ s : ℝ, 0 < s → Gen (P s.toNNReal f) (g s))
    (hG : ∀ s : ℝ, 0 < s → IsPhysicalH1Graph volume (Or.inl rfl) (P s.toNNReal f) (G s)) :
    ContinuousOn g (Ioi 0) ∧ ∀ j, ContinuousOn (fun s => G s j) (Ioi 0) := by
  have hgc := gpc_gen_continuousOn hP f g hg
  refine ⟨hgc, fun j s₀ hs₀ => ?_⟩
  have hs₀ : (0 : ℝ) < s₀ := hs₀
  apply ContinuousAt.continuousWithinAt
  let u : ℝ → Lp ℂ 2 (volume : Measure (Vec d)) := fun s => P s.toNNReal f
  have hu : Continuous u := (hP.cont f).comp continuous_real_toNNReal
  have hgat : ContinuousAt g s₀ := hgc.continuousAt (Ioi_mem_nhds hs₀)
  have hb : ∀ᶠ s in 𝓝 s₀, ‖G s j - G s₀ j‖ ^ 2 ≤
      C₁ * ‖u s - u s₀‖ * ‖g s - g s₀‖ + C₂ * ‖u s - u s₀‖ ^ 2 := by
    filter_upwards [Ioi_mem_nhds hs₀] with s hs
    have hs : (0 : ℝ) < s := hs
    obtain ⟨H, hH, hHb⟩ := hbound _ _ (gpc_gen_sub hP (hg s hs) (hg s₀ hs₀))
    have he := physicalH1Graph_gradient_unique volume (Or.inl rfl) (u s - u s₀)
      H (fun k => G s k - G s₀ k) hH (gpc_physicalH1_sub (hG s hs) (hG s₀ hs₀))
    rw [he] at hHb
    exact (Finset.single_le_sum (fun k _ => sq_nonneg ‖G s k - G s₀ k‖)
      (Finset.mem_univ j)).trans hHb
  have hlimu : Tendsto (fun s => ‖u s - u s₀‖) (𝓝 s₀) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((hu.tendsto s₀).sub (tendsto_const_nhds (x := u s₀))).norm
  have hlimg : Tendsto (fun s => ‖g s - g s₀‖) (𝓝 s₀) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((hgat.tendsto).sub (tendsto_const_nhds (x := g s₀))).norm
  have hlim : Tendsto (fun s => C₁ * ‖u s - u s₀‖ * ‖g s - g s₀‖ + C₂ * ‖u s - u s₀‖ ^ 2)
      (𝓝 s₀) (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_add] using
      ((hlimu.const_mul C₁).mul hlimg).add ((hlimu.pow 2).const_mul C₂)
  have hsquare := squeeze_zero' (Eventually.of_forall fun s => sq_nonneg ‖G s j - G s₀ j‖)
    hb hlim
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsquare
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- At positive times the time derivative and the spatial gradient of both physical
evolutions depend continuously on time in `L²`. -/
theorem physical_evolution_generator_paths_continuous
    {d : ℕ} {Λ : ℝ} {M : ℕ → ℝ} {ω : FieldPair d} {i : Fin d} {ζ : ℂ}
    {P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Vec d))}
    (hΛ : 1 ≤ Λ) (hell : IsElliptic Λ ω.1) (hsmooth : IsSmoothWithBounds M ω)
    (hP : IsPhysicalComplexSemigroup ω.1 i ζ P)
    (hPdag : IsPhysicalComplexTransposeSemigroup ω.1 i ζ P Pdag)
    (f : Lp ℂ 2 (volume : Measure (Vec d))) :
    (∀ (g : ℝ → Lp ℂ 2 (volume : Measure (Vec d)))
      (G : ℝ → Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      (∀ s : ℝ, 0 < s → IsPhysicalComplexGeneratorPair ω.1 i ζ (P s.toNNReal f) (g s)) →
      (∀ s : ℝ, 0 < s → IsPhysicalH1Graph volume (Or.inl rfl) (P s.toNNReal f) (G s)) →
      ContinuousOn g (Ioi 0) ∧ ∀ j, ContinuousOn (fun s => G s j) (Ioi 0)) ∧
    (∀ (g : ℝ → Lp ℂ 2 (volume : Measure (Vec d)))
      (G : ℝ → Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      (∀ s : ℝ, 0 < s →
        IsPhysicalComplexTransposeGeneratorPair ω.1 i ζ (Pdag s.toNNReal f) (g s)) →
      (∀ s : ℝ, 0 < s → IsPhysicalH1Graph volume (Or.inl rfl) (Pdag s.toNNReal f) (G s)) →
      ContinuousOn g (Ioi 0) ∧ ∀ j, ContinuousOn (fun s => G s j) (Ioi 0)) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have ha := memLp_complex_elliptic_entry volume ω.1 Λ hΛ0 hell
    (fun j k => (hsmooth.1.1 j k).continuous)
  have hA : ∀ᵐ x ∂(volume : Measure (Vec d)), S5Elliptic (ω.1 x) Λ :=
    Filter.Eventually.of_forall (s5Elliptic_of_isElliptic hΛ hell)
  have hS : S5Semigroup P (IsPhysicalComplexGeneratorPair ω.1 i ζ) :=
    ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2⟩
  have hSdag : S5Semigroup Pdag (IsPhysicalComplexTransposeGeneratorPair ω.1 i ζ) :=
    ⟨hPdag.1, hPdag.2.1, hPdag.2.2.1, hPdag.2.2.2.1⟩
  refine ⟨fun g G hg hG => ?_, fun g G hg hG => ?_⟩
  · exact generator_paths_continuous_of_gradient_bound hS (4 * Λ)
      (4 * ((d : ℝ) + 1) ^ 2 * Λ ^ 4 * ‖ζ‖ ^ 2)
      (fun u g hug => by
        obtain ⟨H, hH, hb⟩ :=
          Blueprint.physical_complex_generator_gradient_bound ω.1 i ζ ha hΛ0 hA hug
        exact ⟨H, hH, by linarith⟩)
      f g G hg hG
  · exact generator_paths_continuous_of_gradient_bound hSdag (4 * Λ)
      (4 * ((d : ℝ) + 1) ^ 2 * Λ ^ 4 * ‖ζ‖ ^ 2)
      (fun u g hug => by
        obtain ⟨H, hH, hb⟩ :=
          Blueprint.physical_complex_transpose_generator_gradient_bound ω.1 i ζ ha hΛ0 hA hug
        exact ⟨H, hH, by linarith⟩)
      f g G hg hG

end EinsteinFull
