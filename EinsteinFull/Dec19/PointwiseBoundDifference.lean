import EinsteinFull.Dec19.PointwiseBoundInBall
import EinsteinFull.Dec19.WeightedEnergyDifference

/-!
# Pointwise bound for the difference of two evolutions

Two smooth elliptic fields which agree on a ball of radius `ρ`, and two data
which agree there, give evolutions whose difference is bounded in the ball of
radius `ρ/8` by `C K exp (C ‖ζ‖² t - c ρ² / t)`, where `K` bounds the difference
in the larger ball up to time `t`.

The continuity in time of the generator and of the gradient along each
evolution is a hypothesis here.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace EinsteinFull

open EinsteinRelation

variable {d : ℕ}

/-- Pointwise bound in a ball for the difference of the forward evolutions of two
smooth elliptic fields which agree on the ball, with data agreeing there. -/
theorem pointwise_bound_difference_on_ball (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ)
    (hΛ1 : 1 ≤ Λ)
    (hpaths : ∀ (M : ℕ → ℝ) (ω : FieldPair d), IsElliptic Λ ω.1 → IsSmoothWithBounds M ω →
      ∀ (i : Fin d) (ζ : ℂ)
        (P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
          Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalComplexSemigroup ω.1 i ζ P →
      IsPhysicalComplexTransposeSemigroup ω.1 i ζ P Pdag →
      ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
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
        ContinuousOn g (Ioi 0) ∧ ∀ j, ContinuousOn (fun s => G s j) (Ioi 0))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (M M' : ℕ → ℝ) (ω ω' : FieldPair d),
      IsElliptic Λ ω.1 → IsElliptic Λ ω'.1 →
      IsSmoothWithBounds M ω → IsSmoothWithBounds M' ω' →
    ∀ (i : Fin d) (ζ : ℂ)
      (P Pdag P' Pdag' : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalComplexSemigroup ω.1 i ζ P →
      IsPhysicalComplexTransposeSemigroup ω.1 i ζ P Pdag →
      IsPhysicalComplexSemigroup ω'.1 i ζ P' →
      IsPhysicalComplexTransposeSemigroup ω'.1 i ζ P' Pdag' →
    ∀ (x₀ : Vec d) (ρ K : ℝ) (t : ℝ≥0), 0 < ρ → 0 < t → 0 ≤ K →
      (∀ y, euclideanNorm (y - x₀) < ρ → ω.1 y = ω'.1 y) →
    ∀ (f f' : Lp ℂ 2 (volume : Measure (Vec d))),
      (∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → f y = f' y) →
      (∀ s : ℝ≥0, s ≤ t → ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ →
        ‖P s f y - P' s f' y‖ ≤ K) →
      ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ / 8 →
        ‖P t f y - P' t f' y‖ ≤
          C * K * Real.exp (C * ‖ζ‖ ^ 2 * t - c * (ρ ^ 2 / t)) := by
  have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  have hd1 : 1 ≤ d := le_trans one_le_two hd
  obtain ⟨C, c, hC, hc0, h⟩ := pointwise_bound_in_ball d hd Λ hΛ1
  refine ⟨C, c, hC, hc0, ?_⟩
  intro M M' ω ω' hE hE' hS hS' i ζ P Pdag P' Pdag' hP hPd hP' hPd' x₀ ρ K t hρ ht hK hab
    f f' hff hbound
  have hca : ∀ j k, Continuous (fun x => ω.1 x j k) := fun j k => (hS.1.1 j k).continuous
  have hcb : ∀ j k, Continuous (fun x => ω'.1 x j k) := fun j k => (hS'.1.1 j k).continuous
  have hsg : S5Semigroup P (IsPhysicalComplexGeneratorPair ω.1 i ζ) :=
    ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2⟩
  have hsg' : S5Semigroup P' (IsPhysicalComplexGeneratorPair ω'.1 i ζ) :=
    ⟨hP'.1, hP'.2.1, hP'.2.2.1, hP'.2.2.2⟩
  have horb := fun s hs => S5Semigroup.hasDerivAt_orbit_of_positive_generator hsg
    (fun g r hr => (c18_physical_positive_time_generator_pairs hΛ1 hE hS hP hPd g r hr).1)
    f s hs
  have horb' := fun s hs => S5Semigroup.hasDerivAt_orbit_of_positive_generator hsg'
    (fun g r hr => (c18_physical_positive_time_generator_pairs hΛ1 hE' hS' hP' hPd' g r hr).1)
    f' s hs
  choose! g hgen hder using horb
  choose! g' hgen' hder' using horb'
  have hpair := hgen
  have hpair' := hgen'
  choose! Gf hGf heq using hgen
  choose! Gf' hGf' heq' using hgen'
  have hcont := (hpaths M ω hE hS i ζ P Pdag hP hPd f).1 g Gf hpair hGf
  have hcont' := (hpaths M' ω' hE' hS' i ζ P' Pdag' hP' hPd' f').1 g' Gf' hpair' hGf'
  have hIoc : Ioc (0 : ℝ) t ⊆ Ioi 0 := Ioc_subset_Ioi_self
  set w : ℝ → Lp ℂ 2 (volume : Measure (Vec d)) :=
    fun s => P s.toNNReal f - P' s.toNNReal f' with hw
  have hwt : ∀ᵐ y ∂volume, w t y = P t f y - P' t f' y := by
    have : w t = P t f - P' t f' := by simp only [hw, Real.toNNReal_coe]
    rw [this]
    exact Lp.coeFn_sub _ _
  have hwc : Continuous w := ((hsg.cont f).comp continuous_real_toNNReal).sub
    ((hsg'.cont f').comp continuous_real_toNNReal)
  have main := h ω.1 hE hca i ζ x₀ ρ t K hρ (NNReal.coe_pos.mpr ht) hK w (fun s => g s - g' s)
    (fun s j => Gf s j - Gf' s j) hwc.continuousOn
    (fun s hs => (hder s hs.1).sub (hder' s hs.1))
    ((hcont.1.mono hIoc).sub (hcont'.1.mono hIoc))
    (by
      have h0 : w 0 = f - f' := by
        simp only [hw, Real.toNNReal_zero, hsg.zero, hsg'.zero, ContinuousLinearMap.id_apply]
      rw [h0]
      filter_upwards [hff, Lp.coeFn_sub f f'] with y h1 h2 hy
      rw [h2, Pi.sub_apply, h1 hy, sub_self])
    (fun s hs => physicalH1Graph_sub (hGf s hs.1) (hGf' s hs.1))
    (fun j => ((hcont.2 j).mono hIoc).sub ((hcont'.2 j).mono hIoc))
    (fun s hs v J hv hvU => difference_weak_equation hΛ hd1 ω.1 ω'.1 hE hE' hca hcb i ζ
      x₀ ρ hab (P s.toNNReal f) (P' s.toNNReal f') (g s) (g' s) (Gf s) (Gf' s)
      (heq s hs.1) (heq' s hs.1) v J hv hvU)
    (fun s hs => by
      have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      filter_upwards [hbound s.toNNReal hst,
        Lp.coeFn_sub (P s.toNNReal f) (P' s.toNNReal f')] with y h1 h2 hy
      simp only [hw]
      rw [h2, Pi.sub_apply]
      exact h1 hy)
  filter_upwards [main, hwt] with y hy hyw hyn
  rw [← hyw]
  exact hy hyn

/-- Pointwise bound in a ball for the difference of the transpose evolutions of
two smooth elliptic fields which agree on the ball, with data agreeing there. -/
theorem transpose_pointwise_bound_difference_on_ball (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ)
    (hΛ1 : 1 ≤ Λ)
    (hpaths : ∀ (M : ℕ → ℝ) (ω : FieldPair d), IsElliptic Λ ω.1 → IsSmoothWithBounds M ω →
      ∀ (i : Fin d) (ζ : ℂ)
        (P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
          Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalComplexSemigroup ω.1 i ζ P →
      IsPhysicalComplexTransposeSemigroup ω.1 i ζ P Pdag →
      ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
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
        ContinuousOn g (Ioi 0) ∧ ∀ j, ContinuousOn (fun s => G s j) (Ioi 0))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (M M' : ℕ → ℝ) (ω ω' : FieldPair d),
      IsElliptic Λ ω.1 → IsElliptic Λ ω'.1 →
      IsSmoothWithBounds M ω → IsSmoothWithBounds M' ω' →
    ∀ (i : Fin d) (ζ : ℂ)
      (P Pdag P' Pdag' : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalComplexSemigroup ω.1 i ζ P →
      IsPhysicalComplexTransposeSemigroup ω.1 i ζ P Pdag →
      IsPhysicalComplexSemigroup ω'.1 i ζ P' →
      IsPhysicalComplexTransposeSemigroup ω'.1 i ζ P' Pdag' →
    ∀ (x₀ : Vec d) (ρ K : ℝ) (t : ℝ≥0), 0 < ρ → 0 < t → 0 ≤ K →
      (∀ y, euclideanNorm (y - x₀) < ρ → ω.1 y = ω'.1 y) →
    ∀ (f f' : Lp ℂ 2 (volume : Measure (Vec d))),
      (∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → f y = f' y) →
      (∀ s : ℝ≥0, s ≤ t → ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ →
        ‖Pdag s f y - Pdag' s f' y‖ ≤ K) →
      ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ / 8 →
        ‖Pdag t f y - Pdag' t f' y‖ ≤
          C * K * Real.exp (C * ‖ζ‖ ^ 2 * t - c * (ρ ^ 2 / t)) := by
  have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  have hd1 : 1 ≤ d := le_trans one_le_two hd
  obtain ⟨C, c, hC, hc0, h⟩ := transpose_pointwise_bound_in_ball d hd Λ hΛ1
  refine ⟨C, c, hC, hc0, ?_⟩
  intro M M' ω ω' hE hE' hS hS' i ζ P Pdag P' Pdag' hP hPd hP' hPd' x₀ ρ K t hρ ht hK hab
    f f' hff hbound
  have hca : ∀ j k, Continuous (fun x => ω.1 x j k) := fun j k => (hS.1.1 j k).continuous
  have hcb : ∀ j k, Continuous (fun x => ω'.1 x j k) := fun j k => (hS'.1.1 j k).continuous
  have hsg : S5Semigroup Pdag (IsPhysicalComplexTransposeGeneratorPair ω.1 i ζ) :=
    ⟨hPd.1, hPd.2.1, hPd.2.2.1, hPd.2.2.2.1⟩
  have hsg' : S5Semigroup Pdag' (IsPhysicalComplexTransposeGeneratorPair ω'.1 i ζ) :=
    ⟨hPd'.1, hPd'.2.1, hPd'.2.2.1, hPd'.2.2.2.1⟩
  have horb := fun s hs => S5Semigroup.hasDerivAt_orbit_of_positive_generator hsg
    (fun g r hr => (c18_physical_positive_time_generator_pairs hΛ1 hE hS hP hPd g r hr).2)
    f s hs
  have horb' := fun s hs => S5Semigroup.hasDerivAt_orbit_of_positive_generator hsg'
    (fun g r hr => (c18_physical_positive_time_generator_pairs hΛ1 hE' hS' hP' hPd' g r hr).2)
    f' s hs
  choose! g hgen hder using horb
  choose! g' hgen' hder' using horb'
  have hpair := hgen
  have hpair' := hgen'
  choose! Gf hGf heq using hgen
  choose! Gf' hGf' heq' using hgen'
  have hcont := (hpaths M ω hE hS i ζ P Pdag hP hPd f).2 g Gf hpair hGf
  have hcont' := (hpaths M' ω' hE' hS' i ζ P' Pdag' hP' hPd' f').2 g' Gf' hpair' hGf'
  have hIoc : Ioc (0 : ℝ) t ⊆ Ioi 0 := Ioc_subset_Ioi_self
  set w : ℝ → Lp ℂ 2 (volume : Measure (Vec d)) :=
    fun s => Pdag s.toNNReal f - Pdag' s.toNNReal f' with hw
  have hwt : ∀ᵐ y ∂volume, w t y = Pdag t f y - Pdag' t f' y := by
    have : w t = Pdag t f - Pdag' t f' := by simp only [hw, Real.toNNReal_coe]
    rw [this]
    exact Lp.coeFn_sub _ _
  have hwc : Continuous w := ((hsg.cont f).comp continuous_real_toNNReal).sub
    ((hsg'.cont f').comp continuous_real_toNNReal)
  have main := h ω.1 hE hca i ζ x₀ ρ t K hρ (NNReal.coe_pos.mpr ht) hK w (fun s => g s - g' s)
    (fun s j => Gf s j - Gf' s j) hwc.continuousOn
    (fun s hs => (hder s hs.1).sub (hder' s hs.1))
    ((hcont.1.mono hIoc).sub (hcont'.1.mono hIoc))
    (by
      have h0 : w 0 = f - f' := by
        simp only [hw, Real.toNNReal_zero, hsg.zero, hsg'.zero, ContinuousLinearMap.id_apply]
      rw [h0]
      filter_upwards [hff, Lp.coeFn_sub f f'] with y h1 h2 hy
      rw [h2, Pi.sub_apply, h1 hy, sub_self])
    (fun s hs => physicalH1Graph_sub (hGf s hs.1) (hGf' s hs.1))
    (fun j => ((hcont.2 j).mono hIoc).sub ((hcont'.2 j).mono hIoc))
    (fun s hs v J hv hvU => difference_transpose_weak_equation hΛ hd1 ω.1 ω'.1 hE hE' hca
      hcb i ζ x₀ ρ hab (Pdag s.toNNReal f) (Pdag' s.toNNReal f') (g s) (g' s) (Gf s) (Gf' s)
      (heq s hs.1) (heq' s hs.1) v J hv hvU)
    (fun s hs => by
      have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      filter_upwards [hbound s.toNNReal hst,
        Lp.coeFn_sub (Pdag s.toNNReal f) (Pdag' s.toNNReal f')] with y h1 h2 hy
      simp only [hw]
      rw [h2, Pi.sub_apply]
      exact h1 hy)
  filter_upwards [main, hwt] with y hy hyw hyn
  rw [← hyw]
  exact hy hyn

end EinsteinFull
