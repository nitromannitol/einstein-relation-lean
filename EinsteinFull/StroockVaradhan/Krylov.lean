import EinsteinFull.StroockVaradhan.Occupation

/-!
# An occupation bound for diffusion matrices close to the identity

Let `R` be the resolvent of `½ Δ` at `λ > 0` on compactly supported smooth functions, with the
`Lᵖ` bounds `|R g| ≤ C∞ ‖g‖_p`, `‖∂ R g‖_p ≤ C₁ ‖g‖_p`, `‖∂² R g‖_p ≤ C₂ ‖g‖_p`, commuting with
mollification. If the diffusion matrix `a` is within `ε` of the identity and uniformly continuous,
the drift is bounded by `Λ₂`, and `½ d² (ε + ω) C₂ + d Λ₂ C₁ ≤ ¾`, then every solution of the
martingale problem satisfies `|∫₀^∞ e^{-λ t} E F(X_t ⋆ φ) dt| ≤ 4 C∞ ‖F‖_p` for the mollifier `φ`
of a scale on which the oscillation of `a` is at most `ω`.

The argument (Stroock–Varadhan, *Multidimensional Diffusion Processes*, Section 7.1, Krylov's
estimate) is a self-improvement: the a priori bound `|occ(F ⋆ φ)| ≤ ‖φ‖_q ‖F‖_p / λ` is
improved by the resolvent identity applied to `R (g ⋆ φ)`, the commutator of `a` with
mollification being controlled by its oscillation on the scale of the mollifier.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- Properties of the resolvent of `½ Δ` at `λ` on compactly supported smooth functions. -/
structure ResolventFacts (d : ℕ) (lam : ℝ) (p : ℝ≥0∞) (R : (Vec d → ℝ) → Vec d → ℝ)
    (Cinf C1 C2 : ℝ) : Prop where
  boundedC2 : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
    ∃ m, BoundedC2 m (R g)
  eq : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ x,
    lam * R g x - (1 / 2 : ℝ) * ∑ i, D2 (R g) i i x = g x
  sup_le : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ x,
    |R g x| ≤ Cinf * (eLpNorm g p volume).toReal
  memLp_D1 : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ j,
    MemLp (D1 (R g) j) p volume
  D1_le : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ j,
    (eLpNorm (D1 (R g) j) p volume).toReal ≤ C1 * (eLpNorm g p volume).toReal
  memLp_D2 : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ i j,
    MemLp (D2 (R g) i j) p volume
  D2_le : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ i j,
    (eLpNorm (D2 (R g) i j) p volume).toReal ≤ C2 * (eLpNorm g p volume).toReal
  mollify_R : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ n,
    R (mollify n g) = mollify n (R g)
  mollify_D1 : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ n j,
    D1 (R (mollify n g)) j = mollify n (D1 (R g) j)
  mollify_D2 : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ n i j,
    D2 (R (mollify n g)) i j = mollify n (D2 (R g) i j)

section Helpers

theorem BoundedC2.continuous_D1 {u : Vec d → ℝ} {m : ℝ} (hu : BoundedC2 m u) (j : Fin d) :
    Continuous (D1 u j) := by
  have h1 : Continuous (fderiv ℝ u) := hu.1.continuous_fderiv (by simp)
  exact h1.clm_apply continuous_const

theorem BoundedC2.continuous_D2 {u : Vec d → ℝ} {m : ℝ} (hu : BoundedC2 m u) (i j : Fin d) :
    Continuous (D2 u i j) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ u z (unitVector j)) :=
    (hu.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  exact (h1.continuous_fderiv (by simp)).clm_apply continuous_const

/-- A pointwise bound by a multiple of an `Lᵖ` function gives the corresponding norm bound. -/
theorem memLp_toReal_eLpNorm_le {F G : Vec d → ℝ} {p : ℝ≥0∞} (hG : MemLp G p volume)
    (hF : AEStronglyMeasurable F volume) {c : ℝ} (hc : 0 ≤ c) (hFG : ∀ x, |F x| ≤ c * |G x|) :
    MemLp F p volume ∧ (eLpNorm F p volume).toReal ≤ c * (eLpNorm G p volume).toReal := by
  have hle : ∀ᵐ x ∂volume, ‖F x‖ ≤ c * ‖G x‖ :=
    Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hFG x
  refine ⟨hG.of_le_mul hF hle, ?_⟩
  have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hF hle p
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top)
    h1).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

/-- Mollifications of `Lᵖ` functions are continuous and bounded by Hölder's inequality. -/
theorem mollify_memLp_facts {p q : ℝ≥0∞} [q.HolderConjugate p] (hp1 : 1 ≤ p)
    {F : Vec d → ℝ} (hF : MemLp F p volume) (n : ℕ) :
    Continuous (mollify n F) ∧ ∀ x, |mollify n F x| ≤
      (eLpNorm (moll d n) q volume).toReal * (eLpNorm F p volume).toReal := by
  refine ⟨(hasCompactSupport_moll n).continuous_convolution_left _ (continuous_moll n)
    (hF.locallyIntegrable hp1), fun x => ?_⟩
  have hmoll : MemLp (moll d n) q volume :=
    (continuous_moll n).memLp_of_hasCompactSupport (hasCompactSupport_moll n)
  have h := enorm_mollify_le (p := p) (q := q) hF.aestronglyMeasurable n x
  rw [← Real.norm_eq_abs, ← toReal_enorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hmoll.eLpNorm_ne_top hF.eLpNorm_ne_top) h

theorem mollify_sub {p q : ℝ≥0∞} [q.HolderConjugate p] {F G : Vec d → ℝ}
    (hF : MemLp F p volume) (hG : MemLp G p volume) (n : ℕ) :
    mollify n F = mollify n G + mollify n (F - G) := by
  have hmoll : MemLp (moll d n) q volume :=
    (continuous_moll n).memLp_of_hasCompactSupport (hasCompactSupport_moll n)
  have h1 : ConvolutionExists (moll d n) G (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    ConvolutionExists.of_memLp_memLp _ hmoll hG
  have h2 : ConvolutionExists (moll d n) (F - G) (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    ConvolutionExists.of_memLp_memLp _ hmoll (hF.sub hG)
  have h := h1.distrib_add h2
  simp only [add_sub_cancel] at h
  exact h

theorem toReal_eLpNorm_le_add_sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) {F g : Vec d → ℝ}
    (hF : MemLp F p volume) (hg : MemLp g p volume) :
    (eLpNorm g p volume).toReal ≤ (eLpNorm F p volume).toReal +
      (eLpNorm (F - g) p volume).toReal := by
  have h : eLpNorm g p volume ≤ eLpNorm F p volume + eLpNorm (F - g) p volume := by
    have := eLpNorm_sub_le (μ := volume) (f := F) (g := F - g) hp1
    simpa only [sub_sub_cancel] using this
  rw [← ENNReal.toReal_add hF.eLpNorm_ne_top (hF.sub hg).eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hF.eLpNorm_ne_top,
    (hF.sub hg).eLpNorm_ne_top⟩) h

end Helpers

end EinsteinFull.StroockVaradhan
