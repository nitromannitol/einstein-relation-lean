import EinsteinFull.StroockVaradhan.CloseToIdentity

/-!
# The Krylov estimate for coefficients close to the identity

There is `κ₀ > 0`, depending only on the dimension, such that for diffusion matrices `A` with
`|Aᵢⱼ - δᵢⱼ| ≤ ε`, oscillation at most `ω` on small scales, `ε + ω ≤ κ₀`, and drift bounded by
`Λ₂`, there are `λ > 0`, `p ∈ (d/2, ∞)` and `C` such that every solution of the martingale problem
satisfies `|E ∫₀^∞ e^{-λt} F(X_t) dt| ≤ C ‖F‖_p` for continuous compactly supported `F`. The
resolvent facts are supplied by the Gaussian resolvent, as in the uniqueness theorem.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The Krylov estimate for diffusion matrices uniformly close to the identity. -/
theorem exists_krylov_estimate (hd : 0 < d) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ {Λ₂ : ℝ}, 0 ≤ Λ₂ → ∃ lam : ℝ, 0 < lam ∧ ∃ p : ℝ≥0∞, 1 < p ∧ p ≠ ∞ ∧
      (d : ℝ) < 2 * p.toReal ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}, BddCoef A b M →
      ∀ {ε ω : ℝ}, 0 ≤ ε → (∀ y i j, |A y i j - (1 : Mat d) i j| ≤ ε) →
      (∀ y i, |b y i| ≤ Λ₂) → 0 ≤ ω →
      (∀ᶠ n in atTop, ∀ y z, ‖y - z‖ < mollScale n → ∀ i j, |A y i j - A z i j| ≤ ω) →
      ε + ω ≤ κ₀ → ∀ {μ : Measure (Vec d)} {P : Measure (Path d)},
        SolvesMPLaw (External.Draft.svGenerator A b) μ P →
        ∀ {F : Vec d → ℝ}, Continuous F → HasCompactSupport F →
          |occ P lam F| ≤ C * (eLpNorm F p volume).toReal := by
  obtain ⟨K, hK, hD2⟩ := exists_memLp_D2_gaussRes hd
  set p₀ : ℝ := max 4 ((d : ℝ) + 1) with hp₀
  have hp4 : 4 ≤ p₀ := le_max_left _ _
  have hpd : (d : ℝ) + 1 ≤ p₀ := le_max_right _ _
  set C2 : ℝ := 4 * K * p₀ with hC2def
  have hC2 : 0 ≤ C2 := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨1 / ((d : ℝ) * d * C2 + 1), by positivity, fun {Λ₂} hΛ₂ => ?_⟩
  set Pe : ℝ≥0∞ := ENNReal.ofReal p₀ with hPe
  have hp0 : 0 < p₀ := by linarith
  have hPr : Pe.toReal = p₀ := ENNReal.toReal_ofReal hp0.le
  have hP1 : 1 < Pe := by
    rw [hPe, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr (by linarith)
  have hPtop : Pe ≠ ∞ := ENNReal.ofReal_ne_top
  have hPd : (d : ℝ) < 2 * Pe.toReal := by rw [hPr]; linarith
  have hev : ∀ᶠ lam in atTop, (d : ℝ) * (Λ₂ * gradConst lam) ≤ 1 / 4 := by
    have ht := (tendsto_gradConst.const_mul Λ₂).const_mul (d : ℝ)
    rw [mul_zero, mul_zero] at ht
    exact ht.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨lam, hlam, hlam0⟩ := (hev.and (eventually_gt_atTop 0)).exists
  have hq : ENNReal.HolderConjugate (1 - Pe⁻¹)⁻¹ Pe :=
    ENNReal.holderConjugate_iff.mpr (by
      rw [inv_inv]
      exact tsub_add_cancel_of_le (ENNReal.inv_le_one.mpr hP1.le))
  have hfacts := gaussRes_resolventFacts hlam0 hP1 hPtop hPd
    (fun g hg hgc i j => hD2 p₀ hp4 lam hlam0 g hg hgc i j) (C2 := C2)
  refine ⟨lam, hlam0, Pe, hP1, hPtop, hPd, 4 * supConst d Pe.toReal lam,
    by have := supConst_nonneg d Pe.toReal lam; positivity, ?_⟩
  intro A b M h ε ω hε0 hε hb hω0 hω hsmall μ P hP F hF hFc
  refine abs_occ_le_of_resolventFacts (q := (1 - Pe⁻¹)⁻¹) h hP hlam0 hP1.le hPtop hfacts
    (supConst_nonneg _ _ _) (gradConst_nonneg hlam0) hC2 hε0 hε hΛ₂ hb hω0 hω ?_ hF hFc
  have h1 : (d : ℝ) * (d * ((ε + ω) * C2)) ≤ 1 := by
    have hden : 0 < (d : ℝ) * d * C2 + 1 := by positivity
    calc (d : ℝ) * (d * ((ε + ω) * C2)) ≤ d * (d * (1 / ((d : ℝ) * d * C2 + 1) * C2)) := by
          gcongr
      _ = (d : ℝ) * d * C2 / ((d : ℝ) * d * C2 + 1) := by ring
      _ ≤ 1 := by rw [div_le_one hden]; linarith
  linarith

end EinsteinFull.StroockVaradhan
