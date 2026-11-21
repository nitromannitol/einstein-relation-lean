import EinsteinFull.StroockVaradhan.GaussResolventCZ

/-!
# Uniqueness for diffusion matrices uniformly close to the identity

There is `κ₀ > 0`, depending only on the dimension, such that the martingale problem for a
diffusion matrix `a` with `|aᵢⱼ - δᵢⱼ| ≤ ε` and oscillation at most `ω` on small scales, with
`ε + ω ≤ κ₀`, and a bounded measurable drift, has at most one solution for each initial law
(Stroock–Varadhan, *Multidimensional Diffusion Processes*, Theorem 7.1.6). The resolvent facts
are supplied by the Gaussian resolvent with `p = max 4 (d + 1)` and `λ` large.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem tendsto_gradConst : Tendsto gradConst atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).mul_const
    (Real.Gamma (1 / 2))).mul_const gaussAbsMean
  rw [zero_mul, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  unfold gradConst
  rw [one_div lam, Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le]

theorem gradConst_antitone {lam lam' : ℝ} (hlam : 0 < lam) (hle : lam ≤ lam') :
    gradConst lam' ≤ gradConst lam := by
  unfold gradConst
  have hΓ : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hE := gaussAbsMean_nonneg
  have h1 : (1 / lam') ^ (1 / 2 : ℝ) ≤ (1 / lam) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (one_div_nonneg.mpr (by linarith)) (one_div_le_one_div_of_le hlam hle)
      (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hΓ.le) hE

/-- Uniqueness for diffusion matrices uniformly close to the identity. -/
theorem exists_uniqueness_of_close_to_identity (hd : 0 < d) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}, BddCoef A b M →
      ∀ {ε Λ₂ ω : ℝ}, 0 ≤ ε → (∀ y i j, |A y i j - (1 : Mat d) i j| ≤ ε) → 0 ≤ Λ₂ →
      (∀ y i, |b y i| ≤ Λ₂) → 0 ≤ ω →
      (∀ᶠ n in atTop, ∀ y z, ‖y - z‖ < mollScale n → ∀ i j, |A y i j - A z i j| ≤ ω) →
      ε + ω ≤ κ₀ → ∀ {μ : Measure (Vec d)} {P Q : Measure (Path d)},
        SolvesMPLaw (External.Draft.svGenerator A b) μ P →
        SolvesMPLaw (External.Draft.svGenerator A b) μ Q → P = Q := by
  obtain ⟨K, hK, hD2⟩ := exists_memLp_D2_gaussRes hd
  set p₀ : ℝ := max 4 ((d : ℝ) + 1) with hp₀
  have hp4 : 4 ≤ p₀ := le_max_left _ _
  have hpd : (d : ℝ) + 1 ≤ p₀ := le_max_right _ _
  set C2 : ℝ := 4 * K * p₀ with hC2def
  have hC2 : 0 ≤ C2 := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨1 / ((d : ℝ) * d * C2 + 1), by positivity, ?_⟩
  intro A b M h ε Λ₂ ω hε0 hε hΛ₂ hb hω0 hω hsmall μ P Q hP hQ
  set Pe : ℝ≥0∞ := ENNReal.ofReal p₀ with hPe
  have hp0 : 0 < p₀ := by linarith
  have hPr : Pe.toReal = p₀ := ENNReal.toReal_ofReal hp0.le
  have hP1 : 1 < Pe := by
    rw [hPe, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr (by linarith)
  have hPtop : Pe ≠ ∞ := ENNReal.ofReal_ne_top
  have hPd : (d : ℝ) < 2 * Pe.toReal := by rw [hPr]; linarith
  have hq : ENNReal.HolderConjugate (1 - Pe⁻¹)⁻¹ Pe :=
    ENNReal.holderConjugate_iff.mpr (by
      rw [inv_inv]
      exact tsub_add_cancel_of_le (ENNReal.inv_le_one.mpr hP1.le))
  -- choose λ
  have hev : ∀ᶠ lam in atTop, (d : ℝ) * (Λ₂ * gradConst lam) ≤ 1 / 4 := by
    have ht := (tendsto_gradConst.const_mul Λ₂).const_mul (d : ℝ)
    rw [mul_zero, mul_zero] at ht
    exact ht.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨lam, hlam, hlam0⟩ := (hev.and (eventually_gt_atTop 0)).exists
  refine eq_of_resolventFacts (q := (1 - Pe⁻¹)⁻¹) h hlam0 hP1.le hPtop hε0 hε hΛ₂ hb hω0 hω
    (fun n => ?_) hP hQ
  have hlamn : 0 < lam + n := by positivity
  refine ⟨gaussRes (lam + n), supConst d Pe.toReal (lam + n), gradConst (lam + n), C2,
    gaussRes_resolventFacts hlamn hP1 hPtop hPd (fun g hg hgc i j => ?_),
    supConst_nonneg _ _ _, gradConst_nonneg hlamn, hC2, ?_⟩
  · exact hD2 p₀ hp4 (lam + n) hlamn g hg hgc i j
  · have h1 : (d : ℝ) * (d * ((ε + ω) * C2)) ≤ 1 := by
      have hden : 0 < (d : ℝ) * d * C2 + 1 := by positivity
      calc (d : ℝ) * (d * ((ε + ω) * C2)) ≤ d * (d * (1 / ((d : ℝ) * d * C2 + 1) * C2)) := by
            gcongr
        _ = (d : ℝ) * d * C2 / ((d : ℝ) * d * C2 + 1) := by ring
        _ ≤ 1 := by rw [div_le_one hden]; linarith
    have h2 : (d : ℝ) * (Λ₂ * gradConst (lam + n)) ≤ 1 / 4 := by
      refine le_trans ?_ hlam
      gcongr
      exact gradConst_antitone hlam0 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    linarith

end EinsteinFull.StroockVaradhan
