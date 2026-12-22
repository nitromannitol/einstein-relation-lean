import EinsteinFull.Dec19.WeightedEnergyOnBall

/-!
# Energy inequality for the adjoint equation with the gradient kept

For a solution at one time of the adjoint weak equation, tested against the
square of a smooth compactly supported cutoff, the weighted integral of the
squared gradient is controlled by the pairing of the solution with the right
side and by the weighted integral of the squared solution.
-/

open MeasureTheory
open scoped ENNReal

namespace EinsteinFull
open EinsteinRelation

/-- The energy inequality at one time for the adjoint equation, with the gradient kept. -/
theorem transpose_cutoff_gradient_inequality {d : ℕ}
    (a : Vec d → Mat d) (Λ : ℝ) (hΛ : 0 < Λ) (hEll : IsElliptic Λ a)
    (hc : ∀ j k, Continuous (fun x => a x j k)) (i : Fin d) (ζ : ℂ)
    (U : Set (Vec d)) (φ : Vec d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφU : Function.support φ ⊆ U)
    (u V : Lp ℂ 2 (volume : Measure (Vec d)))
    (G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hu : IsPhysicalH1Graph volume (Or.inl rfl) u G)
    (hweak : ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
      (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) v J →
      (∀ᵐ x ∂volume, x ∉ U → v x = 0) →
      (∫ x, v x * V x) + physicalBilinearForm volume a
        (memLp_complex_elliptic_entry volume a Λ hΛ hEll hc) i 0 0 v J u G -
        ζ * (∫ x, u x * (∑ j, (a x j i : ℂ) * J j x)) = 0) :
    (Λ⁻¹ / 8) * (∫ x, φ x ^ 2 * (∑ j, ‖G j x‖ ^ 2)) ≤
      -(∫ x, (φ x : ℂ) ^ 2 * star (u x) * V x).re +
      (2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 + (d : ℝ) * (2 * Λ ^ 3 + Λ)) *
        ∫ x, (‖ζ‖ ^ 2 * φ x ^ 2 +
          (∑ j, (coordinateDerivative j φ x) ^ 2)) * ‖u x‖ ^ 2 := by
  obtain ⟨hφb, hDφ⟩ := physicalLocalEnergy_cutoff_bounds φ hφ hφc
  have ha := memLp_complex_elliptic_entry volume a Λ hΛ hEll hc
  have hlower : ∀ᵐ x ∂volume, ∀ ξ : Vec d,
      Λ⁻¹ * euclideanSq ξ ≤ dot ξ ((a x).mulVec ξ) :=
    Filter.Eventually.of_forall fun x ξ => ((hEll x).2 ξ).1
  have hA : ∀ x j k, |a x j k| ≤ Λ := fun x j k =>
    Correctors.IsElliptic.entry_abs_le hΛ hEll x j k
  -- The test function is the solution multiplied by the square of the cutoff.
  obtain ⟨v, J, hv, hvr, hJr⟩ := physicalH1Graph_cutoff_test φ hφ hφb hDφ u G hu
  have hvU : ∀ᵐ x ∂volume, x ∉ U → v x = 0 := by
    filter_upwards [hvr] with x hx hxU
    have hz : φ x = 0 := by
      by_contra hn
      exact hxU (hφU hn)
    simp only [hx, hz, Complex.ofReal_zero, zero_pow (two_ne_zero), zero_mul]
  have heq := hweak v J hv hvU
  -- Ellipticity bounds the form from below by a quarter of the weighted gradient.
  have hlow := physicalLocalEnergy_form_lowerBound a ha i Λ⁻¹ Λ (inv_pos.mpr hΛ) hlower
    (Filter.Eventually.of_forall hA) 0 φ hφb hDφ u v G J hvr hJr
  simp only [zero_mul, sub_zero, norm_zero, zero_pow (two_ne_zero), zero_add] at hlow
  have hconst : 2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 2 / Λ⁻¹ =
      2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 := by
    rw [div_inv_eq_mul]
    ring
  rw [hconst] at hlow
  have hVt : (∫ x, v x * V x) = ∫ x, (φ x : ℂ) ^ 2 * star (u x) * V x := by
    refine integral_congr_ae ?_
    filter_upwards [hvr] with x hx
    rw [hx]
  rw [← hVt]
  -- Integrability of the densities involved.
  obtain ⟨hE, -⟩ := physicalLocalEnergy_integrable φ hφb hDφ ζ u G
  obtain ⟨-, hM⟩ := physicalLocalEnergy_integrable φ hφb hDφ ζ u G
  obtain ⟨-, hM0⟩ := physicalLocalEnergy_integrable φ hφb hDφ 0 u G
  simp only [norm_zero, zero_pow (two_ne_zero), zero_mul, zero_add] at hM0
  set T : Vec d → ℂ := fun x => u x * (∑ j, (a x j i : ℂ) * J j x) with hT
  have hTi : Integrable T volume := by
    have h := integrable_finsetSum Finset.univ fun j _ =>
      ((Lp.memLp u).mul' (r := 2) (ha j i)).integrable_mul (Lp.memLp (J j))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hT, Finset.mul_sum, Pi.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  set c1 : ℝ := (d : ℝ) * (2 * Λ ^ 3 + Λ) with hc1
  have hΛ3 : 0 ≤ Λ ^ 3 := by positivity
  -- The cross term takes only an eighth of the weighted gradient.
  have hcross : (ζ * ∫ x, T x).re ≤
      (Λ⁻¹ / 8) * (∫ x, φ x ^ 2 * (∑ j, ‖G j x‖ ^ 2)) +
      c1 * (∫ x, (‖ζ‖ ^ 2 * φ x ^ 2 +
        (∑ j, (coordinateDerivative j φ x) ^ 2)) * ‖u x‖ ^ 2) := by
    have hpt : ∀ᵐ x ∂volume, ‖ζ * T x‖ ≤
        (Λ⁻¹ / 8) * (φ x ^ 2 * (∑ j, ‖G j x‖ ^ 2)) +
        c1 * ((‖ζ‖ ^ 2 * φ x ^ 2 +
          (∑ j, (coordinateDerivative j φ x) ^ 2)) * ‖u x‖ ^ 2) := by
      filter_upwards [ae_all_iff.mpr hJr] with x hJx
      set X : ℝ := ‖ζ‖ * |φ x| * ‖u x‖ with hX
      set Y : Fin d → ℝ := fun j => |φ x| * ‖G j x‖ with hY
      set Z : Fin d → ℝ := fun j => |coordinateDerivative j φ x| * ‖u x‖ with hZ
      have hX0 : 0 ≤ X := by positivity
      have hJn : ∀ j, ‖J j x‖ ≤ |φ x| * Y j + 2 * |φ x| * Z j := by
        intro j
        rw [hJx j]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul, norm_pow, norm_star, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_ofNat, hY, hZ]
        ring
      have h1 : ‖ζ * T x‖ ≤ ∑ j, (Λ * X * Y j + 2 * Λ * X * Z j) := by
        have h2 : ‖∑ j, (a x j i : ℂ) * J j x‖ ≤
            ∑ j, Λ * (|φ x| * Y j + 2 * |φ x| * Z j) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hA x j i) (hJn j) (norm_nonneg _) hΛ.le
        have h3 : ‖ζ * T x‖ ≤
            ‖ζ‖ * ‖u x‖ * ∑ j, Λ * (|φ x| * Y j + 2 * |φ x| * Z j) := by
          simp only [hT, norm_mul]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
        refine h3.trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hX]
        ring
      have h4 : ∀ j, Λ * X * Y j + 2 * Λ * X * Z j ≤
          (Λ⁻¹ / 8) * (Y j) ^ 2 + (2 * Λ ^ 3 + Λ) * X ^ 2 + Λ * (Z j) ^ 2 := by
        intro j
        have h5 : Λ * X * Y j ≤ (Λ⁻¹ / 8) * (Y j) ^ 2 + 2 * Λ ^ 3 * X ^ 2 := by
          have h6 : (Λ⁻¹ / 8) * (Y j) ^ 2 + 2 * Λ ^ 3 * X ^ 2 - Λ * X * Y j =
              (Λ⁻¹ / 8) * (Y j - 4 * Λ ^ 2 * X) ^ 2 := by
            field_simp
            ring
          have h7 : 0 ≤ (Λ⁻¹ / 8) * (Y j - 4 * Λ ^ 2 * X) ^ 2 :=
            mul_nonneg (by positivity) (sq_nonneg _)
          linarith
        have h8 : 2 * Λ * X * Z j ≤ Λ * X ^ 2 + Λ * (Z j) ^ 2 := by
          nlinarith [mul_nonneg hΛ.le (sq_nonneg (X - Z j))]
        linear_combination h5 + h8
      refine h1.trans ((Finset.sum_le_sum fun j _ => h4 j).trans ?_)
      have hY2 : ∑ j, (Y j) ^ 2 = φ x ^ 2 * ∑ j, ‖G j x‖ ^ 2 := by
        simp only [hY, mul_pow, sq_abs, ← Finset.mul_sum]
      have hZ2 : ∑ j, (Z j) ^ 2 = (∑ j, (coordinateDerivative j φ x) ^ 2) * ‖u x‖ ^ 2 := by
        simp only [hZ, mul_pow, sq_abs, ← Finset.sum_mul]
      have hX2 : X ^ 2 = ‖ζ‖ ^ 2 * φ x ^ 2 * ‖u x‖ ^ 2 := by
        simp only [hX, mul_pow, sq_abs]
      have hsum : ∑ j, ((Λ⁻¹ / 8) * (Y j) ^ 2 + (2 * Λ ^ 3 + Λ) * X ^ 2 + Λ * (Z j) ^ 2) =
          (Λ⁻¹ / 8) * (∑ j, (Y j) ^ 2) + (d : ℝ) * ((2 * Λ ^ 3 + Λ) * X ^ 2) +
            Λ * ∑ j, (Z j) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum, hY2, hZ2, hX2, hc1]
      have hS : 0 ≤ (∑ j, (coordinateDerivative j φ x) ^ 2) * ‖u x‖ ^ 2 :=
        mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      have hX20 : 0 ≤ ‖ζ‖ ^ 2 * φ x ^ 2 * ‖u x‖ ^ 2 := by positivity
      have hΛd : Λ ≤ (d : ℝ) * (2 * Λ ^ 3 + Λ) := by
        have hd1 : (1 : ℝ) ≤ d := by
          exact_mod_cast lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
        calc Λ ≤ 2 * Λ ^ 3 + Λ := le_add_of_nonneg_left (by positivity)
          _ = 1 * (2 * Λ ^ 3 + Λ) := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hd1 (by positivity)
      linear_combination mul_le_mul_of_nonneg_right hΛd hS
    have h9 : (ζ * ∫ x, T x).re = ∫ x, (ζ * T x).re := by
      rw [← integral_const_mul]
      exact (Complex.reCLM.integral_comp_comm (hTi.const_mul ζ)).symm
    have h10 : Integrable (fun x => (Λ⁻¹ / 8) * (φ x ^ 2 * (∑ j, ‖G j x‖ ^ 2)) +
        c1 * ((‖ζ‖ ^ 2 * φ x ^ 2 +
          (∑ j, (coordinateDerivative j φ x) ^ 2)) * ‖u x‖ ^ 2)) volume :=
      (hE.const_mul _).add (hM.const_mul _)
    rw [h9, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hE.const_mul _) (hM.const_mul _)]
    refine integral_mono_ae (Complex.reCLM.integrable_comp (hTi.const_mul ζ)) h10 ?_
    filter_upwards [hpt] with x hx
    exact (Complex.re_le_norm _).trans hx
  have hmono : (∫ x, (∑ j, (coordinateDerivative j φ x) ^ 2) * ‖u x‖ ^ 2) ≤
      ∫ x, (‖ζ‖ ^ 2 * φ x ^ 2 +
        (∑ j, (coordinateDerivative j φ x) ^ 2)) * ‖u x‖ ^ 2 := by
    refine integral_mono hM0 hM fun x => ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)
  have hc0 : (0 : ℝ) ≤ 2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 := by positivity
  have h11 := mul_le_mul_of_nonneg_left hmono hc0
  -- Take real parts in the weak equation and combine.
  have h12 := congrArg Complex.re heq
  simp only [Complex.sub_re, Complex.add_re, Complex.zero_re] at h12
  rw [add_mul]
  linarith

end EinsteinFull
