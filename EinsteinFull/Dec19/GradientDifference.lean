import EinsteinFull.Dec19.PointwiseBoundDifference
import EinsteinFull.Dec19.AdjointForwardData
import EinsteinFull.Dec19.AdjointBoundedData

/-!
# Gradient of the difference of two evolutions in a unit ball

Two fields agree on a ball of radius `ρ`, and so do two data. The data lie in
the domains of the generators, and the data and the generator values are bounded
by `M`. Then at every time `t ≥ 0` the difference of the gradients in the unit
ball has `L²` norm at most `C M exp (C ‖ζ‖² t - c ρ² / (1 + t))`.

The argument is static: at each time the difference solves an equation in the
ball whose right side is the difference of the two bounded time derivatives.

For the transpose equation the cutoff inequality which keeps the gradient is a
hypothesis here.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace EinsteinFull

open EinsteinRelation

variable {d : ℕ}

/-- The inequality at one time for the adjoint equation, with the gradient kept. -/
def TransposeCutoffGradientInequality (d : ℕ) (Λ : ℝ) (hΛ : 0 < Λ) : Prop :=
  ∀ (a : Vec d → Mat d) (hEll : IsElliptic Λ a)
    (hc : ∀ j k, Continuous (fun x => a x j k)) (i : Fin d) (ζ : ℂ)
    (U : Set (Vec d)) (φ : Vec d → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → Function.support φ ⊆ U →
  ∀ (u V : Lp ℂ 2 (volume : Measure (Vec d)))
    (G : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
    IsPhysicalH1Graph volume (Or.inl rfl) u G →
    (∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
      (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) v J →
      (∀ᵐ x ∂volume, x ∉ U → v x = 0) →
      (∫ x, v x * V x) + physicalBilinearForm volume a
        (memLp_complex_elliptic_entry volume a Λ hΛ hEll hc) i 0 0 v J u G -
        ζ * (∫ x, u x * (∑ j, (a x j i : ℂ) * J j x)) = 0) →
    (Λ⁻¹ / 8) * (∫ x, φ x ^ 2 * (∑ j, ‖G j x‖ ^ 2)) ≤
      -(∫ x, (φ x : ℂ) ^ 2 * star (u x) * V x).re +
      (2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 + (d : ℝ) * (2 * Λ ^ 3 + Λ)) *
        ∫ x, (‖ζ‖ ^ 2 * φ x ^ 2 +
          (∑ j, (coordinateDerivative j φ x) ^ 2)) * ‖u x‖ ^ 2

/-- The inequality for all cutoffs supported in the ball of radius three. -/
private def CutoffBound (c0 K : ℝ) (ζ : ℂ) (z : Vec d)
    (u V : Lp ℂ 2 (volume : Measure (Vec d)))
    (G : Fin d → Lp ℂ 2 (volume : Measure (Vec d))) : Prop :=
  ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    Function.support φ ⊆ {y | euclideanNorm (y - z) < 3} →
    c0 * (∫ x, φ x ^ 2 * (∑ j, ‖G j x‖ ^ 2)) ≤
      -(∫ x, (φ x : ℂ) ^ 2 * star (u x) * V x).re +
      K * ∫ x, (‖ζ‖ ^ 2 * φ x ^ 2 +
        (∑ j, (coordinateDerivative j φ x) ^ 2)) * ‖u x‖ ^ 2

private theorem gradDiff_continuous_norm (z : Vec d) :
    Continuous fun y : Vec d => euclideanNorm (y - z) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private theorem gradDiff_volume_ball (z : Vec d) (r : ℝ) :
    volume {y : Vec d | euclideanNorm (y - z) < r} =
      volume {y : Vec d | euclideanNorm y < r} := by
  have h : {y : Vec d | euclideanNorm (y - z) < r} =
      (fun y => y + -z) ⁻¹' {y : Vec d | euclideanNorm y < r} := by
    ext y
    simp [sub_eq_add_neg]
  rw [h, measure_preimage_add_right]

private theorem gradDiff_volume_ball_lt_top (z : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    volume {y : Vec d | euclideanNorm (y - z) < r} < ∞ := by
  exact lt_of_le_of_lt (volume_euclidean_ball_le z hr) ENNReal.ofReal_lt_top

/-- The squared gradient in the unit ball, from the inequality with cutoffs and
bounds for the solution and the right side in the ball of radius three. -/
private theorem gradDiff_static (d : ℕ) (c0 K : ℝ) (hc0 : 0 < c0) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (ζ : ℂ) (z : Vec d) (u V : Lp ℂ 2 (volume : Measure (Vec d)))
      (G : Fin d → Lp ℂ 2 (volume : Measure (Vec d))) (M1 M2 : ℝ), 0 ≤ M1 → 0 ≤ M2 →
      (∀ᵐ y ∂volume, euclideanNorm (y - z) < 3 → ‖u y‖ ≤ M1) →
      (∀ᵐ y ∂volume, euclideanNorm (y - z) < 3 → ‖V y‖ ≤ M2) →
      CutoffBound c0 K ζ z u V G →
      (∫ y in {y | euclideanNorm (y - z) < 1}, ∑ j, ‖G j y‖ ^ 2) ≤
        C * (M1 * M2 + (1 + ‖ζ‖ ^ 2) * M1 ^ 2) := by
  obtain ⟨B, hB, hcut⟩ := exists_physical_euclidean_cutoff d
  set W : ℝ := volume.real {y : Vec d | euclideanNorm y < 3} with hW
  have hW0 : 0 ≤ W := measureReal_nonneg
  set C : ℝ := c0⁻¹ * W * (1 + K * (1 + d * B ^ 2)) + 1 with hC
  have hC0 : 0 < C := by
    have : 0 ≤ c0⁻¹ * W * (1 + K * (1 + d * B ^ 2)) := by positivity
    linarith
  refine ⟨C, hC0, ?_⟩
  intro ζ z u V G M1 M2 hM1 hM2 hu hV hineq
  obtain ⟨φ, hφt, hφ01, hφ1, hφ0, hφD⟩ := hcut z 1 one_pos
  have hφ := hφt.1
  have hφc := hφt.2.1
  have hsupp : Function.support φ ⊆ {y | euclideanNorm (y - z) < 3} := by
    intro y hy
    by_contra h
    have h3 : (3 : ℝ) ≤ euclideanNorm (y - z) := not_lt.mp h
    exact hy (hφ0 y (by linarith))
  obtain ⟨hφb, hDφ⟩ := physicalLocalEnergy_cutoff_bounds φ hφ hφc
  obtain ⟨hE, hM⟩ := physicalLocalEnergy_integrable φ hφb hDφ ζ u G
  have hB3 : MeasurableSet {y : Vec d | euclideanNorm (y - z) < 3} :=
    (isOpen_lt (gradDiff_continuous_norm z) continuous_const).measurableSet
  have hB1 : MeasurableSet {y : Vec d | euclideanNorm (y - z) < 1} :=
    (isOpen_lt (gradDiff_continuous_norm z) continuous_const).measurableSet
  have hfin : volume {y : Vec d | euclideanNorm (y - z) < 3} < ∞ :=
    gradDiff_volume_ball_lt_top z (by norm_num)
  have hreal : volume.real {y : Vec d | euclideanNorm (y - z) < 3} = W := by
    rw [hW]
    exact congrArg ENNReal.toReal (gradDiff_volume_ball z 3)
  -- the gradient in the unit ball
  have hsq : Integrable (fun y => ∑ j, ‖G j y‖ ^ 2) volume :=
    integrable_finsetSum Finset.univ fun j _ =>
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (G j))).mp (Lp.memLp (G j))
  have hlhs : (∫ y in {y | euclideanNorm (y - z) < 1}, ∑ j, ‖G j y‖ ^ 2) ≤
      ∫ x, φ x ^ 2 * (∑ j, ‖G j x‖ ^ 2) := by
    have h1 : (∫ y in {y | euclideanNorm (y - z) < 1}, ∑ j, ‖G j y‖ ^ 2) =
        ∫ y in {y | euclideanNorm (y - z) < 1}, φ y ^ 2 * (∑ j, ‖G j y‖ ^ 2) := by
      refine setIntegral_congr_fun hB1 fun y hy => ?_
      simp only [hφ1 y (le_of_lt (α := ℝ) hy), one_pow, one_mul]
    rw [h1]
    exact setIntegral_le_integral hE (Eventually.of_forall fun y =>
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- the term with the right side
  have hpair : -(∫ x, (φ x : ℂ) ^ 2 * star (u x) * V x).re ≤ M1 * M2 * W := by
    have h1 : (∫ x, (φ x : ℂ) ^ 2 * star (u x) * V x) =
        ∫ x in {y | euclideanNorm (y - z) < 3}, (φ x : ℂ) ^ 2 * star (u x) * V x := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      have : φ x = 0 := by
        by_contra h
        exact hx (hsupp h)
      simp [this]
    have h2 : ‖∫ x in {y | euclideanNorm (y - z) < 3}, (φ x : ℂ) ^ 2 * star (u x) * V x‖ ≤
        M1 * M2 * volume.real {y : Vec d | euclideanNorm (y - z) < 3} := by
      refine norm_setIntegral_le_of_norm_le_const_ae' hfin ?_
      filter_upwards [hu, hV] with y hy1 hy2 hy
      have hφ2 : ‖(φ y : ℂ) ^ 2‖ ≤ 1 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ01 y).1]
        exact pow_le_one₀ (hφ01 y).1 (hφ01 y).2
      rw [norm_mul, norm_mul, norm_star]
      calc ‖(φ y : ℂ) ^ 2‖ * ‖u y‖ * ‖V y‖ ≤ 1 * M1 * M2 :=
            mul_le_mul (mul_le_mul hφ2 (hy1 hy) (norm_nonneg _) zero_le_one) (hy2 hy)
              (norm_nonneg _) (by positivity)
        _ = M1 * M2 := by ring
    rw [hreal, ← h1] at h2
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans h2)
  -- the term with the solution
  have hmass : (∫ x, (‖ζ‖ ^ 2 * φ x ^ 2 +
      (∑ j, (coordinateDerivative j φ x) ^ 2)) * ‖u x‖ ^ 2) ≤
      (‖ζ‖ ^ 2 + d * B ^ 2) * M1 ^ 2 * W := by
    set f : Vec d → ℝ := fun x => (‖ζ‖ ^ 2 * φ x ^ 2 +
      (∑ j, (coordinateDerivative j φ x) ^ 2)) * ‖u x‖ ^ 2 with hf
    have h1 : (∫ x, f x) = ∫ x in {y | euclideanNorm (y - z) < 3}, f x := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      have h3 : (3 : ℝ) ≤ euclideanNorm (x - z) := not_lt.mp hx
      have hz : φ x = 0 := hφ0 x (by linarith)
      have hz' : ∀ j, coordinateDerivative j φ x = 0 := by
        intro j
        have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          have hopen : IsOpen {y : Vec d | 2 < euclideanNorm (y - z)} :=
            isOpen_lt continuous_const (gradDiff_continuous_norm z)
          filter_upwards [hopen.mem_nhds (show 2 < euclideanNorm (x - z) by linarith)]
            with y hy
          exact hφ0 y (by have : 2 < euclideanNorm (y - z) := hy; linarith)
        unfold coordinateDerivative
        rw [hev.fderiv_eq]
        simp
      simp [hf, hz, hz']
    have h2 : ‖∫ x in {y | euclideanNorm (y - z) < 3}, f x‖ ≤
        (‖ζ‖ ^ 2 + d * B ^ 2) * M1 ^ 2 *
          volume.real {y : Vec d | euclideanNorm (y - z) < 3} := by
      refine norm_setIntegral_le_of_norm_le_const_ae' hfin ?_
      filter_upwards [hu] with y hy1 hy
      have hφ2 : φ y ^ 2 ≤ 1 := pow_le_one₀ (hφ01 y).1 (hφ01 y).2
      have hD : (∑ j, (coordinateDerivative j φ y) ^ 2) ≤ d * B ^ 2 := by
        have h := Finset.sum_le_card_nsmul Finset.univ
          (fun j => (coordinateDerivative j φ y) ^ 2) (B ^ 2) fun j _ => by
            have hj := hφD j y
            rw [div_one] at hj
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hj 2
        simpa [nsmul_eq_mul] using h
      have h0 : 0 ≤ ‖ζ‖ ^ 2 * φ y ^ 2 + ∑ j, (coordinateDerivative j φ y) ^ 2 :=
        add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
      refine mul_le_mul (add_le_add ?_ hD) (pow_le_pow_left₀ (norm_nonneg _) (hy1 hy) 2)
        (sq_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_left hφ2 (sq_nonneg _)).trans_eq (mul_one _)
    rw [hreal, ← h1] at h2
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h2)
  have main := hineq φ hφ hφc hsupp
  have h3 : c0 * (∫ y in {y | euclideanNorm (y - z) < 1}, ∑ j, ‖G j y‖ ^ 2) ≤
      M1 * M2 * W + K * ((‖ζ‖ ^ 2 + d * B ^ 2) * M1 ^ 2 * W) :=
    (mul_le_mul_of_nonneg_left hlhs hc0.le).trans
      (main.trans (add_le_add hpair (mul_le_mul_of_nonneg_left hmass hK)))
  have h4 : (‖ζ‖ ^ 2 + d * B ^ 2) ≤ (1 + d * B ^ 2) * (1 + ‖ζ‖ ^ 2) := by
    have h0 : 0 ≤ (d : ℝ) * B ^ 2 := by positivity
    nlinarith [mul_nonneg h0 (sq_nonneg ‖ζ‖)]
  set X : ℝ := M1 * M2 + (1 + ‖ζ‖ ^ 2) * M1 ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have h5 : M1 * M2 * W + K * ((‖ζ‖ ^ 2 + d * B ^ 2) * M1 ^ 2 * W) ≤
      W * (1 + K * (1 + d * B ^ 2)) * X := by
    have h6 : (‖ζ‖ ^ 2 + d * B ^ 2) * M1 ^ 2 ≤ (1 + d * B ^ 2) * X := by
      refine (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hM1 hM2))
        (by positivity)
    have h7 : M1 * M2 ≤ X := le_add_of_nonneg_right (by positivity)
    have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 hW0) hK
    have h9 := mul_le_mul_of_nonneg_right h7 hW0
    linear_combination h8 + h9
  calc (∫ y in {y | euclideanNorm (y - z) < 1}, ∑ j, ‖G j y‖ ^ 2)
      ≤ c0⁻¹ * (W * (1 + K * (1 + d * B ^ 2)) * X) :=
        (le_inv_mul_iff₀ hc0).mpr (h3.trans h5)
    _ = (c0⁻¹ * W * (1 + K * (1 + d * B ^ 2))) * X := by ring
    _ ≤ C * X := mul_le_mul_of_nonneg_right (by linarith) hX0

/-- The estimate for two semigroups with the generator relations `Gen` and
`Gen'`, given the cutoff inequalities, the bound on bounded data and the bound
for the difference in a ball. -/
private theorem gradDiff_abstract (d : ℕ) (c0 K Cb Cp c : ℝ) (hc0 : 0 < c0) (hK : 0 ≤ K)
    (hCb : 0 < Cb) (hCp : 0 < Cp) (hc : 0 < c) :
    ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧
    ∀ (ζ : ℂ), ‖ζ‖ ≤ 4 →
    ∀ (Q Q' : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d)))
      (Gen Gen' : Lp ℂ 2 (volume : Measure (Vec d)) →
        Lp ℂ 2 (volume : Measure (Vec d)) → Prop),
      S5Semigroup Q Gen → S5Semigroup Q' Gen' →
    ∀ (x₀ : Vec d) (ρ : ℝ), 0 ≤ ρ →
      (∀ f g G, Gen f g → IsPhysicalH1Graph volume (Or.inl rfl) f G →
        ∀ z, CutoffBound c0 K ζ z f g G) →
      (∀ f g G, Gen' f g → IsPhysicalH1Graph volume (Or.inl rfl) f G →
        ∀ z, CutoffBound c0 K ζ z f g G) →
      (3 ≤ ρ → ∀ f g G f' g' G', Gen f g → Gen' f' g' →
        IsPhysicalH1Graph volume (Or.inl rfl) f G →
        IsPhysicalH1Graph volume (Or.inl rfl) f' G' →
        CutoffBound c0 K ζ x₀ (f - f') (g - g') (fun j => G j - G' j)) →
      (∀ (t : ℝ≥0) (M : ℝ), 0 ≤ M → ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
        (∀ᵐ y ∂volume, ‖f y‖ ≤ M) →
        ∀ᵐ y ∂volume, ‖Q t f y‖ ≤ Cb * Real.exp (Cb * ‖ζ‖ ^ 2 * t) * M) →
      (∀ (t : ℝ≥0) (M : ℝ), 0 ≤ M → ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
        (∀ᵐ y ∂volume, ‖f y‖ ≤ M) →
        ∀ᵐ y ∂volume, ‖Q' t f y‖ ≤ Cb * Real.exp (Cb * ‖ζ‖ ^ 2 * t) * M) →
    ∀ (f f' h h' : Lp ℂ 2 (volume : Measure (Vec d))) (M : ℝ), 0 ≤ M →
      Gen f h → Gen' f' h' →
      (∀ᵐ y ∂volume, ‖f y‖ ≤ M) → (∀ᵐ y ∂volume, ‖f' y‖ ≤ M) →
      (∀ᵐ y ∂volume, ‖h y‖ ≤ M) → (∀ᵐ y ∂volume, ‖h' y‖ ≤ M) →
      (∀ (t : ℝ≥0) (L : ℝ), 0 < ρ → 0 < t → 0 ≤ L →
        (∀ s : ℝ≥0, s ≤ t → ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ →
          ‖Q s f y - Q' s f' y‖ ≤ L) →
        ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ / 8 →
          ‖Q t f y - Q' t f' y‖ ≤
            Cp * L * Real.exp (Cp * ‖ζ‖ ^ 2 * t - c * (ρ ^ 2 / t))) →
      (∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → f y = f' y) →
    ∀ (t : ℝ≥0) (G G' : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) (Q t f) G →
      IsPhysicalH1Graph volume (Or.inl rfl) (Q' t f') G' →
      Real.sqrt (∫ y in {y | euclideanNorm (y - x₀) < 1}, ∑ j, ‖G j y - G' j y‖ ^ 2) ≤
        C * M * Real.exp (C * ‖ζ‖ ^ 2 * t - c' * (ρ ^ 2 / (1 + t))) := by
  obtain ⟨Cs, hCs, hstat⟩ := gradDiff_static d c0 K hc0 hK
  set Afar : ℝ := Cs * (4 * Cp * Cb ^ 2 + 17 * (4 * Cp ^ 2 * Cb ^ 2)) with hAfar
  set Anear : ℝ := 72 * Cs * Cb ^ 2 * Real.exp (576 * c) with hAnear
  have hAfar0 : 0 ≤ Afar := by positivity
  have hAnear0 : 0 ≤ Anear := by positivity
  set C : ℝ := max (Real.sqrt (Afar + Anear) + 1) (Cp + Cb) with hC
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, c / 2, hC0, half_pos hc, ?_⟩
  intro ζ hζ Q Q' Gen Gen' hQ hQ' x₀ ρ hρ hcut hcut' hcutD hbdd hbdd' f f' h h' M hM
    hfh hfh' hf hf' hh hh' hpt hff t G G' hG hG'
  have hζ2 : ‖ζ‖ ^ 2 ≤ 16 := by
    have := pow_le_pow_left₀ (norm_nonneg ζ) hζ 2
    norm_num at this ⊢
    exact this
  set z : ℝ := ‖ζ‖ ^ 2 with hz
  have hz0 : 0 ≤ z := sq_nonneg _
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  set e : ℝ := Real.exp (Cb * z * t) with he
  have he0 : 0 < e := Real.exp_pos _
  set Y : ℝ := Real.exp (2 * (Cp + Cb) * z * t - c * (ρ ^ 2 / (1 + t))) with hY
  have hY0 : 0 < Y := Real.exp_pos _
  -- the values at time `t` and their generator values
  have hgen : Gen (Q t f) (Q t h) := hQ.map_gen hfh t
  have hgen' : Gen' (Q' t f') (Q' t h') := hQ'.map_gen hfh' t
  have hsub : ∀ u v : Lp ℂ 2 (volume : Measure (Vec d)), ∀ L1 L2 : ℝ,
      (∀ᵐ y ∂volume, ‖u y‖ ≤ L1) → (∀ᵐ y ∂volume, ‖v y‖ ≤ L2) →
      ∀ᵐ y ∂volume, ‖(u - v) y‖ ≤ L1 + L2 := by
    intro u v L1 L2 hu hv
    filter_upwards [hu, hv, Lp.coeFn_sub u v] with y hy1 hy2 hy3
    rw [hy3, Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add hy1 hy2)
  have hgradsub : (∫ y in {y | euclideanNorm (y - x₀) < 1}, ∑ j, ‖G j y - G' j y‖ ^ 2) =
      ∫ y in {y | euclideanNorm (y - x₀) < 1},
        ∑ j, ‖(G j - G' j : Lp ℂ 2 (volume : Measure (Vec d))) y‖ ^ 2 := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_all_iff.mpr fun j => Lp.coeFn_sub (G j) (G' j)] with y hy
    exact Finset.sum_congr rfl fun j _ => by rw [hy j, Pi.sub_apply]
  have key : (∫ y in {y | euclideanNorm (y - x₀) < 1}, ∑ j, ‖G j y - G' j y‖ ^ 2) ≤
      (Afar + Anear) * M ^ 2 * Y := by
    by_cases hfar : 24 ≤ ρ
    · have hρ0 : 0 < ρ := by linarith
      set M1 : ℝ := 2 * Cp * Cb * M *
        Real.exp ((Cp + Cb) * z * t - c * (ρ ^ 2 / (1 + t))) with hM1
      set M2 : ℝ := 2 * Cb * e * M with hM2
      have hM10 : 0 ≤ M1 := by positivity
      have hM20 : 0 ≤ M2 := by positivity
      have hD : ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < 3 → ‖(Q t f - Q' t f') y‖ ≤ M1 := by
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht | ht
        · have h0 : Q t f - Q' t f' = f - f' := by
            rw [← ht, hQ.zero, hQ'.zero]
            rfl
          rw [h0]
          filter_upwards [hff, Lp.coeFn_sub f f'] with y hy hy' h3
          rw [hy', Pi.sub_apply, hy (by linarith), sub_self, norm_zero]
          exact hM10
        · have hL : ∀ s : ℝ≥0, s ≤ t → ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ →
              ‖Q s f y - Q' s f' y‖ ≤ 2 * Cb * e * M := by
            intro s hs
            have hmono : Real.exp (Cb * z * s) ≤ e :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs)
                (by positivity))
            have hmono' : Cb * Real.exp (Cb * z * s) * M ≤ Cb * e * M :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hCb.le) hM
            filter_upwards [hbdd s M hM f hf, hbdd' s M hM f' hf'] with y hy1 hy2 _
            refine (norm_sub_le _ _).trans ?_
            linear_combination hy1 + hy2 + 2 * hmono'
          have hp := hpt t (2 * Cb * e * M) hρ0 ht (by positivity) hL
          filter_upwards [hp, Lp.coeFn_sub (Q t f) (Q' t f')] with y hy hy' h3
          rw [hy', Pi.sub_apply]
          refine (hy (by linarith)).trans ?_
          have hdiv : c * (ρ ^ 2 / (1 + t)) ≤ c * (ρ ^ 2 / t) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _)
              (NNReal.coe_pos.mpr ht) (le_add_of_nonneg_left zero_le_one)) hc.le
          have hexp : e * Real.exp (Cp * z * t - c * (ρ ^ 2 / t)) ≤
              Real.exp ((Cp + Cb) * z * t - c * (ρ ^ 2 / (1 + t))) := by
            rw [he, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            linear_combination hdiv
          calc Cp * (2 * Cb * e * M) * Real.exp (Cp * z * t - c * (ρ ^ 2 / t))
              = 2 * Cp * Cb * M * (e * Real.exp (Cp * z * t - c * (ρ ^ 2 / t))) := by ring
            _ ≤ M1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      have hV : ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < 3 → ‖(Q t h - Q' t h') y‖ ≤ M2 := by
        filter_upwards [hsub _ _ _ _ (hbdd t M hM h hh) (hbdd' t M hM h' hh')] with y hy _
        refine hy.trans (le_of_eq ?_)
        simp only [hM2, he]
        ring
      have hmain := hstat ζ x₀ _ _ _ M1 M2 hM10 hM20 hD hV
        (hcutD (by linarith) _ _ G _ _ G' hgen hgen' hG hG')
      rw [hgradsub]
      refine hmain.trans ?_
      have h12 : M1 * M2 ≤ 4 * Cp * Cb ^ 2 * M ^ 2 * Y := by
        have hexp : Real.exp ((Cp + Cb) * z * t - c * (ρ ^ 2 / (1 + t))) * e ≤ Y := by
          rw [he, hY, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have : 0 ≤ Cp * z * t := by positivity
          linear_combination this
        calc M1 * M2 = 4 * Cp * Cb ^ 2 * M ^ 2 *
              (Real.exp ((Cp + Cb) * z * t - c * (ρ ^ 2 / (1 + t))) * e) := by
              simp only [hM1, hM2]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
      have h11 : M1 ^ 2 ≤ 4 * Cp ^ 2 * Cb ^ 2 * M ^ 2 * Y := by
        have hexp : Real.exp ((Cp + Cb) * z * t - c * (ρ ^ 2 / (1 + t))) ^ 2 ≤ Y := by
          rw [sq, hY, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have : 0 ≤ c * (ρ ^ 2 / (1 + t)) := by positivity
          linear_combination this
        calc M1 ^ 2 = 4 * Cp ^ 2 * Cb ^ 2 * M ^ 2 *
              Real.exp ((Cp + Cb) * z * t - c * (ρ ^ 2 / (1 + t))) ^ 2 := by
              simp only [hM1]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
      have h17 : (1 + z) * M1 ^ 2 ≤ 17 * (4 * Cp ^ 2 * Cb ^ 2 * M ^ 2 * Y) :=
        mul_le_mul (by linarith) h11 (sq_nonneg _) (by norm_num)
      calc Cs * (M1 * M2 + (1 + z) * M1 ^ 2)
          ≤ Cs * (4 * Cp * Cb ^ 2 * M ^ 2 * Y +
              17 * (4 * Cp ^ 2 * Cb ^ 2 * M ^ 2 * Y)) :=
            mul_le_mul_of_nonneg_left (add_le_add h12 h17) hCs.le
        _ = Afar * M ^ 2 * Y := by rw [hAfar]; ring
        _ ≤ (Afar + Anear) * M ^ 2 * Y := by
            gcongr
            exact le_add_of_nonneg_right hAnear0
    · set N : ℝ := Cb * e * M with hN
      have hN0 : 0 ≤ N := by positivity
      have one : ∀ (u v : Lp ℂ 2 (volume : Measure (Vec d)))
          (H : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
          (∀ᵐ y ∂volume, ‖u y‖ ≤ N) → (∀ᵐ y ∂volume, ‖v y‖ ≤ N) →
          CutoffBound c0 K ζ x₀ u v H →
          (∫ y in {y | euclideanNorm (y - x₀) < 1}, ∑ j, ‖H j y‖ ^ 2) ≤
            18 * Cs * N ^ 2 := by
        intro u v H hu hv hc'
        refine (hstat ζ x₀ u v H N N hN0 hN0 (hu.mono fun y hy _ => hy)
          (hv.mono fun y hy _ => hy) hc').trans ?_
        have h1 : (1 + z) * N ^ 2 ≤ 17 * N ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        calc Cs * (N * N + (1 + z) * N ^ 2) ≤ Cs * (N * N + 17 * N ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hCs.le
          _ = 18 * Cs * N ^ 2 := by ring
      have h1 := one _ _ G (hbdd t M hM f hf) (hbdd t M hM h hh) (hcut _ _ _ hgen hG x₀)
      have h2 := one _ _ G' (hbdd' t M hM f' hf') (hbdd' t M hM h' hh')
        (hcut' _ _ _ hgen' hG' x₀)
      have hi : ∀ H : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
          Integrable (fun y => ∑ j, ‖H j y‖ ^ 2)
            (volume.restrict {y | euclideanNorm (y - x₀) < 1}) := fun H =>
        (integrable_finsetSum Finset.univ fun j _ =>
          (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (H j))).mp
            (Lp.memLp (H j))).restrict
      have hsum : (∫ y in {y | euclideanNorm (y - x₀) < 1}, ∑ j, ‖G j y - G' j y‖ ^ 2) ≤
          2 * (∫ y in {y | euclideanNorm (y - x₀) < 1}, ∑ j, ‖G j y‖ ^ 2) +
          2 * (∫ y in {y | euclideanNorm (y - x₀) < 1}, ∑ j, ‖G' j y‖ ^ 2) := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hi G).const_mul 2) ((hi G').const_mul 2)]
        refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (((hi G).const_mul 2).add ((hi G').const_mul 2)) (Eventually.of_forall fun y => ?_)
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have h3 := norm_sub_le (G j y) (G' j y)
        have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        nlinarith [sq_nonneg (‖G j y‖ - ‖G' j y‖)]
      have hρ2 : c * (ρ ^ 2 / (1 + t)) ≤ 576 * c := by
        have h3 : ρ ^ 2 / (1 + t) ≤ ρ ^ 2 :=
          div_le_self (sq_nonneg _) (le_add_of_nonneg_right ht0)
        have h4 : ρ ^ 2 ≤ 576 := by nlinarith [not_le.mp hfar]
        rw [mul_comm 576 c]
        exact mul_le_mul_of_nonneg_left (h3.trans h4) hc.le
      have he2 : e ^ 2 ≤ Real.exp (576 * c) * Y := by
        rw [sq, he, hY, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have : 0 ≤ Cp * z * t := by positivity
        linear_combination hρ2 + 2 * this
      calc (∫ y in {y | euclideanNorm (y - x₀) < 1}, ∑ j, ‖G j y - G' j y‖ ^ 2)
          ≤ 72 * Cs * N ^ 2 := by linear_combination hsum + 2 * h1 + 2 * h2
        _ = 72 * Cs * Cb ^ 2 * M ^ 2 * e ^ 2 := by rw [hN]; ring
        _ ≤ 72 * Cs * Cb ^ 2 * M ^ 2 * (Real.exp (576 * c) * Y) :=
            mul_le_mul_of_nonneg_left he2 (by positivity)
        _ = Anear * M ^ 2 * Y := by rw [hAnear]; ring
        _ ≤ (Afar + Anear) * M ^ 2 * Y := by
            gcongr
            exact le_add_of_nonneg_left hAfar0
  set E : ℝ := Real.exp ((Cp + Cb) * z * t - c / 2 * (ρ ^ 2 / (1 + t))) with hE
  have hE2 : E ^ 2 = Y := by
    rw [sq, hE, hY, ← Real.exp_add]
    congr 1
    ring
  have hsq : Real.sqrt (∫ y in {y | euclideanNorm (y - x₀) < 1}, ∑ j, ‖G j y - G' j y‖ ^ 2) ≤
      Real.sqrt (Afar + Anear) * M * E := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, key.trans_eq ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (add_nonneg hAfar0 hAnear0), hE2]
  refine hsq.trans ?_
  have h1 : Real.sqrt (Afar + Anear) ≤ C := le_trans (by linarith) (le_max_left _ _)
  have h2 : E ≤ Real.exp (C * z * t - c / 2 * (ρ ^ 2 / (1 + t))) := by
    refine Real.exp_le_exp.mpr (sub_le_sub_right ?_ _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hz0) ht0
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hM) h2 (Real.exp_pos _).le (by positivity)

/-- The forward cutoff inequality for the difference of two solutions at one time, for fields
which agree on the ball of radius three. -/
private theorem gradDiff_forward_cut {Λ : ℝ} (hΛ1 : 1 ≤ Λ) (hd : 1 ≤ d)
    (a b : Vec d → Mat d) (hEa : IsElliptic Λ a) (hEb : IsElliptic Λ b)
    (hca : ∀ j k, Continuous (fun x => a x j k))
    (hcb : ∀ j k, Continuous (fun x => b x j k))
    (i : Fin d) (ζ : ℂ) (z : Vec d)
    (hab : ∀ y, euclideanNorm (y - z) < 3 → a y = b y)
    (f f' g g' : Lp ℂ 2 (volume : Measure (Vec d)))
    (Gf Gf' : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hG : IsPhysicalH1Graph volume (Or.inl rfl) f Gf)
    (hG' : IsPhysicalH1Graph volume (Or.inl rfl) f' Gf')
    (heq : ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
      (Gv : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) v Gv →
      (∫ x, g x * v x) =
        -(1 / 2 : ℂ) * (∫ x, ∑ j, ∑ k, (a x j k : ℂ) * Gf k x * Gv j x) +
        ζ * (∫ x, (∑ j, (a x j i : ℂ) * Gf j x) * v x))
    (heq' : ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
      (Gv : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) v Gv →
      (∫ x, g' x * v x) =
        -(1 / 2 : ℂ) * (∫ x, ∑ j, ∑ k, (b x j k : ℂ) * Gf' k x * Gv j x) +
        ζ * (∫ x, (∑ j, (b x j i : ℂ) * Gf' j x) * v x)) :
    CutoffBound (Λ⁻¹ / 8)
      (2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 + (d : ℝ) * (2 * Λ ^ 3 + Λ)) ζ z
      (f - f') (g - g') (fun j => Gf j - Gf' j) := by
  intro φ hφ hφc hsupp
  have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  have hF : ∀ v : Lp ℂ 2 (volume : Measure (Vec d)),
      (∫ x, v x * (0 : Lp ℂ 2 (volume : Measure (Vec d))) x) = 0 := by
    intro v
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Vec d))] with x hx
    simp only [hx, Pi.zero_apply, mul_zero]
  have hen := physicalLocalEnergy_compactCutoff a Λ hΛ hEa hca i ζ
    {y | euclideanNorm (y - z) < 3} φ hφ hφc hsupp (f - f') (g - g') 0
    (fun j => Gf j - Gf' j) (physicalH1Graph_sub hG hG')
    (fun v J hv hvU => by
      rw [hF]
      exact difference_weak_equation hΛ hd a b hEa hEb hca hcb i ζ z 3 hab
        f f' g g' Gf Gf' heq heq' v J hv hvU)
  have hFV : (∫ x, (φ x : ℂ) ^ 2 * star ((f - f' : Lp ℂ 2 (volume : Measure (Vec d))) x) *
      ((0 : Lp ℂ 2 (volume : Measure (Vec d))) x -
        (g - g' : Lp ℂ 2 (volume : Measure (Vec d))) x)) =
      -(∫ x, (φ x : ℂ) ^ 2 * star ((f - f' : Lp ℂ 2 (volume : Measure (Vec d))) x) *
        (g - g' : Lp ℂ 2 (volume : Measure (Vec d))) x) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Vec d))] with x hx
    rw [hx, Pi.zero_apply, zero_sub, mul_neg]
  rw [hFV, Complex.neg_re] at hen
  have hΛ3 : 0 ≤ Λ ^ 3 := by positivity
  refine le_trans ?_ (hen.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (integral_nonneg fun x =>
      mul_nonneg (add_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)))))
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have : 0 ≤ Λ⁻¹ := inv_nonneg.mpr hΛ.le
  linarith

/-- The zero function solves the forward equation. -/
private theorem gradDiff_zero_forward (a : Vec d → Mat d) (i : Fin d) (ζ : ℂ)
    (v : Lp ℂ 2 (volume : Measure (Vec d)))
    (Gv : Fin d → Lp ℂ 2 (volume : Measure (Vec d))) :
    (∫ x, (0 : Lp ℂ 2 (volume : Measure (Vec d))) x * v x) =
      -(1 / 2 : ℂ) * (∫ x, ∑ j, ∑ k,
        (a x j k : ℂ) * (0 : Lp ℂ 2 (volume : Measure (Vec d))) x * Gv j x) +
      ζ * (∫ x, (∑ j, (a x j i : ℂ) *
        (0 : Lp ℂ 2 (volume : Measure (Vec d))) x) * v x) := by
  have h0 := Lp.coeFn_zero ℂ 2 (volume : Measure (Vec d))
  have h1 : (∫ x, (0 : Lp ℂ 2 (volume : Measure (Vec d))) x * v x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx
    simp [hx]
  have h2 : (∫ x, ∑ j, ∑ k,
      (a x j k : ℂ) * (0 : Lp ℂ 2 (volume : Measure (Vec d))) x * Gv j x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx
    simp [hx]
  have h3 : (∫ x, (∑ j, (a x j i : ℂ) *
      (0 : Lp ℂ 2 (volume : Measure (Vec d))) x) * v x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx
    simp [hx]
  rw [h1, h2, h3, mul_zero, mul_zero, add_zero]

/-- The gradients in the unit ball of the difference of two forward evolutions, for fields and
data which agree on the ball of radius `ρ`. -/
theorem gradient_difference_on_unit_ball (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ1 : 1 ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (M₁ M₂ : ℕ → ℝ) (ω ω' : FieldPair d),
      IsElliptic Λ ω.1 → IsElliptic Λ ω'.1 →
      IsSmoothWithBounds M₁ ω → IsSmoothWithBounds M₂ ω' →
    ∀ (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 4 →
    ∀ (P Pdag P' Pdag' : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalComplexSemigroup ω.1 i ζ P →
      IsPhysicalComplexTransposeSemigroup ω.1 i ζ P Pdag →
      IsPhysicalComplexSemigroup ω'.1 i ζ P' →
      IsPhysicalComplexTransposeSemigroup ω'.1 i ζ P' Pdag' →
    ∀ (x₀ : Vec d) (ρ : ℝ), 0 ≤ ρ →
      (∀ y, euclideanNorm (y - x₀) < ρ → ω.1 y = ω'.1 y) →
    ∀ (f f' h h' : Lp ℂ 2 (volume : Measure (Vec d))) (M : ℝ), 0 ≤ M →
      IsPhysicalComplexGeneratorPair ω.1 i ζ f h →
      IsPhysicalComplexGeneratorPair ω'.1 i ζ f' h' →
      (∀ᵐ y ∂volume, ‖f y‖ ≤ M) → (∀ᵐ y ∂volume, ‖f' y‖ ≤ M) →
      (∀ᵐ y ∂volume, ‖h y‖ ≤ M) → (∀ᵐ y ∂volume, ‖h' y‖ ≤ M) →
      (∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → f y = f' y) →
    ∀ (t : ℝ≥0) (G G' : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) (P t f) G →
      IsPhysicalH1Graph volume (Or.inl rfl) (P' t f') G' →
      Real.sqrt (∫ y in {y | euclideanNorm (y - x₀) < 1}, ∑ j, ‖G j y - G' j y‖ ^ 2) ≤
        C * M * Real.exp (C * ‖ζ‖ ^ 2 * t - c * (ρ ^ 2 / (1 + t))) := by
  have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  have hd1 : 1 ≤ d := le_trans one_le_two hd
  obtain ⟨Cb, hCb, hb⟩ := forward_bounded_data d hd Λ hΛ1
  obtain ⟨Cp, c, hCp, hc, hp⟩ := pointwise_bound_difference_on_ball d hd Λ hΛ1
  obtain ⟨C, c', hC, hc', h⟩ := gradDiff_abstract d (Λ⁻¹ / 8)
    (2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 + (d : ℝ) * (2 * Λ ^ 3 + Λ)) Cb Cp c
    (by positivity) (by positivity) hCb hCp hc
  refine ⟨C, c', hC, hc', ?_⟩
  intro M₁ M₂ ω ω' hE hE' hS hS' i ζ hζ P Pdag P' Pdag' hP hPd hP' hPd' x₀ ρ hρ hab
    f f' g g' M hM hfg hfg' hf hf' hg hg' hff t G G' hG hG'
  have hca : ∀ j k, Continuous (fun x => ω.1 x j k) := fun j k => (hS.1.1 j k).continuous
  have hcb : ∀ j k, Continuous (fun x => ω'.1 x j k) := fun j k => (hS'.1.1 j k).continuous
  have hsg : S5Semigroup P (IsPhysicalComplexGeneratorPair ω.1 i ζ) :=
    ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2⟩
  have hsg' : S5Semigroup P' (IsPhysicalComplexGeneratorPair ω'.1 i ζ) :=
    ⟨hP'.1, hP'.2.1, hP'.2.2.1, hP'.2.2.2⟩
  -- the inequality for one solution
  have single : ∀ (a : Vec d → Mat d), IsElliptic Λ a →
      (∀ j k, Continuous (fun x => a x j k)) →
      ∀ f g G, IsPhysicalComplexGeneratorPair a i ζ f g →
        IsPhysicalH1Graph volume (Or.inl rfl) f G →
        ∀ z, CutoffBound (Λ⁻¹ / 8)
          (2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 + (d : ℝ) * (2 * Λ ^ 3 + Λ)) ζ z f g G := by
    intro a ha hac f g G hfg hG z
    obtain ⟨Gf, hGf, heq⟩ := hfg
    obtain rfl := physicalH1Graph_gradient_unique volume (Or.inl rfl) f G Gf hG hGf
    have hG0 : IsPhysicalH1Graph volume (Or.inl rfl)
        (0 : Lp ℂ 2 (volume : Measure (Vec d))) (fun _ => 0) := by
      have := physicalH1Graph_sub hG hG
      simpa only [sub_self] using this
    have h := gradDiff_forward_cut hΛ1 hd1 a a ha ha hac hac i ζ z (fun _ _ => rfl)
      f 0 g 0 G (fun _ => 0) hG hG0 heq (fun v Gv _ => gradDiff_zero_forward a i ζ v Gv)
    simpa only [sub_zero] using h
  have hbdd : ∀ (ω : FieldPair d), IsElliptic Λ ω.1 →
      (∀ j k, Continuous (fun x => ω.1 x j k)) →
      ∀ P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d)),
      IsPhysicalComplexSemigroup ω.1 i ζ P →
      IsPhysicalComplexTransposeSemigroup ω.1 i ζ P Pdag →
      ∀ (t : ℝ≥0) (M : ℝ), 0 ≤ M → ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
        (∀ᵐ y ∂volume, ‖f y‖ ≤ M) →
        ∀ᵐ y ∂volume, ‖P t f y‖ ≤ Cb * Real.exp (Cb * ‖ζ‖ ^ 2 * t) * M := by
    intro ω hE hc P Pdag hP hPd
    exact hb ⟨ω.1, continuous_matrix hc⟩ (fun x => s5Elliptic_of_isElliptic hΛ1 hE x)
      i ζ hζ P Pdag hP hPd
  refine h ζ hζ P P' _ _ hsg hsg' x₀ ρ hρ (single ω.1 hE hca) (single ω'.1 hE' hcb) ?_
    (hbdd ω hE hca P Pdag hP hPd) (hbdd ω' hE' hcb P' Pdag' hP' hPd') f f' g g' M hM hfg hfg'
    hf hf' hg hg' (fun t L hρ0 ht hL hbound => hp M₁ M₂ ω ω' hE hE' hS hS' i ζ P Pdag P' Pdag'
      hP hPd hP' hPd' x₀ ρ L t hρ0 ht hL hab f f' hff hbound) hff t G G' hG hG'
  intro hρ3 f g G f' g' G' hfg hfg' hG hG'
  obtain ⟨Gf, hGf, heq⟩ := hfg
  obtain ⟨Gf', hGf', heq'⟩ := hfg'
  obtain rfl := physicalH1Graph_gradient_unique volume (Or.inl rfl) f G Gf hG hGf
  obtain rfl := physicalH1Graph_gradient_unique volume (Or.inl rfl) f' G' Gf' hG' hGf'
  exact gradDiff_forward_cut hΛ1 hd1 ω.1 ω'.1 hE hE' hca hcb i ζ x₀
    (fun y hy => hab y (lt_of_lt_of_le hy hρ3)) f f' g g' G G' hG hG' heq heq'

/-- The transpose cutoff inequality for the difference of two solutions at one time. -/
private theorem gradDiff_transpose_cut {Λ : ℝ} (hΛ1 : 1 ≤ Λ) (hd : 1 ≤ d)
    (hT : TransposeCutoffGradientInequality d Λ (lt_of_lt_of_le zero_lt_one hΛ1))
    (a b : Vec d → Mat d) (hEa : IsElliptic Λ a) (hEb : IsElliptic Λ b)
    (hca : ∀ j k, Continuous (fun x => a x j k))
    (hcb : ∀ j k, Continuous (fun x => b x j k))
    (i : Fin d) (ζ : ℂ) (z : Vec d)
    (hab : ∀ y, euclideanNorm (y - z) < 3 → a y = b y)
    (f f' g g' : Lp ℂ 2 (volume : Measure (Vec d)))
    (Gf Gf' : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hG : IsPhysicalH1Graph volume (Or.inl rfl) f Gf)
    (hG' : IsPhysicalH1Graph volume (Or.inl rfl) f' Gf')
    (heq : ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
      (Gv : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) v Gv →
      (∫ x, g x * v x) =
        -(1 / 2 : ℂ) * (∫ x, ∑ j, ∑ k, (a x k j : ℂ) * Gf k x * Gv j x) +
        ζ * (∫ x, f x * (∑ j, (a x j i : ℂ) * Gv j x)))
    (heq' : ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
      (Gv : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) v Gv →
      (∫ x, g' x * v x) =
        -(1 / 2 : ℂ) * (∫ x, ∑ j, ∑ k, (b x k j : ℂ) * Gf' k x * Gv j x) +
        ζ * (∫ x, f' x * (∑ j, (b x j i : ℂ) * Gv j x))) :
    CutoffBound (Λ⁻¹ / 8)
      (2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 + (d : ℝ) * (2 * Λ ^ 3 + Λ)) ζ z
      (f - f') (g - g') (fun j => Gf j - Gf' j) := by
  intro φ hφ hφc hsupp
  exact hT a hEa hca i ζ {y | euclideanNorm (y - z) < 3} φ hφ hφc hsupp (f - f') (g - g')
    (fun j => Gf j - Gf' j) (physicalH1Graph_sub hG hG') fun v J hv hvU =>
      difference_transpose_weak_equation (lt_of_lt_of_le zero_lt_one hΛ1) hd a b hEa hEb hca hcb
        i ζ z 3 hab f f' g g' Gf Gf' heq heq' v J hv hvU

/-- The zero function solves the transpose equation. -/
private theorem gradDiff_zero_transpose (a : Vec d → Mat d) (i : Fin d) (ζ : ℂ)
    (v : Lp ℂ 2 (volume : Measure (Vec d)))
    (Gv : Fin d → Lp ℂ 2 (volume : Measure (Vec d))) :
    (∫ x, (0 : Lp ℂ 2 (volume : Measure (Vec d))) x * v x) =
      -(1 / 2 : ℂ) * (∫ x, ∑ j, ∑ k,
        (a x k j : ℂ) * (0 : Lp ℂ 2 (volume : Measure (Vec d))) x * Gv j x) +
      ζ * (∫ x, (0 : Lp ℂ 2 (volume : Measure (Vec d))) x *
        (∑ j, (a x j i : ℂ) * Gv j x)) := by
  have h0 := Lp.coeFn_zero ℂ 2 (volume : Measure (Vec d))
  have h1 : (∫ x, (0 : Lp ℂ 2 (volume : Measure (Vec d))) x * v x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx
    simp [hx]
  have h2 : (∫ x, ∑ j, ∑ k,
      (a x k j : ℂ) * (0 : Lp ℂ 2 (volume : Measure (Vec d))) x * Gv j x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx
    simp [hx]
  have h3 : (∫ x, (0 : Lp ℂ 2 (volume : Measure (Vec d))) x *
      (∑ j, (a x j i : ℂ) * Gv j x)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx
    simp [hx]
  rw [h1, h2, h3, mul_zero, mul_zero, add_zero]

/-- The gradients in the unit ball of the difference of two transpose evolutions, for fields and
data which agree on the ball of radius `ρ`. -/
theorem transpose_gradient_difference_on_unit_ball (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ)
    (hΛ1 : 1 ≤ Λ)
    (hT : TransposeCutoffGradientInequality d Λ (lt_of_lt_of_le zero_lt_one hΛ1)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (M₁ M₂ : ℕ → ℝ) (ω ω' : FieldPair d),
      IsElliptic Λ ω.1 → IsElliptic Λ ω'.1 →
      IsSmoothWithBounds M₁ ω → IsSmoothWithBounds M₂ ω' →
    ∀ (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 4 →
    ∀ (P Pdag P' Pdag' : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalComplexSemigroup ω.1 i ζ P →
      IsPhysicalComplexTransposeSemigroup ω.1 i ζ P Pdag →
      IsPhysicalComplexSemigroup ω'.1 i ζ P' →
      IsPhysicalComplexTransposeSemigroup ω'.1 i ζ P' Pdag' →
    ∀ (x₀ : Vec d) (ρ : ℝ), 0 ≤ ρ →
      (∀ y, euclideanNorm (y - x₀) < ρ → ω.1 y = ω'.1 y) →
    ∀ (f f' h h' : Lp ℂ 2 (volume : Measure (Vec d))) (M : ℝ), 0 ≤ M →
      IsPhysicalComplexTransposeGeneratorPair ω.1 i ζ f h →
      IsPhysicalComplexTransposeGeneratorPair ω'.1 i ζ f' h' →
      (∀ᵐ y ∂volume, ‖f y‖ ≤ M) → (∀ᵐ y ∂volume, ‖f' y‖ ≤ M) →
      (∀ᵐ y ∂volume, ‖h y‖ ≤ M) → (∀ᵐ y ∂volume, ‖h' y‖ ≤ M) →
      (∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → f y = f' y) →
    ∀ (t : ℝ≥0) (G G' : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) (Pdag t f) G →
      IsPhysicalH1Graph volume (Or.inl rfl) (Pdag' t f') G' →
      Real.sqrt (∫ y in {y | euclideanNorm (y - x₀) < 1}, ∑ j, ‖G j y - G' j y‖ ^ 2) ≤
        C * M * Real.exp (C * ‖ζ‖ ^ 2 * t - c * (ρ ^ 2 / (1 + t))) := by
  have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  have hd1 : 1 ≤ d := le_trans one_le_two hd
  obtain ⟨Cb, hCb, hb⟩ := transpose_bounded_data d hd Λ hΛ1
  obtain ⟨Cp, c, hCp, hc, hp⟩ := transpose_pointwise_bound_difference_on_ball d hd Λ hΛ1
  obtain ⟨C, c', hC, hc', h⟩ := gradDiff_abstract d (Λ⁻¹ / 8)
    (2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 + (d : ℝ) * (2 * Λ ^ 3 + Λ)) Cb Cp c
    (by positivity) (by positivity) hCb hCp hc
  refine ⟨C, c', hC, hc', ?_⟩
  intro M₁ M₂ ω ω' hE hE' hS hS' i ζ hζ P Pdag P' Pdag' hP hPd hP' hPd' x₀ ρ hρ hab
    f f' g g' M hM hfg hfg' hf hf' hg hg' hff t G G' hG hG'
  have hca : ∀ j k, Continuous (fun x => ω.1 x j k) := fun j k => (hS.1.1 j k).continuous
  have hcb : ∀ j k, Continuous (fun x => ω'.1 x j k) := fun j k => (hS'.1.1 j k).continuous
  have hsg : S5Semigroup Pdag (IsPhysicalComplexTransposeGeneratorPair ω.1 i ζ) :=
    ⟨hPd.1, hPd.2.1, hPd.2.2.1, hPd.2.2.2.1⟩
  have hsg' : S5Semigroup Pdag' (IsPhysicalComplexTransposeGeneratorPair ω'.1 i ζ) :=
    ⟨hPd'.1, hPd'.2.1, hPd'.2.2.1, hPd'.2.2.2.1⟩
  have single : ∀ (a : Vec d → Mat d), IsElliptic Λ a →
      (∀ j k, Continuous (fun x => a x j k)) →
      ∀ f g G, IsPhysicalComplexTransposeGeneratorPair a i ζ f g →
        IsPhysicalH1Graph volume (Or.inl rfl) f G →
        ∀ z, CutoffBound (Λ⁻¹ / 8)
          (2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 + (d : ℝ) * (2 * Λ ^ 3 + Λ)) ζ z f g G := by
    intro a ha hac f g G hfg hG z
    obtain ⟨Gf, hGf, heq⟩ := hfg
    obtain rfl := physicalH1Graph_gradient_unique volume (Or.inl rfl) f G Gf hG hGf
    have hG0 : IsPhysicalH1Graph volume (Or.inl rfl)
        (0 : Lp ℂ 2 (volume : Measure (Vec d))) (fun _ => 0) := by
      have := physicalH1Graph_sub hG hG
      simpa only [sub_self] using this
    have h := gradDiff_transpose_cut hΛ1 hd1 hT a a ha ha hac hac i ζ z (fun _ _ => rfl)
      f 0 g 0 G (fun _ => 0) hG hG0 heq (fun v Gv _ => gradDiff_zero_transpose a i ζ v Gv)
    simpa only [sub_zero] using h
  have hbdd : ∀ (ω : FieldPair d), IsElliptic Λ ω.1 →
      (∀ j k, Continuous (fun x => ω.1 x j k)) →
      ∀ P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d)),
      IsPhysicalComplexTransposeSemigroup ω.1 i ζ P Pdag →
      ∀ (t : ℝ≥0) (M : ℝ), 0 ≤ M → ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
        (∀ᵐ y ∂volume, ‖f y‖ ≤ M) →
        ∀ᵐ y ∂volume, ‖Pdag t f y‖ ≤ Cb * Real.exp (Cb * ‖ζ‖ ^ 2 * t) * M := by
    intro ω hE hc P Pdag hPd
    exact hb ⟨ω.1, continuous_matrix hc⟩ (fun x => s5Elliptic_of_isElliptic hΛ1 hE x)
      i ζ hζ P Pdag hPd
  refine h ζ hζ Pdag Pdag' _ _ hsg hsg' x₀ ρ hρ (single ω.1 hE hca) (single ω'.1 hE' hcb) ?_
    (hbdd ω hE hca P Pdag hPd) (hbdd ω' hE' hcb P' Pdag' hPd') f f' g g' M hM hfg hfg'
    hf hf' hg hg' (fun t L hρ0 ht hL hbound => hp M₁ M₂ ω ω' hE hE' hS hS' i ζ P Pdag P' Pdag'
      hP hPd hP' hPd' x₀ ρ L t hρ0 ht hL hab f f' hff hbound) hff t G G' hG hG'
  intro hρ3 f g G f' g' G' hfg hfg' hG hG'
  obtain ⟨Gf, hGf, heq⟩ := hfg
  obtain ⟨Gf', hGf', heq'⟩ := hfg'
  obtain rfl := physicalH1Graph_gradient_unique volume (Or.inl rfl) f G Gf hG hGf
  obtain rfl := physicalH1Graph_gradient_unique volume (Or.inl rfl) f' G' Gf' hG' hGf'
  exact gradDiff_transpose_cut hΛ1 hd1 hT ω.1 ω'.1 hE hE' hca hcb i ζ x₀
    (fun y hy => hab y (lt_of_lt_of_le hy hρ3)) f f' g g' G G' hG hG' heq heq'

end EinsteinFull
