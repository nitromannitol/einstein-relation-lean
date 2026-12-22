import EinsteinFull.Dec19.AdjointLocalSup
import EinsteinRelation.TimeChange.EuclideanTransport

/-! Bound of the physical transpose evolution on bounded data supported in an
annulus, for one fixed continuous elliptic field. -/

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace EinsteinFull
open EinsteinRelation

set_option maxHeartbeats 1000000 in
/-- Data of size `M` supported on the annulus of index `j` at scale `√t` give,
near the centre, a value of size `M` with a Gaussian factor in `j`. -/
theorem transpose_annulus_bound (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ A : C(Vec d, Mat d), (∀ x, S5Elliptic (A x) Λ) →
    ∀ (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 4 →
    ∀ P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d)),
      IsPhysicalComplexTransposeSemigroup (fun x => A x) i ζ P Pdag →
    ∀ t : ℝ≥0, 0 < (t : ℝ) → ∀ (x : Vec d) (j : ℕ) (M : ℝ), 0 ≤ M →
    ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
      (∀ᵐ y ∂volume, ¬ ((j : ℝ) * √(t : ℝ) ≤ euclideanNorm (y - x) ∧
          euclideanNorm (y - x) < ((j : ℝ) + 1) * √(t : ℝ)) → f y = 0) →
      (∀ᵐ y ∂volume, ‖f y‖ ≤ M) →
      ∀ᵐ y ∂volume, euclideanNorm (y - x) ≤ c * min (√(t : ℝ)) 1 →
        ‖(Pdag t f) y‖ ≤ C * (1 + ‖ζ‖ * √(t : ℝ)) ^ d * (1 + (j : ℝ)) ^ d *
          Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ) - c * (j : ℝ) ^ 2) * M := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hsup⟩ := adj_local_sup d Λ hΛ
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hΛ3 : 1 ≤ Λ ^ 3 := one_le_pow₀ hΛ
  set C : ℝ := max (C₀ * 2 ^ d * Real.exp 1) (10 * Λ ^ 3) with hCdef
  set c : ℝ := min (c₀ / 10) (1 / (80 * Λ ^ 3)) with hcdef
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨C, c, hC, hc, ?_⟩
  intro A hA i ζ hζ P Pdag hP t ht x j M hM f hsupp hbound
  set r : ℝ := √(t : ℝ) with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hr2 : r ^ 2 = (t : ℝ) := Real.sq_sqrt ht.le
  set k : ℝ := 1 + ‖ζ‖ * r with hkdef
  have hk : 1 ≤ k := by
    have : 0 ≤ ‖ζ‖ * r := by positivity
    linarith
  have hk0 : 0 < k := lt_of_lt_of_le one_pos hk
  set R : ℝ := r / k with hRdef
  have hR : 0 < R := div_pos hr hk0
  have hRr : R ≤ r := div_le_self hr.le hk
  have hRt : R ^ 2 ≤ (t : ℝ) := by
    rw [← hr2]
    exact pow_le_pow_left₀ hR.le hRr 2
  have hRζ : R * ‖ζ‖ ≤ 1 := by
    rw [hRdef, div_mul_eq_mul_div, div_le_one hk0, hkdef]
    linarith [mul_comm r ‖ζ‖]
  have hmeas : ∀ a b, Measurable fun y => A y a b := fun a b =>
    (A.continuous.matrix_elem a b).measurable
  set q : ℝ := (j : ℝ) / (20 * Λ ^ 3 * r) with hqdef
  have hq : 0 ≤ q := by positivity
  set ψ : Vec d → ℝ := fun y => euclideanNorm (y - x) with hψdef
  have hψ : ∀ a b, |ψ a - ψ b| ≤ euclideanNorm (a - b) := by
    intro a b
    have h1 := TimeChange.euclideanNorm_add_le (a - b) (b - x)
    have h2 := TimeChange.euclideanNorm_add_le (b - a) (a - x)
    rw [sub_add_sub_cancel] at h1 h2
    have h3 : euclideanNorm (b - a) = euclideanNorm (a - b) := by
      rw [← neg_sub a b]
      unfold euclideanNorm euclideanSq dot
      simp only [Pi.neg_apply, neg_mul_neg]
    rw [h3] at h2
    rw [abs_sub_le_iff]
    exact ⟨by simp only [hψdef]; linarith, by simp only [hψdef]; linarith⟩
  have hψc : Continuous ψ := by
    unfold ψ euclideanNorm euclideanSq dot
    fun_prop
  -- the datum
  set S : Set (Vec d) := Metric.ball x (((j : ℝ) + 1) * r) with hSdef
  have hρ : 0 < ((j : ℝ) + 1) * r := by positivity
  have hSsub : ∀ y, ψ y < ((j : ℝ) + 1) * r → y ∈ S := by
    intro y hy
    rw [hSdef, Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ]
    exact fun a => lt_of_le_of_lt (adj_abs_apply_le (y - x) a) hy
  have hSf : volume S = ENNReal.ofReal ((2 * (((j : ℝ) + 1) * r)) ^ d) := by
    rw [hSdef, Real.volume_pi_ball x hρ, Fintype.card_fin]
  have hf2 : ‖f‖ ^ 2 ≤ M ^ 2 * (2 * (((j : ℝ) + 1) * r)) ^ d := by
    rw [adj_norm_sq_eq_integral]
    have hSne : volume S ≠ ⊤ := by
      rw [hSf]
      exact ENNReal.ofReal_ne_top
    have hle : (∫ y, ‖f y‖ ^ 2) ≤ ∫ y, S.indicator (fun _ => M ^ 2) y := by
      refine integral_mono_ae (Lp.memLp f).norm.integrable_sq
        ((integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const hSne)) ?_
      filter_upwards [hsupp, hbound] with y h1 h2
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy]
        exact pow_le_pow_left₀ (norm_nonneg _) h2 2
      · rw [Set.indicator_of_notMem hy, h1 (fun h => hy (hSsub y h.2)), norm_zero]
        simp
    refine hle.trans (le_of_eq ?_)
    rw [integral_indicator measurableSet_ball, setIntegral_const, measureReal_def, hSf,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
  have hwf : (fun y => ((Real.exp (-q * ψ y) : ℝ) : ℂ) * f y) =ᵐ[volume]
      fun y => ((Real.exp (-q * ψ y) : ℝ) : ℂ) * f y := Filter.EventuallyEq.rfl
  have hle1 : ∀ᵐ y ∂volume, ‖((Real.exp (-q * ψ y) : ℝ) : ℂ) * f y‖ ≤
      Real.exp (-q * ((j : ℝ) * r)) * ‖f y‖ := by
    filter_upwards [hsupp] with y hy
    by_cases h : (j : ℝ) * r ≤ ψ y ∧ ψ y < ((j : ℝ) + 1) * r
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left h.1 hq]
    · rw [hy h, mul_zero, norm_zero, mul_zero]
  have hwm : MemLp (fun y => ((Real.exp (-q * ψ y) : ℝ) : ℂ) * f y) 2 volume :=
    (Lp.memLp f).of_le_mul
      ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (hψc.const_mul (-q)))).aestronglyMeasurable.mul
          (Lp.memLp f).aestronglyMeasurable) hle1
  have hwn : (eLpNorm (fun y => ((Real.exp (-q * ψ y) : ℝ) : ℂ) * f y) 2 volume).toReal ≤
      Real.exp (-q * ((j : ℝ) * r)) * ‖f‖ := by
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hwm.aestronglyMeasurable hle1 2
    have h' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Lp.norm_def] at h'
  -- the local norms
  set E : Set (Vec d) := {y | euclideanNorm (y - x) < R} with hEdef
  have hEm : MeasurableSet E := measurableSet_lt hψc.measurable measurable_const
  set W : ℝ := Real.exp (q * R) * Real.exp (5 * Λ ^ 3 * (‖ζ‖ ^ 2 + q ^ 2) * (2 * (t : ℝ))) *
    Real.exp (-q * ((j : ℝ) * r)) with hWdef
  have hW : 0 < W := by positivity
  set N : ℝ := W * (M * √((2 * (((j : ℝ) + 1) * r)) ^ d)) with hNdef
  have hN : 0 ≤ N := by positivity
  have hfN : ‖f‖ ≤ M * √((2 * (((j : ℝ) + 1) * r)) ^ d) := by
    have h0 : (0 : ℝ) ≤ (2 * (((j : ℝ) + 1) * r)) ^ d := by positivity
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt h0]
    exact hf2
  have hlocal : ∀ s : ℝ≥0, |(s : ℝ) - (t : ℝ)| ≤ R ^ 2 →
      ∫ y in E, ‖(Pdag s f) y‖ ^ 2 ≤ N ^ 2 := by
    intro s hs
    have hs2 : (s : ℝ) ≤ 2 * (t : ℝ) := by
      have := (abs_le.mp hs).2
      linarith
    obtain ⟨hm, hn⟩ := s5_weighted_transpose hA hmeas i ζ hP s (-q) hψ f hwm
    rw [neg_sq] at hn
    set g : Vec d → ℂ := fun y => ((Real.exp (-q * ψ y) : ℝ) : ℂ) * (Pdag s f) y with hgdef
    have hgn : (eLpNorm g 2 volume).toReal ≤
        Real.exp (5 * Λ ^ 3 * (‖ζ‖ ^ 2 + q ^ 2) * (2 * (t : ℝ))) *
          (Real.exp (-q * ((j : ℝ) * r)) * ‖f‖) := by
      refine hn.trans (mul_le_mul (Real.exp_le_exp.mpr ?_) hwn ENNReal.toReal_nonneg
        (Real.exp_pos _).le)
      exact mul_le_mul_of_nonneg_left hs2 (by positivity)
    have hg2 : (∫ y, ‖g y‖ ^ 2) = (eLpNorm g 2 volume).toReal ^ 2 := by
      have h := adj_norm_sq_eq_integral (hm.toLp g)
      rw [Lp.norm_toLp] at h
      rw [h]
      refine integral_congr_ae ?_
      filter_upwards [hm.coeFn_toLp] with y hy
      rw [hy]
    have h1 : (∫ y in E, ‖(Pdag s f) y‖ ^ 2) ≤ Real.exp (q * R) ^ 2 * ∫ y, ‖g y‖ ^ 2 := by
      have hgi : Integrable (fun y => Real.exp (q * R) ^ 2 * ‖g y‖ ^ 2) volume :=
        hm.norm.integrable_sq.const_mul _
      rw [← integral_const_mul]
      refine le_trans ?_ (setIntegral_le_integral (s := E) hgi
        (Filter.Eventually.of_forall fun y => by positivity))
      refine setIntegral_mono_on
        ((Lp.memLp (Pdag s f)).norm.integrable_sq.integrableOn) hgi.integrableOn hEm ?_
      intro y hy
      change ψ y < R at hy
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [hgdef]
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [← mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
      nlinarith [mul_le_mul_of_nonneg_left hy.le hq]
    refine h1.trans ?_
    rw [hg2, ← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) ?_ 2
    refine (mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le).trans ?_
    rw [hNdef, hWdef]
    have h2 := mul_le_mul_of_nonneg_left hfN hW.le
    rw [hWdef] at h2
    calc Real.exp (q * R) * (Real.exp (5 * Λ ^ 3 * (‖ζ‖ ^ 2 + q ^ 2) * (2 * (t : ℝ))) *
          (Real.exp (-q * ((j : ℝ) * r)) * ‖f‖))
        = Real.exp (q * R) * Real.exp (5 * Λ ^ 3 * (‖ζ‖ ^ 2 + q ^ 2) * (2 * (t : ℝ))) *
          Real.exp (-q * ((j : ℝ) * r)) * ‖f‖ := by ring
      _ ≤ _ := h2
  have hmain := hsup A hA i ζ P Pdag hP t x R hR hRt hRζ f N hN hlocal
  -- the exponent
  have hexp : W ≤ Real.exp 1 *
      Real.exp (10 * Λ ^ 3 * ‖ζ‖ ^ 2 * (t : ℝ) - (j : ℝ) ^ 2 / (80 * Λ ^ 3)) := by
    rw [hWdef, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hqR : q * R ≤ (j : ℝ) / (20 * Λ ^ 3) := by
      refine (mul_le_mul_of_nonneg_left hRr hq).trans (le_of_eq ?_)
      rw [hqdef]
      field_simp
    have e1 : 5 * Λ ^ 3 * q ^ 2 * (2 * (t : ℝ)) = (j : ℝ) ^ 2 / (40 * Λ ^ 3) := by
      rw [hqdef, ← hr2]
      field_simp
      ring
    have e2 : -q * ((j : ℝ) * r) = -((j : ℝ) ^ 2 / (20 * Λ ^ 3)) := by
      rw [hqdef]
      field_simp
    have e3 : 5 * Λ ^ 3 * (‖ζ‖ ^ 2 + q ^ 2) * (2 * (t : ℝ)) =
        10 * Λ ^ 3 * ‖ζ‖ ^ 2 * (t : ℝ) + (j : ℝ) ^ 2 / (40 * Λ ^ 3) := by
      rw [← e1]
      ring
    have key : (j : ℝ) / (20 * Λ ^ 3) + (j : ℝ) ^ 2 / (40 * Λ ^ 3) -
        (j : ℝ) ^ 2 / (20 * Λ ^ 3) ≤ 1 - (j : ℝ) ^ 2 / (80 * Λ ^ 3) := by
      have h0 : (0 : ℝ) < 80 * Λ ^ 3 := by positivity
      have h1 : 4 * (j : ℝ) - (j : ℝ) ^ 2 ≤ 80 * Λ ^ 3 := by
        nlinarith [sq_nonneg ((j : ℝ) - 2)]
      have e : (j : ℝ) / (20 * Λ ^ 3) + (j : ℝ) ^ 2 / (40 * Λ ^ 3) -
          (j : ℝ) ^ 2 / (20 * Λ ^ 3) =
            (4 * (j : ℝ) - (j : ℝ) ^ 2) / (80 * Λ ^ 3) - (j : ℝ) ^ 2 / (80 * Λ ^ 3) := by
        field_simp
        ring
      have h2 : (4 * (j : ℝ) - (j : ℝ) ^ 2) / (80 * Λ ^ 3) ≤ 1 := (div_le_one h0).mpr h1
      linarith
    rw [e3, e2]
    linarith
  -- the volume factor
  have hvol : √((2 * (((j : ℝ) + 1) * r)) ^ d) / √(R ^ d) ≤
      2 ^ d * k ^ d * (1 + (j : ℝ)) ^ d := by
    have hj : (1 : ℝ) ≤ 1 + (j : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    set b : ℝ := 2 * (1 + (j : ℝ)) * k with hbdef
    have hb : 1 ≤ b := by
      have h1 : (1 : ℝ) ≤ 2 * (1 + (j : ℝ)) := by linarith
      exact one_le_mul_of_one_le_of_one_le h1 hk
    have e : (2 * (((j : ℝ) + 1) * r)) ^ d = b ^ d * R ^ d := by
      rw [← mul_pow]
      congr 1
      rw [hbdef, hRdef]
      field_simp
      ring
    have hbd : (1 : ℝ) ≤ b ^ d := one_le_pow₀ hb
    rw [e, Real.sqrt_mul (by positivity), mul_div_assoc,
      div_self (Real.sqrt_pos.mpr (pow_pos hR d)).ne', mul_one]
    have hsq : √(b ^ d) ≤ b ^ d :=
      Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hbd two_ne_zero⟩
    refine hsq.trans_eq ?_
    rw [hbdef, mul_pow, mul_pow]
    ring
  filter_upwards [hmain] with y hy hyc
  have hyR : euclideanNorm (y - x) < c₀ * R := by
    have hmin : min r 1 / 5 ≤ R := by
      have h5 : k ≤ 1 + 4 * r := by
        rw [hkdef]
        have := mul_le_mul_of_nonneg_right hζ hr.le
        linarith
      rw [hRdef, le_div_iff₀ hk0]
      rcases le_total r 1 with h | h
      · rw [min_eq_left h]
        nlinarith
      · rw [min_eq_right h]
        nlinarith
    have h0 : 0 < min r 1 := lt_min hr one_pos
    calc euclideanNorm (y - x) ≤ c * min r 1 := hyc
      _ ≤ c₀ / 10 * min r 1 := mul_le_mul_of_nonneg_right (min_le_left _ _) h0.le
      _ < c₀ * (min r 1 / 5) := by nlinarith [mul_pos hc₀ h0]
      _ ≤ c₀ * R := mul_le_mul_of_nonneg_left hmin hc₀.le
  refine (hy hyR).trans ?_
  have hcj : c * (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 / (80 * Λ ^ 3) := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (le_of_eq ?_)
    ring
  have hex2 : Real.exp (10 * Λ ^ 3 * ‖ζ‖ ^ 2 * (t : ℝ) - (j : ℝ) ^ 2 / (80 * Λ ^ 3)) ≤
      Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ) - c * (j : ℝ) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : 10 * Λ ^ 3 * ‖ζ‖ ^ 2 * (t : ℝ) ≤ C * ‖ζ‖ ^ 2 * (t : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) ht.le
    linarith
  set X : ℝ := Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ) - c * (j : ℝ) ^ 2) with hXdef
  have hWX : W ≤ Real.exp 1 * X :=
    hexp.trans (mul_le_mul_of_nonneg_left hex2 (Real.exp_pos _).le)
  calc C₀ * N / √(R ^ d)
      = C₀ * W * M * (√((2 * (((j : ℝ) + 1) * r)) ^ d) / √(R ^ d)) := by
        rw [hNdef]
        ring
    _ ≤ C₀ * (Real.exp 1 * X) * M * (2 ^ d * k ^ d * (1 + (j : ℝ)) ^ d) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hWX hC₀.le) hM) hvol (by positivity) (by positivity)
    _ = (C₀ * 2 ^ d * Real.exp 1) * k ^ d * (1 + (j : ℝ)) ^ d * X * M := by ring
    _ ≤ C * k ^ d * (1 + (j : ℝ)) ^ d * X * M := by
        gcongr
        exact le_max_left _ _

end EinsteinFull

#print axioms EinsteinFull.transpose_annulus_bound
