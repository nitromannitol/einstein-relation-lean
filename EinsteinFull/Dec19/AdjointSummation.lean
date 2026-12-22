import EinsteinFull.Dec19.AdjointCoreSup

/-! From a local sup estimate and an off-diagonal `L²` estimate of an evolution
on `L²(ℝ^d)` to its bound on bounded data. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace EinsteinFull
open EinsteinRelation

variable {d : ℕ}

/-- The local sup estimate of an evolution at scale `R`. -/
def AdjLocal (T : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Vec d))) (ζ : ℂ)
    (C₀ c₀ : ℝ) : Prop :=
  ∀ (t : ℝ≥0) (x₀ : Vec d) (R : ℝ), 0 < R → R ^ 2 ≤ (t : ℝ) → R * ‖ζ‖ ≤ 1 →
  ∀ (f : Lp ℂ 2 (volume : Measure (Vec d))) (N : ℝ), 0 ≤ N →
    (∀ s : ℝ≥0, |(s : ℝ) - (t : ℝ)| ≤ R ^ 2 →
      ∫ x in {x | euclideanNorm (x - x₀) < R}, ‖(T s f) x‖ ^ 2 ≤ N ^ 2) →
    ∀ᵐ x ∂volume, euclideanNorm (x - x₀) < c₀ * R →
      ‖(T t f) x‖ ≤ C₀ * N / √(R ^ d)

/-- The off-diagonal `L²` estimate of an evolution. -/
def AdjOff (T : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Vec d))) (ζ : ℂ) (Λ : ℝ) : Prop :=
  ∀ (x : Vec d) (s : ℝ≥0) (q R ρ : ℝ), 0 ≤ q →
  ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
    (∀ᵐ y ∂volume, euclideanNorm (y - x) < ρ → f y = 0) →
    (∫ y in {y | euclideanNorm (y - x) < R}, ‖(T s f) y‖ ^ 2) ≤
      (Real.exp (q * R) * Real.exp (5 * Λ ^ 3 * (‖ζ‖ ^ 2 + q ^ 2) * (s : ℝ)) *
        Real.exp (-q * ρ) * ‖f‖) ^ 2

/-- The bound of an evolution on bounded data supported in an annulus. -/
def AdjAnnulus (T : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Vec d))) (ζ : ℂ)
    (C c : ℝ) : Prop :=
  ∀ t : ℝ≥0, 0 < (t : ℝ) → ∀ (x : Vec d) (j : ℕ) (M : ℝ), 0 ≤ M →
  ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
    (∀ᵐ y ∂volume, ¬ ((j : ℝ) * √(t : ℝ) ≤ euclideanNorm (y - x) ∧
        euclideanNorm (y - x) < ((j : ℝ) + 1) * √(t : ℝ)) → f y = 0) →
    (∀ᵐ y ∂volume, ‖f y‖ ≤ M) →
    ∀ᵐ y ∂volume, euclideanNorm (y - x) ≤ c * min (√(t : ℝ)) 1 →
      ‖(T t f) y‖ ≤ C * (1 + ‖ζ‖ * √(t : ℝ)) ^ d * (1 + (j : ℝ)) ^ d *
        Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ) - c * (j : ℝ) ^ 2) * M

set_option maxHeartbeats 1000000 in
/-- The local sup estimate and the off-diagonal estimate give the annulus
bound, with constants which do not depend on the evolution. -/
theorem adj_annulus_of_local (d : ℕ) (Λ C₀ c₀ : ℝ) (hΛ : 1 ≤ Λ) (hC₀ : 0 < C₀)
    (hc₀ : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ ζ : ℂ, ‖ζ‖ ≤ 4 →
    ∀ T : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Vec d)),
      AdjLocal T ζ C₀ c₀ → AdjOff T ζ Λ → AdjAnnulus T ζ C c := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hΛ3 : 1 ≤ Λ ^ 3 := one_le_pow₀ hΛ
  set C : ℝ := max (C₀ * 2 ^ d * Real.exp 1) (10 * Λ ^ 3) with hCdef
  set c : ℝ := min (c₀ / 10) (1 / (80 * Λ ^ 3)) with hcdef
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨C, c, hC, hc, ?_⟩
  intro ζ hζ T hsup hoff t ht x j M hM f hsupp hbound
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
  set q : ℝ := (j : ℝ) / (20 * Λ ^ 3 * r) with hqdef
  have hq : 0 ≤ q := by positivity
  set ψ : Vec d → ℝ := fun y => euclideanNorm (y - x) with hψdef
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
  have hfρ : ∀ᵐ y ∂volume, euclideanNorm (y - x) < (j : ℝ) * r → f y = 0 := by
    filter_upwards [hsupp] with y hy h
    exact hy fun h' => absurd h'.1 (not_le.mpr h)
  have hlocal : ∀ s : ℝ≥0, |(s : ℝ) - (t : ℝ)| ≤ R ^ 2 →
      ∫ y in {y | euclideanNorm (y - x) < R}, ‖(T s f) y‖ ^ 2 ≤ N ^ 2 := by
    intro s hs
    have hs2 : (s : ℝ) ≤ 2 * (t : ℝ) := by
      have := (abs_le.mp hs).2
      linarith
    refine (hoff x s q R ((j : ℝ) * r) hq f hfρ).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    rw [hNdef, hWdef]
    refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le) (Real.exp_pos _).le) hfN (norm_nonneg _)
      (by positivity)
    exact mul_le_mul_of_nonneg_left hs2 (by positivity)
  have hmain := hsup t x R hR hRt hRζ f N hN hlocal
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

theorem adj_euclideanNorm_le_card {d : ℕ} (z : Vec d) : euclideanNorm z ≤ d * ‖z‖ := by
  unfold euclideanNorm euclideanSq dot
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h : ∀ i, z i * z i ≤ ‖z‖ ^ 2 := fun i => by
    rw [← sq, ← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast Nat.le_self_pow two_ne_zero d

/-- The annulus bounds, summed over the annuli and over countably many
centres, give the bound on bounded data. -/
theorem adj_bounded_of_annulus (d : ℕ) (hd : 2 ≤ d) (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ C' : ℝ, 0 < C' ∧
    ∀ (ζ : ℂ) (T : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Vec d))),
      (∀ f, T 0 f = f) → AdjAnnulus T ζ C c →
    ∀ (t : ℝ≥0) (M : ℝ), 0 ≤ M →
    ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
      (∀ᵐ y ∂volume, ‖f y‖ ≤ M) →
      ∀ᵐ y ∂volume, ‖(T t f) y‖ ≤ C' * Real.exp (C' * ‖ζ‖ ^ 2 * (t : ℝ)) * M := by
  set a : ℕ → ℝ := fun j => (1 + (j : ℝ)) ^ d * Real.exp (-c * (j : ℝ) ^ 2) with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => by positivity
  have has : Summable a := by
    have h1 := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul d hc)
    refine Summable.of_nonneg_of_le ha0 (fun j => ?_) (h1.mul_left (Real.exp c))
    have hj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero j
    change (1 + (j : ℝ)) ^ d * Real.exp (-c * (j : ℝ) ^ 2) ≤
      Real.exp c * (((j + 1 : ℕ) : ℝ) ^ d * Real.exp (-c * ((j + 1 : ℕ) : ℝ)))
    rw [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ),
      show Real.exp c * (((j : ℝ) + 1) ^ d * Real.exp (-c * ((j : ℝ) + 1))) =
        ((j : ℝ) + 1) ^ d * (Real.exp c * Real.exp (-c * ((j : ℝ) + 1))) by ring,
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hj hc.le]
  set S : ℝ := ∑' j, a j with hS
  have hS0 : 0 ≤ S := tsum_nonneg ha0
  set C' : ℝ := max (C * Real.exp (d / 4) * S + 1) (C + d) with hC'
  have hC'0 : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C', hC'0, ?_⟩
  intro ζ T hT0 hann t M hM f hf
  rcases eq_or_lt_of_le t.coe_nonneg with ht | ht
  · have ht0 : t = 0 := by exact_mod_cast ht.symm
    subst ht0
    have h1 : 1 ≤ C' := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      exact le_trans (by linarith) (le_max_right _ _)
    filter_upwards [hf] with y hy
    rw [hT0]
    simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one]
    exact hy.trans (le_mul_of_one_le_left hM h1)
  set r : ℝ := √(t : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr ht
  have hr2 : r ^ 2 = (t : ℝ) := Real.sq_sqrt ht.le
  set ρ : ℝ := c * min r 1 with hρ
  have hρ0 : 0 < ρ := mul_pos hc (lt_min hr0 one_pos)
  set k : ℝ := 1 + ‖ζ‖ * r with hk
  set B : ℝ := C * k ^ d * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * M with hB
  have hB0 : 0 ≤ B := by positivity
  have hnc : ∀ x : Vec d, Continuous fun y => euclideanNorm (y - x) := by
    intro x
    unfold euclideanNorm euclideanSq dot
    fun_prop
  -- the bound near one centre
  have hcentre : ∀ x : Vec d, ∀ᵐ y ∂volume, y ∈ {y | euclideanNorm (y - x) ≤ ρ} →
      ‖(T t f) y‖ ≤ B * S := by
    intro x
    set E : ℕ → Set (Vec d) := fun j =>
      {y | (j : ℝ) * r ≤ euclideanNorm (y - x) ∧ euclideanNorm (y - x) < ((j : ℝ) + 1) * r}
      with hE
    have hEm : ∀ j, MeasurableSet (E j) := fun j =>
      (measurableSet_le measurable_const (hnc x).measurable).inter
        (measurableSet_lt (hnc x).measurable measurable_const)
    have hfm : ∀ j, MemLp ((E j).indicator f) 2 volume := fun j =>
      (Lp.memLp f).indicator (hEm j)
    set F : ℕ → Lp ℂ 2 (volume : Measure (Vec d)) := fun j => (hfm j).toLp _ with hF
    have hpiece : ∀ j, ∀ᵐ y ∂volume, euclideanNorm (y - x) ≤ ρ →
        ‖(T t (F j)) y‖ ≤ B * a j := by
      intro j
      have h1 : ∀ᵐ y ∂volume, y ∉ E j → F j y = 0 := by
        filter_upwards [(hfm j).coeFn_toLp] with y hy hyE
        rw [hy, Set.indicator_of_notMem hyE]
      have h2 : ∀ᵐ y ∂volume, ‖F j y‖ ≤ M := by
        filter_upwards [(hfm j).coeFn_toLp, hf] with y hy hfy
        rw [hy]
        exact (norm_indicator_le_norm_self _ _).trans hfy
      filter_upwards [hann t ht x j M hM (F j) h1 h2] with y hy hyρ
      refine (hy hyρ).trans (le_of_eq ?_)
      simp only [hB, ha, sub_eq_add_neg, Real.exp_add, neg_mul]
      ring
    set g : ℕ → Lp ℂ 2 (volume : Measure (Vec d)) := fun n => ∑ j ∈ Finset.range n, F j with hg
    have hgae : ∀ n, ∀ᵐ y ∂volume,
        g n y = {y | euclideanNorm (y - x) < (n : ℝ) * r}.indicator f y := by
      intro n
      induction n with
      | zero =>
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Vec d))] with y hy
        have h0 : y ∉ {y | euclideanNorm (y - x) < ((0 : ℕ) : ℝ) * r} := by
          rw [mem_setOf_eq, Nat.cast_zero, zero_mul, not_lt]
          exact Real.sqrt_nonneg _
        rw [Set.indicator_of_notMem h0]
        simpa [hg] using hy
      | succ n ih =>
        have hsucc : g (n + 1) = g n + F n := Finset.sum_range_succ _ _
        filter_upwards [ih, (hfm n).coeFn_toLp, Lp.coeFn_add (g n) (F n)] with y h1 h2 h3
        rw [hsucc, h3, Pi.add_apply, h1, h2]
        have hmono : (n : ℝ) * r ≤ ((n : ℝ) + 1) * r :=
          mul_le_mul_of_nonneg_right (by linarith) hr0.le
        simp only [Set.indicator_apply, mem_setOf_eq, hE, Nat.cast_add, Nat.cast_one]
        by_cases ha1 : euclideanNorm (y - x) < (n : ℝ) * r
        · rw [if_pos ha1, if_neg (fun h => absurd h.1 (not_le.mpr ha1)),
            if_pos (ha1.trans_le hmono), add_zero]
        · rw [if_neg ha1, zero_add]
          exact if_congr (and_iff_right (not_lt.mp ha1)) rfl rfl
    have hgt : Tendsto g atTop (𝓝 f) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun n => ‖g n - f‖ ^ 2) atTop (𝓝 0) := by
        have h : Tendsto (fun n => ∫ y, ‖(g n - f) y‖ ^ 2) atTop
            (𝓝 (∫ _ : Vec d, (0 : ℝ))) := by
          refine tendsto_integral_of_dominated_convergence (fun y => ‖f y‖ ^ 2)
            (fun n => ((Lp.aestronglyMeasurable (g n - f)).norm.pow 2))
            (Lp.memLp f).norm.integrable_sq ?_ ?_
          · intro n
            filter_upwards [hgae n, Lp.coeFn_sub (g n) f] with y h1 h2
            rw [Real.norm_of_nonneg (sq_nonneg _), h2, Pi.sub_apply, h1]
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            by_cases hy : y ∈ {y | euclideanNorm (y - x) < (n : ℝ) * r}
            · rw [Set.indicator_of_mem hy, sub_self, norm_zero]
              exact norm_nonneg _
            · rw [Set.indicator_of_notMem hy, zero_sub, norm_neg]
          · filter_upwards [ae_all_iff.mpr hgae,
              ae_all_iff.mpr (fun n => Lp.coeFn_sub (g n) f)] with y h1 h2
            refine tendsto_const_nhds.congr' ?_
            obtain ⟨N, hN⟩ := exists_nat_gt (euclideanNorm (y - x) / r)
            filter_upwards [eventually_ge_atTop N] with n hn
            have hlt : euclideanNorm (y - x) < (n : ℝ) * r := by
              rw [div_lt_iff₀ hr0] at hN
              exact hN.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hr0.le)
            rw [h2 n, Pi.sub_apply, h1 n, Set.indicator_of_mem
              (show y ∈ {y | euclideanNorm (y - x) < (n : ℝ) * r} from hlt), sub_self, norm_zero]
            simp
        rw [integral_zero] at h
        exact h.congr fun n => (adj_norm_sq_eq_integral _).symm
      have h := hsq.sqrt
      rw [Real.sqrt_zero] at h
      exact h.congr fun n => Real.sqrt_sq (norm_nonneg _)
    refine adj_ae_bound_of_tendsto (w := fun n => T t (g n)) (K := fun _ => B * S)
      (((T t).continuous.tendsto f).comp hgt) tendsto_const_nhds (fun n => ?_)
    have hsum : T t (g n) = ∑ j ∈ Finset.range n, T t (F j) := map_sum (T t) F _
    filter_upwards [ae_all_iff.mpr hpiece,
      Lp.coeFn_finsetSum (Finset.range n) (fun j => T t (F j))] with y h1 h2 hy
    rw [hsum, h2, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h1 j hy).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (has.sum_le_tsum _ (fun j _ => ha0 j)) hB0
  -- countably many centres
  have hall := ae_all_iff.mpr fun n => hcentre (TopologicalSpace.denseSeq (Vec d) n)
  filter_upwards [hall] with y hy
  obtain ⟨n, hn⟩ : ∃ n, dist y (TopologicalSpace.denseSeq (Vec d) n) < ρ / (d + 1) :=
    (TopologicalSpace.denseRange_denseSeq (Vec d)).exists_dist_lt y (by positivity)
  have hmem : euclideanNorm (y - TopologicalSpace.denseSeq (Vec d) n) ≤ ρ := by
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hn
    refine (adj_euclideanNorm_le_card _).trans (le_trans ?_ hn.le)
    nlinarith [norm_nonneg (y - TopologicalSpace.denseSeq (Vec d) n)]
  refine (hy n hmem).trans ?_
  have hkexp : k ^ d ≤ Real.exp (d / 4) * Real.exp (d * ‖ζ‖ ^ 2 * (t : ℝ)) := by
    have h1 : k ≤ Real.exp (1 / 4 + ‖ζ‖ ^ 2 * (t : ℝ)) := by
      have h2 : k ≤ Real.exp (‖ζ‖ * r) := by
        rw [hk, add_comm]
        exact Real.add_one_le_exp _
      refine h2.trans (Real.exp_le_exp.mpr ?_)
      rw [← hr2, ← mul_pow]
      nlinarith [sq_nonneg (‖ζ‖ * r - 1 / 2)]
    refine (pow_le_pow_left₀ (by positivity) h1 d).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hexp : Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * Real.exp (d * ‖ζ‖ ^ 2 * (t : ℝ)) ≤
      Real.exp (C' * ‖ζ‖ ^ 2 * (t : ℝ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : C + d ≤ C' := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖ζ‖)) t.coe_nonneg
    linarith
  calc B * S = C * S * k ^ d * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * M := by rw [hB]; ring
    _ ≤ C * S * (Real.exp (d / 4) * Real.exp (d * ‖ζ‖ ^ 2 * (t : ℝ))) *
          Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * M := by
        gcongr
    _ = (C * Real.exp (d / 4) * S) *
          (Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * Real.exp (d * ‖ζ‖ ^ 2 * (t : ℝ))) * M := by
        ring
    _ ≤ C' * Real.exp (C' * ‖ζ‖ ^ 2 * (t : ℝ)) * M := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hexp (by positivity) hC'0.le) hM
        exact le_trans (by linarith) (le_max_left _ _)

end EinsteinFull
