import EinsteinFull.Calculus.C7UnitInitializationSupport

/-!
# Gaussian averages of fields with local approximants

If a field is approximated in `L²`, with errors `L * exp (-b n² / (1 + t))`, by
bounded centered fields which are local in the ball of radius `R + n`, then every
finite `Lᵖ` norm of its Gaussian average at time `s` decays like `s ^ (-d / 4)`,
with a polynomial factor in `1 + t`.  A polynomial factor is absorbed by
`exp (z² t)` as soon as `z √t` is at least a positive power of `t`.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace EinsteinFull

open EinsteinRelation EinsteinRelation.Clock EinsteinFull.Blueprint
open EinsteinFull.UnitInitialization

/-- A polynomial weight summed against a Gaussian of variance of order `τ`. -/
theorem tsum_add_two_pow_mul_exp_neg_sq_div_le (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, 1 ≤ τ →
      Summable (fun n : ℕ => ((n : ℝ) + 2) ^ k * Real.exp (-(c * (n : ℝ) ^ 2 / τ))) ∧
      (∑' n : ℕ, ((n : ℝ) + 2) ^ k * Real.exp (-(c * (n : ℝ) ^ 2 / τ))) ≤
        K * τ ^ (((k : ℝ) + 1) / 2) := by
  refine ⟨2 * Real.exp ((k : ℝ) + ((k : ℝ) + 1) ^ 2 / (4 * c)), by positivity,
    fun τ hτ => ?_⟩
  have hτ0 : 0 < τ := by linarith
  set E : ℝ := Real.exp ((k : ℝ) + ((k : ℝ) + 1) ^ 2 / (4 * c)) with hE
  set q : ℝ := √τ with hqdef
  have hq : 1 ≤ q := by
    rw [hqdef]
    exact Real.one_le_sqrt.mpr hτ
  have hq0 : 0 < q := by linarith
  have hq2 : q ^ 2 = τ := Real.sq_sqrt hτ0.le
  set r : ℝ := Real.exp (-(1 / q)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (by positivity)
  have hterm (n : ℕ) : ((n : ℝ) + 2) ^ k * Real.exp (-(c * (n : ℝ) ^ 2 / τ)) ≤
      q ^ k * E * r ^ n := by
    set x : ℝ := (n : ℝ) / q with hx
    have hx0 : 0 ≤ x := by positivity
    have hnx : (n : ℝ) = q * x := by
      rw [hx]
      field_simp
    have h1 : (n : ℝ) + 2 ≤ q * (x + 2) := by
      rw [hnx]
      nlinarith
    have h2 : x + 2 ≤ Real.exp (x + 1) := by
      have := Real.add_one_le_exp (x + 1)
      linarith
    have h3 : ((n : ℝ) + 2) ^ k ≤ q ^ k * Real.exp ((k : ℝ) * (x + 1)) := by
      rw [Real.exp_nat_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (h1.trans (mul_le_mul_of_nonneg_left h2 hq0.le)) k
    have h4 : c * (n : ℝ) ^ 2 / τ = c * x ^ 2 := by
      rw [hnx, ← hq2]
      field_simp
    have h5 : (k : ℝ) * (x + 1) + -(c * x ^ 2) ≤
        ((k : ℝ) + ((k : ℝ) + 1) ^ 2 / (4 * c)) + (n : ℝ) * (-(1 / q)) := by
      have h6 : (n : ℝ) * (-(1 / q)) = -x := by
        rw [hx]
        ring
      have h7 : ((k : ℝ) + 1) * x - c * x ^ 2 ≤ ((k : ℝ) + 1) ^ 2 / (4 * c) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (2 * c * x - ((k : ℝ) + 1))]
      rw [h6]
      nlinarith
    calc
      _ ≤ (q ^ k * Real.exp ((k : ℝ) * (x + 1))) * Real.exp (-(c * x ^ 2)) := by
        rw [h4]
        exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = q ^ k * Real.exp ((k : ℝ) * (x + 1) + -(c * x ^ 2)) := by
        rw [Real.exp_add]
        ring
      _ ≤ q ^ k * Real.exp (((k : ℝ) + ((k : ℝ) + 1) ^ 2 / (4 * c)) +
          (n : ℝ) * (-(1 / q))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h5) (by positivity)
      _ = _ := by
        rw [Real.exp_add, Real.exp_nat_mul, ← hE, ← hr]
        ring
  have hgeo : Summable (fun n : ℕ => q ^ k * E * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hsum : Summable (fun n : ℕ =>
      ((n : ℝ) + 2) ^ k * Real.exp (-(c * (n : ℝ) ^ 2 / τ))) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hterm hgeo
  refine ⟨hsum, ?_⟩
  have hinv : (1 - r)⁻¹ ≤ 2 * q := by
    have h1 : r ≤ q / (q + 1) := by
      have h2 : 1 / q + 1 ≤ Real.exp (1 / q) := Real.add_one_le_exp _
      have h3 : (Real.exp (1 / q))⁻¹ ≤ (1 / q + 1)⁻¹ := inv_anti₀ (by positivity) h2
      rw [hr, Real.exp_neg]
      refine h3.trans (le_of_eq ?_)
      field_simp
      ring
    have h4 : (q + 1)⁻¹ ≤ 1 - r := by
      have h5 : q / (q + 1) = 1 - (q + 1)⁻¹ := by
        field_simp
        ring
      rw [h5] at h1
      linarith
    have h6 := inv_anti₀ (by positivity : (0 : ℝ) < (q + 1)⁻¹) h4
    rw [inv_inv] at h6
    linarith
  have hpow : q ^ (k + 1) = τ ^ (((k : ℝ) + 1) / 2) := by
    rw [hqdef, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]
    congr 1
    push_cast
    ring
  calc
    _ ≤ ∑' n : ℕ, q ^ k * E * r ^ n := Summable.tsum_le_tsum hterm hsum hgeo
    _ = q ^ k * E * (1 - r)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    _ ≤ q ^ k * E * (2 * q) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2 * E * q ^ (k + 1) := by ring
    _ = _ := by rw [hpow]

/-- **Averages of fields with local approximants.**  The power of `1 + t` does not
depend on the exponent `p`; the constant does. -/
theorem gaussian_average_of_local_approximants (d : ℕ) (Λ r R b p : ℝ)
    (hR : 0 ≤ R) (hb : 0 < b) (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (hd : 2 ≤ d) {r₀ : ℝ} (Q : EnvironmentLaw d Λ r₀),
      HasFiniteRange r (reducedLaw Q) →
      ∀ t B L : ℝ, 0 ≤ t → 0 ≤ B → 0 ≤ L →
      ∀ (H : Lp ℂ 2 (reducedLaw Q)) (K : ℕ → Lp ℂ 2 (reducedLaw Q)),
      (∀ n, ∀ᵐ ω ∂reducedLaw Q, ‖K n ω‖ ≤ B) →
      (∀ n : ℕ, IsComplexLocalObservation Q (R + n) (K n)) →
      (∀ n, (∫ ω, K n ω ∂reducedLaw Q) = 0) →
      (∀ n : ℕ, ‖H - K n‖ ≤ L * Real.exp (-(b * (n : ℝ) ^ 2 / (1 + t)))) →
      ∀ s : ℝ, ∀ hs : 0 < s,
      MemLp (gaussianAverage hd Q s hs H : FieldPair d → ℂ)
        (ENNReal.ofReal p) (reducedLaw Q) ∧
      (eLpNorm (gaussianAverage hd Q s hs H : FieldPair d → ℂ)
        (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤
          C * (1 + t) ^ (((d : ℝ) + 1) / 2) * (B + L) * s ^ (-(d : ℝ) / 4) := by
  have hp0 : 0 < p := by linarith
  have hθ : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
  have hθ' : 0 ≤ 1 / p := by positivity
  have hθsum : (p - 1) / p + 1 / p = 1 := by
    field_simp
    ring
  obtain ⟨M, hM⟩ := exists_nat_gt (|r| + 2 * R + 4)
  have hMpos : (0 : ℝ) < M := by linarith [abs_nonneg r]
  have hMne : M ≠ 0 := by exact_mod_cast hMpos.ne'
  have hMtwo : 0 ≤ (M : ℝ) - 2 := by linarith [abs_nonneg r]
  obtain ⟨C, hC, hbound⟩ := exists_gaussian_average_norm_approximants_bound d Λ r p hp
  obtain ⟨K₀, hK₀, hsumK⟩ :=
    tsum_add_two_pow_mul_exp_neg_sq_div_le d (div_pos hb hp0)
  obtain ⟨K₁, _, hsumK₁⟩ := tsum_add_two_pow_mul_exp_neg_sq_div_le 0 hb
  refine ⟨C * 2 * (M : ℝ) ^ d * (1 + 2 * K₀), by positivity, ?_⟩
  intro hd r₀ Q hfr t B L ht hB hL H K hKB hlocal hmean herr s hs
  set τ : ℝ := 1 + t with hτdef
  have hτ : 1 ≤ τ := by linarith
  set N : ℕ → ℕ := fun n => M * (n + 1) with hN
  set a : ℕ → ℝ := fun n => L * Real.exp (-(b * (n : ℝ) ^ 2 / τ)) with ha_def
  have ha0 (n : ℕ) : 0 ≤ a n := mul_nonneg hL (Real.exp_pos _).le
  have ha : Summable a := by
    refine (Summable.mul_left L (hsumK₁ τ hτ).1).congr (fun n => ?_)
    simp only [ha_def, pow_zero, one_mul]
  have hstep (n : ℕ) : a (n + 1) ≤ a n := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hL
    gcongr
    omega
  set w : ℕ → ℝ := fun n => (N (n + 1) : ℝ) ^ d * (a n + a (n + 1)) ^ (1 / p) with hw_def
  set v : ℕ → ℝ := fun n =>
    ((n : ℝ) + 2) ^ d * Real.exp (-(b / p * (n : ℝ) ^ 2 / τ)) with hv_def
  have hwv (n : ℕ) : w n ≤ (M : ℝ) ^ d * (2 * L ^ (1 / p)) * v n := by
    have h1 : (a n + a (n + 1)) ^ (1 / p) ≤
        2 * L ^ (1 / p) * Real.exp (-(b / p * (n : ℝ) ^ 2 / τ)) := by
      calc
        _ ≤ (2 * a n) ^ (1 / p) :=
          Real.rpow_le_rpow (add_nonneg (ha0 _) (ha0 _)) (by linarith [hstep n]) hθ'
        _ = (2 : ℝ) ^ (1 / p) * L ^ (1 / p) *
            Real.exp (-(b * (n : ℝ) ^ 2 / τ)) ^ (1 / p) := by
          rw [ha_def]
          dsimp only
          rw [Real.mul_rpow (by norm_num) (mul_nonneg hL (Real.exp_pos _).le),
            Real.mul_rpow hL (Real.exp_pos _).le, mul_assoc]
        _ ≤ 2 * L ^ (1 / p) * Real.exp (-(b * (n : ℝ) ^ 2 / τ)) ^ (1 / p) := by
          have h2 : (2 : ℝ) ^ (1 / p) ≤ 2 := by
            conv_rhs => rw [← Real.rpow_one 2]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
              ((div_le_one hp0).mpr (by linarith))
          gcongr
        _ = _ := by
          rw [← Real.exp_mul]
          congr 2
          ring
    have h3 : (N (n + 1) : ℝ) ^ d = (M : ℝ) ^ d * ((n : ℝ) + 2) ^ d := by
      rw [← mul_pow, hN]
      push_cast
      ring
    calc
      w n ≤ (N (n + 1) : ℝ) ^ d *
          (2 * L ^ (1 / p) * Real.exp (-(b / p * (n : ℝ) ^ 2 / τ))) := by
        rw [hw_def]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by
        rw [h3, hv_def]
        ring
  have hv : Summable v := (hsumK τ hτ).1
  have hw0 (n : ℕ) : 0 ≤ w n :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (add_nonneg (ha0 _) (ha0 _)) _)
  have hw : Summable w := Summable.of_nonneg_of_le hw0 hwv (hv.mul_left _)
  have htsum : (∑' n, w n) ≤
      (M : ℝ) ^ d * (2 * L ^ (1 / p)) * (K₀ * τ ^ (((d : ℝ) + 1) / 2)) := by
    calc
      _ ≤ ∑' n, (M : ℝ) ^ d * (2 * L ^ (1 / p)) * v n :=
        Summable.tsum_le_tsum hwv hw (hv.mul_left _)
      _ = (M : ℝ) ^ d * (2 * L ^ (1 / p)) * ∑' n, v n := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsumK τ hτ).2 (by positivity)
  let (n : ℕ) : NeZero (N n) := ⟨Nat.mul_ne_zero hMne (Nat.succ_ne_zero n)⟩
  have hρ : Monotone (fun n : ℕ => R + (n : ℝ)) :=
    fun n m hnm => by
      dsimp only
      linarith [(Nat.cast_le.mpr hnm : (n : ℝ) ≤ m)]
  have hgap (n : ℕ) : r < (N n : ℝ) - 1 - 2 * (R + n) := by
    simp only [hN]
    push_cast
    nlinarith [mul_nonneg hMtwo (Nat.cast_nonneg (α := ℝ) n), le_abs_self r]
  have h := hbound hd Q hfr H K (fun n => R + n) N hρ hgap B hB hKB hlocal hmean
    a ha0 ha herr hw s hs
  refine ⟨h.1, h.2.trans ?_⟩
  set T : ℝ := τ ^ (((d : ℝ) + 1) / 2) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow hτ (by positivity)
  have hN0 : (N 0 : ℝ) = M := by simp [hN]
  have h2B : (2 * B) ^ ((p - 1) / p) ≤ 2 * B ^ ((p - 1) / p) := by
    rw [Real.mul_rpow (by norm_num) hB]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hB _)
    conv_rhs => rw [← Real.rpow_one 2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((div_le_one hp0).mpr (by linarith))
  have hBB : B ^ ((p - 1) / p) * B ^ (1 / p) = B := by
    rw [← Real.rpow_add' hB (by rw [hθsum]; norm_num), hθsum, Real.rpow_one]
  have hBL : B ^ ((p - 1) / p) * L ^ (1 / p) ≤ B + L := by
    refine (Real.geom_mean_le_arith_mean2_weighted hθ hθ' hB hL hθsum).trans
      (add_le_add ?_ ?_)
    · exact mul_le_of_le_one_left hB ((div_le_one hp0).mpr (by linarith))
    · exact mul_le_of_le_one_left hL ((div_le_one hp0).mpr (by linarith))
  have hmain : (2 * B) ^ ((p - 1) / p) *
      ((N 0 : ℝ) ^ d * B ^ (1 / p) + ∑' n, w n) ≤
        2 * (M : ℝ) ^ d * (1 + 2 * K₀) * T * (B + L) := by
    calc
      _ ≤ (2 * B ^ ((p - 1) / p)) *
          ((M : ℝ) ^ d * B ^ (1 / p) +
            (M : ℝ) ^ d * (2 * L ^ (1 / p)) * (K₀ * T)) := by
        rw [hN0]
        exact mul_le_mul h2B (add_le_add le_rfl htsum)
          (add_nonneg (by positivity) (tsum_nonneg hw0))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hB _))
      _ = 2 * (M : ℝ) ^ d * (B ^ ((p - 1) / p) * B ^ (1 / p) +
          2 * K₀ * T * (B ^ ((p - 1) / p) * L ^ (1 / p))) := by ring
      _ ≤ 2 * (M : ℝ) ^ d * (T * (B + L) + 2 * K₀ * T * (B + L)) := by
        rw [hBB]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact (le_add_of_nonneg_right hL).trans
            (le_mul_of_one_le_left (add_nonneg hB hL) hT1)
        · exact mul_le_mul_of_nonneg_left hBL (by positivity)
      _ = _ := by ring
  have hs0 : 0 ≤ s ^ (-(d : ℝ) / 4) := Real.rpow_nonneg hs.le _
  calc
    _ = C * ((2 * B) ^ ((p - 1) / p) *
        ((N 0 : ℝ) ^ d * B ^ (1 / p) + ∑' n, w n)) * s ^ (-(d : ℝ) / 4) := by
      simp only [hw_def]
      ring
    _ ≤ C * (2 * (M : ℝ) ^ d * (1 + 2 * K₀) * T * (B + L)) * s ^ (-(d : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmain hC) hs0
    _ = _ := by ring

/-- A power of `1 + t` is absorbed by `exp (z² t)` when `z √t` is at least a
positive power of `t`. -/
theorem power_le_exp_outside_window (η N : ℝ) (hη : 0 < η) (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ t z : ℝ, 1 ≤ t → 0 ≤ z → t ^ η ≤ z * √t →
      (1 + t) ^ N ≤ C * Real.exp (z ^ 2 * t) := by
  set k : ℕ := ⌈N / (2 * η)⌉₊ with hk
  refine ⟨(2 : ℝ) ^ N * (k.factorial : ℝ), by positivity, ?_⟩
  intro t z ht hz hwin
  have ht0 : 0 < t := by linarith
  set y : ℝ := t ^ (2 * η) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow ht (by positivity)
  have hyz : y ≤ z ^ 2 * t := by
    have h1 : y = (t ^ η) ^ 2 := by
      rw [hy, mul_comm, Real.rpow_mul ht0.le, Real.rpow_two]
    have h2 : (z * √t) ^ 2 = z ^ 2 * t := by
      rw [mul_pow, Real.sq_sqrt ht0.le]
    rw [h1, ← h2]
    exact pow_le_pow_left₀ (Real.rpow_nonneg ht0.le _) hwin 2
  have htN : t ^ N ≤ (k.factorial : ℝ) * Real.exp (z ^ 2 * t) := by
    have h1 : t ^ N = y ^ (N / (2 * η)) := by
      rw [hy, ← Real.rpow_mul ht0.le]
      congr 1
      field_simp
    have h2 : y ^ (N / (2 * η)) ≤ y ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hy1 (Nat.le_ceil _)
    have h3 : y ^ k ≤ (k.factorial : ℝ) * Real.exp y := by
      have h4 := Real.pow_div_factorial_le_exp y (by linarith) k
      rw [div_le_iff₀ (by positivity)] at h4
      linarith
    rw [h1]
    exact h2.trans (h3.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hyz) (by positivity)))
  calc
    (1 + t) ^ N ≤ (2 * t) ^ N :=
      Real.rpow_le_rpow (by linarith) (by linarith) hN
    _ = (2 : ℝ) ^ N * t ^ N := Real.mul_rpow (by norm_num) ht0.le
    _ ≤ (2 : ℝ) ^ N * ((k.factorial : ℝ) * Real.exp (z ^ 2 * t)) :=
      mul_le_mul_of_nonneg_left htN (by positivity)
    _ = _ := by ring

end EinsteinFull

#print axioms EinsteinFull.tsum_add_two_pow_mul_exp_neg_sq_div_le
#print axioms EinsteinFull.gaussian_average_of_local_approximants
#print axioms EinsteinFull.power_le_exp_outside_window
