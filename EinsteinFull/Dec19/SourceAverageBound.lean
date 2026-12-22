import EinsteinFull.Blueprint.G3.Proofs.W4Queue0420_1
import EinsteinFull.Blueprint.G3.Proofs.W1SplitTailClosure
import EinsteinFull.Work.W4.HomogeneousGaussianTimeDerivativeBoundSupport
import EinsteinFull.Work.W4.HomogeneousGaussianTimeDerivativeSupport

/-!
# A source operator built from homogeneous Gaussian averages

For a drift `w` and a scalar `c` with `|c| ≤ |w|`, consider the operator
`S(v) F = ½ Σ_j D_w(v)_j F_j + c H_w(v) F_0`, where `H_w(v)` is the homogeneous Gaussian
average with drift `w` and `D_w(v)_j` its first derivative in direction `j`. We show that
`S(v)` is bounded by `C e^{C|w|²v} v^{-1/2}` times the Euclidean norm of the Gaussian
averages `G_{v/4} F_j`, and that the time increment `S(v + r) - S(v)` is bounded by
`C r v^{-3/2} e^{C|w|²(v+r)}` times the Euclidean norm of the averages `G_{v/8} F_j`.
-/

open MeasureTheory
open scoped NNReal

namespace EinsteinFull
open EinsteinRelation

namespace SourceAverageBound

variable {d : ℕ} {Λ r₀ : ℝ}

/-- The Gaussian average depends only on the value of the time. -/
theorem gaussianAverage_congr (hd : 2 ≤ d) (Q : EnvironmentLaw d Λ r₀) {s t : ℝ}
    (h : s = t) (hs : 0 < s) (ht : 0 < t) (f : Lp ℂ 2 (reducedLaw Q)) :
    gaussianAverage hd Q s hs f = gaussianAverage hd Q t ht f := by
  subst h
  rfl

/-- The unforced Gaussian average is a contraction. -/
theorem norm_gaussianAverage_le (hd : 2 ≤ d) (Q : EnvironmentLaw d Λ r₀) (s : ℝ)
    (hs : 0 < s) (f : Lp ℂ 2 (reducedLaw Q)) :
    ‖gaussianAverage hd Q s hs f‖ ≤ ‖f‖ := by
  have h := norm_homogeneousAverage_le Q ⟨0, by omega⟩ s hs 0 f
  change ‖homogeneousAverage Q ⟨0, by omega⟩ s hs 0 f‖ ≤ ‖f‖
  simpa using h

/-- A single entry is bounded by the Euclidean norm of the family. -/
theorem le_sqrt_sum_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) (j : ι) :
    a j ≤ Real.sqrt (∑ l, (a l) ^ 2) :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun l _ => sq_nonneg (a l)) (Finset.mem_univ j))

/-- Parabolic scaling of the derivative factor at a quarter of the time. -/
theorem rpow_quarter {v : ℝ} (hv : 0 < v) :
    (v / 2 / 2) ^ (-((1 : ℕ) : ℝ) / 2) = 2 * v ^ (-(1 / 2 : ℝ)) := by
  have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  rw [show v / 2 / 2 = (1 / 4) * v by ring, Real.mul_rpow (by norm_num) hv.le, h4,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Halving the time multiplies the factor `v^{-1/2}` by at most two. -/
theorem rpow_half_le {v : ℝ} (hv : 0 < v) :
    (v / 2) ^ (-(1 / 2 : ℝ)) ≤ 2 * v ^ (-(1 / 2 : ℝ)) := by
  rw [show v / 2 = (1 / 2) * v by ring, Real.mul_rpow (by norm_num) hv.le]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hv.le _)
  rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, Real.rpow_neg (by norm_num),
    one_div, inv_inv]
  calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

/-- The size of the drift is absorbed by an exponential factor and `v^{-1/2}`. -/
theorem le_exp_mul_rpow {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    x ≤ Real.exp (x ^ 2 * v) * v ^ (-(1 / 2 : ℝ)) := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hp : v ^ (-(1 / 2 : ℝ)) = (Real.sqrt v)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hv.le]
  rw [hp, ← div_eq_mul_inv, le_div_iff₀ hs]
  have ht : 0 ≤ x * Real.sqrt v := mul_nonneg hx hs.le
  have h1 : x * Real.sqrt v ≤ 1 + x ^ 2 * v := by
    nlinarith [sq_nonneg (x * Real.sqrt v - 1), Real.sq_sqrt hv.le]
  linarith [Real.add_one_le_exp (x ^ 2 * v)]

/-- The factor `(v/2)⁻¹ + |w|²` of the time derivative is at most `2 v⁻¹ e^{|w|² v}`. -/
theorem inv_add_le_exp {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    (v / 2)⁻¹ + x ≤ 2 * v⁻¹ * Real.exp (x * v) := by
  have he : (v / 2)⁻¹ + x = 2 * v⁻¹ * (1 + x * v / 2) := by
    field_simp
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : 0 ≤ x * v := mul_nonneg hx hv.le
  linarith [Real.add_one_le_exp (x * v)]

/-- A first derivative of the homogeneous average is controlled by the Gaussian
average at a quarter of the time, with the factor `v^{-1/2}`. -/
theorem exists_derivative_term_bound (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (r₀ : ℝ) (Q : EnvironmentLaw d Λ r₀) (v : ℝ) (hv : 0 < v)
      (w : ℂ) (j : Fin d) (f : Lp ℂ 2 (reducedLaw Q)),
      ‖homogeneousDerivativeAverage Q ⟨0, by omega⟩ v hv w 1 (fun _ => j) f‖ ≤
        2 * C₀ * Real.exp (sourceReducedBound Λ * ‖w‖ ^ 2 * v) * v ^ (-(1 / 2 : ℝ)) *
          ‖gaussianAverage hd Q (v / 4) (by linarith) f‖ := by
  obtain ⟨C₀, hC₀, hb⟩ := Blueprint.SplitTail.exists_gaussianDerivativeAverage_bound d hd Λ hΛ 1
  refine ⟨C₀, hC₀, ?_⟩
  intro r₀ Q v hv w j f
  have h1 := Blueprint.UnforcedIdentification.norm_homogeneousDerivativeAverage_le_half hd Q
    v hv w 1 (by norm_num) (fun _ => j) f
  rw [Blueprint.SplitTail.gaussianDerivativeAverage_half_split hd Q (v / 2) (half_pos hv)] at h1
  have h2 := hb r₀ Q (v / 2 / 2) (half_pos (half_pos hv)) (fun _ => j)
    (gaussianAverage hd Q (v / 2 / 2) (half_pos (half_pos hv)) f)
  rw [rpow_quarter hv] at h2
  have h3 : gaussianAverage hd Q (v / 2 / 2) (half_pos (half_pos hv)) f =
      gaussianAverage hd Q (v / 4) (by linarith) f :=
    gaussianAverage_congr hd Q (by ring) _ _ f
  calc _ ≤ _ := h1
    _ ≤ Real.exp (sourceReducedBound Λ * ‖w‖ ^ 2 * v) *
        (C₀ * (2 * v ^ (-(1 / 2 : ℝ))) *
          ‖gaussianAverage hd Q (v / 2 / 2) (half_pos (half_pos hv)) f‖) :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := by rw [h3]; ring

/-- The first bound: the source operator at time `v` is controlled by the Gaussian
averages at time `v/4`, with the factor `v^{-1/2}`. -/
theorem exists_source_bound (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (r₀ : ℝ) (Q : EnvironmentLaw d Λ r₀) (w c : ℂ), ‖c‖ ≤ ‖w‖ →
      ∀ (F : Fin d → Lp ℂ 2 (reducedLaw Q)) (v : ℝ) (hv : 0 < v),
      ‖(1 / 2 : ℂ) • ∑ j : Fin d,
            homogeneousDerivativeAverage Q ⟨0, by omega⟩ v hv w 1 (fun _ => j) (F j) +
          c • homogeneousAverage Q ⟨0, by omega⟩ v hv w (F ⟨0, by omega⟩)‖ ≤
        A * Real.exp (A * ‖w‖ ^ 2 * v) * v ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (∑ j : Fin d, ‖gaussianAverage hd Q (v / 4) (by linarith) (F j)‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hD⟩ := exists_derivative_term_bound d hd Λ hΛ
  have hK : 0 < sourceReducedBound Λ :=
    mul_pos (Real.exp_pos _) (by nlinarith [sq_nonneg Λ])
  refine ⟨d * C₀ + sourceReducedBound Λ + 2, by
    have : 0 ≤ (d : ℝ) * C₀ := mul_nonneg (Nat.cast_nonneg d) hC₀.le
    linarith, ?_⟩
  intro r₀ Q w c hc F v hv
  set K := sourceReducedBound Λ with hKdef
  set A := (d : ℝ) * C₀ + K + 2 with hAdef
  have h4 : 0 < v / 4 := by linarith
  set N := Real.sqrt (∑ j : Fin d, ‖gaussianAverage hd Q (v / 4) h4 (F j)‖ ^ 2) with hNdef
  set P := v ^ (-(1 / 2 : ℝ)) with hPdef
  set E := Real.exp (K * ‖w‖ ^ 2 * v) with hEdef
  set X := Real.exp (A * ‖w‖ ^ 2 * v) with hXdef
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hP : 0 < P := Real.rpow_pos_of_pos hv _
  have hE : 0 < E := Real.exp_pos _
  have hX : 0 < X := Real.exp_pos _
  have hw2v : 0 ≤ ‖w‖ ^ 2 * v := mul_nonneg (sq_nonneg _) hv.le
  have hGj (j : Fin d) : ‖gaussianAverage hd Q (v / 4) h4 (F j)‖ ≤ N :=
    le_sqrt_sum_sq (fun l => ‖gaussianAverage hd Q (v / 4) h4 (F l)‖) j
  -- The derivative terms.
  have hsum : ‖(1 / 2 : ℂ) • ∑ j : Fin d,
      homogeneousDerivativeAverage Q ⟨0, by omega⟩ v hv w 1 (fun _ => j) (F j)‖ ≤
      d * C₀ * E * P * N := by
    rw [norm_smul]
    have hs : ‖∑ j : Fin d,
        homogeneousDerivativeAverage Q ⟨0, by omega⟩ v hv w 1 (fun _ => j) (F j)‖ ≤
        ∑ _j : Fin d, 2 * C₀ * E * P * N := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (hD r₀ Q v hv w j (F j)).trans ?_
      exact mul_le_mul_of_nonneg_left (hGj j)
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC₀.le) hE.le) hP.le)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hh]
    nlinarith
  -- The homogeneous term.
  have hH : ‖homogeneousAverage Q ⟨0, by omega⟩ v hv w (F ⟨0, by omega⟩)‖ ≤ E * N := by
    rw [Blueprint.UnforcedIdentification.homogeneousAverage_half_split hd Q v hv w]
    have hop := (homogeneousAverageCLM Q ⟨0, by omega⟩ (v / 2) (half_pos hv) (2 * w)).le_opNorm
      (gaussianAverage hd Q (v / 2) (half_pos hv) (F ⟨0, by omega⟩))
    have hn := norm_homogeneousAverageCLM_le Q ⟨0, by omega⟩ (v / 2) (half_pos hv) (2 * w)
    have he : sourceReducedBound Λ * ‖2 * w‖ ^ 2 * (v / 2) / 2 =
        sourceReducedBound Λ * ‖w‖ ^ 2 * v := by
      rw [norm_mul]
      norm_num
      ring
    rw [he] at hn
    rw [homogeneousAverageCLM_apply] at hop
    have hsplit : gaussianAverage hd Q (v / 2) (half_pos hv) (F ⟨0, by omega⟩) =
        gaussianAverage hd Q (v / 4) h4
          (gaussianAverage hd Q (v / 4) h4 (F ⟨0, by omega⟩)) := by
      rw [gaussianAverage_congr hd Q (show v / 2 = v / 4 + v / 4 by ring) (half_pos hv)
        (add_pos h4 h4)]
      exact (homogeneousAverage_add Q ⟨0, by omega⟩ (v / 4) (v / 4) h4 h4 0
        (F ⟨0, by omega⟩)).symm
    have hG : ‖gaussianAverage hd Q (v / 2) (half_pos hv) (F ⟨0, by omega⟩)‖ ≤ N := by
      rw [hsplit]
      exact (norm_gaussianAverage_le hd Q _ h4 _).trans (hGj _)
    calc _ ≤ _ := hop
      _ ≤ E * N := mul_le_mul hn hG (norm_nonneg _) hE.le
  have hcw : ‖c‖ ≤ Real.exp (‖w‖ ^ 2 * v) * P :=
    hc.trans (le_exp_mul_rpow (norm_nonneg w) hv)
  have hdC : 0 ≤ (d : ℝ) * C₀ := by positivity
  have hEX : E ≤ X := Real.exp_le_exp.mpr (by
    have : 0 ≤ (A - K) * (‖w‖ ^ 2 * v) := mul_nonneg (by rw [hAdef]; linarith) hw2v
    nlinarith)
  have hE2X : Real.exp (‖w‖ ^ 2 * v) * E ≤ X := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ (A - K - 1) * (‖w‖ ^ 2 * v) := mul_nonneg (by rw [hAdef]; linarith) hw2v
    nlinarith
  have hsecond : ‖c • homogeneousAverage Q ⟨0, by omega⟩ v hv w (F ⟨0, by omega⟩)‖ ≤
      Real.exp (‖w‖ ^ 2 * v) * P * (E * N) := by
    rw [norm_smul]
    exact mul_le_mul hcw hH (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le hP.le)
  have h1 : d * C₀ * E * P * N ≤ d * C₀ * X * P * N := by
    have := mul_le_mul_of_nonneg_left hEX
      (show 0 ≤ (d : ℝ) * C₀ * P * N from mul_nonneg (mul_nonneg hdC hP.le) hN)
    nlinarith
  have h2 : Real.exp (‖w‖ ^ 2 * v) * P * (E * N) ≤ X * P * N := by
    have := mul_le_mul_of_nonneg_right hE2X (show 0 ≤ P * N from mul_nonneg hP.le hN)
    nlinarith
  have h3 : 0 ≤ (A - d * C₀ - 1) * X * P * N := by
    have : 0 ≤ A - d * C₀ - 1 := by rw [hAdef]; linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg this hX.le) hP.le) hN
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ d * C₀ * E * P * N + Real.exp (‖w‖ ^ 2 * v) * P * (E * N) := add_le_add hsum hsecond
    _ ≤ A * X * P * N := by nlinarith

/-- The source operator propagates by the homogeneous semigroup with the same drift. -/
theorem source_add (hd : 2 ≤ d) (Q : EnvironmentLaw d Λ r₀) (w c : ℂ)
    (F : Fin d → Lp ℂ 2 (reducedLaw Q)) (S : ℝ → Lp ℂ 2 (reducedLaw Q))
    (hS : ∀ (u : ℝ) (hu : 0 < u), S u =
      (1 / 2 : ℂ) • ∑ j : Fin d,
          homogeneousDerivativeAverage Q ⟨0, by omega⟩ u hu w 1 (fun _ => j) (F j) +
        c • homogeneousAverage Q ⟨0, by omega⟩ u hu w (F ⟨0, by omega⟩))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    S (a + b) = homogeneousAverage Q ⟨0, by omega⟩ a ha w (S b) := by
  rw [hS (a + b) (add_pos ha hb), hS b hb]
  conv_rhs => rw [← homogeneousAverageCLM_apply]
  simp only [map_add, map_smul, map_sum, homogeneousAverageCLM_apply,
    homogeneousAverage_add, ← Blueprint.UnforcedIdentification.homogeneousDerivativeAverage_one_add]

end SourceAverageBound

open SourceAverageBound in
/-- The source operator `S(v) = ½ Σ_j D_w(v)_j F_j + c H_w(v) F_0` with `|c| ≤ |w|` is
bounded by `C e^{C|w|²v} v^{-1/2}` times the Euclidean norm of the averages `G_{v/4} F_j`,
and its increment `S(v + r) - S(v)` by `C r v^{-3/2} e^{C|w|²(v+r)}` times the Euclidean
norm of the averages `G_{v/8} F_j`. -/
theorem exists_norm_derivative_add_homogeneousAverage_le
    (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r₀ : ℝ) (Q : EnvironmentLaw d Λ r₀) (w c : ℂ), ‖c‖ ≤ ‖w‖ →
      ∀ (F : Fin d → Lp ℂ 2 (reducedLaw Q)) (S : ℝ → Lp ℂ 2 (reducedLaw Q)),
      (∀ (u : ℝ) (hu : 0 < u), S u =
        (1 / 2 : ℂ) • ∑ j : Fin d,
            homogeneousDerivativeAverage Q ⟨0, by omega⟩ u hu w 1 (fun _ => j) (F j) +
          c • homogeneousAverage Q ⟨0, by omega⟩ u hu w (F ⟨0, by omega⟩)) →
      ∀ (v : ℝ) (hv : 0 < v),
      (‖S v‖ ≤ C * Real.exp (C * ‖w‖ ^ 2 * v) * v ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (∑ j : Fin d, ‖gaussianAverage hd Q (v / 4) (by linarith) (F j)‖ ^ 2)) ∧
      ∀ r : ℝ, 0 ≤ r →
        ‖S (v + r) - S v‖ ≤
          C * r * v ^ (-(3 / 2 : ℝ)) * Real.exp (C * ‖w‖ ^ 2 * (v + r)) *
            Real.sqrt (∑ j : Fin d, ‖gaussianAverage hd Q (v / 8) (by linarith) (F j)‖ ^ 2) := by
  obtain ⟨A, hA, hAb⟩ := exists_source_bound d hd Λ hΛ
  set B := homogeneousGaussianTimeDerivativeBound d Λ with hBdef
  have hB : 0 < B := homogeneousGaussianTimeDerivativeBound_pos d Λ
  have hAB : 0 ≤ 4 * A * B := by
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hA) hB
    linarith
  refine ⟨4 * A * B + A + B + 1, by linarith, ?_⟩
  set C := 4 * A * B + A + B + 1 with hCdef
  have hC : 0 < C := by linarith
  have hAC : A ≤ C := by linarith
  intro r₀ Q w c hc F S hS v hv
  set P := v ^ (-(1 / 2 : ℝ)) with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos hv _
  have hw2 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  refine ⟨?_, ?_⟩
  · -- The first bound, with the constant enlarged.
    rw [hS v hv]
    refine (hAb r₀ Q w c hc F v hv).trans ?_
    have hX : Real.exp (A * ‖w‖ ^ 2 * v) ≤ Real.exp (C * ‖w‖ ^ 2 * v) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAC hw2) hv.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hAC hX (Real.exp_pos _).le hC.le) hP.le) (Real.sqrt_nonneg _)
  · intro r hr
    rcases hr.eq_or_lt with rfl | hr
    · simp
    have h2 : 0 < v / 2 := half_pos hv
    -- The semigroup law writes both times as propagations of `S (v / 2)`.
    have e1 : S (v + r) =
        homogeneousAverage Q ⟨0, by omega⟩ (v / 2 + r) (add_pos h2 hr) w (S (v / 2)) := by
      have := source_add hd Q w c F S hS (v / 2 + r) (v / 2) (add_pos h2 hr) h2
      rwa [show v / 2 + r + v / 2 = v + r by ring] at this
    have e2 : S v = homogeneousAverage Q ⟨0, by omega⟩ (v / 2) h2 w (S (v / 2)) := by
      have := source_add hd Q w c F S hS (v / 2) (v / 2) h2 h2
      rwa [add_halves] at this
    rw [e1, e2]
    have hinc := Blueprint.UnforcedIdentification.homogeneousAverage_increment_le Q
      ⟨0, by omega⟩ (v / 2) r h2 hr w (S (v / 2))
    have h8 : 0 < v / 8 := by linarith
    set N := Real.sqrt (∑ j : Fin d, ‖gaussianAverage hd Q (v / 8) h8 (F j)‖ ^ 2) with hNdef
    have hN : 0 ≤ N := Real.sqrt_nonneg _
    -- The first bound at time `v / 2`.
    have hg : ‖S (v / 2)‖ ≤ A * Real.exp (A * ‖w‖ ^ 2 * (v / 2)) * (2 * P) * N := by
      rw [hS (v / 2) h2]
      refine (hAb r₀ Q w c hc F (v / 2) h2).trans ?_
      have hsum : (∑ j : Fin d,
          ‖gaussianAverage hd Q (v / 2 / 4) (by linarith) (F j)‖ ^ 2) =
          ∑ j : Fin d, ‖gaussianAverage hd Q (v / 8) h8 (F j)‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => by
          rw [gaussianAverage_congr hd Q (show v / 2 / 4 = v / 8 by ring) _ h8]
      rw [hsum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rpow_half_le hv)
        (mul_nonneg hA.le (Real.exp_pos _).le)) hN
    have hT := inv_add_le_exp hw2 hv
    set e₀ := Real.exp (‖w‖ ^ 2 * v) with he₀
    set e₁ := Real.exp (B * ‖w‖ ^ 2 * (v / 2 + r)) with he₁
    set e₂ := Real.exp (A * ‖w‖ ^ 2 * (v / 2)) with he₂
    set Y := Real.exp (C * ‖w‖ ^ 2 * (v + r)) with hY
    have hvi : 0 ≤ v⁻¹ := inv_nonneg.mpr hv.le
    have hexp : e₀ * e₁ * e₂ ≤ Y := by
      rw [he₀, he₁, he₂, hY, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have k1 : 0 ≤ ‖w‖ ^ 2 * v * (C - 1 - B - A) :=
        mul_nonneg (mul_nonneg hw2 hv.le) (by linarith)
      have k2 : 0 ≤ ‖w‖ ^ 2 * v * (A + B) :=
        mul_nonneg (mul_nonneg hw2 hv.le) (by linarith)
      have k3 : 0 ≤ ‖w‖ ^ 2 * r * (C - B) :=
        mul_nonneg (mul_nonneg hw2 hr.le) (by linarith)
      nlinarith
    have hstep : B * ((v / 2)⁻¹ + ‖w‖ ^ 2) * e₁ * ‖S (v / 2)‖ * r ≤
        B * (2 * v⁻¹ * e₀) * e₁ * (A * e₂ * (2 * P) * N) * r := by
      have k1 : B * ((v / 2)⁻¹ + ‖w‖ ^ 2) * e₁ ≤ B * (2 * v⁻¹ * e₀) * e₁ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hB.le) (Real.exp_pos _).le
      have k2 := mul_le_mul k1 hg (norm_nonneg _)
        (mul_nonneg (mul_nonneg hB.le (mul_nonneg (mul_nonneg zero_le_two hvi)
          (Real.exp_pos _).le)) (Real.exp_pos _).le)
      exact mul_le_mul_of_nonneg_right k2 hr.le
    have hP32 : v ^ (-(3 / 2 : ℝ)) = P * v⁻¹ := by
      rw [hPdef, show -(3 / 2 : ℝ) = -(1 / 2) + -1 by norm_num, Real.rpow_add hv,
        Real.rpow_neg_one]
    rw [hP32]
    have hfin : 4 * A * B * r * (P * v⁻¹) * (e₀ * e₁ * e₂) * N ≤
        C * r * (P * v⁻¹) * Y * N := by
      have hPv : 0 ≤ P * v⁻¹ := mul_nonneg hP.le hvi
      have hee : 0 ≤ e₀ * e₁ * e₂ :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hr.le) hPv) hexp hee
        (mul_nonneg (mul_nonneg hC.le hr.le) hPv)) hN
    calc _ ≤ _ := hinc
      _ ≤ B * (2 * v⁻¹ * e₀) * e₁ * (A * e₂ * (2 * P) * N) * r := hstep
      _ = 4 * A * B * r * (P * v⁻¹) * (e₀ * e₁ * e₂) * N := by ring
      _ ≤ _ := hfin

end EinsteinFull
