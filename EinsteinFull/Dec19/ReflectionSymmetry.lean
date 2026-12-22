import EinsteinFull.Dec19.Closing
import EinsteinFull.Calculus.CLForcedLLNV2
import EinsteinFull.Calculus.S3LocalAvSupport
import EinsteinFull.Calculus.C12ElementaryExpansionRate
import EinsteinFull.Closures.RootClosures
import EinsteinFull.Proofs.PhysicalFamily
import EinsteinFull.Proofs.PhysicalTransport
import Mathlib.Analysis.Polynomial.Basic

/-!
# Environments whose law is invariant under reflection

If the joint law of the matrix field and the potential is invariant under the reflection
`x ↦ -x`, then the velocity is an odd function of the force. Hence the coefficients of the even
powers of the force in the expansion of the velocity vanish, and the velocity divided by the force
differs from the diffusivity in the direction of the force by at most a constant times
`lam ^ 2 * log (1 / |lam|)` in dimension two and `lam ^ 2` in higher dimensions.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinRelation.TimeChange

/-! ## Statements -/

/-- The joint law of the matrix field `a` and the potential `V` is invariant under reflection: the
pair of the fields `x ↦ a (-x)` and `x ↦ V (-x)` has the same law as the pair `(a, V)`. The entries
of the matrix are not changed, since a matrix commutes with `-1`. -/
def IsReflectionInvariant {d : ℕ} (Q : Measure (FieldPair d)) : Prop :=
  Q.map reflectEnvironment = Q

/-- If the law of the environment is invariant under reflection, the velocity is an odd function of
the force. -/
def VelocityOddStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange), HasSmoothBounds D Q →
  IsReflectionInvariant Q.measure →
  ∀ P : DiffusionFamily d, IsSignedPhysicalFamily (firstDir hd) Q P →
  ∀ velocity : ℝ → Vec d,
    (∀ lam ≠ 0, HasQuenchedVelocity Q.measure (originLaw (P lam)) (velocity lam)) →
  ∀ lam : ℝ, lam ≠ 0 → velocity (-lam) = -velocity lam

/-- If the law of the environment is invariant under reflection, the coefficients of the even powers
of the force in the expansion of the velocity vanish. The coefficient of `lam ^ (j + 1)` is
`b j`. -/
def ReflectionExpansionStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
  ∃ (C lamStar : ℝ), 0 < C ∧ 0 < lamStar ∧ ∃ hstar : lamStar ≤ Real.exp (-1),
  ∀ Q : EnvironmentLaw d D.ellipticity D.dependenceRange, HasSmoothBounds D Q →
  IsReflectionInvariant Q.measure →
  ∃ (b : Fin (d + 1) → Vec d) (c : Vec d),
    (∑ j, euclideanNorm (b j)) + euclideanNorm c ≤ C ∧
    (∀ j : Fin (d + 1), Even (j.val + 1) → b j = 0) ∧
    ∀ P : DiffusionFamily d, IsSignedPhysicalFamily (firstDir hd) Q P →
    ∀ covariance : Mat d, HasDiffusivity Q.measure (originLaw (P 0)) covariance →
      b 0 = covariance.mulVec (unitVector (firstDir hd)) ∧
      ∀ velocity : ℝ → Vec d,
        (∀ lam ≠ 0, HasQuenchedVelocity Q.measure (originLaw (P lam)) (velocity lam)) →
      ∀ (lam : ℝ) (hlam : 0 < |lam|) (hsmall : |lam| ≤ lamStar),
        euclideanNorm (velocity lam - (∑ j : Fin (d + 1), lam ^ (j.val + 1) • b j) -
            criticalVelocityTerm d lam (abs_pos.mp hlam) • c) ≤
          C * |lam| ^ (d + 1) * expansionModulus |lam| hlam (hsmall.trans hstar)

/-- If the law of the environment is invariant under reflection, the velocity divided by the force
differs from the diffusivity in the direction of the force by at most a constant times
`lam ^ 2 * log (1 / |lam|)` in dimension two and `lam ^ 2` in dimension at least three. The force
may have either sign. -/
def ReflectionMobilityRateStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
  ∃ (C lamStar : ℝ), 0 < C ∧ 0 < lamStar ∧ lamStar ≤ Real.exp (-1) ∧
  ∀ Q : EnvironmentLaw d D.ellipticity D.dependenceRange, HasSmoothBounds D Q →
  IsReflectionInvariant Q.measure →
  ∀ P : DiffusionFamily d, IsSignedPhysicalFamily (firstDir hd) Q P →
  ∀ covariance : Mat d, HasDiffusivity Q.measure (originLaw (P 0)) covariance →
  ∀ velocity : ℝ → Vec d,
    (∀ lam ≠ 0, HasQuenchedVelocity Q.measure (originLaw (P lam)) (velocity lam)) →
  ∀ lam : ℝ, 0 < |lam| → |lam| ≤ lamStar →
    euclideanNorm (lam⁻¹ • velocity lam - covariance.mulVec (unitVector (firstDir hd))) ≤
      C * (if d = 2 then lam ^ 2 * Real.log (1 / |lam|) else lam ^ 2)

/-! ## The velocity is odd -/

/-- The velocity is an odd function of the force. The reflected diffusion with force `lam` solves
the martingale problem with force `-lam` in the reflected environment, and the solution is
unique. -/
theorem velocityOdd : VelocityOddStatement := by
  intro d hd D Q hQ hinv P hP velocity hv lam hlam
  let e := (reflectEnvironmentHomeomorph d).toMeasurableEquiv
  let R := reindexVelocityKernel (originLaw (P lam)) e (-1) 1
  have hmap : Q.measure.map e = Q.measure := hinv
  have hR : ∀ᵐ ω ∂Q.measure,
      SolvesMartingaleProblem (physicalGenerator (firstDir hd) ω (-lam)) 0 (R ω) := by
    rw [← hmap]
    apply e.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hP lam] with ω hω
    rw [reindexVelocityKernel_apply]
    change SolvesMartingaleProblem
      (physicalGenerator (firstDir hd) (reflectEnvironment ω) (-lam)) 0
      ((P lam (0, ω)).map (velocityPathTransform (-1) 1))
    simpa only [neg_zero] using
      solvesMartingaleProblem_reflectedPath (firstDir hd) ω lam 0 hω
  have hvR : HasQuenchedVelocity Q.measure R (-velocity lam) := by
    have h := hasQuenchedVelocity_reflectedJointLaw (hv lam hlam)
    have hmap' : Q.measure.map (reflectEnvironmentHomeomorph d) = Q.measure := hinv
    rw [hmap'] at h
    exact h
  have heq := clr_physical_mp_unique_smooth
    Blueprint.clr_cl_node_eq_u2E_reduced_u2D_generator_u23_pathwise hd D Q hQ (firstDir hd) (-lam)
    (R.comap Prod.snd measurable_snd) (P (-lam)) hR (hP (-lam))
  have hvR' : HasQuenchedVelocity Q.measure (originLaw (P (-lam))) (-velocity lam) := by
    filter_upwards [hvR, heq] with ω hω hωeq
    have h : R ω = originLaw (P (-lam)) ω := hωeq
    rwa [h] at hω
  have hprob : ∀ᵐ ω ∂Q.measure, IsProbabilityMeasure (originLaw (P (-lam)) ω) := by
    filter_upwards [hP (-lam)] with ω hω
    exact hω.1
  exact HasQuenchedVelocity.unique hprob (hv (-lam) (neg_ne_zero.mpr hlam)) hvR'

/-! ## The even coefficients -/

/-- A polynomial with powers from `1` to `d + 1` which is smaller than `lam ^ (d + 1)` as `lam`
decreases to zero has only zero coefficients. -/
private theorem coefficients_zero {d : ℕ} (a : Fin (d + 1) → ℝ) (m : ℝ → ℝ)
    (hm : Tendsto m atTop (𝓝 0))
    (h : ∀ᶠ x : ℝ in atTop,
      |∑ j : Fin (d + 1), (x⁻¹) ^ (j.val + 1) * a j| ≤ (x⁻¹) ^ (d + 1) * m x) :
    ∀ j, a j = 0 := by
  let p : Polynomial ℝ := ∑ j : Fin (d + 1), Polynomial.C (a j) * Polynomial.X ^ (d - j.val)
  have hp : ∀ x : ℝ, 0 < x → p.eval x =
      x ^ (d + 1) * ∑ j : Fin (d + 1), (x⁻¹) ^ (j.val + 1) * a j := by
    intro x hx
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : x ^ (d + 1) = x ^ (d - j.val) * x ^ (j.val + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hj, inv_pow]
    have : x ^ (j.val + 1) ≠ 0 := pow_ne_zero _ hx.ne'
    field_simp
  have hlim : Tendsto (fun x => p.eval x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hm
    filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
    rw [hp x hx0, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx0 _)]
    calc x ^ (d + 1) * |∑ j : Fin (d + 1), (x⁻¹) ^ (j.val + 1) * a j|
        ≤ x ^ (d + 1) * ((x⁻¹) ^ (d + 1) * m x) :=
          mul_le_mul_of_nonneg_left hx (pow_nonneg hx0.le _)
      _ = m x := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0.ne', one_pow, one_mul]
  have hp0 : p = 0 := Polynomial.leadingCoeff_eq_zero.mp (p.tendsto_nhds_iff.mp hlim).1
  intro j
  have hc : p.coeff (d - j.val) = a j := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      have : d - j.val ≠ d - k.val := by
        intro h'
        exact hk (Fin.ext (by omega))
      simp [this]
    · simp
  rw [← hc, hp0, Polynomial.coeff_zero]

/-- The modulus of the error of the expansion tends to zero with the force. -/
private theorem modulus_tendsto :
    Tendsto (fun x : ℝ => Real.exp (-Real.sqrt (Real.log x))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)

/-- The term with the possible logarithm is an odd function of the force. -/
private theorem criticalVelocityTerm_neg (d : ℕ) (lam : ℝ) (h : lam ≠ 0) (h' : -lam ≠ 0) :
    criticalVelocityTerm d (-lam) h' = -criticalVelocityTerm d lam h := by
  unfold criticalVelocityTerm criticalKernelTerm
  by_cases hd : Even d
  · rw [ite_eq_left hd, ite_eq_left hd, abs_neg, hd.neg_pow, neg_mul]
  · rw [ite_eq_right hd, ite_eq_right hd, abs_neg, neg_mul]

/-- If an odd function has the expansion, the coefficients of the even powers vanish. -/
private theorem even_coefficients_zero {d : ℕ} (b : Fin (d + 1) → Vec d) (c : Vec d)
    (v : ℝ → Vec d) {C lamStar : ℝ} (hstar0 : 0 < lamStar) (hstar : lamStar ≤ Real.exp (-1))
    (hodd : ∀ lam : ℝ, lam ≠ 0 → v (-lam) = -v lam)
    (hrem : ∀ (lam : ℝ) (hlam : 0 < |lam|) (hsmall : |lam| ≤ lamStar),
      euclideanNorm (v lam - (∑ j : Fin (d + 1), lam ^ (j.val + 1) • b j) -
          criticalVelocityTerm d lam (abs_pos.mp hlam) • c) ≤
        C * |lam| ^ (d + 1) * expansionModulus |lam| hlam (hsmall.trans hstar)) :
    ∀ j : Fin (d + 1), Even (j.val + 1) → b j = 0 := by
  have key : ∀ i : Fin d, ∀ j : Fin (d + 1), (if Even (j.val + 1) then b j i else 0) = 0 := by
    intro i
    refine coefficients_zero _ (fun x => C * Real.exp (-Real.sqrt (Real.log x)))
      (by simpa only [mul_zero] using modulus_tendsto.const_mul C) ?_
    filter_upwards [eventually_ge_atTop lamStar⁻¹, eventually_gt_atTop 0] with x hx hx0
    have hl0 : 0 < x⁻¹ := inv_pos.mpr hx0
    have hls : x⁻¹ ≤ lamStar := inv_le_of_inv_le₀ hstar0 hx
    have habs : |x⁻¹| = x⁻¹ := abs_of_pos hl0
    have hne : x⁻¹ ≠ 0 := hl0.ne'
    have hmod : ∀ (s : ℝ) (hs : 0 < s) (hs' : s ≤ Real.exp (-1)), s = x⁻¹ →
        expansionModulus s hs hs' = Real.exp (-Real.sqrt (Real.log x)) := by
      intro s hs hs' h
      subst h
      unfold expansionModulus
      rw [one_div, inv_inv]
    have h1 : euclideanNorm (v x⁻¹ - (∑ j : Fin (d + 1), (x⁻¹) ^ (j.val + 1) • b j) -
        criticalVelocityTerm d x⁻¹ hne • c) ≤
        C * (x⁻¹) ^ (d + 1) * Real.exp (-Real.sqrt (Real.log x)) := by
      refine (hrem x⁻¹ (by rwa [habs]) (by rwa [habs])).trans (le_of_eq ?_)
      rw [hmod _ _ _ habs, habs]
    have h2 : euclideanNorm (-v x⁻¹ - (∑ j : Fin (d + 1), (-x⁻¹) ^ (j.val + 1) • b j) -
        (-criticalVelocityTerm d x⁻¹ hne) • c) ≤
        C * (x⁻¹) ^ (d + 1) * Real.exp (-Real.sqrt (Real.log x)) := by
      rw [← hodd _ hne, ← criticalVelocityTerm_neg d _ hne (neg_ne_zero.mpr hne)]
      refine (hrem (-x⁻¹) (by rwa [abs_neg, habs]) (by rwa [abs_neg, habs])).trans (le_of_eq ?_)
      rw [hmod _ _ _ (by rw [abs_neg, habs]), abs_neg, habs]
    have h3 := (abs_apply_le_euclideanNorm _ i).trans h1
    have h4 := (abs_apply_le_euclideanNorm _ i).trans h2
    have hsum : 2 * ∑ j : Fin (d + 1),
        (x⁻¹) ^ (j.val + 1) * (if Even (j.val + 1) then b j i else 0) =
        (∑ j : Fin (d + 1), (x⁻¹) ^ (j.val + 1) • b j) i +
          (∑ j : Fin (d + 1), (-x⁻¹) ^ (j.val + 1) • b j) i := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : Even (j.val + 1)
      · rw [ite_eq_left hj, hj.neg_pow]; ring
      · rw [ite_eq_right hj, (Nat.not_even_iff_odd.mp hj).neg_pow]; ring
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul] at h3 h4
    have h5 := (abs_add_le _ _).trans (add_le_add h3 h4)
    have h6 : 2 * |∑ j : Fin (d + 1),
        (x⁻¹) ^ (j.val + 1) * (if Even (j.val + 1) then b j i else 0)| ≤
        2 * ((x⁻¹) ^ (d + 1) * (C * Real.exp (-Real.sqrt (Real.log x)))) := by
      rw [← abs_two, ← abs_mul, abs_two, hsum]
      refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq (by ring)))
      rw [← abs_neg]
      congr 1
      ring
    linarith
  intro j hj
  funext i
  have h := key i j
  rw [ite_eq_left hj] at h
  exact h

/-- The expansion of the velocity for a law which is invariant under reflection. -/
theorem reflectionExpansion : ReflectionExpansionStatement := by
  intro d hd D
  obtain ⟨C, lamStar, hC, hstar0, hstar, hexp⟩ := Closing.velocityExpansion d hd D
  refine ⟨C, lamStar, hC, hstar0, hstar, fun Q hQ hinv => ?_⟩
  obtain ⟨b, c, hbc, hfamily⟩ := hexp Q hQ
  refine ⟨b, c, hbc, ?_, hfamily⟩
  obtain ⟨P, hP⟩ := Proofs.exists_signed_physical_family hd D Q hQ
  obtain ⟨velocity, -, hv⟩ := Proofs.exists_signed_physical_velocity_family hd D Q hQ P hP
  exact even_coefficients_zero b c velocity hstar0 hstar
    (velocityOdd d hd D Q hQ hinv P hP velocity hv)
    ((hfamily P hP _ (Proofs.hasDiffusivity_unforced_physical d hd D Q hQ P hP)).2 velocity hv)

/-! ## The rate -/

/-- The size of the error in dimension `d`. -/
private noncomputable def rate (d : ℕ) (lam : ℝ) : ℝ :=
  if d = 2 then lam ^ 2 * Real.log (1 / |lam|) else lam ^ 2

private theorem one_le_log {lam : ℝ} (hlam : 0 < |lam|) (hsmall : |lam| ≤ Real.exp (-1)) :
    1 ≤ Real.log (1 / |lam|) := by
  rw [one_div, Real.log_inv, le_neg, ← Real.log_exp (-1)]
  exact Real.log_le_log hlam hsmall

private theorem sq_le_rate (d : ℕ) {lam : ℝ} (hlam : 0 < |lam|)
    (hsmall : |lam| ≤ Real.exp (-1)) : lam ^ 2 ≤ rate d lam := by
  unfold rate
  split_ifs
  · exact le_mul_of_one_le_right (sq_nonneg _) (one_le_log hlam hsmall)
  · exact le_rfl

private theorem pow_le_sq {lam : ℝ} (h1 : |lam| ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    |lam| ^ n ≤ lam ^ 2 := by
  rw [← sq_abs lam]
  exact pow_le_pow_of_le_one (abs_nonneg _) h1 hn

private theorem criticalKernelTerm_le_rate {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < |lam|)
    (hsmall : |lam| ≤ Real.exp (-1)) :
    |criticalKernelTerm d lam (abs_pos.mp hlam)| ≤ rate d lam := by
  have h1 : |lam| ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hlog : 0 ≤ Real.log (1 / |lam|) := zero_le_one.trans (one_le_log hlam hsmall)
  unfold criticalKernelTerm
  by_cases hE : Even d
  · rw [ite_eq_left hE, abs_mul, abs_pow, abs_of_nonneg hlog]
    by_cases h2 : d = 2
    · subst h2
      rw [sq_abs, rate, ite_eq_left rfl]
    · have h3 : 2 ≤ d - 1 := by
        rcases hE with ⟨k, hk⟩
        omega
      have hmul : |lam| * Real.log (1 / |lam|) ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (one_div_pos.mpr hlam)) hlam.le
        have hid : |lam| * (1 / |lam| - 1) = 1 - |lam| := by field_simp
        rw [hid] at h
        linarith
      rw [rate, ite_eq_right h2]
      calc |lam| ^ d * Real.log (1 / |lam|)
          = |lam| ^ (d - 1) * (|lam| * Real.log (1 / |lam|)) := by
            rw [← mul_assoc, ← pow_succ]
            congr 2
            omega
        _ ≤ |lam| ^ (d - 1) * 1 :=
            mul_le_mul_of_nonneg_left hmul (pow_nonneg (abs_nonneg _) _)
        _ ≤ lam ^ 2 := by
            rw [mul_one]
            exact pow_le_sq h1 h3
  · rw [ite_eq_right hE, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact (pow_le_sq h1 hd).trans (sq_le_rate d hlam hsmall)

/-- Without the coefficient of the second power, the terms after the first are of second order. -/
private theorem tail_le {d : ℕ} (b : Fin (d + 1) → Vec d) {lam C : ℝ}
    (h1 : |lam| ≤ 1) (hb : (∑ j, euclideanNorm (b j)) ≤ C)
    (hzero : ∀ j : Fin (d + 1), Even (j.val + 1) → b j = 0) :
    euclideanNorm (∑ j : Fin d, lam ^ (j.val + 1) • b j.succ) ≤ C * lam ^ 2 := by
  have hsum : (∑ j : Fin d, euclideanNorm (b j.succ)) ≤ C := by
    rw [Fin.sum_univ_succ] at hb
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hb
  calc euclideanNorm (∑ j : Fin d, lam ^ (j.val + 1) • b j.succ)
      ≤ ∑ j : Fin d, euclideanNorm (lam ^ (j.val + 1) • b j.succ) := euclideanNorm_sum_le _ _
    _ ≤ ∑ j : Fin d, lam ^ 2 * euclideanNorm (b j.succ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [euclideanNorm_smul, abs_pow]
        by_cases hj : j.val = 0
        · have h0 : b j.succ = 0 := hzero _ (by rw [Fin.val_succ, hj]; exact even_two)
          have hn : euclideanNorm (b j.succ) = 0 := by
            rw [h0, euclideanNorm_eq_norm_toLp, WithLp.toLp_zero, norm_zero]
          rw [hn, mul_zero, mul_zero]
        · exact mul_le_mul_of_nonneg_right (pow_le_sq h1 (by omega)) (Real.sqrt_nonneg _)
    _ = lam ^ 2 * ∑ j : Fin d, euclideanNorm (b j.succ) := (Finset.mul_sum _ _ _).symm
    _ ≤ lam ^ 2 * C := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = C * lam ^ 2 := mul_comm _ _

/-- The rate of convergence for a law which is invariant under reflection. -/
theorem reflectionMobilityRate : ReflectionMobilityRateStatement := by
  intro d hd D
  obtain ⟨C, lamStar, hC, hstar0, hstar, hexp⟩ := reflectionExpansion d hd D
  refine ⟨3 * C, lamStar, by positivity, hstar0, hstar, ?_⟩
  intro Q hQ hinv P hP covariance hcov velocity hv lam hlam hsmall
  obtain ⟨b, c, hbc, hzero, hfamily⟩ := hexp Q hQ hinv
  obtain ⟨hb0, hrem⟩ := hfamily P hP covariance hcov
  have hrem := hrem velocity hv lam hlam hsmall
  have hn : lam ≠ 0 := abs_pos.mp hlam
  have hs := hsmall.trans hstar
  have h1 : |lam| ≤ 1 := hs.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hb : (∑ j, euclideanNorm (b j)) ≤ C :=
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hbc
  have hc : euclideanNorm c ≤ C :=
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)).trans hbc
  have hsq := sq_le_rate d hlam hs
  change _ ≤ 3 * C * rate d lam
  rw [← hb0]
  let tail : Vec d := ∑ j : Fin d, lam ^ (j.val + 1) • b j.succ
  let err : Vec d := velocity lam - (∑ j, lam ^ (j.val + 1) • b j) -
    criticalVelocityTerm d lam hn • c
  have herr : euclideanNorm (lam⁻¹ • err) ≤ C * rate d lam := by
    rw [euclideanNorm_smul, abs_inv]
    calc |lam|⁻¹ * euclideanNorm err
        ≤ |lam|⁻¹ * (C * |lam| ^ (d + 1) * expansionModulus |lam| hlam hs) :=
          mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr hlam.le)
      _ ≤ |lam|⁻¹ * (C * |lam| ^ (d + 1) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Blueprint.elementaryRate_modulus_le_one hlam hs)
              (mul_nonneg hC.le (pow_nonneg hlam.le _))) (inv_nonneg.mpr hlam.le)
      _ = C * |lam| ^ d := by rw [pow_succ]; field_simp
      _ ≤ C * rate d lam :=
          mul_le_mul_of_nonneg_left ((pow_le_sq h1 hd).trans hsq) hC.le
  have htail : euclideanNorm tail ≤ C * rate d lam :=
    (tail_le b h1 hb hzero).trans (mul_le_mul_of_nonneg_left hsq hC.le)
  have hcrit : euclideanNorm (criticalKernelTerm d lam hn • c) ≤ C * rate d lam := by
    rw [euclideanNorm_smul, mul_comm C]
    exact mul_le_mul (criticalKernelTerm_le_rate hd hlam hs) hc (Real.sqrt_nonneg _)
      ((sq_nonneg _).trans hsq)
  have hpoly : (∑ j : Fin (d + 1), lam ^ (j.val + 1) • b j) = lam • (b 0 + tail) := by
    rw [Fin.sum_univ_succ, smul_add, Finset.smul_sum]
    congr 1
    · simp only [Fin.val_zero, zero_add, pow_one]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, Fin.val_succ, pow_succ, mul_comm]
  have hid : lam⁻¹ • velocity lam - b 0 =
      (lam⁻¹ • err + tail) + criticalKernelTerm d lam hn • c := by
    dsimp only [err]
    rw [hpoly, criticalVelocityTerm, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hn, one_smul,
      smul_smul, inv_mul_cancel_left₀ hn]
    module
  rw [hid]
  exact (euclideanNorm_add_le _ _).trans
    ((add_le_add ((euclideanNorm_add_le _ _).trans (add_le_add herr htail)) hcrit).trans
      (le_of_eq (by ring)))

end EinsteinFull.Dec19
