import EinsteinFull.Dec19.Closing

/-!
# No polynomial approximation at zero in odd dimensions

In odd dimension the critical term of the expansion of the velocity is `λ|λ|^d c`, with opposite
signs on the two sides of zero. If `c ≠ 0`, no polynomial of degree at most `d + 1` approximates the
velocity up to `o(λ^{d+1})` at zero.
-/

open MeasureTheory Filter Asymptotics
open scoped Topology NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- A polynomial of degree at most `n` which is `o(x ^ n)` along a filter that tends to zero through
nonzero points is zero. -/
private lemma eq_zero_of_natDegree_le_of_isLittleO_pow {q : Polynomial ℝ} {n : ℕ}
    (hq : q.natDegree ≤ n) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] (0 : ℝ))
    (h : (fun x => q.eval x) =o[l] fun x => x ^ n) : q = 0 := by
  by_contra hq0
  set k := q.natTrailingDegree with hk
  have hkn : k ≤ n := (Polynomial.natTrailingDegree_le_natDegree q).trans hq
  obtain ⟨r, hr⟩ : Polynomial.X ^ k ∣ q :=
    Polynomial.X_pow_dvd_iff.2 fun m hm => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hm
  have hr0 : r.eval 0 ≠ 0 := by
    have hcoeff : q.coeff k = r.coeff 0 := by
      have := Polynomial.coeff_X_pow_mul r k 0
      rw [zero_add, ← hr] at this
      exact this
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← hcoeff]
    exact mt Polynomial.trailingCoeff_eq_zero.1 hq0
  have hl0 : l ≤ 𝓝 (0 : ℝ) := hl.trans nhdsWithin_le_nhds
  have h1 : Tendsto (fun x => q.eval x / x ^ n * x ^ (n - k)) l (𝓝 (0 * 0 ^ (n - k))) :=
    h.tendsto_div_nhds_zero.mul ((tendsto_id.mono_left hl0).pow (n - k))
  rw [zero_mul] at h1
  have h2 : Tendsto (fun x => r.eval x) l (𝓝 0) := by
    refine h1.congr' ?_
    have hne : ∀ᶠ x in l, x ≠ (0 : ℝ) := hl self_mem_nhdsWithin
    filter_upwards [hne] with x hx
    have hpow : x ^ n = x ^ k * x ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    rw [hr, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hpow]
    field_simp
  exact hr0 (tendsto_nhds_unique (r.continuous.continuousAt.tendsto.mono_left hl0) h2)

/-- The factor which multiplies `|λ| ^ (d + 1)` in the error of the expansion tends to zero. -/
private lemma tendsto_exp_neg_sqrt_log :
    Tendsto (fun lam : ℝ => Real.exp (-Real.sqrt (Real.log (1 / |lam|)))) (𝓝[≠] (0 : ℝ))
      (𝓝 0) := by
  have h : Tendsto (fun lam : ℝ => 1 / |lam|) (𝓝[≠] (0 : ℝ)) atTop := by
    have := tendsto_inv_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := ℝ))
    simpa only [Function.comp_def, Real.norm_eq_abs, one_div] using this
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp h)))

/-- A function with the expansion of the velocity, in odd dimension and with `c ≠ 0`, is not
approximated at zero by any polynomial of degree at most `d + 1` up to `o(λ ^ (d + 1))`. -/
theorem no_taylorExpansion_of_odd_criticalTerm {d : ℕ} (hd : Odd d) (f : ℝ → Vec d)
    (b : Fin (d + 1) → Vec d) (c : Vec d) (hc : c ≠ 0)
    (C lamStar : ℝ) (hstar0 : 0 < lamStar) (hstar : lamStar ≤ Real.exp (-1))
    (hexp : ∀ (lam : ℝ) (hlam : 0 < |lam|) (hsmall : |lam| ≤ lamStar),
      euclideanNorm (f lam - (∑ j : Fin (d + 1), lam ^ (j.val + 1) • b j) -
          criticalVelocityTerm d lam (abs_pos.mp hlam) • c) ≤
        C * |lam| ^ (d + 1) * expansionModulus |lam| hlam (hsmall.trans hstar)) :
    ¬ ∃ a : Fin (d + 2) → Vec d,
      (fun lam : ℝ => f lam - ∑ j : Fin (d + 2), lam ^ j.val • a j)
        =o[𝓝[≠] (0 : ℝ)] (fun lam : ℝ => lam ^ (d + 1)) := by
  rintro ⟨a, ha⟩
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := Function.ne_iff.1 hc
  set q : Polynomial ℝ :=
    (∑ j : Fin (d + 1), Polynomial.C (b j i) * Polynomial.X ^ (j.val + 1)) -
      ∑ j : Fin (d + 2), Polynomial.C (a j i) * Polynomial.X ^ j.val with hqdef
  have hq : q.natDegree ≤ d + 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := j.isLt; omega)
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := j.isLt; omega)
  -- the error of the expansion is small
  have herr : (fun lam : ℝ => f lam i - (∑ j : Fin (d + 1), lam ^ (j.val + 1) * b j i) -
      lam * |lam| ^ d * c i) =o[𝓝[≠] (0 : ℝ)] fun lam : ℝ => lam ^ (d + 1) := by
    refine isLittleO_iff.2 fun ε hε => ?_
    have hmod : ∀ᶠ lam in 𝓝[≠] (0 : ℝ),
        |C| * Real.exp (-Real.sqrt (Real.log (1 / |lam|))) ≤ ε := by
      have := tendsto_exp_neg_sqrt_log.const_mul |C|
      rw [mul_zero] at this
      exact this.eventually_le_const hε
    have hsmall : ∀ᶠ lam in 𝓝[≠] (0 : ℝ), |lam| ≤ lamStar := by
      have : Tendsto (fun lam : ℝ => |lam|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have h := (continuous_abs.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
        rwa [abs_zero] at h
      exact this.eventually_le_const hstar0
    filter_upwards [hmod, hsmall, self_mem_nhdsWithin] with lam h1 h2 h3
    have hpos : 0 < |lam| := abs_pos.2 h3
    have hb := hexp lam hpos h2
    have hcoord : ∀ v : Vec d, |v i| ≤ euclideanNorm v := fun v => by
      rw [euclideanNorm, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have hcrit : criticalVelocityTerm d lam (abs_pos.mp hpos) = lam * |lam| ^ d := by
      rw [criticalVelocityTerm, criticalKernelTerm, ite_eq_right (Nat.not_even_iff_odd.2 hd)]
    have hb' := (hcoord _).trans hb
    rw [hcrit, expansionModulus] at hb'
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hb'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    refine hb'.trans ?_
    calc C * |lam| ^ (d + 1) * Real.exp (-Real.sqrt (Real.log (1 / |lam|)))
        ≤ |C| * |lam| ^ (d + 1) * Real.exp (-Real.sqrt (Real.log (1 / |lam|))) := by
          gcongr
          exact le_abs_self C
      _ = |C| * Real.exp (-Real.sqrt (Real.log (1 / |lam|))) * |lam| ^ (d + 1) := by ring
      _ ≤ ε * |lam| ^ (d + 1) := by gcongr
  -- so the two polynomials differ from the critical term by a small amount
  have hsum : (fun lam : ℝ => q.eval lam + c i * (lam * |lam| ^ d))
      =o[𝓝[≠] (0 : ℝ)] fun lam : ℝ => lam ^ (d + 1) := by
    refine ((isLittleO_pi.1 ha i).sub herr).congr_left fun lam => ?_
    simp only [hqdef, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    simp only [mul_comm (b _ i), mul_comm (a _ i)]
    ring
  have hright : q + Polynomial.C (c i) * Polynomial.X ^ (d + 1) = 0 := by
    refine eq_zero_of_natDegree_le_of_isLittleO_pow (n := d + 1)
      ((Polynomial.natDegree_add_le _ _).trans
        (max_le hq (Polynomial.natDegree_C_mul_X_pow_le _ _)))
      (nhdsGT_le_nhdsNE (0 : ℝ)) ?_
    refine (hsum.mono (nhdsGT_le_nhdsNE (0 : ℝ))).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    rw [abs_of_pos hlam, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hleft : q - Polynomial.C (c i) * Polynomial.X ^ (d + 1) = 0 := by
    refine eq_zero_of_natDegree_le_of_isLittleO_pow (n := d + 1)
      ((Polynomial.natDegree_sub_le _ _).trans
        (max_le hq (Polynomial.natDegree_C_mul_X_pow_le _ _)))
      (nhdsLT_le_nhdsNE (0 : ℝ)) ?_
    refine (hsum.mono (nhdsLT_le_nhdsNE (0 : ℝ))).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : lam < 0)
    rw [abs_of_neg hlam, hd.neg_pow, Polynomial.eval_sub q, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have h1 := congrArg (fun p : Polynomial ℝ => p.coeff (d + 1)) hright
  have h2 := congrArg (fun p : Polynomial ℝ => p.coeff (d + 1)) hleft
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
    ite_true, Polynomial.coeff_zero] at h1 h2
  exact hi (by linarith)

/-- The expansion of the velocity in odd dimension, together with: if the coefficient `c` of the
critical term is not zero, the velocity is not approximated at zero by any polynomial of degree at
most `d + 1` up to `o(λ ^ (d + 1))`. -/
theorem velocity_no_taylorExpansion (d : ℕ) (hd : 2 ≤ d) (hodd : Odd d) (D : StructuralData d) :
    ∃ (C lamStar : ℝ), 0 < C ∧ 0 < lamStar ∧ ∃ hstar : lamStar ≤ Real.exp (-1),
    ∀ Q : EnvironmentLaw d D.ellipticity D.dependenceRange, HasSmoothBounds D Q →
    ∃ (b : Fin (d + 1) → Vec d) (c : Vec d),
      (∑ j, euclideanNorm (b j)) + euclideanNorm c ≤ C ∧
      ∀ P : DiffusionFamily d, IsSignedPhysicalFamily (firstDir hd) Q P →
      ∀ covariance : Mat d, HasDiffusivity Q.measure (originLaw (P 0)) covariance →
        b 0 = covariance.mulVec (unitVector (firstDir hd)) ∧
        ∀ velocity : ℝ → Vec d,
          (∀ lam ≠ 0, HasQuenchedVelocity Q.measure (originLaw (P lam)) (velocity lam)) →
          (∀ (lam : ℝ) (hlam : 0 < |lam|) (hsmall : |lam| ≤ lamStar),
            euclideanNorm (velocity lam - (∑ j : Fin (d + 1), lam ^ (j.val + 1) • b j) -
                criticalVelocityTerm d lam (abs_pos.mp hlam) • c) ≤
              C * |lam| ^ (d + 1) * expansionModulus |lam| hlam (hsmall.trans hstar)) ∧
          (c ≠ 0 → ¬ ∃ a : Fin (d + 2) → Vec d,
            (fun lam : ℝ => velocity lam - ∑ j : Fin (d + 2), lam ^ j.val • a j)
              =o[𝓝[≠] (0 : ℝ)] (fun lam : ℝ => lam ^ (d + 1))) := by
  obtain ⟨C, lamStar, hC, hstar0, hstar, h⟩ := Closing.velocityExpansion d hd D
  refine ⟨C, lamStar, hC, hstar0, hstar, fun Q hQ => ?_⟩
  obtain ⟨b, c, hbc, hfamily⟩ := h Q hQ
  refine ⟨b, c, hbc, fun P hP covariance hcov => ?_⟩
  obtain ⟨hb0, hvelocity⟩ := hfamily P hP covariance hcov
  refine ⟨hb0, fun velocity hv => ⟨hvelocity velocity hv, fun hc => ?_⟩⟩
  exact no_taylorExpansion_of_odd_criticalTerm hodd velocity b c hc C lamStar hstar0 hstar
    (hvelocity velocity hv)

end EinsteinFull.Dec19
