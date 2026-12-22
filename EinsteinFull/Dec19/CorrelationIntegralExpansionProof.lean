import EinsteinFull.Dec19.Statements
import EinsteinFull.Closures.RootClosuresS3
import EinsteinFull.Blueprint.Roots.Proofs.CLTExpansionRoot

/-!
# Expansion of the time integrals of the correlation kernels

The expansion with ordinary coefficients of the degrees `0` to `d` and one critical term is
already proved. Here the coefficient of degree zero is identified with the integral of the kernel at
zero force: it is the integral of the kernel minus its Gaussian profile, plus the integral of the
profile.
-/

open MeasureTheory Filter
open scoped Topology NNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- The integral of the profile at zero force over times at least one. -/
private lemma profileAtZero_integral {d : ℕ} (hd : 2 ≤ d) (u : ℝ) :
    IntegrableOn (fun t : ℝ => if 1 ≤ t then t ^ (-1 - (d : ℝ) / 2) * u else 0)
      (Set.Ici 0) ∧
    (∫ t in Set.Ici (0 : ℝ), if 1 ≤ t then t ^ (-1 - (d : ℝ) / 2) * u else 0) =
      2 * u / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ha : -1 - (d : ℝ) / 2 < -1 := by linarith
  have hfun : (fun t : ℝ => if 1 ≤ t then t ^ (-1 - (d : ℝ) / 2) * u else 0) =
      (Set.Ici (1 : ℝ)).indicator (fun t => t ^ (-1 - (d : ℝ) / 2) * u) := by
    funext t
    simp [Set.indicator_apply]
  have hint : IntegrableOn (fun t : ℝ => t ^ (-1 - (d : ℝ) / 2) * u) (Set.Ici 1) :=
    IntegrableOn.congr_set_ae ((integrableOn_Ioi_rpow_of_lt ha one_pos).mul_const u)
      Ioi_ae_eq_Ici.symm
  rw [hfun]
  refine ⟨(hint.integrable_indicator measurableSet_Ici).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Ici,
    Set.inter_eq_right.mpr (Set.Ici_subset_Ici.mpr zero_le_one), integral_Ici_eq_integral_Ioi,
    integral_mul_const, integral_Ioi_rpow_of_lt ha one_pos, Real.one_rpow]
  have h1 : -1 - (d : ℝ) / 2 + 1 = -((d : ℝ) / 2) := by ring
  rw [h1]
  field_simp

/-- The expansion of the integrated correlation kernels, with integrability at zero force and at
small nonzero force. -/
theorem correlationIntegralExpansion_proved : CorrelationIntegralExpansionStatement := by
  intro d hd D
  obtain ⟨C, lamStar, hC, hlamStar, hsmallStar, h⟩ :=
    Blueprint.cls3_cl_node_p_u3A_integration_u23_actual_u2D_kernel_u2D_application d hd D
  refine ⟨C, lamStar, hC, hlamStar, hsmallStar, ?_⟩
  intro Q hQ β a μ hobs P hP κ
  obtain ⟨_, _, _, Z, -, -, -, hZ⟩ := Blueprint.tExpansion_observations D Q hQ
  obtain ⟨cov, hcov⟩ := Blueprint.tExpansion_joint_covariance hd D Q hQ Z hZ
  obtain ⟨hγ, hK, hR, hI, hk, hχ, hmain⟩ :=
    h Q hQ β a μ Z cov hobs.drift hobs.coefficient hobs.clock hZ hcov P hP
  set K : ℝ → ℂ → ℂ := fun t z => correlationKernel hd Q P β a μ κ t z with hKdef
  -- the kernels of the old statement are those of the new one
  have hsame : ∀ t z, correlationKernel hd Q P β a μ κ t z =
      (match κ with
        | none => clockCorrelation Q (firstDir hd) z (P z) β μ t.toNNReal
        | some i => velocityCorrelation Q (firstDir hd) i z (P z) β a t.toNNReal) := by
    intro t z
    cases κ <;> rfl
  have hreal : ∀ lam : ℝ, ∀ t : ℝ, 0 ≤ t → K t (lam : ℂ) = ((K t (lam : ℂ)).re : ℂ) := by
    intro lam t ht
    have him : (K t (lam : ℂ)).im = 0 := by
      have h := hR κ t ht lam
      change (correlationKernel hd Q P β a μ κ t (lam : ℂ)).im = 0
      cases κ <;> exact h
    exact Complex.ext (by simp) (by simp [him])
  -- passage from the real integrals to the complex ones
  have htransfer : ∀ lam : ℝ, IntegrableOn (fun t => (K t (lam : ℂ)).re) (Set.Ici 0) →
      IntegrableOn (fun t => K t (lam : ℂ)) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), K t (lam : ℂ)) =
        ((∫ t in Set.Ici (0 : ℝ), (K t (lam : ℂ)).re : ℝ) : ℂ) := by
    intro lam hint
    have hae : (fun t => (((K t (lam : ℂ)).re : ℝ) : ℂ)) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun t => K t (lam : ℂ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hreal lam t (le_of_lt ht)).symm
    refine ⟨(hint.mono_set Set.Ioi_subset_Ici_self).ofReal.congr hae, ?_⟩
    rw [← integral_congr_ae hae, integral_complex_ofReal, integral_Ici_eq_integral_Ioi]
  -- the coefficient of degree zero
  set u₀ : ℝ := (match κ with
    | none => (0 : ℝ)
    | some i => (2 * Real.pi) ^ (-(d : ℝ) / 2) / Real.sqrt (homogenizedCoefficient Q).det / 4 *
        ∑ j, ∑ k, ((homogenizedCoefficient Q)⁻¹) j k *
          cov (.inl (j, firstDir hd)) (.inl (k, i))) with hu₀
  set u₂ : ℝ := (match κ with
    | none => (2 * Real.pi) ^ (-(d : ℝ) / 2) / Real.sqrt (homogenizedCoefficient Q).det / 2 *
        cov (.inl (firstDir hd, firstDir hd)) (.inr ())
    | some i => (2 * Real.pi) ^ (-(d : ℝ) / 2) / Real.sqrt (homogenizedCoefficient Q).det / 4 *
        cov (.inl (firstDir hd, firstDir hd)) (.inl (firstDir hd, i))) with hu₂
  set γ : ℝ := homogenizedCoefficient Q (firstDir hd) (firstDir hd) / 2 with hγdef
  have hK0 : (fun t : ℝ => iteratedDeriv 0 (fun lam : ℝ =>
      (kernelProfileRemainder d u₀ u₂ γ K t (lam : ℂ)).re) 0 / ((0 : ℕ).factorial : ℝ)) =
      fun t => (K t 0).re - if 1 ≤ t then t ^ (-1 - (d : ℝ) / 2) * u₀ else 0 := by
    funext t
    rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    unfold kernelProfileRemainder complexGaussianProfile
    rw [Complex.ofReal_zero, Complex.sub_re]
    congr 1
    split_ifs
    · simp [-Complex.ofReal_cpow]
    · simp
  have hrem : IntegrableOn (fun t : ℝ => iteratedDeriv 0 (fun lam : ℝ =>
      (kernelProfileRemainder d u₀ u₂ γ K t (lam : ℂ)).re) 0 / ((0 : ℕ).factorial : ℝ))
      (Set.Ici 0) := by
    have h := hI κ 0
    cases κ <;> exact h
  obtain ⟨hgint, hgval⟩ := profileAtZero_integral hd u₀
  have hzero : IntegrableOn (fun t => (K t 0).re) (Set.Ici 0) := by
    have h := hrem
    rw [hK0] at h
    refine (h.add hgint).congr (ae_of_all _ fun t => ?_)
    simp only [Pi.add_apply, sub_add_cancel]
  have hzeroC := htransfer 0 (by simpa using hzero)
  rw [Complex.ofReal_zero] at hzeroC
  refine ⟨hzeroC.1, ?_⟩
  -- the coefficients
  have hcoeff : ∃ (k : Fin (d + 1) → ℝ) (χ : ℝ), (∀ j, |k j| ≤ C) ∧ |χ| ≤ C ∧
      k 0 = (∫ t in Set.Ici (0 : ℝ), (K t 0).re) ∧
      ∀ (lam : ℝ) (h₀ : 0 < |lam|) (h₁ : |lam| ≤ lamStar) (hs : |lam| ≤ Real.exp (-1)),
        IntegrableOn (fun t : ℝ => (K t (lam : ℂ)).re) (Set.Ici 0) ∧
        |(∫ t in Set.Ici (0 : ℝ), (K t (lam : ℂ)).re) - (∑ j : Fin (d + 1), k j * lam ^ j.val) -
          χ * criticalKernelTerm d lam (abs_pos.mp h₀)| ≤
            C * |lam| ^ d * expansionModulus |lam| h₀ hs := by
    refine ⟨_, _, hk κ, hχ κ, ?_, fun lam h₀ h₁ hs => ?_⟩
    swap
    · have h := hmain κ lam h₀ h₁ hs
      cases κ <;> exact h
    have hval : (∫ t in Set.Ici (0 : ℝ), iteratedDeriv 0 (fun lam : ℝ =>
        (kernelProfileRemainder d u₀ u₂ γ K t (lam : ℂ)).re) 0 / ((0 : ℕ).factorial : ℝ)) =
        (∫ t in Set.Ici (0 : ℝ), (K t 0).re) - 2 * u₀ / d := by
      rw [hK0, integral_sub hzero hgint, hgval]
    have htaylor : profileTaylorCoefficient u₀ u₂ γ 0 = u₀ := by
      simp [profileTaylorCoefficient, gaussianProfile]
    have hgoal : (∫ t in Set.Ici (0 : ℝ), iteratedDeriv 0 (fun lam : ℝ =>
          (kernelProfileRemainder d u₀ u₂ γ K t (lam : ℂ)).re) 0 / ((0 : ℕ).factorial : ℝ)) +
          2 * profileTaylorCoefficient u₀ u₂ γ 0 / ((d - 0 : ℕ) : ℝ) =
        ∫ t in Set.Ici (0 : ℝ), (K t 0).re := by
      rw [hval, htaylor, Nat.sub_zero]
      ring
    unfold integratedKernelCoefficient integratedRemainderCoefficient
    simp only [Fin.val_zero, if_pos (show 0 < d by omega)]
    cases κ <;> exact hgoal
  obtain ⟨k, χ, hkb, hχb, hk0, hest⟩ := hcoeff
  refine ⟨fun j => k j.succ, χ, fun j => hkb _, hχb, fun lam hlam hsmall => ?_⟩
  obtain ⟨hint, hbound⟩ := hest lam hlam hsmall (hsmall.trans hsmallStar)
  obtain ⟨hintC, hval⟩ := htransfer lam hint
  refine ⟨hintC, ?_⟩
  change ‖(∫ t in Set.Ioi (0 : ℝ), K t (lam : ℂ)) - (∫ t in Set.Ioi (0 : ℝ), K t 0) - _‖ ≤ _
  rw [hval, hzeroC.2, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  refine le_of_eq_of_le (congrArg _ ?_) hbound
  rw [Fin.sum_univ_succ, hk0]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  ring

#print axioms correlationIntegralExpansion_proved

end EinsteinFull.Dec19
