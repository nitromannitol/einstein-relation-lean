import EinsteinFull.Frozen.UniformLatticeRenewal
import EinsteinFull.Work.W5.UniformLatticeRenewalProof
import EinsteinFull.Regeneration.LatticeSupport

/-! Convergence and positivity for the series in the uniform lattice renewal estimate. -/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull.Proofs

open EinsteinRelation EinsteinFull.Work.W5

/-- The uniform lattice renewal estimate with convergence of its defining series. -/
theorem uniform_lattice_renewal_with_summability :
  ∀ (d : ℕ) (hd : 2 ≤ d) (Λ₀ r₀ : ℝ) (hΛ : 1 ≤ Λ₀) (hr : 1 ≤ r₀),
    ∃ l₀ : ℝ, 0 < l₀ ∧ r₀ < 2 * l₀ ∧
    ∀ l : ℝ, l₀ ≤ l → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ c C a M : ℝ, 0 < c ∧ 0 < C ∧ 0 < a ∧ 0 < M ∧
    ∀ (β : ℕ → ℝ) (hβ : ∀ k, 1 ≤ k → 0 < β k),
    let D : StructuralData d := ⟨Λ₀, r₀, β, hΛ, hr, hβ⟩
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange)
      (_hQ : HasSmoothBounds D Q) (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1)
      (P : QuenchedPathLaws d) (K : Regeneration.CoupledQuenchedLaws d),
    ∀ hK : IsRegenerationCoupling hd Q lam l δ h₀.le h₁ P K,
    ∀ hD : Regeneration.annealedCoupledLaw Q.measure K
      (regenerationNoReturn hd (l / lam)) ≠ 0,
      let p := regenerationLatticeMass hd Q lam l K hK.1 hD
      let m := ∑' n : ℕ, p n * (n : ℝ)
      Summable (fun n : ℕ => p n * (n : ℝ)) ∧
      2 ≤ m ∧ 0 < m ∧
      (∀ n : ℕ, Summable (fun j : ℕ => latticeConvolutionPower p j n)) ∧
      (∀ n : ℕ, |(∑' j : ℕ, latticeConvolutionPower p j n) - m⁻¹| ≤
        C * Real.exp (-c * n)) ∧
      (∀ j : ℕ,
        (∫⁻ ωz, if regenerationTime hd lam l j ωz.2 = ⊤ then ⊤ else
          ENNReal.ofReal (Real.exp (a * lam ^ 2 *
            (regenerationTime hd lam l j ωz.2).toReal))
          ∂regenerationConditionedLaw hd Q lam l K hK.1 hD) ≤ ENNReal.ofReal (M ^ j)) ∧
      (∀ j : ℕ,
        (∫⁻ ωz, if regenerationTime hd lam l j ωz.2 = ⊤ then ⊤ else
          ENNReal.ofReal (Real.exp (a * lam ^ 2 *
            (regenerationTime hd lam l j ωz.2).toReal))
          ∂ Regeneration.annealedCoupledLaw Q.measure K) ≤
            ENNReal.ofReal (C * M ^ j)) := by
  intro d hd Λ₀ r₀ hΛ hr
  obtain ⟨l₀, hl₀, hr₀, hrenewal⟩ :=
    EinsteinFull.Frozen.uniform_lattice_renewal d hd Λ₀ r₀ hΛ hr
  refine ⟨l₀, hl₀, hr₀, ?_⟩
  intro l hl δ hδ hδ1
  obtain ⟨c, C, a, M, hc, hC, ha, hM, hrenewal⟩ := hrenewal l hl δ hδ hδ1
  refine ⟨c, C, a, M, hc, hC, ha, hM, ?_⟩
  intro β hβ D Q hQ lam h₀ h₁ P K hK hD
  obtain ⟨hdecay, hcond, hann⟩ := hrenewal β hβ Q hQ lam h₀ h₁ P K hK hD
  let p := regenerationLatticeMass hd Q lam l K hK.1 hD
  have hlpos : 0 < l := lt_of_lt_of_le hl₀ hl
  have hcond' : (∫⁻ ωz, regenerationExponentialWeight hd lam l a 1 ωz.2
      ∂regenerationConditionedLaw hd Q lam l K hK.1 hD) ≤ ENNReal.ofReal M := by
    simpa only [regenerationExponentialWeight, pow_one] using hcond 1
  have hfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcond'
  have hp : ∀ n, 0 ≤ p n := regenerationLatticeMass_nonneg hd Q lam l K hK.1 hD
  have hnorm := regenerationLatticeMass_hasSum_of_exponentialMoment
    hd Q lam l a h₀.ne' K hK.1 hD hfinite
  have hexp := regenerationLatticeMass_exponential_hasSum
    hd Q lam l a h₀.ne' K hK.1 hD hfinite
  have hbound := regenerationLatticeMass_exponential_tsum_le
    hd Q lam l a M h₀.ne' hM.le K hK.1 hD hcond'
  obtain ⟨K₀, C₀, _hK₀, _hC₀, hmoment⟩ := exists_renewal_moment_bounds a M ha hM
  obtain ⟨hs, _hsR, hf, _hfK, _hss, _hssC⟩ := hmoment p hp hexp.summable hbound
  have hR : 1 ≤ Real.exp (a / 2) := (Real.one_lt_exp_iff.mpr (half_pos ha)).le
  have hmeanSum := summable_renewalMean p hp hR hf
  have hmean : 2 ≤ ∑' n : ℕ, p n * (n : ℝ) := by
    have hsmall (n : ℕ) (hn : n < 2) : p n = 0 :=
      regenerationLatticeMass_eq_zero_of_lt_two hd Q lam l h₀ hlpos K hK.1 hD n hn
    have hterm (n : ℕ) : 2 * p n ≤ p n * (n : ℝ) := by
      by_cases hn : n < 2
      · rw [hsmall n hn]; simp
      · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_not_gt hn)
        nlinarith only [hp n, hn']
    have ht := (hs.mul_left 2).tsum_le_tsum hterm hmeanSum
    have hnorm' : ∑' n, p n = 1 := hnorm.tsum_eq
    simpa only [tsum_mul_left, hnorm', mul_one] using ht
  have hpzero : p 0 = 0 := regenerationLatticeMass_zero hd Q lam l h₀ hlpos K hK.1 hD
  have hcycles (n : ℕ) : Summable (fun j : ℕ => latticeConvolutionPower p j n) := by
    apply summable_of_ne_finset_zero (s := Finset.range (n + 1))
    intro j hj
    apply convolutionPower_eq_zero p hpzero j n
    have hj' : ¬j < n + 1 := by simpa only [Finset.mem_range] using hj
    omega
  exact ⟨hmeanSum, hmean, lt_of_lt_of_le (by norm_num) hmean, hcycles, hdecay, hcond, hann⟩

end EinsteinFull.Proofs
