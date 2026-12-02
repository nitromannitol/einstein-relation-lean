import EinsteinFull.Proofs.LipschitzEnvironmentalFactorization
import EinsteinFull.Blueprint.G1.Proofs.W1Queue0212_2
import EinsteinFull.Blueprint.Roots.node_rt_u3A_renewal
import EinsteinFull.Regeneration.LatticeSupport

/-! Uniform lattice renewal under the standing environment law. -/

open MeasureTheory EinsteinRelation EinsteinFull.Blueprint EinsteinFull.Work.W5
open scoped NNReal ENNReal

namespace EinsteinFull.Proofs

/-- Uniform exponential moments for the actual regeneration times under Assumption 1.1. -/
theorem regeneration_moments_of_environmentLaw : node_rt_u3A_many_u2D_cycle_u2D_momentStmt :=
  node_rt_u3A_many_u2D_cycle_u2D_moment_of_deps environmental_factorization_of_environmentLaw
    cls3_cl_node_app_u3A_regen_u2D_tails
    cls3_cl_node_rt_u3A_renewal_u23_coupling_u2D_parameter_u2D_transfer

/-- The uniform lattice estimate for every admissible reduced split coupling
under Assumption 1.1. -/
theorem uniform_lattice_renewal_estimate_of_environmentLaw : node_rt_u3A_renewalStmt := by
  intro d hd Lambda range
  obtain ⟨lc, hlc, hrc, hc⟩ := cls3_cl_node_rt_u3A_renewal_u23_cauchy d hd Lambda range
  obtain ⟨lm, _, _, hm⟩ := regeneration_moments_of_environmentLaw d hd Lambda range
  refine ⟨max lc lm, hlc.trans_le (le_max_left _ _),
    hrc.trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)), ?_⟩
  intro l hl delta hd₀ hd₁
  obtain ⟨_, _, c, Cdecay, _, _, hcpos, hCdecay, hdecay⟩ :=
    hc l ((le_max_left lc lm).trans hl) delta hd₀ hd₁
  obtain ⟨a, M, Cmoment, hapos, hM, _, hmoment⟩ :=
    hm l ((le_max_right lc lm).trans hl) delta hd₀ hd₁
  refine ⟨c, max Cdecay Cmoment, a, M, hcpos,
    hCdecay.trans_le (le_max_left _ _), hapos, hM, ?_⟩
  intro Q lam h₀ h₁ P K hK hD
  obtain ⟨_, _, _, hdec⟩ := hdecay Q lam h₀ h₁ P K hK hD
  obtain ⟨hcond, hann⟩ := hmoment Q lam h₀ h₁ P K hK hD
  refine ⟨?_, hcond, ?_⟩
  · intro n
    apply (hdec n).trans
    exact mul_le_mul_of_nonneg_right (le_max_left Cdecay Cmoment) (Real.exp_pos _).le
  · intro j
    apply (hann j).trans
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right Cdecay Cmoment) (pow_nonneg hM.le j))

/-- Lemma 3.2 (`rt:renewal`) under Assumption 1.1, with the actual reduced split coupling,
positive no-return mass and convergence of both renewal series. -/
theorem uniform_lattice_renewal_of_environmentLaw :
  ∀ (d : ℕ) (hd : 2 ≤ d) (Lambda range : ℝ),
    ∃ l₀ : ℝ, 0 < l₀ ∧ range < 2 * l₀ ∧
    ∀ l : ℝ, l₀ ≤ l → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    ∃ c C a M : ℝ, 0 < c ∧ 0 < C ∧ 0 < a ∧ 0 < M ∧
    ∀ (Q : EnvironmentLaw d Lambda range) (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1),
    ∃ (P : QuenchedPathLaws d) (K : Regeneration.CoupledQuenchedLaws d),
    ∃ hK : IsRegenerationCoupling hd Q lam l δ h₀.le h₁ P K,
    ∃ hD : Regeneration.annealedCoupledLaw Q.measure K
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
  intro d hd Lambda range
  obtain ⟨lr, hlr, hrange, hrenewal⟩ :=
    uniform_lattice_renewal_estimate_of_environmentLaw d hd Lambda range
  obtain ⟨lk, _, _, hk⟩ := Regeneration.full_range_reduced_coupling_nonreturn d hd Lambda range
  refine ⟨max lr lk, hlr.trans_le (le_max_left _ _),
    hrange.trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)), ?_⟩
  intro l hl
  have hrl : lr ≤ l := (le_max_left lr lk).trans hl
  have hlpos : 0 < l := hlr.trans_le hrl
  obtain ⟨delta, hd₀, hd₁, hcouple⟩ := hk l ((le_max_right lr lk).trans hl)
  obtain ⟨c, C, a, M, hc, hC, ha, hM, hestimate⟩ := hrenewal l hrl delta hd₀ hd₁
  refine ⟨delta, hd₀, hd₁, c, C, a, M, hc, hC, ha, hM, ?_⟩
  intro Q lam h₀ h₁
  obtain ⟨P, K, hK, hD⟩ := hcouple Q lam h₀ h₁
  obtain ⟨hdecay, hcond, hann⟩ := hestimate Q lam h₀ h₁ P K hK hD
  let p := regenerationLatticeMass hd Q lam l K hK.1 hD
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
  obtain ⟨_, _, _, _, hgetMoment⟩ := exists_renewal_moment_bounds a M ha hM
  obtain ⟨hs, _hsR, hf, _hfK, _hss, _hssC⟩ := hgetMoment p hp hexp.summable hbound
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
  exact ⟨P, K, hK, hD,
    hmeanSum, hmean, lt_of_lt_of_le (by norm_num) hmean, hcycles, hdecay, hcond, hann⟩

end EinsteinFull.Proofs
