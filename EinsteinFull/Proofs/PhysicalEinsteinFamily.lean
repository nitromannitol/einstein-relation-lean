import EinsteinFull.Frozen.UniformSmallForceExpansion
import EinsteinFull.Frozen.MobilityRate
import EinsteinFull.Proofs.PhysicalFamily
import EinsteinFull.Proofs.PhysicalTransport
import EinsteinFull.Calculus.C12ElementaryExpansionRate
import EinsteinFull.Calculus.C20UnforcedClockRate

/-! The small-force expansion and mobility estimate on one physical diffusion family. -/

open MeasureTheory EinsteinRelation

namespace EinsteinFull.Proofs

/-- Theorems 1.1 and 1.2 on the same signed physical family. The unforced
invariance principle gives its diffusivity, and the forced law of large
numbers gives its velocities. -/
theorem exists_physical_einstein_family (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ Cexp lamExp Cmob lamMob : ℝ,
      0 ≤ Cexp ∧ 0 < lamExp ∧ 0 ≤ Cmob ∧ 0 < lamMob ∧
      ∃ hExp : lamExp ≤ Real.exp (-1),
      ∀ Q : EnvironmentLaw d D.ellipticity D.dependenceRange,
        HasSmoothBounds D Q →
        ∃ (b : Fin (d + 1) → Vec d) (c : Vec d),
          (∑ j, euclideanNorm (b j)) + euclideanNorm c ≤ Cexp ∧
          ∃ (P : DiffusionFamily d) (velocity : ℝ → Vec d),
            let i : Fin d := ⟨0, by omega⟩
            let covariance := ((∫ ω, ω.2 0 ∂reducedLaw Q)⁻¹ • homogenizedCoefficient Q)
            IsSignedPhysicalFamily i Q P ∧
            Integrable (fun ω : FieldPair d => ω.2 (0 : Vec d)) (reducedLaw Q) ∧
            0 < (∫ ω, ω.2 (0 : Vec d) ∂reducedLaw Q) ∧
            HasDiffusivity Q.measure (originLaw (P 0)) covariance ∧
            velocity 0 = 0 ∧
            (∀ lam : ℝ, lam ≠ 0 →
              HasQuenchedVelocity Q.measure (originLaw (P lam)) (velocity lam)) ∧
            b ⟨0, by omega⟩ = covariance.mulVec (unitVector i) ∧
            (∀ (lam : ℝ) (hlam : 0 < |lam|) (hsmall : |lam| ≤ lamExp),
              euclideanNorm (velocity lam -
                (∑ j : Fin (d + 1), lam ^ (j.val + 1) • b j) -
                criticalVelocityTerm d lam (abs_pos.mp hlam) • c) ≤
                Cexp * |lam| ^ (d + 1) * expansionModulus |lam| hlam (hsmall.trans hExp)) ∧
            (∀ lam : ℝ, 0 < lam → lam ≤ lamMob →
              euclideanNorm ((lam⁻¹ • velocity lam) -
                covariance.mulVec (unitVector i)) ≤ Cmob * lam) ∧
            (∀ lam : ℝ, 0 < |lam| → |lam| ≤ lamExp →
              euclideanNorm ((lam⁻¹ • velocity lam) -
                covariance.mulVec (unitVector i)) ≤ (4 * Cexp) * |lam|) := by
  obtain ⟨Cexp, lamExp, hCexp, hlamExp, hExp, hexp⟩ :=
    Frozen.uniform_small_force_expansion d hd D
  obtain ⟨Cmob, lamMob, hCmob, hlamMob, hrate⟩ := Frozen.mobility_rate d hd D
  refine ⟨Cexp, lamExp, Cmob, lamMob, hCexp, hlamExp, hCmob, hlamMob, hExp, ?_⟩
  intro Q hQ
  obtain ⟨b, c, hsize, hcoeff⟩ := hexp Q hQ
  obtain ⟨P, hP⟩ := exists_signed_physical_family hd D Q hQ
  have hdiff := hasDiffusivity_unforced_physical d hd D Q hQ P hP
  obtain ⟨velocity, hvzero, hvelocity⟩ := exists_signed_physical_velocity_family hd D Q hQ P hP
  obtain ⟨hb, hexpBound⟩ := hcoeff P hP _ hdiff
  refine ⟨b, c, hsize, P, velocity, hP, Blueprint.c20_clock_integrable Q,
    Blueprint.c20_clock_mean_pos Q, hdiff, hvzero, hvelocity, hb,
    hexpBound velocity hvelocity, ?_, ?_⟩
  · intro lam hlam hsmall
    exact hrate Q hQ P hP _ hdiff lam hlam hsmall (velocity lam) (hvelocity lam hlam.ne')
  · intro lam hlam hsmall
    have hrateSigned := Blueprint.elementaryRate_of_vector_expansion hd b c (velocity lam)
      hCexp hlam (hsmall.trans hExp) hsize (hexpBound velocity hvelocity lam hlam hsmall)
    have hbzero := hb
    change b 0 = _ at hbzero
    rw [hbzero] at hrateSigned
    exact hrateSigned

end EinsteinFull.Proofs
