import EinsteinFull.Closures.RootClosures
import EinsteinFull.Calculus.CLElementaryRate

/-! Diffusivity and deterministic velocities of the smooth physical diffusion. -/

open MeasureTheory EinsteinRelation
open scoped NNReal

namespace EinsteinFull.Proofs

open EinsteinFull.Blueprint

/-- The unforced member of a signed physical family has the homogenized diffusivity. -/
theorem hasDiffusivity_unforced_physical
    (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange)
    (hQ : HasSmoothBounds D Q) (P : DiffusionFamily d)
    (hP : IsSignedPhysicalFamily (⟨0, by omega⟩ : Fin d) Q P) :
    HasDiffusivity Q.measure (originLaw (P 0))
      ((∫ ω, ω.2 0 ∂reducedLaw Q)⁻¹ • homogenizedCoefficient Q) := by
  have hX : ∀ᵐ ω ∂Q.measure,
      SolvesMartingaleProblem (physicalGenerator (⟨0, by omega⟩ : Fin d) ω 0)
        0 (P 0 (0, ω)) := hP 0
  obtain ⟨⟨_, Y, _, hY⟩, hpath⟩ :=
    clr_cl_node_eq_u2E_reduced_u2D_generator_u23_pathwise d hd D Q hQ
      (⟨0, by omega⟩ : Fin d) 0
  have hclock : ∀ᵐ ω ∂Q.measure, ∃ hω : IsRegular D.ellipticity ω,
      P 0 (0, ω) = (Y (0, ω)).map
        (fun γ => Clock.InverseMeaningV3.inverseClockPath ω γ D.ellipticity hω) := by
    filter_upwards [hpath (P 0) Y hX hY, Q.regular] with ω hpathω hω
    exact ⟨hω, (hpathω hω).1⟩
  exact (clr_cl_node_eq_u2E_time_u2D_change_u2D_identities_u23_unforced_u2D_clock
    d hd D.ellipticity D.dependenceRange D.derivativeBound Q
    D.one_le_ellipticity D.one_le_dependenceRange D.derivativeBound_pos hQ
    (P 0) Y hX hY hclock).2

/-- Every member of the signed physical family at nonzero force has the quenched velocity
of Section 3. The velocity at zero force is set to zero. -/
theorem exists_signed_physical_velocity_family {d : ℕ} (hd : 2 ≤ d)
    (D : StructuralData d) (Q : EnvironmentLaw d D.ellipticity D.dependenceRange)
    (hQ : HasSmoothBounds D Q) (P : DiffusionFamily d)
    (hP : IsSignedPhysicalFamily (⟨0, by omega⟩ : Fin d) Q P) :
    ∃ velocity : ℝ → Vec d, velocity 0 = 0 ∧
      ∀ lam : ℝ, lam ≠ 0 → HasQuenchedVelocity Q.measure (originLaw (P lam)) (velocity lam) := by
  classical
  have hi : EinsteinRelation.External.GantertSection7Support.firstCoordinateIndex hd =
      (⟨0, by omega⟩ : Fin d) := Fin.ext rfl
  have hex (lam : ℝ) (hlam : lam ≠ 0) :
      ∃ v, HasQuenchedVelocity Q.measure (originLaw (P lam)) v := by
    obtain ⟨v, hv, _⟩ := EinsteinFull.clr_physical_velocity_signed
      Blueprint.node_eq_u2E_reduced_u2D_generator_u23_pathwise_of_deps hd D Q hQ hlam
      (originLaw (P lam)) (by rw [hi]; exact hP lam)
    exact ⟨v, hv⟩
  let velocity : ℝ → Vec d := fun lam =>
    if h : lam = 0 then 0 else Classical.choose (hex lam h)
  refine ⟨velocity, by simp [velocity], ?_⟩
  intro lam hlam
  simpa only [velocity, hlam, dite_false] using Classical.choose_spec (hex lam hlam)

end EinsteinFull.Proofs
