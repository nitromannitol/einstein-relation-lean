import EinsteinFull.Closures.RootClosures

/-! Existence of the signed physical diffusion family in the smooth class. -/

open MeasureTheory EinsteinRelation

namespace EinsteinFull.Proofs

/-- The smooth physical diffusion can be realized at every real force, on the
same environment law, with the prescribed origin martingale problems. -/
theorem exists_signed_physical_family {d : ℕ} (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q) :
    ∃ P : DiffusionFamily d, IsSignedPhysicalFamily (⟨0, by omega⟩ : Fin d) Q P := by
  let i : Fin d := ⟨0, by omega⟩
  have hex (lam : ℝ) : ∃ PX : QuenchedPathLaws d, ∀ᵐ ω ∂Q.measure,
      SolvesMartingaleProblem (physicalGenerator i ω lam) 0 (PX (0, ω)) := by
    obtain ⟨PX, _, hPX, _⟩ :=
      (Blueprint.clr_cl_node_eq_u2E_reduced_u2D_generator_u23_pathwise d hd D Q hQ i lam).1
    exact ⟨PX, hPX⟩
  exact ⟨fun lam => Classical.choose (hex lam), fun lam => Classical.choose_spec (hex lam)⟩

end EinsteinFull.Proofs
