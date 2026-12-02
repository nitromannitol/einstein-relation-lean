import EinsteinFull.Regeneration.GMPUniformExitMinorization
import EinsteinFull.Calculus.SbxS1CouplingAssemblyR02
import EinsteinFull.Work.W5.StructuralRegenerationMomentsProof

/-!
# Reduced-kernel coupling and nonreturn

Uniform endpoint minorization transfers from regular reduced realizations to the
joint reduced kernel and yields a split coupling with positive nonreturn mass.
-/

open MeasureTheory ProbabilityTheory EinsteinRelation
open EinsteinRelation.Regeneration
open EinsteinRelation.External.GantertSection7Support
open EinsteinFull.External.Source.GMP
open scoped NNReal ENNReal

namespace EinsteinFull.Regeneration

/-- The uniform source minorization holds for every reduced kernel. -/
theorem uniform_source_minorization_reduced :
    SbxS1CouplingAssemblyR02.UniformSourceMinorization := by
  intro d hd Λ r l hl
  obtain ⟨δ, hδ₀, hδ₁, hmin⟩ :=
    uniform_regular_gmp_source_minorization d hd Λ r l hl
  refine ⟨δ, hδ₀, hδ₁, ?_⟩
  intro Q lam h₀ h₁ P hP
  filter_upwards [hP] with ω hω
  obtain ⟨hω', G, hG⟩ := hω
  have hf : (fun x => P (x, ω)) = fun x => G.pathLaw x := funext hG
  rw [hf]
  exact hmin Q lam h₀ h₁ ω hω' G

/-- The GMP tail estimate supplies the first-cycle exponential moments. -/
theorem regeneration_tails_reduced : Blueprint.node_app_u3A_regen_u2D_tailsStmt := by
  intro d hd Λ₀ r₀
  obtain ⟨l₀, hl₀, hsep, htail⟩ := External.gantert_regeneration_tail_holds d hd Λ₀ r₀
  refine ⟨l₀, hl₀, hsep, ?_⟩
  intro l hl δ hδ₀ hδ₁
  obtain ⟨c, C, hc, hC, ht⟩ := htail l hl δ hδ₀ hδ₁
  let B : ℝ := (1 + C) / (1 - Real.exp (-(c / 4)))
  have hB : 0 < B := div_pos (by linarith)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  refine ⟨c, C, c / 4, 2 * B, hc, hC, by positivity, by linarith,
    by positivity, ?_⟩
  intro Q lam h₀ h₁ P K hK
  obtain ⟨hno, htau⟩ := ht Q lam h₀ h₁ P K hK
  have hD : annealedCoupledLaw Q.measure K (regenerationNoReturn hd (l / lam)) ≠ 0 :=
    ne_of_gt ((ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).trans_le hno)
  have hm := Work.W5.regeneration_first_exponentialMoment_le_of_tail
    hd Q lam l c C h₀ hc hC K hK.1 htau
  have hmD := Work.W5.regenerationConditioned_exponentialMoment_le_of_annealed
    hd Q lam l (c / 4) (1 / 2) B (by norm_num) K hK.1 hD hno 1 hm
  have he : B / (1 / 2) = 2 * B := by ring
  rw [he] at hmD
  exact ⟨hD, hno, htau, hm.trans (ENNReal.ofReal_le_ofReal (by linarith)), hmD⟩

/-- Reduced split couplings exist uniformly and have positive nonreturn mass. -/
theorem full_range_reduced_coupling_nonreturn :
    ∀ (d : ℕ) (hd : 2 ≤ d) (Λ₀ r₀ : ℝ),
    ∃ L : ℝ, 0 < L ∧ r₀ < 2 * L ∧
    ∀ l : ℝ, L ≤ l → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    ∀ (Q : EnvironmentLaw d Λ₀ r₀) (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1),
      ∃ (P : QuenchedPathLaws d) (K : CoupledQuenchedLaws d),
        ∃ _hK : IsRegenerationCoupling hd Q lam l δ h₀.le h₁ P K,
          annealedCoupledLaw Q.measure K (regenerationNoReturn hd (l / lam)) ≠ 0 :=
  SbxS1CouplingAssemblyR02.full_range_coupling_nonreturn_of_uniform_source_minorization
    regeneration_tails_reduced uniform_source_minorization_reduced

end EinsteinFull.Regeneration
