import EinsteinFull.Dec19.Statements
import EinsteinFull.Closures.RootClosuresS3

/-!
# Analyticity and moments of the evolved fields

The evolved fields are entire functions of the force with values in `L²`, and their `L^p` norms are
bounded for bounded times and bounded forces.
-/

open MeasureTheory
open scoped Topology NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull.Blueprint

/-- Holomorphy of representatives in `L^q` with `q = 2` is holomorphy in `L²`. -/
private theorem differentiableOn_of_ae_eq_Lp_two {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q = 2) (E : ℂ → Lp ℂ q μ)
    (F : ℂ → Lp ℂ 2 μ) (hEF : ∀ ζ, (E ζ : α → ℂ) =ᵐ[μ] (F ζ : α → ℂ)) (s : Set ℂ)
    (hE : DifferentiableOn ℂ E s) : DifferentiableOn ℂ F s := by
  subst hq
  have h : E = F := funext fun ζ => Lp.ext (hEF ζ)
  rwa [h] at hE

/-- The evolved fields are entire in the force, with values in `L²`, and their `L^p` norms are
bounded for bounded times and bounded forces. -/
theorem evolvedFieldAnalytic_proved : EvolvedFieldAnalyticStatement := by
  intro d hd D p hp T M
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1⟩
  have h21 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := ENNReal.one_le_ofReal.mpr one_le_two
  have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨h21⟩
  obtain ⟨C, _, hC, _, hbound⟩ :=
    cls3_cl_node_stationary_u2D_analytic_u2D_semigroup_u23_endpoints d hd D p hp
      (max T 0) (max M 1) (le_max_right _ _) (lt_of_lt_of_le one_pos (le_max_right _ _))
  refine ⟨C, lt_of_lt_of_le one_pos hC, ?_⟩
  intro Q hQ β a μ hobs P Pdag hPair ν t
  constructor
  · intro ζ₀
    obtain ⟨C', _, _, _, hentire⟩ :=
      cls3_cl_node_stationary_u2D_analytic_u2D_semigroup_u23_endpoints d hd D 2 le_rfl
        (t : ℝ) (‖ζ₀‖ + 1) t.2 (by positivity)
    obtain ⟨E, _, hrep, hdiff, _⟩ :=
      hentire Q hQ β a μ hobs.drift hobs.coefficient hobs.clock P Pdag hPair.forward
        hPair.transpose ν t le_rfl
    have hF := differentiableOn_of_ae_eq_Lp_two (ENNReal.ofReal 2) (by norm_num) E
      (fun ζ => indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) hrep _ hdiff
    refine hF.differentiableAt ((isOpen_lt continuous_norm continuous_const).mem_nhds ?_)
    change ‖ζ₀‖ < ‖ζ₀‖ + 1 + 1
    linarith
  · intro ht ζ hζ
    obtain ⟨E, _, hrep, _, _, hE, _⟩ :=
      hbound Q hQ β a μ hobs.drift hobs.coefficient hobs.clock P Pdag hPair.forward
        hPair.transpose ν t (ht.trans (le_max_left _ _))
    rw [← eLpNorm_congr_ae (hrep ζ), ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (E ζ)),
      ← Lp.norm_def]
    exact ENNReal.ofReal_le_ofReal
      (hE ζ (hζ.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))))

#print axioms evolvedFieldAnalytic_proved

end EinsteinFull.Dec19
