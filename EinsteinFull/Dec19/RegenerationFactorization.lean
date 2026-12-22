import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.RegenerationSetting
import EinsteinFull.Dec19.HistoryProductIdentity
import EinsteinFull.Closures.RootClosuresS3

/-!
# Factorization at a regeneration time
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull.Blueprint

/-- Factorization at the `k`-th regeneration time on each slice of the grid, under the annealed law
and under the annealed law conditioned on no return. -/
theorem regenerationFactorization : RegenerationFactorizationStatement := by
  intro d hd D
  obtain ⟨rStar, hr, hsep, h⟩ := exists_regeneration_threshold d hd D
  refine ⟨rStar, hr, hsep, fun r₁ hr₁ => ⟨(h r₁ hr₁).1, ?_⟩⟩
  intro δ₀ hδ₀ hδ₁ Q _ lam h₀ h₁ Y K hK k hk n hn F hF hbF H hH hbH Φ hΦ hbΦ μ hμ
  have hl : 0 < r₁ := lt_of_lt_of_le hr hr₁
  have hs : D.dependenceRange < 2 * r₁ := by linarith
  have hD := ((h r₁ hr₁).2 δ₀ hδ₀ hδ₁ Q lam h₀ h₁ Y K hK).1
  have hg : Measurable (fun _ : Vec d => (1 : ℝ)) := measurable_const
  have hbg : Regeneration.BoundedRealTest (fun _ : Vec d => (1 : ℝ)) := ⟨1, fun _ => by norm_num⟩
  rcases hμ with rfl | rfl
  · have e := product_identity_history_annealed hd Q lam h₀ h₁ r₁ δ₀ hl hs hδ₀ hδ₁ Y K hK hD
      cls3_cl_node_rt_u3A_global_u2D_geometry
      cls3_cl_node_app_u3A_factorization_u23_past_u2D_kernel
      cls3_cl_node_app_u3A_factorization_u23_independence
      cls3_cl_node_rt_u3A_prebridge_u2D_k k n hk hn F hF hbF H hH hbH _ hg hbg Φ hΦ hbΦ
    simp only [mul_one] at e
    exact e
  · have e := product_identity_history_noReturn hd Q lam h₀ h₁ r₁ δ₀ hl hs hδ₀ hδ₁ Y K hK hD
      cls3_cl_node_rt_u3A_global_u2D_geometry
      cls3_cl_node_app_u3A_factorization_u23_past_u2D_kernel
      cls3_cl_node_app_u3A_factorization_u23_independence
      cls3_cl_node_rt_u3A_prebridge_u2D_k k n hk hn F hF hbF H hH hbH _ hg hbg Φ hΦ hbΦ
    simp only [mul_one] at e
    exact e

end EinsteinFull.Dec19

#print axioms EinsteinFull.Dec19.regenerationFactorization
