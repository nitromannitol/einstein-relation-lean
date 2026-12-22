import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.WeakFluxExistence
import EinsteinFull.Work.W4.HomogeneousAllDataHorizontalSmoothingSupport
import EinsteinFull.Calculus.GaussianModelTestScalingSupport

/-!
# The Gaussian average of the reduced drift

The reduced drift is half the divergence of the columns of the coefficient field.  A Gaussian
average commutes with horizontal derivatives, and the derivative of a Gaussian average falls on
the kernel.  Hence the Gaussian average of the drift is half the sum of the first-order
derivative averages of the centered coefficient entries.
-/

open MeasureTheory
open scoped NNReal

namespace EinsteinFull.Dec19
open EinsteinRelation

variable {d : ℕ}

/-- The first-order derivative average in a coordinate direction is the corresponding
component of the kernel gradient of the Gaussian average. -/
theorem homogeneousDerivativeAverage_one_eq_gradient {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (e j : Fin d) (s : ℝ) (hs : 0 < s) (w : ℂ)
    (F : Lp ℂ 2 (reducedLaw Q)) :
    homogeneousDerivativeAverage Q e s hs w 1 (fun _ => j) F =
      homogeneousGaussianHorizontalGradient Q e s hs w F j := by
  simp only [homogeneousDerivativeAverage, homogeneousGaussianHorizontalGradient,
    iteratedFDeriv_one_apply, fderiv_homogenizedGaussianKernel_neg_force_neg, neg_smul,
    integral_neg]

/-- If `F` has the horizontal derivative `G` in direction `j`, then the Gaussian average of
`G` is the first-order derivative average of `F` in direction `j`: both are the horizontal
derivative of the Gaussian average of `F`. -/
theorem homogeneousAverage_eq_derivativeAverage_of_derivative {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (e j : Fin d) (s : ℝ) (hs : 0 < s) (w : ℂ)
    {F G : Lp ℂ 2 (reducedLaw Q)}
    (hF : HasComplexHorizontalDerivative (reducedLaw Q) (reducedLaw_stationary Q) j F G) :
    homogeneousAverage Q e s hs w G =
      homogeneousDerivativeAverage Q e s hs w 1 (fun _ => j) F := by
  rw [homogeneousDerivativeAverage_one_eq_gradient]
  exact (hF.homogeneousAverage e s hs w).unique
    (homogeneousAverage_hasComplexHorizontalGradient_allData Q e s hs w F j)

/-- The reduced drift is one half of a sum of horizontal derivatives: the derivative of the
entry `a j i` in direction `j`, summed over `j`. -/
theorem exists_reducedDrift_derivatives (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (hβ : IsReducedDriftObservation Q hQ β) (ha : IsReducedCoefficientObservation Q a)
    (i : Fin d) :
    ∃ G : Fin d → Lp ℂ 2 (reducedLaw Q), β i = (1 / 2 : ℂ) • ∑ j, G j ∧
      ∀ j, HasComplexHorizontalDerivative (reducedLaw Q) (reducedLaw_stationary Q) j
        (a j i) (G j) := by
  have := reducedLaw_probability Q
  have hA (j : Fin d) := exists_complex_jets (reducedLaw Q) (reducedLaw_stationary Q)
    (fun η : FieldPair d => η.1 0 j i) (Blueprint.timeFlux_coefficient_jets hQ j i)
  choose A hAae hAd using hA
  refine ⟨fun j => A j [j], ?_, fun j => ?_⟩
  · apply Lp.ext
    filter_upwards [hβ i, ae_all_iff.mpr (fun j => hAae j [j]),
      Lp.coeFn_smul (1 / 2 : ℂ) (∑ j, A j [j]),
      Lp.coeFn_finsetSum Finset.univ (fun j => A j [j])] with ω h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, h4, Finset.sum_apply, smul_eq_mul]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h2 j]
    change _ = ((coordinateDerivative j (orbit (fun η : FieldPair d => η.1 0 j i) ω) 0 : ℝ) : ℂ)
    have ho : orbit (fun η : FieldPair d => η.1 0 j i) ω = fun x => ω.1 x j i := by
      funext x
      simp only [orbit, translate_matrix, add_zero]
    rw [ho]
  · have he : a j i = A j [] := by
      apply Lp.ext
      filter_upwards [ha j i, hAae j []] with ω h1 h2
      rw [h1, h2]
      rfl
    rw [he]
    exact hAd j [] j

/-- The Gaussian average of the reduced drift is one half of the sum of the first-order
derivative averages of the centered coefficient entries. -/
theorem homogeneousAverage_reducedDrift {d : ℕ} (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (hβ : IsReducedDriftObservation Q hQ β) (ha : IsReducedCoefficientObservation Q a)
    (e : Fin d) (s : ℝ) (hs : 0 < s) (w : ℂ) (i : Fin d) :
    homogeneousAverage Q e s hs w (β i) =
      (1 / 2 : ℂ) • ∑ j : Fin d,
        homogeneousDerivativeAverage Q e s hs w 1 (fun _ => j)
          (centeredComplexLp Q (a j i)) := by
  obtain ⟨G, hβG, hG⟩ := exists_reducedDrift_derivatives D Q hQ β a hβ ha i
  rw [hβG, ← homogeneousAverageCLM_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [homogeneousAverageCLM_apply]
  exact homogeneousAverage_eq_derivativeAverage_of_derivative Q e j s hs w
    (hasComplexHorizontalDerivative_centered (hG j))

end EinsteinFull.Dec19
