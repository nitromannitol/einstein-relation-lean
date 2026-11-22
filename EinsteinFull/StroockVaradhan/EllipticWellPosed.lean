import EinsteinFull.StroockVaradhan.GlobalExistence

/-!
# Well-posedness for continuous elliptic coefficients and bounded measurable drifts

For a continuous symmetric diffusion matrix `a` with `Λ₁ |ξ|² ≤ ξ · a ξ ≤ Λ₁⁻¹ |ξ|²` and a bounded
measurable drift `b`, the martingale problem for `½ ∑ aᵢⱼ ∂ᵢ∂ⱼ + ∑ bᵢ ∂ᵢ` on compactly supported
smooth tests has exactly one solution from every point (Stroock–Varadhan, *Multidimensional
Diffusion Processes*, Theorem 7.2.1; Bass, *Diffusions and Elliptic Operators*, VI.4.3).
-/

open MeasureTheory
open scoped MatrixOrder

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem diag_le_of_quadratic_le {M : Mat d} {K : ℝ}
    (hup : ∀ ξ : Vec d, dot ξ (M.mulVec ξ) ≤ K * euclideanSq ξ) (i : Fin d) : M i i ≤ K := by
  have h := hup (Pi.single i 1)
  have h1 : dot (Pi.single i 1) (M.mulVec (Pi.single i 1)) = M i i := by
    simp [dot, Matrix.mulVec, dotProduct, Pi.single_apply]
  have h2 : euclideanSq (Pi.single i (1 : ℝ) : Vec d) = 1 := by
    simp [euclideanSq, dot, Pi.single_apply]
  rw [h1, h2, mul_one] at h
  exact h

/-- Entries of a symmetric matrix with quadratic form between `0` and `K |ξ|²` are bounded by
`K`. -/
theorem abs_entry_le_of_quadratic {M : Mat d} (hsym : M.transpose = M) {K : ℝ} (hK : 0 ≤ K)
    (hlow : ∀ ξ : Vec d, 0 ≤ dot ξ (M.mulVec ξ))
    (hup : ∀ ξ : Vec d, dot ξ (M.mulVec ξ) ≤ K * euclideanSq ξ) (i j : Fin d) :
    |M i j| ≤ K := by
  have h0 : 0 ≤ M := nonneg_of_quadratic hsym hlow
  have hσ := sqrtCoef_mul_transpose (A := fun _ : Vec d => M) (fun _ => h0) 0
  set σ := sqrtCoef (fun _ : Vec d => M) 0
  have hentry : ∀ k l, M k l = ∑ m, σ k m * σ l m := fun k l => by
    rw [← hσ, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m => σ i m) (fun m => σ j m)
  have hii : ∑ m, σ i m ^ 2 = M i i := by rw [hentry]; simp only [sq]
  have hjj : ∑ m, σ j m ^ 2 = M j j := by rw [hentry]; simp only [sq]
  rw [← hentry, hii, hjj] at hcs
  have h1 := diag_le_of_quadratic_le hup i
  have h2 := diag_le_of_quadratic_le hup j
  have hii0 : 0 ≤ M i i := by rw [← hii]; positivity
  have hjj0 : 0 ≤ M j j := by rw [← hjj]; positivity
  have hsq : M i j ^ 2 ≤ K ^ 2 := hcs.trans (by nlinarith)
  calc |M i j| ≤ Real.sqrt (K ^ 2) := Real.abs_le_sqrt hsq
    _ = K := Real.sqrt_sq hK

theorem euclideanSq_pos {ξ : Vec d} (hξ : ξ ≠ 0) : 0 < euclideanSq ξ := by
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ ξ k * ξ k := fun k _ => mul_self_nonneg _
  have hsum : euclideanSq ξ = ∑ k, ξ k * ξ k := rfl
  rw [hsum]
  refine lt_of_le_of_ne (Finset.sum_nonneg hnn) fun h => hξ ?_
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h.symm
  funext k
  exact mul_self_eq_zero.mp (h0 k (Finset.mem_univ k))

/-- **Well-posedness** of the martingale problem for continuous elliptic diffusion matrices and
bounded measurable drifts. -/
theorem existsUnique_solvesMartingaleProblem_elliptic (hd : 0 < d) {a : Vec d → Mat d}
    (ha : Continuous a) (hsym : ∀ y, (a y).transpose = a y) {Λ₁ : ℝ} (hΛ₁ : 0 < Λ₁)
    (hell : ∀ y ξ, Λ₁ * euclideanSq ξ ≤ dot ξ ((a y).mulVec ξ) ∧
      dot ξ ((a y).mulVec ξ) ≤ Λ₁⁻¹ * euclideanSq ξ)
    {b : Vec d → Vec d} (hb : Measurable b) {Λ₂ : ℝ} (hbb : ∀ y i, |b y i| ≤ Λ₂) (x : Vec d) :
    ∃! P : Measure (Path d),
      SolvesMartingaleProblem (External.Draft.svGenerator a b) x P := by
  have hpos : ∀ y (ξ : Vec d), ξ ≠ 0 → 0 < dot ξ ((a y).mulVec ξ) := fun y ξ hξ =>
    lt_of_lt_of_le (mul_pos hΛ₁ (euclideanSq_pos hξ)) (hell y ξ).1
  have haM : ∀ y i j, |a y i j| ≤ Λ₁⁻¹ := fun y =>
    abs_entry_le_of_quadratic (hsym y) (inv_nonneg.mpr hΛ₁.le)
      (fun ξ => (mul_nonneg hΛ₁.le (by
        have : euclideanSq ξ = ∑ k, ξ k * ξ k := rfl
        rw [this]
        exact Finset.sum_nonneg fun k _ => mul_self_nonneg _)).trans (hell y ξ).1)
      (fun ξ => (hell y ξ).2)
  have hcoef : BddCoef a b (max Λ₁⁻¹ Λ₂) :=
    ⟨fun i k => ((continuous_apply k).comp ((continuous_apply i).comp ha)).measurable,
      fun i => (measurable_pi_apply i).comp hb,
      fun y i k => (haM y i k).trans (le_max_left _ _),
      fun y i => (hbb y i).trans (le_max_right _ _)⟩
  obtain ⟨P, hP⟩ := exists_solvesMPLaw_elliptic hd ha hsym hpos haM hb hbb x
  refine ⟨P, solves_of_solvesMPLaw_dirac hcoef hP, fun Q hQ => ?_⟩
  exact eq_of_solvesMPLaw_elliptic hd ha hsym hpos haM hb hbb
    (solvesMPLaw_dirac_of_solves hQ) hP

end EinsteinFull.StroockVaradhan
