import EinsteinFull.Frozen.ClockGaussianProfile
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# A real matrix is determined by its pairing with Schwartz functions

If two real matrices `A` and `B` give the same value of
`∫ ∑ k, ∑ l, F x k * A k l * G x l` for all pairs of vector valued Schwartz functions `F` and `G`,
then `A = B`. To see this, test the identity against `F = φ • e_k` and `G = φ • e_l`, where `φ`
is a smooth bump function and `e_k`, `e_l` are standard basis vectors: the pairing becomes
`A k l * ∫ φ ^ 2`, and the integral of `φ ^ 2` is strictly positive.
-/

open MeasureTheory EinsteinRelation
open scoped SchwartzMap

namespace EinsteinFull

/-- A fixed smooth bump function on `Vec d` centred at the origin: it equals one on the closed
unit ball and vanishes outside the ball of radius two. -/
noncomputable def pairingBump (d : ℕ) : ContDiffBump (0 : Vec d) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The vector valued Schwartz function `x ↦ φ x • e_k`, where `φ` is the bump function
`pairingBump d` and `e_k` is the `k`-th standard basis vector. It is smooth and has compact
support, hence it is a Schwartz function. -/
noncomputable def bumpSchwartz (d : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) :
    𝓢(Vec d, EuclideanSpace ℂ ι) :=
  HasCompactSupport.toSchwartzMap
    (f := fun x => pairingBump d x • EuclideanSpace.single k (1 : ℂ))
    ((pairingBump d).hasCompactSupport.smul_right (f' := fun _ => EuclideanSpace.single k (1 : ℂ)))
    ((pairingBump d).contDiff.smul contDiff_const)

theorem bumpSchwartz_apply (d : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) (x : Vec d) :
    bumpSchwartz d k x = pairingBump d x • EuclideanSpace.single k (1 : ℂ) := rfl

/-- Pairing a matrix with `φ • e_k` and `φ • e_l` picks out the entry `M k l`, multiplied by
`φ x ^ 2`. -/
theorem bumpSchwartz_pairing_integrand (d : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (k l : ι) (x : Vec d) :
    ∑ k', ∑ l', bumpSchwartz d k x k' * (M k' l' : ℂ) * bumpSchwartz d l x l' =
      ((pairingBump d x * pairingBump d x : ℝ) : ℂ) * (M k l : ℂ) := by
  simp [bumpSchwartz_apply, EuclideanSpace.single_apply, Complex.real_smul, mul_ite, ite_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq'] <;> ring

/-- The integral of the square of the bump function is strictly positive. -/
theorem integral_pairingBump_sq_pos (d : ℕ) :
    0 < ∫ x : Vec d, pairingBump d x * pairingBump d x := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    ((pairingBump d).continuous.mul (pairingBump d).continuous)
    ((pairingBump d).hasCompactSupport.mul_right) (fun x => ?_) ?_
  · exact mul_nonneg (pairingBump d).nonneg (pairingBump d).nonneg
  · rw [(pairingBump d).one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
    norm_num

/-- The pairing of a real matrix `M` with `φ • e_k` and `φ • e_l` equals `M k l` times the
integral of `φ ^ 2`. -/
theorem integral_bumpSchwartz_pairing (d : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (k l : ι) :
    ∫ x : Vec d, ∑ k', ∑ l', bumpSchwartz d k x k' * (M k' l' : ℂ) * bumpSchwartz d l x l' =
      ((∫ x : Vec d, pairingBump d x * pairingBump d x : ℝ) : ℂ) * (M k l : ℂ) := by
  simp_rw [bumpSchwartz_pairing_integrand]
  rw [integral_mul_const, integral_complex_ofReal]

/-- A real matrix is determined by its bilinear pairing with all pairs of vector valued
Schwartz functions. -/
theorem matrix_eq_of_forall_schwartz_pairing {d : ℕ} {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ}
    (h : ∀ F G : 𝓢(Vec d, EuclideanSpace ℂ ι),
      ∫ x : Vec d, ∑ k, ∑ l, F x k * (A k l : ℂ) * G x l =
        ∫ x : Vec d, ∑ k, ∑ l, F x k * (B k l : ℂ) * G x l) :
    A = B := by
  classical
  ext k l
  have hkl := h (bumpSchwartz d k) (bumpSchwartz d l)
  rw [integral_bumpSchwartz_pairing, integral_bumpSchwartz_pairing] at hkl
  have hpos := integral_pairingBump_sq_pos d
  have hne : ((∫ x : Vec d, pairingBump d x * pairingBump d x : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  exact Complex.ofReal_injective (mul_left_cancel₀ hne hkl)

end EinsteinFull
