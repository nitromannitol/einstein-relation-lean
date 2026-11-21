import EinsteinFull.StroockVaradhan.CloseToIdentity
import EinsteinFull.StroockVaradhan.LocalCoefficients
import Mathlib.Analysis.Matrix.Order

/-!
# Uniqueness for diffusion matrices close to a constant positive definite matrix

If `A₀` is symmetric positive definite with square root `R`, the change of variables
`y ↦ R⁻¹ y` turns coefficients `A` uniformly within `κ` of `A₀` into coefficients uniformly
within `κ τ²` of the identity, where `τ` is the sum of the absolute entries of `R⁻¹`. Hence there
is `κ > 0` such that the martingale problem for a uniformly continuous `A` within `κ` of `A₀` and
a bounded measurable drift has at most one solution for each initial law. In particular, for a
continuous `a`, symmetric positive definite at `y₀`, the coefficients `a ∘ π` clamped to a small
cube around `y₀` have this uniqueness property.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology MatrixOrder

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- A uniformly continuous function has an eventual modulus at the mollifier scales. -/
theorem eventually_modulus_of_uniformContinuous {f : Vec d → ℝ} (hf : UniformContinuous f)
    {ω : ℝ} (hω : 0 < ω) :
    ∀ᶠ n in atTop, ∀ y z : Vec d, ‖y - z‖ < mollScale n → |f y - f z| ≤ ω := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hf ω hω
  filter_upwards [tendsto_mollScale.eventually (gt_mem_nhds hδ)] with n hn y z hyz
  have := h (show dist y z < δ by rw [dist_eq_norm]; linarith)
  rw [Real.dist_eq] at this
  exact this.le

/-- The sum of the absolute entries of a matrix. -/
def entrySum (T : Mat d) : ℝ := ∑ i, ∑ j, |T i j|

theorem entrySum_nonneg (T : Mat d) : 0 ≤ entrySum T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem row_abs_sum_le (T : Mat d) (i : Fin d) : ∑ l, |T i l| ≤ entrySum T :=
  Finset.single_le_sum (f := fun i => ∑ l, |T i l|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem abs_conj_apply_le (T E : Mat d) {κ : ℝ} (hE : ∀ l m, |E l m| ≤ κ) (i j : Fin d) :
    |(T * E * T.transpose) i j| ≤ κ * entrySum T ^ 2 := by
  have hκ : 0 ≤ κ := (abs_nonneg _).trans (hE i i)
  have h0 : 0 ≤ ∑ m, |T j m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  calc |∑ m, (∑ l, T i l * E l m) * T j m|
      ≤ ∑ m, (∑ l, |T i l| * κ) * |T j m| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun l _ => ?_)) (abs_nonneg _)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hE l m) (abs_nonneg _)
    _ = κ * ((∑ l, |T i l|) * ∑ m, |T j m|) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ ≤ κ * entrySum T ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hκ
        rw [sq]
        exact mul_le_mul (row_abs_sum_le T i) (row_abs_sum_le T j) h0 (entrySum_nonneg T)

theorem abs_mulVec_apply_le (T : Mat d) {v : Vec d} {Λ : ℝ} (hv : ∀ l, |v l| ≤ Λ) (i : Fin d) :
    |T.mulVec v i| ≤ Λ * entrySum T := by
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (hv i)
  simp only [Matrix.mulVec, dotProduct]
  calc |∑ l, T i l * v l| ≤ ∑ l, |T i l| * Λ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hv l) (abs_nonneg _))
    _ = Λ * ∑ l, |T i l| := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ Λ * entrySum T := mul_le_mul_of_nonneg_left (row_abs_sum_le T i) hΛ

/-- Bounded measurable coefficients stay bounded and measurable under a linear change of
variables. -/
theorem bddCoef_linear {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ} (h : BddCoef A b M)
    (T S : Mat d) :
    BddCoef (fun z => T * A (S.mulVec z) * T.transpose) (fun z => T.mulVec (b (S.mulVec z)))
      (M * entrySum T ^ 2 + M * entrySum T) where
  Am i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun l _ => (Finset.measurable_sum _ fun m _ =>
      measurable_const.mul ((h.Am m l).comp (matCLM S).continuous.measurable)).mul
        measurable_const
  bm i := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun l _ =>
      measurable_const.mul ((h.bm l).comp (matCLM S).continuous.measurable)
  Ab y i j := by
    have hM : 0 ≤ M := (abs_nonneg _).trans (h.Ab y i i)
    have h1 := abs_conj_apply_le T (A (S.mulVec y)) (fun l m => h.Ab _ l m) i j
    have h2 : 0 ≤ M * entrySum T := mul_nonneg hM (entrySum_nonneg T)
    linarith
  bb y k := by
    have hM : 0 ≤ M := (abs_nonneg _).trans (h.Ab y k k)
    have h1 := abs_mulVec_apply_le T (fun l => h.bb (S.mulVec y) l) k
    have h2 : 0 ≤ M * entrySum T ^ 2 := mul_nonneg hM (sq_nonneg _)
    linarith

/-- Uniqueness for uniformly continuous diffusion matrices uniformly close to a constant
symmetric positive definite matrix. -/
theorem exists_uniqueness_of_close_to_constant (hd : 0 < d) {A₀ : Mat d}
    (hsym : A₀.transpose = A₀) (hpos : ∀ ξ : Vec d, ξ ≠ 0 → 0 < dot ξ (A₀.mulVec ξ)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}, BddCoef A b M →
      (∀ i j, UniformContinuous fun y => A y i j) → (∀ y i j, |A y i j - A₀ i j| ≤ κ) →
      ∀ {μ : Measure (Vec d)} {P Q : Measure (Path d)},
        SolvesMPLaw (External.Draft.svGenerator A b) μ P →
        SolvesMPLaw (External.Draft.svGenerator A b) μ Q → P = Q := by
  obtain ⟨κ₀, hκ₀, huniq⟩ := exists_uniqueness_of_close_to_identity hd
  have hD : A₀.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
    · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsym
    · simpa only [star_trivial, dot, dotProduct] using hpos x hx
  set R := CFC.sqrt A₀ with hRdef
  have hRs : R.transpose = R := by
    have hs0 : (0 : Mat d) ≤ CFC.sqrt A₀ := CFC.sqrt_nonneg A₀
    have h := (Matrix.nonneg_iff_posSemidef.mp hs0).isHermitian
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hRR : R * R = A₀ := by
    simpa only [sq] using CFC.sq_sqrt A₀ hD.posSemidef.nonneg
  have hdet : IsUnit R.det := by
    have h1 : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).mp hD.isUnit
    rw [← hRR, Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_left h1
  set T := R⁻¹ with hTdef
  have hST : R * T = 1 := Matrix.mul_nonsing_inv R hdet
  have hTS : T * R = 1 := Matrix.nonsing_inv_mul R hdet
  have hTt : T.transpose = T := by rw [hTdef, Matrix.transpose_nonsing_inv, hRs]
  have hTA : T * A₀ * T.transpose = 1 := by
    rw [hTt, ← hRR, ← Matrix.mul_assoc, hTS, Matrix.one_mul, hST]
  set τ := entrySum T with hτ
  have hτ0 : 0 ≤ τ := entrySum_nonneg T
  set κ := κ₀ / (2 * (τ ^ 2 + 1)) with hκdef
  have hκ : 0 < κ := by positivity
  have hκτ : κ * τ ^ 2 ≤ κ₀ / 2 := by
    rw [hκdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg τ]
  refine ⟨κ, hκ, fun {A b M} h hA hclose μ P Q hP hQ => ?_⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (h.Ab 0 ⟨0, hd⟩ ⟨0, hd⟩)
  have h' := bddCoef_linear h T R
  have hε : ∀ y i j, |(T * A (R.mulVec y) * T.transpose) i j - (1 : Mat d) i j| ≤ κ * τ ^ 2 := by
    intro y i j
    have he : (T * A (R.mulVec y) * T.transpose) i j - (1 : Mat d) i j =
        (T * (A (R.mulVec y) - A₀) * T.transpose) i j := by
      rw [← hTA, Matrix.mul_sub, Matrix.sub_mul]
      rfl
    rw [he]
    exact abs_conj_apply_le T _ (fun l m => hclose _ l m) i j
  have hb' : ∀ y i, |T.mulVec (b (R.mulVec y)) i| ≤ M * τ := fun y i =>
    abs_mulVec_apply_le T (fun l => h.bb _ l) i
  have hω : ∀ᶠ n in atTop, ∀ y z : Vec d, ‖y - z‖ < mollScale n → ∀ i j,
      |(T * A (R.mulVec y) * T.transpose) i j - (T * A (R.mulVec z) * T.transpose) i j| ≤
        κ₀ / 2 := by
    have hmod : ∀ l m, ∀ᶠ n in atTop, ∀ y z : Vec d, ‖y - z‖ < mollScale n →
        |A (R.mulVec y) l m - A (R.mulVec z) l m| ≤ κ := fun l m =>
      eventually_modulus_of_uniformContinuous
        (f := fun y => A (R.mulVec y) l m) ((hA l m).comp (matCLM R).uniformContinuous) hκ
    have hall := Filter.eventually_all.mpr fun l => Filter.eventually_all.mpr (hmod l)
    filter_upwards [hall] with n hn y z hyz i j
    have he : (T * A (R.mulVec y) * T.transpose) i j - (T * A (R.mulVec z) * T.transpose) i j =
        (T * (A (R.mulVec y) - A (R.mulVec z)) * T.transpose) i j := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      rfl
    rw [he]
    exact (abs_conj_apply_le T _ (fun l m => hn l m y z hyz) i j).trans hκτ
  have heq := huniq h' (by positivity) hε (mul_nonneg hM hτ0) hb' (by positivity) hω
    (by linarith) (solvesMPLaw_map_linPath h hST hTS hP) (solvesMPLaw_map_linPath h hST hTS hQ)
  have hid : linPath R ∘ linPath T = id := by
    funext γ
    ext t i
    simp only [Function.comp_apply, linPath_apply, Matrix.mulVec_mulVec, hST,
      Matrix.one_mulVec, id]
  have key : ∀ P' : Measure (Path d), (P'.map (linPath T)).map (linPath R) = P' := fun P' => by
    rw [Measure.map_map (measurable_linPath R) (measurable_linPath T), hid, Measure.map_id]
  rw [← key P, ← key Q, heq]

/-- Local uniqueness: for continuous `a`, symmetric positive definite at `y₀`, the coefficients
clamped to a small cube around `y₀` give at most one solution for each initial law. -/
theorem exists_uniqueness_clamped (hd : 0 < d) {a : Vec d → Mat d} (ha : Continuous a)
    {y₀ : Vec d} (hsym : (a y₀).transpose = a y₀)
    (hpos : ∀ ξ : Vec d, ξ ≠ 0 → 0 < dot ξ ((a y₀).mulVec ξ)) :
    ∃ r > 0, ∀ {b : Vec d → Vec d} {M : ℝ}, BddCoef (fun y => a (clampCube y₀ r y)) b M →
      ∀ {μ : Measure (Vec d)} {P Q : Measure (Path d)},
        SolvesMPLaw (External.Draft.svGenerator (fun y => a (clampCube y₀ r y)) b) μ P →
        SolvesMPLaw (External.Draft.svGenerator (fun y => a (clampCube y₀ r y)) b) μ Q →
          P = Q := by
  obtain ⟨κ, hκ, huniq⟩ := exists_uniqueness_of_close_to_constant hd hsym hpos
  obtain ⟨r, hr, hclose⟩ := exists_clamp_close ha y₀ hκ
  exact ⟨r, hr, fun h => huniq h (uniformContinuous_comp_clampCube ha y₀ hr.le) hclose⟩

end EinsteinFull.StroockVaradhan
