import EinsteinFull.StroockVaradhan.Localization

/-!
# Local well-posedness for continuous elliptic coefficients

For a continuous diffusion matrix `a` with symmetric positive definite values, every point has a
cube on which `a` is uniformly close to its value at the centre; clamping to the cube gives a
uniformly continuous matrix near a constant positive definite one, for which the martingale
problem with any bounded measurable drift is well posed, with Krylov bounds and stopped moment
bounds. Countably many of the half-size balls cover the space (Lindelöf). Hence the martingale
problem for `a` and any bounded measurable drift has at most one solution for each initial law.
-/

open MeasureTheory Filter Set Topology Metric ProbabilityTheory
open scoped NNReal ENNReal MatrixOrder

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The local well-posedness facts used along the localization, for a diffusion matrix `A` and
every drift bounded by `Λ`. -/
def LocalWellPosed (A : Vec d → Mat d) (Λ lam : ℝ) (p : ℝ≥0∞) (C : ℝ) (Cm : ℝ≥0 → ℝ) : Prop :=
  ∀ {b : Vec d → Vec d}, Measurable b → (∀ y i, |b y i| ≤ Λ) →
    (∀ {μ : Measure (Vec d)} {P Q : Measure (Path d)},
      SolvesMPLaw (External.Draft.svGenerator A b) μ P →
      SolvesMPLaw (External.Draft.svGenerator A b) μ Q → P = Q) ∧
    (∀ {μ : Measure (Vec d)} {P : Measure (Path d)},
      SolvesMPLaw (External.Draft.svGenerator A b) μ P →
      ∀ {F : Vec d → ℝ}, Measurable F → (∃ B, ∀ y, |F y| ≤ B) → HasCompactSupport F →
        |occ P lam F| ≤ C * (eLpNorm F p volume).toReal) ∧
    ∀ x : Vec d, ∃ P : Measure (Path d),
      SolvesMPLaw (External.Draft.svGenerator A b) (Measure.dirac x) P ∧
      ∀ T a c : ℝ≥0, ∫⁻ η, edist (η (min a T)) (η (min c T)) ^ (4 : ℝ) ∂P ≤
        ENNReal.ofReal (Cm T * dist a c ^ 2)

/-- Countably many balls whose halves cover the space, on each of which the clamped diffusion
matrix gives well-posed problems. -/
theorem exists_local_balls (hd : 0 < d) {a : Vec d → Mat d} (ha : Continuous a)
    (hsym : ∀ y, (a y).transpose = a y)
    (hpos : ∀ y (ξ : Vec d), ξ ≠ 0 → 0 < dot ξ ((a y).mulVec ξ)) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ (c : ℕ → Vec d) (r : ℕ → ℝ), (∀ j, 0 < r j) ∧ (∀ y, ∃ j, y ∈ ball (c j) (r j / 2)) ∧
      ∀ j, ∃ lam : ℝ, 0 < lam ∧ ∃ p : ℝ≥0∞, 1 < p ∧ p ≠ ∞ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∃ Cm : ℝ≥0 → ℝ, (∀ T, 0 ≤ Cm T) ∧
          LocalWellPosed (fun y => a (clampCube (c j) (r j) y)) Λ lam p C Cm := by
  have hpsd : ∀ y, 0 ≤ a y := fun y => nonneg_of_quadratic (hsym y) fun ξ => by
    by_cases hξ : ξ = 0
    · subst hξ
      simp [dot]
    · exact (hpos y ξ hξ).le
  have hloc : ∀ y : Vec d, ∃ r > 0, ∃ lam : ℝ, 0 < lam ∧ ∃ p : ℝ≥0∞, 1 < p ∧ p ≠ ∞ ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ Cm : ℝ≥0 → ℝ, (∀ T, 0 ≤ Cm T) ∧
        LocalWellPosed (fun z => a (clampCube y r z)) Λ lam p C Cm := by
    intro y
    obtain ⟨κ, hκ, hwp⟩ := exists_wellPosed_near_constant hd (hsym y) (hpos y)
    obtain ⟨r, hr, hclose⟩ := exists_clamp_close ha y hκ
    obtain ⟨lam, hlam, p, hp1, hptop, C, hC, Cm, hCm, hall⟩ := hwp hΛ
    refine ⟨r, hr, lam, hlam, p, hp1, hptop, C, hC, Cm, hCm, fun {b} hb hbb => ?_⟩
    exact hall (ha.comp (continuous_clampCube y r)) (fun z => hpsd _)
      (uniformContinuous_comp_clampCube ha y hr.le) hclose hb hbb
  choose R hR lam hlam p hp1 hptop C hC Cm hCm hwp using hloc
  have hopen : ∀ y : Vec d, IsOpen (ball y (R y / 2)) := fun y => isOpen_ball
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y : Vec d => ball y (R y / 2)) hopen
  have hcov : ∀ z : Vec d, ∃ y ∈ T, z ∈ ball y (R y / 2) := by
    intro z
    have hz : z ∈ ⋃ y, ball y (R y / 2) := mem_iUnion.mpr ⟨z, mem_ball_self (by
      have := hR z; positivity)⟩
    rw [← hTU] at hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hz
    exact ⟨y, hy, hzy⟩
  have hTne : T.Nonempty := by
    obtain ⟨y, hy, -⟩ := hcov 0
    exact ⟨y, hy⟩
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  refine ⟨f, fun j => R (f j), fun j => hR (f j), fun z => ?_, fun j => ⟨lam (f j), hlam _,
    p (f j), hp1 _, hptop _, C (f j), hC _, Cm (f j), hCm _, hwp (f j)⟩⟩
  obtain ⟨y, hy, hzy⟩ := hcov z
  rw [hf] at hy
  obtain ⟨j, rfl⟩ := hy
  exact ⟨j, hzy⟩

/-- For continuous elliptic coefficients and a bounded measurable drift there is a local cover
of the martingale problem. -/
theorem nonempty_localCover (hd : 0 < d) {a : Vec d → Mat d} (ha : Continuous a)
    (hsym : ∀ y, (a y).transpose = a y)
    (hpos : ∀ y (ξ : Vec d), ξ ≠ 0 → 0 < dot ξ ((a y).mulVec ξ)) {Ma : ℝ}
    (haM : ∀ y i j, |a y i j| ≤ Ma) {b : Vec d → Vec d} (hb : Measurable b) {Λ : ℝ}
    (hbb : ∀ y i, |b y i| ≤ Λ) (hΛ : 0 ≤ Λ) : Nonempty (LocalCover a b (max Ma Λ)) := by
  obtain ⟨c, r, hr, hcov, hdata⟩ := exists_local_balls hd ha hsym hpos hΛ
  choose lam hlam p hp1 hptop C hC Cm hCm hwp using hdata
  have hdat := fun j => hwp j hb hbb
  have hbdd : ∀ j, BddCoef (fun y => a (clampCube (c j) (r j) y)) b (max Ma Λ) := fun j =>
    ⟨fun i k => ((continuous_apply k).comp ((continuous_apply i).comp
        (ha.comp (continuous_clampCube (c j) (r j))))).measurable,
      fun i => (measurable_pi_apply i).comp hb,
      fun y i k => (haM _ i k).trans (le_max_left _ _),
      fun y i => (hbb y i).trans (le_max_right _ _)⟩
  have hexj := fun j => (hdat j).2.2
  choose Q hQ hQm using hexj
  let Qp : ℕ → Vec d → ProbabilityMeasure (Path d) := fun j x => ⟨Q j x, (hQ j x).1⟩
  have hcont : ∀ j, Continuous (Qp j) := fun j =>
    continuous_of_unique_solutions (ha.comp (continuous_clampCube (c j) (r j))) hb hbb
      (hlam j) (hp1 j).le (hptop j) (hC j) (hdat j).2.1 (hdat j).1 (hCm j) (Qp j)
      (fun x => hQ j x) (fun x => hQm j x)
  exact ⟨{
    c := c
    r := r
    r_pos := hr
    cover := hcov
    A' := fun j y => a (clampCube (c j) (r j) y)
    bdd := hbdd
    agree := fun j y hy => by
      have hy' : y ∈ closedBall (c j) (r j) := closure_ball_subset_closedBall hy
      simp only [clampCube_of_mem hy']
    κ := fun j => pathKernel (hcont j)
    markov := fun j => isMarkovKernel_pathKernel (hcont j)
    solves := fun j y => hQ j y
    uniq := fun j => (hdat j).1 }⟩

/-- Uniqueness for continuous elliptic coefficients and bounded measurable drifts. -/
theorem eq_of_solvesMPLaw_elliptic (hd : 0 < d) {a : Vec d → Mat d} (ha : Continuous a)
    (hsym : ∀ y, (a y).transpose = a y)
    (hpos : ∀ y (ξ : Vec d), ξ ≠ 0 → 0 < dot ξ ((a y).mulVec ξ)) {Ma : ℝ}
    (haM : ∀ y i j, |a y i j| ≤ Ma) {b : Vec d → Vec d} (hb : Measurable b) {Λ : ℝ}
    (hbb : ∀ y i, |b y i| ≤ Λ) {μ : Measure (Vec d)} {P P' : Measure (Path d)}
    (hP : SolvesMPLaw (External.Draft.svGenerator a b) μ P)
    (hP' : SolvesMPLaw (External.Draft.svGenerator a b) μ P') : P = P' := by
  have hΛ : 0 ≤ max Λ 0 := le_max_right _ _
  have hbb' : ∀ y i, |b y i| ≤ max Λ 0 := fun y i => (hbb y i).trans (le_max_left _ _)
  obtain ⟨C⟩ := nonempty_localCover hd ha hsym hpos haM hb hbb' hΛ
  have hglob : BddCoef a b (max Ma (max Λ 0)) :=
    ⟨fun i k => ((continuous_apply k).comp ((continuous_apply i).comp ha)).measurable,
      fun i => (measurable_pi_apply i).comp hb,
      fun y i k => (haM y i k).trans (le_max_left _ _),
      fun y i => (hbb' y i).trans (le_max_right _ _)⟩
  exact C.eq_of_solvesMPLaw hglob hP hP'

end EinsteinFull.StroockVaradhan
