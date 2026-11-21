import EinsteinFull.StroockVaradhan.BoundedTests
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Averages of translates against a finite measure

For a finite measure `ρ` on `Vec d` and a smooth function `G` all of whose derivatives are
bounded, `x ↦ ∫ G(x + w) dρ(w)` is smooth, and its derivative is the average of the translates of
the derivative of `G`. The coordinate derivatives of an average are the averages of the
coordinate derivatives.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- A smooth function all of whose iterated derivatives are bounded. -/
def AllDerivBounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : Vec d → F) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) G ∧ ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ C

/-- The average of the translates `G (x + w)` against `ρ`. -/
noncomputable def tavg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : Measure (Vec d)) (G : Vec d → F) (x : Vec d) : F :=
  ∫ w, G (x + w) ∂ρ

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem AllDerivBounded.fderiv {G : Vec d → F} (h : AllDerivBounded G) :
    AllDerivBounded (fderiv ℝ G) := by
  refine ⟨h.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp), fun k => ?_⟩
  obtain ⟨C, hC⟩ := h.2 (k + 1)
  exact ⟨C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hC x⟩

omit [CompleteSpace F] in
theorem AllDerivBounded.norm_le {G : Vec d → F} (h : AllDerivBounded G) :
    ∃ C, ∀ x, ‖G x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.2 0
  exact ⟨C, fun x => by simpa using hC x⟩

theorem allDerivBounded_of_hasCompactSupport {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) : AllDerivBounded g := by
  refine ⟨hg, fun k => ?_⟩
  exact (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (hgc.iteratedFDeriv k)

variable {ρ : Measure (Vec d)} [IsFiniteMeasure ρ]

omit [NormedSpace ℝ F] [CompleteSpace F] in
theorem integrable_translate {G : Vec d → F} (hG : Continuous G) {C : ℝ} (hC : ∀ x, ‖G x‖ ≤ C)
    (x : Vec d) : Integrable (fun w => G (x + w)) ρ :=
  Integrable.of_bound (hG.comp' (by fun_prop : Continuous fun w : Vec d => x + w)).aestronglyMeasurable C
    (Eventually.of_forall fun w => hC _)

omit [CompleteSpace F] in
theorem norm_tavg_le {G : Vec d → F} {C : ℝ} (hC : ∀ x, ‖G x‖ ≤ C) (x : Vec d) :
    ‖tavg ρ G x‖ ≤ ρ.real univ * C := by
  unfold tavg
  refine (norm_integral_le_of_norm_le_const (C := C) (Eventually.of_forall fun w => hC _)).trans ?_
  rw [mul_comm]

omit [CompleteSpace F] in
theorem hasFDerivAt_tavg {G : Vec d → F} (h : AllDerivBounded G) (x : Vec d) :
    HasFDerivAt (tavg ρ G) (tavg ρ (fderiv ℝ G) x) x := by
  obtain ⟨C0, hC0⟩ := h.norm_le
  obtain ⟨C1, hC1⟩ := h.fderiv.norm_le
  have hd : Differentiable ℝ G := h.1.differentiable (by simp)
  have hfc : Continuous (fderiv ℝ G) := h.1.continuous_fderiv (by simp)
  have hadd (y : Vec d) : Continuous fun w : Vec d => y + w := by fun_prop
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (bound := fun _ => C1)
    (F := fun y w => G (y + w)) (F' := fun y w => fderiv ℝ G (y + w))
    Filter.univ_mem (Eventually.of_forall fun y => (h.1.continuous.comp' (hadd y)).aestronglyMeasurable)
    (integrable_translate (ρ := ρ) h.1.continuous hC0 x)
    (hfc.comp' (hadd x)).aestronglyMeasurable
    (Eventually.of_forall fun w y _ => hC1 _) (integrable_const C1)
    (Eventually.of_forall fun w y _ => ?_)
  have h1 : HasFDerivAt (fun y : Vec d => y + w) (ContinuousLinearMap.id ℝ (Vec d)) y :=
    (hasFDerivAt_id y).add_const w
  have h2 := (hd (y + w)).hasFDerivAt.comp y h1
  simp only [ContinuousLinearMap.comp_id] at h2
  exact h2

omit [CompleteSpace F] in
theorem fderiv_tavg {G : Vec d → F} (h : AllDerivBounded G) :
    fderiv ℝ (tavg ρ G) = tavg ρ (fderiv ℝ G) :=
  funext fun x => (hasFDerivAt_tavg h x).fderiv

omit [CompleteSpace F] in
theorem continuous_tavg {G : Vec d → F} (hG : Continuous G) {C : ℝ} (hC : ∀ x, ‖G x‖ ≤ C) :
    Continuous (tavg ρ G) := by
  unfold tavg
  exact continuous_of_dominated (bound := fun _ => C)
    (fun x => (hG.comp' (by fun_prop : Continuous fun w : Vec d => x + w)).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun w => hC _) (integrable_const C)
    (Eventually.of_forall fun w => hG.comp' (by fun_prop : Continuous fun x : Vec d => x + w))

theorem contDiff_nat_tavg (n : ℕ) : ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (G : Vec d → F), AllDerivBounded G → ContDiff ℝ n (tavg ρ G) := by
  induction n with
  | zero =>
    intro F _ _ _ G h
    obtain ⟨C, hC⟩ := h.norm_le
    exact contDiff_zero.mpr (continuous_tavg h.1.continuous hC)
  | succ n ih =>
    intro F _ _ _ G h
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_tavg h x).differentiableAt, fun hω => ?_, ?_⟩
    · exact absurd hω (by simp)
    · rw [fderiv_tavg h]
      exact ih (fderiv ℝ G) h.fderiv

theorem contDiff_tavg {G : Vec d → F} (h : AllDerivBounded G) :
    ContDiff ℝ (⊤ : ℕ∞) (tavg ρ G) :=
  contDiff_infty.mpr fun n => contDiff_nat_tavg n G h

end

section Real

variable {ρ : Measure (Vec d)} [IsFiniteMeasure ρ]

theorem D1_tavg {g : Vec d → ℝ} (h : AllDerivBounded g) (j : Fin d) (x : Vec d) :
    D1 (tavg ρ g) j x = tavg ρ (D1 g j) x := by
  obtain ⟨C1, hC1⟩ := h.fderiv.norm_le
  show fderiv ℝ (tavg ρ g) x (unitVector j) = _
  rw [fderiv_tavg h]
  unfold tavg
  rw [ContinuousLinearMap.integral_apply
    (integrable_translate (ρ := ρ) (h.1.continuous_fderiv (by simp)) hC1 x)]
  rfl

theorem D2_eq_fderiv_fderiv {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin d) (x : Vec d) :
    D2 f i j x = fderiv ℝ (fderiv ℝ f) x (unitVector i) (unitVector j) := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  unfold D2
  rw [fderiv_clm_apply hdiff (differentiableAt_const _)]
  simp

theorem D2_tavg {g : Vec d → ℝ} (h : AllDerivBounded g) (i j : Fin d) (x : Vec d) :
    D2 (tavg ρ g) i j x = tavg ρ (D2 g i j) x := by
  obtain ⟨C2, hC2⟩ := h.fderiv.fderiv.norm_le
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ g)) := h.fderiv.1.continuous_fderiv (by simp)
  rw [D2_eq_fderiv_fderiv (contDiff_two_of_top (contDiff_tavg h)), fderiv_tavg h,
    fderiv_tavg h.fderiv]
  unfold tavg
  rw [ContinuousLinearMap.integral_apply (integrable_translate (ρ := ρ) hc2 hC2 x)]
  have hC2' : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y (unitVector i)‖ ≤ C2 * ‖unitVector i‖ :=
    fun y => ((fderiv ℝ (fderiv ℝ g) y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC2 y) (norm_nonneg _))
  rw [ContinuousLinearMap.integral_apply (integrable_translate (ρ := ρ) (hc2.clm_apply continuous_const)
    hC2' x)]
  congr 1
  funext w
  rw [D2_eq_fderiv_fderiv (contDiff_two_of_top h.1)]

end Real

end EinsteinFull.StroockVaradhan
