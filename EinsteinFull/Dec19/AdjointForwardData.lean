import EinsteinFull.Dec19.AdjointForwardBound
import EinsteinFull.Dec19.AdjointOffDiagonal
import EinsteinFull.Dec19.AdjointSummation

/-! Bound of the physical forward evolution of one fixed continuous elliptic
field on bounded data. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace EinsteinFull
open EinsteinRelation Blueprint

/-- The local sup estimate for the forward evolution of every `L²` datum. -/
theorem adj_forward_sup (d : ℕ) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ A : C(Vec d, Mat d), (∀ x, S5Elliptic (A x) Λ) →
    ∀ (i : Fin d) (ζ : ℂ)
      (P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalComplexSemigroup (fun x => A x) i ζ P →
      IsPhysicalComplexTransposeSemigroup (fun x => A x) i ζ P Pdag →
      AdjLocal P ζ C c := by
  obtain ⟨C, c, hC, hc, hreg⟩ := adj_forward_sup_regular d Λ hΛ
  refine ⟨C, c, hC, hc, ?_⟩
  intro A hA i ζ P Pdag hPf hP t x₀ R hR hRt hRζ f N hN hL2
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hp : S5Semigroup P (IsPhysicalComplexGeneratorPair (fun x => A x) i ζ) :=
    ⟨hPf.1, hPf.2.1, hPf.2.2.1, hPf.2.2.2⟩
  have hmeas : ∀ j k, Measurable fun x => A x j k := fun j k =>
    (A.continuous.matrix_elem j k).measurable
  obtain ⟨F, G, hgen, htend⟩ := hp.exists_gen_approx f
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
  have hδt : Tendsto δ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hδ0⟩
  have hF : Tendsto (fun n => F (δ n)) atTop (𝓝 f) := htend.comp hδt
  set M : ℝ := Real.exp (10 * Λ ^ 3 * ‖ζ‖ ^ 2 * (t : ℝ)) with hM
  set e : ℕ → ℝ := fun n => N + M * ‖F (δ n) - f‖ with he
  have he0 : ∀ n, 0 ≤ e n := fun n => by positivity
  set E : Set (Vec d) := {x | euclideanNorm (x - x₀) < R} with hE
  let rE := LpToLpRestrictCLM (Vec d) ℂ ℂ volume 2 E
  have hrE : ∀ w : Lp ℂ 2 (volume : Measure (Vec d)),
      (∫ x in E, ‖w x‖ ^ 2) = ‖rE w‖ ^ 2 := by
    intro w
    rw [adj_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [LpToLpRestrictCLM_coeFn ℂ E w] with x hx
    rw [hx]
  have hrEn : ∀ w : Lp ℂ 2 (volume : Measure (Vec d)), ‖rE w‖ ≤ ‖w‖ := fun w =>
    norm_Lp_toLp_restrict_le E w
  have hbound : ∀ n, ∀ᵐ x ∂volume, x ∈ {x | euclideanNorm (x - x₀) < c * R} →
      ‖(P t (F (δ n))) x‖ ≤ C * e n / √(R ^ d) := by
    intro n
    refine hreg A hA i ζ P hPf t x₀ R hR hRt hRζ (F (δ n)) (G (δ n))
      (hgen _ (hδ0 n)) (e n) (he0 n) ?_
    intro s hs
    rw [hrE]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have hsplit : F (δ n) = f + (F (δ n) - f) := by abel
    rw [hsplit, map_add, map_add]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖rE (P s f)‖ ≤ N := by
      have h := hL2 s hs
      rw [hrE] at h
      exact (sq_le_sq₀ (norm_nonneg _) hN).mp h
    have h2 : ‖rE (P s (F (δ n) - f))‖ ≤ M * ‖F (δ n) - f‖ := by
      refine (hrEn _).trans ((adj_p_norm hA hmeas i ζ hP s _).trans ?_)
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hs2 : (s : ℝ) ≤ 2 * (t : ℝ) := by
        have := (abs_le.mp hs).2
        linarith
      have h0 : 0 ≤ 5 * Λ ^ 3 * ‖ζ‖ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hs2 h0]
    exact add_le_add h1 h2
  have hlim : Tendsto (fun n => C * e n / √(R ^ d)) atTop (𝓝 (C * N / √(R ^ d))) := by
    have h1 : Tendsto (fun n => ‖F (δ n) - f‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hF
    have h2 : Tendsto e atTop (𝓝 (N + M * 0)) := tendsto_const_nhds.add (h1.const_mul M)
    rw [mul_zero, add_zero] at h2
    exact (h2.const_mul C).div_const _
  exact adj_ae_bound_of_tendsto (((P t).continuous.tendsto f).comp hF) hlim hbound

/-- Data of size `M` supported on the annulus of index `j` at scale `√t` give,
near the centre, a value of size `M` with a Gaussian factor in `j`. -/
theorem forward_annulus_bound (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ A : C(Vec d, Mat d), (∀ x, S5Elliptic (A x) Λ) →
    ∀ (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 4 →
    ∀ P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d)),
      IsPhysicalComplexSemigroup (fun x => A x) i ζ P →
      IsPhysicalComplexTransposeSemigroup (fun x => A x) i ζ P Pdag →
      AdjAnnulus P ζ C c := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hsup⟩ := adj_forward_sup d Λ hΛ
  obtain ⟨C, c, hC, hc, h⟩ := adj_annulus_of_local d Λ C₀ c₀ hΛ hC₀ hc₀
  refine ⟨C, c, hC, hc, ?_⟩
  intro A hA i ζ hζ P Pdag hPf hP
  refine h ζ hζ P (hsup A hA i ζ P Pdag hPf hP) fun x s q R ρ hq f hf => ?_
  exact adj_offdiag_forward hA (fun j k => (A.continuous.matrix_elem j k).measurable) i ζ hP
    x s q R ρ hq f hf

/-- The forward evolution is bounded on bounded data, with no power of the
time. -/
theorem forward_bounded_data (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ A : C(Vec d, Mat d), (∀ x, S5Elliptic (A x) Λ) →
    ∀ (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 4 →
    ∀ P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d)),
      IsPhysicalComplexSemigroup (fun x => A x) i ζ P →
      IsPhysicalComplexTransposeSemigroup (fun x => A x) i ζ P Pdag →
    ∀ (t : ℝ≥0) (M : ℝ), 0 ≤ M →
    ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
      (∀ᵐ y ∂volume, ‖f y‖ ≤ M) →
      ∀ᵐ y ∂volume, ‖(P t f) y‖ ≤ C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * M := by
  obtain ⟨C, c, hC, hc, hann⟩ := forward_annulus_bound d hd Λ hΛ
  obtain ⟨C', hC', h⟩ := adj_bounded_of_annulus d hd C c hC hc
  refine ⟨C', hC', ?_⟩
  intro A hA i ζ hζ P Pdag hPf hP
  refine h ζ P (fun f => ?_) (hann A hA i ζ hζ P Pdag hPf hP)
  rw [hPf.1]
  rfl

end EinsteinFull

#print axioms EinsteinFull.forward_annulus_bound
#print axioms EinsteinFull.forward_bounded_data
