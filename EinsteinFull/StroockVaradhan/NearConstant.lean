import EinsteinFull.StroockVaradhan.LocalExistence

/-!
# Well-posedness for bounded measurable drifts near a constant diffusion matrix

For a symmetric positive definite `A₀` with square root `R` and `S = R⁻¹`, the change of
variables `y ↦ S y` turns a diffusion matrix uniformly close to `A₀` into one uniformly close to
the identity. There is therefore `κ > 0` such that, for a continuous uniformly continuous
diffusion matrix with positive semidefinite values uniformly within `κ` of `A₀` and a bounded
measurable drift, the martingale problem has at most one solution for each initial law, every
solution obeys a Krylov bound, and from every point there is a solution with stopped
fourth-moment bounds. The constants depend only on `A₀`, the dimension and the bound of the
drift.
-/

open MeasureTheory Filter Set Topology Metric
open scoped NNReal ENNReal MatrixOrder Uniformity

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- A symmetric positive definite matrix is `R Rᵀ` for an invertible `R` whose symmetric inverse
conjugates it to the identity. -/
theorem exists_sqrt_inverse {A₀ : Mat d} (hsym : A₀.transpose = A₀)
    (hpos : ∀ ξ : Vec d, ξ ≠ 0 → 0 < dot ξ (A₀.mulVec ξ)) :
    ∃ R S : Mat d, R * S = 1 ∧ S * R = 1 ∧ S.transpose = S ∧ R.transpose = R ∧
      S * A₀ * S.transpose = 1 ∧ R * R.transpose = A₀ := by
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
  set S := R⁻¹ with hSdef
  have hRS : R * S = 1 := Matrix.mul_nonsing_inv R hdet
  have hSR : S * R = 1 := Matrix.nonsing_inv_mul R hdet
  have hSt : S.transpose = S := by rw [hSdef, Matrix.transpose_nonsing_inv, hRs]
  have hSA : S * A₀ * S.transpose = 1 := by
    rw [hSt, ← hRR, ← Matrix.mul_assoc, hSR, Matrix.one_mul, hRS]
  exact ⟨R, S, hRS, hSR, hSt, hRs, hSA, by rw [hRs, hRR]⟩

/-- Conjugation by a fixed matrix preserves entrywise uniform continuity. -/
theorem uniformContinuous_conj_apply {A : Vec d → Mat d}
    (hAu : ∀ i j, UniformContinuous fun y => A y i j) (S : Mat d) (i j : Fin d) :
    UniformContinuous fun y => (S * A y * S.transpose) i j := by
  have key : ∀ g : Vec d → ℝ, UniformContinuous g ↔
      ∀ ε > 0, ∀ᶠ q : Vec d × Vec d in 𝓤 (Vec d), dist (g q.1) (g q.2) < ε :=
    fun g => Metric.uniformity_basis_dist.tendsto_right_iff
  rw [key]
  intro ε hε
  set τ := entrySum S
  have hε' : 0 < ε / (τ ^ 2 + 1) := by positivity
  have hall : ∀ᶠ q : Vec d × Vec d in 𝓤 (Vec d), ∀ l m,
      dist (A q.1 l m) (A q.2 l m) < ε / (τ ^ 2 + 1) :=
    Filter.eventually_all.mpr fun l => Filter.eventually_all.mpr fun m =>
      (key _).mp (hAu l m) _ hε'
  filter_upwards [hall] with q hq
  rw [Real.dist_eq]
  have he : (S * A q.1 * S.transpose) i j - (S * A q.2 * S.transpose) i j =
      (S * (A q.1 - A q.2) * S.transpose) i j := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    rfl
  rw [he]
  have hb := abs_conj_apply_le S (A q.1 - A q.2) (κ := ε / (τ ^ 2 + 1))
    (fun l m => by rw [Matrix.sub_apply, ← Real.dist_eq]; exact (hq l m).le) i j
  refine lt_of_le_of_lt hb ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg τ]

theorem dist_mulVec_le (R : Mat d) (v w : Vec d) :
    dist (R.mulVec v) (R.mulVec w) ≤ entrySum R * dist v w := by
  rw [dist_eq_norm, dist_eq_norm, ← Matrix.mulVec_sub]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (entrySum_nonneg R) (norm_nonneg _))).mpr
    fun i => ?_
  rw [Real.norm_eq_abs, mul_comm]
  exact abs_mulVec_apply_le R (fun l => by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (v - w) l) i

/-- Stopped fourth moments under a linear map of paths. -/
theorem lintegral_edist_map_linPath_le (R : Mat d) (Q : Measure (Path d)) (a c : ℝ≥0) :
    ∫⁻ η, edist (η a) (η c) ^ (4 : ℝ) ∂(Q.map (linPath R)) ≤
      ENNReal.ofReal (entrySum R ^ 4) * ∫⁻ η, edist (η a) (η c) ^ (4 : ℝ) ∂Q := by
  have hm : Measurable fun η : Path d => edist (η a) (η c) ^ (4 : ℝ) :=
    ((continuous_eval_const a).edist (continuous_eval_const c)).measurable.pow_const _
  rw [lintegral_map hm (measurable_linPath R), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun η => ?_
  simp only [linPath_apply]
  have h4 : ∀ x : ℝ, 0 ≤ x → x ^ (4 : ℝ) = x ^ 4 := fun x _ => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    h4 _ dist_nonneg, h4 _ dist_nonneg, ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg (dist_mulVec_le R _ _) 4)

/-- The discounted occupation is invariant under a linear map of paths composed with the inverse
map on functions. -/
theorem occ_map_linPath {R S : Mat d} (hRS : R * S = 1) (P : Measure (Path d)) (lam : ℝ)
    {F : Vec d → ℝ} (hF : Measurable F) :
    occ (P.map (linPath S)) lam (fun y => F (R.mulVec y)) = occ P lam F := by
  unfold occ
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  congr 1
  rw [integral_map (measurable_linPath S).aemeasurable]
  · simp only [linPath_apply, Matrix.mulVec_mulVec, hRS, Matrix.one_mulVec]
  · exact (hF.comp ((matCLM R).continuous.measurable.comp
      (continuous_eval_const _).measurable)).aestronglyMeasurable

/-- `Lᵖ` norms under an invertible linear change of variables. -/
theorem eLpNorm_comp_mulVec {R : Mat d} (hR : R.det ≠ 0) {F : Vec d → ℝ} (hF : Measurable F)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    eLpNorm (fun y => F (R.mulVec y)) p volume =
      ENNReal.ofReal |R.det⁻¹| ^ (1 / p).toReal * eLpNorm F p volume := by
  have hdet : LinearMap.det (Matrix.toLin' R) ≠ 0 := by rwa [LinearMap.det_toLin']
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet
  rw [LinearMap.det_toLin'] at hmap
  have h1 : eLpNorm F p (Measure.map (Matrix.toLin' R) volume) =
      eLpNorm (F ∘ Matrix.toLin' R) p volume :=
    eLpNorm_map_measure hF.aestronglyMeasurable
      (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' R)).measurable.aemeasurable
  rw [hmap, eLpNorm_smul_measure_of_ne_top hp _ _ hF.aestronglyMeasurable, smul_eq_mul] at h1
  rw [h1]
  rfl

theorem abs_entry_le_entrySum (M : Mat d) (i j : Fin d) : |M i j| ≤ entrySum M :=
  (Finset.single_le_sum (f := fun l => |M i l|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (row_abs_sum_le M i)

/-- Well-posedness near a constant positive definite matrix for bounded measurable drifts, with
Krylov bounds for all solutions and stopped fourth-moment bounds. -/
theorem exists_wellPosed_near_constant (hd : 0 < d) {A₀ : Mat d} (hsym : A₀.transpose = A₀)
    (hpos : ∀ ξ : Vec d, ξ ≠ 0 → 0 < dot ξ (A₀.mulVec ξ)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {Λ : ℝ}, 0 ≤ Λ → ∃ lam : ℝ, 0 < lam ∧ ∃ p : ℝ≥0∞, 1 < p ∧ p ≠ ∞ ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ Cm : ℝ≥0 → ℝ, (∀ T, 0 ≤ Cm T) ∧
      ∀ {A : Vec d → Mat d} {b : Vec d → Vec d}, Continuous A → (∀ y, 0 ≤ A y) →
        (∀ i j, UniformContinuous fun y => A y i j) → (∀ y i j, |A y i j - A₀ i j| ≤ κ) →
        Measurable b → (∀ y i, |b y i| ≤ Λ) →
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
            ENNReal.ofReal (Cm T * dist a c ^ 2) := by
  obtain ⟨κu, hκu, huniq⟩ := exists_uniqueness_of_close_to_constant hd hsym hpos
  obtain ⟨κe, hκe, hex⟩ := exists_solvesMPLaw_near_identity hd
  obtain ⟨R, S, hRS, hSR, hSt, hRt, hSA, hRR⟩ := exists_sqrt_inverse hsym hpos
  set τ := entrySum S with hτ
  have hτ0 : 0 ≤ τ := entrySum_nonneg S
  set κ := min κu (κe / (τ ^ 2 + 1)) with hκdef
  have hκ : 0 < κ := lt_min hκu (by positivity)
  have hκτ : κ * τ ^ 2 ≤ κe := by
    have h1 : κ ≤ κe / (τ ^ 2 + 1) := min_le_right _ _
    have h2 : κ * (τ ^ 2 + 1) ≤ κe := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [sq_nonneg τ]
  refine ⟨κ, hκ, fun {Λ} hΛ => ?_⟩
  obtain ⟨lam, hlam, p, hp1, hptop, C', hC', hall⟩ := hex (Λ := Λ * τ) (by positivity)
  have hdetR : R.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hRS
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  set cR : ℝ := (ENNReal.ofReal |R.det⁻¹| ^ (1 / p).toReal).toReal with hcR
  have hcR0 : 0 ≤ cR := ENNReal.toReal_nonneg
  have hm0 := fun T => stoppedMomentConst_nonneg d (Real.sqrt (1 + κe)) (Λ * τ) T
  refine ⟨lam, hlam, p, hp1, hptop, C' * cR, mul_nonneg hC' hcR0,
    fun T => entrySum R ^ 4 * stoppedMomentConst d (Real.sqrt (1 + κe)) (Λ * τ) T,
    fun T => mul_nonneg (by positivity) (hm0 T),
    fun {A b} hA h0 hAu hAκ hb hbb => ?_⟩
  have hAb : ∀ y i j, |A y i j| ≤ entrySum A₀ + κ := fun y i j => by
    calc |A y i j| = |(A y i j - A₀ i j) + A₀ i j| := by ring_nf
      _ ≤ |A y i j - A₀ i j| + |A₀ i j| := abs_add_le _ _
      _ ≤ κ + entrySum A₀ := add_le_add (hAκ y i j) (abs_entry_le_entrySum A₀ i j)
      _ = entrySum A₀ + κ := by ring
  have hbdd : BddCoef A b (max (entrySum A₀ + κ) Λ) :=
    ⟨fun i j => ((continuous_apply j).comp ((continuous_apply i).comp hA)).measurable,
      fun i => (measurable_pi_apply i).comp hb,
      fun y i j => (hAb y i j).trans (le_max_left _ _),
      fun y i => (hbb y i).trans (le_max_right _ _)⟩
  -- the transported coefficients
  have hA'c : Continuous fun z => S * A (R.mulVec z) * S.transpose :=
    (continuous_const.matrix_mul (hA.comp (matCLM R).continuous)).matrix_mul continuous_const
  have hA'0 : ∀ z, 0 ≤ S * A (R.mulVec z) * S.transpose := fun z => by
    have := star_right_conjugate_nonneg (h0 (R.mulVec z)) S
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hA'u : ∀ i j, UniformContinuous fun z => (S * A (R.mulVec z) * S.transpose) i j :=
    uniformContinuous_conj_apply (A := fun z => A (R.mulVec z))
      (fun l m => (hAu l m).comp (matCLM R).uniformContinuous) S
  have hA'I : ∀ z i j, |(S * A (R.mulVec z) * S.transpose) i j - (1 : Mat d) i j| ≤ κe := by
    intro z i j
    have he : (S * A (R.mulVec z) * S.transpose) i j - (1 : Mat d) i j =
        (S * (A (R.mulVec z) - A₀) * S.transpose) i j := by
      rw [← hSA, Matrix.mul_sub, Matrix.sub_mul]
      rfl
    rw [he]
    exact (abs_conj_apply_le S _ (fun l m => by
      rw [Matrix.sub_apply]; exact (hAκ _ l m)) i j).trans hκτ
  have hb'm : Measurable fun z => S.mulVec (b (R.mulVec z)) :=
    (matCLM S).continuous.measurable.comp (hb.comp (matCLM R).continuous.measurable)
  have hb'b : ∀ z i, |S.mulVec (b (R.mulVec z)) i| ≤ Λ * τ := fun z i =>
    abs_mulVec_apply_le S (fun l => hbb _ l) i
  obtain ⟨hkry', hex'⟩ := hall hA'c hA'0 hA'u hA'I hb'm hb'b
  refine ⟨fun hP hQ => huniq hbdd hAu (fun y i j => (hAκ y i j).trans (min_le_left _ _)) hP hQ,
    fun {μ P} hP {F} hF hFb hFc => ?_, fun x => ?_⟩
  · -- the Krylov bound
    obtain ⟨B, hB⟩ := hFb
    have hP' := solvesMPLaw_map_linPath hbdd (T := S) (S := R) hRS hSR hP
    have hFR : Measurable fun y => F (R.mulVec y) := hF.comp (matCLM R).continuous.measurable
    have hFRc : HasCompactSupport fun y => F (R.mulVec y) := by
      refine HasCompactSupport.intro (hFc.isCompact.image (matCLM S).continuous) fun y hy => ?_
      by_contra hne
      refine hy ⟨R.mulVec y, subset_tsupport F hne, ?_⟩
      rw [matCLM_apply, Matrix.mulVec_mulVec, hSR, Matrix.one_mulVec]
    have h1 := hkry' hP' hFR ⟨B, fun y => hB _⟩ hFRc
    rw [occ_map_linPath hRS P lam hF, eLpNorm_comp_mulVec hdetR hF hptop,
      ENNReal.toReal_mul] at h1
    calc |occ P lam F| ≤ C' * (cR * (eLpNorm F p volume).toReal) := h1
      _ = C' * cR * (eLpNorm F p volume).toReal := by ring
  · -- existence from `x`
    obtain ⟨Q', hQ', hQ'b⟩ := hex' (S.mulVec x)
    have hbdd' := bddCoef_linear hbdd S R
    have h : SolvesMPLaw (External.Draft.svGenerator
        (fun z => R * (S * A (R.mulVec (S.mulVec z)) * S.transpose) * R.transpose)
        (fun z => R.mulVec (S.mulVec (b (R.mulVec (S.mulVec z))))))
        ((Measure.dirac (S.mulVec x)).map fun y => R.mulVec y) (Q'.map (linPath R)) :=
      solvesMPLaw_map_linPath hbdd' (T := R) (S := S) hSR hRS hQ'
    have e1 : (fun z => R * (S * A (R.mulVec (S.mulVec z)) * S.transpose) * R.transpose) = A := by
      funext z
      rw [Matrix.mulVec_mulVec, hRS, Matrix.one_mulVec]
      calc R * (S * A z * S.transpose) * R.transpose =
          (R * S) * A z * (R * S).transpose := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = A z := by rw [hRS, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have e2 : (fun z => R.mulVec (S.mulVec (b (R.mulVec (S.mulVec z))))) = b := by
      funext z
      rw [Matrix.mulVec_mulVec, hRS, Matrix.one_mulVec, Matrix.mulVec_mulVec, hRS,
        Matrix.one_mulVec]
    have e3 : ((Measure.dirac (S.mulVec x)).map fun y => R.mulVec y) = Measure.dirac x := by
      rw [Measure.map_dirac' (f := fun y => R.mulVec y) (matCLM R).continuous.measurable]
      congr 1
      rw [Matrix.mulVec_mulVec, hRS, Matrix.one_mulVec]
    rw [e1, e2, e3] at h
    refine ⟨Q'.map (linPath R), h, fun T a c => ?_⟩
    refine (lintegral_edist_map_linPath_le R Q' _ _).trans ?_
    calc ENNReal.ofReal (entrySum R ^ 4) * ∫⁻ η, edist (η (min a T)) (η (min c T)) ^ (4 : ℝ) ∂Q'
        ≤ ENNReal.ofReal (entrySum R ^ 4) * ENNReal.ofReal
          (stoppedMomentConst d (Real.sqrt (1 + κe)) (Λ * τ) T * dist a c ^ 2) := by
          gcongr
          exact hQ'b T a c
      _ = ENNReal.ofReal (entrySum R ^ 4 *
          stoppedMomentConst d (Real.sqrt (1 + κe)) (Λ * τ) T * dist a c ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]

end EinsteinFull.StroockVaradhan
