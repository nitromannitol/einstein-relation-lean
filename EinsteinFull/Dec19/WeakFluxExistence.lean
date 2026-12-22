import EinsteinFull.Frozen.ForcedWeakFlux
import EinsteinRelation.Regeneration.HalfSpaces
import EinsteinFull.Dec19.Definitions
import EinsteinFull.Calculus.ComplexForceDriftSupport
import EinsteinFull.Calculus.ComplexHorizontalDensitySupport
import EinsteinFull.Calculus.ComplexHorizontalMeanSupport
import EinsteinFull.Calculus.ComplexTransposeSupport
import EinsteinFull.Blueprint.G3.Proofs.W3Queue0400_1
import EinsteinFull.Blueprint.Foundation.Proofs.W2CenteredEquations

/-!
# Existence of the weak flux of the evolved fields

For every index, every force of absolute value at most two and every time, the
evolved field has a horizontal gradient in `L²` and hence a weak flux.  At positive
times this is the regularity of the forced semigroup.  At time zero the evolved field
is the observation itself, whose gradient is given by the derivatives of the reduced
coefficient, drift and clock fields.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace EinsteinFull

open EinsteinRelation EinsteinRelation.Clock EinsteinFull.Blueprint

variable {d : ℕ}

/-- Finite sums of horizontal derivatives. -/
theorem hasComplexHorizontalDerivative_finsetSum {Q : Measure (FieldPair d)}
    {hQ : IsStationary Q} {i : Fin d} {ι : Type*} (s : Finset ι) (f g : ι → Lp ℂ 2 Q)
    (h : ∀ j ∈ s, HasComplexHorizontalDerivative Q hQ i (f j) (g j)) :
    HasComplexHorizontalDerivative Q hQ i (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      unfold HasComplexHorizontalDerivative
      simp only [Finset.sum_empty, map_zero, sub_self, smul_zero]
      exact tendsto_const_nhds
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Complex classes of the iterated horizontal derivatives of a real observation. -/
theorem exists_complex_jets (Q : Measure (FieldPair d)) (hQ : IsStationary Q)
    (f : FieldPair d → ℝ)
    (h : ∀ cs : List (Fin d), ∃ hf : MemLp (iteratedHorizontalDerivative cs f) 2 Q,
      ∀ l : Fin d, ∃ hg : MemLp (iteratedHorizontalDerivative (l :: cs) f) 2 Q,
        HasHorizontalLpDerivative Q hQ l (hf.toLp _) (hg.toLp _)) :
    ∃ A : List (Fin d) → Lp ℂ 2 Q,
      (∀ cs, ∀ᵐ ω ∂Q, A cs ω = (iteratedHorizontalDerivative cs f ω : ℂ)) ∧
      ∀ cs l, HasComplexHorizontalDerivative Q hQ l (A cs) (A (l :: cs)) := by
  choose hf hstep using h
  refine ⟨fun cs => Complex.ofRealCLM.compLpL 2 Q ((hf cs).toLp _), fun cs => ?_,
    fun cs l => ?_⟩
  · filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := Q) ((hf cs).toLp _),
      (hf cs).coeFn_toLp] with ω h1 h2
    rw [h1, h2]
    rfl
  · obtain ⟨_, h⟩ := hstep cs l
    exact hasComplexHorizontalDerivative_ofReal h

/-- Centering does not change a horizontal derivative. -/
theorem hasComplexHorizontalDerivative_centered {Λ₀ r₀ : ℝ} {Q : EnvironmentLaw d Λ₀ r₀}
    {i : Fin d} {f g : Lp ℂ 2 (reducedLaw Q)}
    (h : HasComplexHorizontalDerivative (reducedLaw Q) (reducedLaw_stationary Q) i f g) :
    HasComplexHorizontalDerivative (reducedLaw Q) (reducedLaw_stationary Q) i
      (centeredComplexLp Q f) g := by
  have := reducedLaw_probability Q
  unfold HasComplexHorizontalDerivative at *
  refine h.congr fun t => ?_
  unfold centeredComplexLp
  rw [map_sub, complexTranslation_const]
  congr 1
  abel

/-- The fluxes formed from a gradient of any field. -/
theorem exists_weakFlux_of_gradient (hd : 2 ≤ d) {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (ν : EndpointIndex d) (ζ : ℂ) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (ha : IsReducedCoefficientObservation Q a) (U : Lp ℂ 2 (reducedLaw Q))
    (G : Fin d → Lp ℂ 2 (reducedLaw Q))
    (hG : HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) U G) :
    ∃ J : Fin d → Lp ℂ 2 (reducedLaw Q), IsEndpointWeakFlux hd Q ν ζ a U G J := by
  set c : Fin d → ℂ := fun k => match ν with
    | .inr true => 2 * ζ * (unitVector (⟨0, by omega⟩ : Fin d) k : ℂ)
    | _ => 0 with hc
  set W : Fin d → Lp ℂ 2 (reducedLaw Q) := fun k => G k - c k • U with hW
  refine ⟨fun j => ∑ k, (complexCoefficientMul Q j k (W k) -
    (homogenizedCoefficient Q j k : ℂ) • W k), hG, fun j => ?_⟩
  have hterm (k : Fin d) : ∀ᵐ ω ∂reducedLaw Q,
      (complexCoefficientMul Q j k (W k) -
        (homogenizedCoefficient Q j k : ℂ) • W k : Lp ℂ 2 (reducedLaw Q)) ω =
      (a j k ω - (homogenizedCoefficient Q j k : ℂ)) * (G k ω - c k * U ω) := by
    have hWk : ∀ᵐ ω ∂reducedLaw Q, W k ω = G k ω - c k * U ω := by
      filter_upwards [Lp.coeFn_sub (G k) (c k • U), Lp.coeFn_smul (c k) U] with ω h1 h2
      simp only [hW, h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
    filter_upwards [Lp.coeFn_sub (complexCoefficientMul Q j k (W k))
        ((homogenizedCoefficient Q j k : ℂ) • W k),
      Lp.coeFn_smul (homogenizedCoefficient Q j k : ℂ) (W k),
      complexCoefficientMul_coe Q j k (W k), ha j k, hWk] with ω h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, smul_eq_mul, h5, h4]
    ring
  filter_upwards [ae_all_iff.mpr hterm,
    Lp.coeFn_finsetSum Finset.univ (fun k => complexCoefficientMul Q j k (W k) -
      (homogenizedCoefficient Q j k : ℂ) • W k)] with ω h1 h2
  rw [h2, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1 k]
  cases ν with
  | inl i => simp only [hc, zero_mul]
  | inr b => cases b <;> simp only [hc, zero_mul]

/-- The unit coordinate directions read off a list of indices. -/
private def jetDirections : (cs : List (Fin d)) → Fin cs.length → Vec d
  | [] => Fin.elim0
  | k :: cs => Fin.cons (unitVector k) (jetDirections cs)

private theorem coordinateIterate_eq_jet {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (cs : List (Fin d)) (x : Vec d) :
    coordinateIterate cs f x = iteratedFDeriv ℝ cs.length f x (jetDirections cs) := by
  induction cs generalizing x with
  | nil => simp [coordinateIterate, iteratedFDeriv_zero_apply]
  | cons k cs ih =>
    have he : coordinateIterate cs f = fun y =>
        iteratedFDeriv ℝ cs.length f y (jetDirections cs) := funext ih
    simp only [coordinateIterate, List.length_cons, jetDirections,
      iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
    rw [he]
    exact fderiv_continuousMultilinear_apply_const_apply
      (hf.differentiable_iteratedFDeriv (m := cs.length) (by
        exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)) x) _ _

private theorem euclideanNorm_unit_coordinate (k : Fin d) :
    euclideanNorm (unitVector k) = 1 := by
  change Real.sqrt (dotProduct (Pi.single k (1 : ℝ)) (Pi.single k 1)) = 1
  simp

private theorem prod_euclideanNorm_jetDirections (cs : List (Fin d)) :
    ∏ j, euclideanNorm (jetDirections cs j) = 1 := by
  induction cs with
  | nil => simp
  | cons k cs ih =>
    change ∏ j : Fin (cs.length + 1),
      euclideanNorm ((Fin.cons (unitVector k) (jetDirections cs) :
        Fin (cs.length + 1) → Vec d) j) = 1
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, euclideanNorm_unit_coordinate, ih, mul_one]

/-- A derivative of positive order of a coefficient entry, everywhere in space. -/
theorem abs_coordinateIterate_coefficient_le {M : ℕ → ℝ} {ω : FieldPair d}
    (hω : IsSmoothWithBounds M ω) (cs : List (Fin d)) (hcs : 1 ≤ cs.length)
    (j k : Fin d) (x : Vec d) :
    |coordinateIterate cs (fun y => ω.1 y j k) x| ≤ M cs.length := by
  obtain ⟨A, B, _, hB, hAB, hA, _⟩ := hω.2 cs.length hcs
  rw [coordinateIterate_eq_jet (hω.1.1 j k)]
  have hc := Regeneration.coordinate_abs_le_euclideanNorm
    (Matrix.mulVec (fun j k => iteratedFDeriv ℝ cs.length
      (fun y => ω.1 y j k) x (jetDirections cs)) (unitVector k)) j
  have hb := hA x (jetDirections cs) (unitVector k)
  have he (N : Mat d) : (N.mulVec (unitVector k)) j = N j k := by
    change dotProduct (fun l => N j l) (Pi.single k 1) = _
    rw [dotProduct_single, mul_one]
  erw [he] at hc
  simp only [prod_euclideanNorm_jetDirections, euclideanNorm_unit_coordinate, mul_one] at hb
  exact (hc.trans hb).trans (by linarith)

/-- A derivative of positive order of the clock density, everywhere in space. -/
theorem abs_coordinateIterate_clock_le {M : ℕ → ℝ} {ω : FieldPair d}
    (hω : IsSmoothWithBounds M ω) (cs : List (Fin d)) (hcs : 1 ≤ cs.length) (x : Vec d) :
    |coordinateIterate cs (fun y => ω.2 y) x| ≤ M cs.length := by
  obtain ⟨A, B, hA, _, hAB, _, hB⟩ := hω.2 cs.length hcs
  rw [coordinateIterate_eq_jet hω.1.2]
  have hb := hB x (jetDirections cs)
  rw [prod_euclideanNorm_jetDirections, mul_one] at hb
  exact hb.trans (by linarith)

/-- The jets of a coefficient entry at the origin. -/
theorem abs_iteratedHorizontalDerivative_coefficient_le {M : ℕ → ℝ} {ω : FieldPair d}
    (hω : IsSmoothWithBounds M ω) (cs : List (Fin d)) (hcs : 1 ≤ cs.length) (j k : Fin d) :
    |iteratedHorizontalDerivative cs (fun η : FieldPair d => η.1 0 j k) ω| ≤ M cs.length := by
  have he := congrFun (orbit_iteratedHorizontalDerivative cs
    (fun η : FieldPair d => η.1 0 j k) ω) 0
  simp only [orbit, translate_zero] at he
  have ho : orbit (fun η : FieldPair d => η.1 0 j k) ω = fun x => ω.1 x j k := by
    funext x
    simp only [orbit, translate_matrix, add_zero]
  rw [he, ho]
  exact abs_coordinateIterate_coefficient_le hω cs hcs j k 0

/-- The jets of the clock density at the origin. -/
theorem abs_iteratedHorizontalDerivative_clock_le {M : ℕ → ℝ} {ω : FieldPair d}
    (hω : IsSmoothWithBounds M ω) (cs : List (Fin d)) (hcs : 1 ≤ cs.length) :
    |iteratedHorizontalDerivative cs (fun η : FieldPair d => η.2 0) ω| ≤ M cs.length := by
  have he := congrFun (orbit_iteratedHorizontalDerivative cs
    (fun η : FieldPair d => η.2 0) ω) 0
  simp only [orbit, translate_zero] at he
  have ho : orbit (fun η : FieldPair d => η.2 0) ω = fun x => ω.2 x := by
    funext x
    simp only [orbit, translate_scalar, add_zero]
  rw [he, ho]
  exact abs_coordinateIterate_clock_le hω cs hcs 0

/-- The observations have horizontal gradients: the value at time zero of each
evolved field.  For force at most two the gradient is bounded by the smooth bounds. -/
theorem exists_gradient_indexedEndpoint_zero (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)) (hβ : IsReducedDriftObservation Q hQ β)
    (ha : IsReducedCoefficientObservation Q a) (hμ : IsReducedClockObservation Q μ)
    (ν : EndpointIndex d) (ζ : ℂ)
    (P Pdag : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (hP : IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ P)
    (hPdag : IsComplexTransposeSemigroup Q P Pdag) :
    ∃ G : Fin d → Lp ℂ 2 (reducedLaw Q),
      HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q)
        (indexedEndpoint hd Q ν ζ P Pdag β a μ 0) G ∧
      ∀ M : ℕ → ℝ, (∀ᵐ ω ∂reducedLaw Q, IsSmoothWithBounds M ω) → ‖ζ‖ ≤ 2 →
        ∀ᵐ ω ∂reducedLaw Q, ∀ l, ‖G l ω‖ ≤ (d : ℝ) * |M 2| + 2 * |M 1| := by
  have := reducedLaw_probability Q
  -- The complex classes of the coefficient and clock jets.
  have hA (j k : Fin d) := exists_complex_jets (reducedLaw Q) (reducedLaw_stationary Q)
    (fun η : FieldPair d => η.1 0 j k) (timeFlux_coefficient_jets hQ j k)
  choose A hAae hAd using hA
  obtain ⟨B, hBae, hBd⟩ := exists_complex_jets (reducedLaw Q) (reducedLaw_stationary Q)
    (fun η : FieldPair d => η.2 0) (centeredClock_jets hQ)
  have haA (j k : Fin d) : a j k = A j k [] := by
    apply Lp.ext
    filter_upwards [ha j k, hAae j k []] with ω h1 h2
    rw [h1, h2]
    rfl
  have hμB : μ = B [] := by
    apply Lp.ext
    filter_upwards [hμ, hBae []] with ω h1 h2
    rw [h1, h2]
    rfl
  have hβA (i : Fin d) : β i = (1 / 2 : ℂ) • ∑ j, A j i [j] := by
    apply Lp.ext
    filter_upwards [hβ i, ae_all_iff.mpr (fun j => hAae j i [j]),
      Lp.coeFn_smul (1 / 2 : ℂ) (∑ j, A j i [j]),
      Lp.coeFn_finsetSum Finset.univ (fun j => A j i [j])] with ω h1 h2 h3 h4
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
  -- The gradients of the three observations.
  have hβd (i l : Fin d) :
      HasComplexHorizontalDerivative (reducedLaw Q) (reducedLaw_stationary Q) l (β i)
        ((1 / 2 : ℂ) • ∑ j, A j i [l, j]) := by
    rw [hβA i]
    exact (hasComplexHorizontalDerivative_finsetSum Finset.univ _ _
      (fun j _ => hAd j i [j] l)).smul _
  have h0 : P 0 = ContinuousLinearMap.id ℂ _ := hP.1
  have h0' : Pdag 0 = ContinuousLinearMap.id ℂ _ := hPdag.zero hP
  -- Pointwise bounds of the jet classes.
  have hjet (M : ℕ → ℝ) (hM : ∀ᵐ ω ∂reducedLaw Q, IsSmoothWithBounds M ω) :
      ∀ᵐ ω ∂reducedLaw Q, (∀ j k cs, 1 ≤ cs.length → ‖A j k cs ω‖ ≤ |M cs.length|) ∧
        ∀ cs, 1 ≤ cs.length → ‖B cs ω‖ ≤ |M cs.length| := by
    have h1 : ∀ᵐ ω ∂reducedLaw Q, ∀ j k cs,
        A j k cs ω = (iteratedHorizontalDerivative cs
          (fun η : FieldPair d => η.1 0 j k) ω : ℂ) :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ae_all_iff.mpr fun cs => hAae j k cs
    filter_upwards [hM, h1, ae_all_iff.mpr hBae] with ω hω h1 h2
    refine ⟨fun j k cs hcs => ?_, fun cs hcs => ?_⟩
    · rw [h1, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_iteratedHorizontalDerivative_coefficient_le hω cs hcs j k).trans (le_abs_self _)
    · rw [h2, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_iteratedHorizontalDerivative_clock_le hω cs hcs).trans (le_abs_self _)
  -- The bound of a half divergence of second jets.
  have hhalf (M : ℕ → ℝ) (i l : Fin d) :
      ∀ᵐ ω ∂reducedLaw Q, (∀ j k cs, 1 ≤ cs.length → ‖A j k cs ω‖ ≤ |M cs.length|) →
        ‖((1 / 2 : ℂ) • ∑ j, A j i [l, j] : Lp ℂ 2 (reducedLaw Q)) ω‖ ≤
          (d : ℝ) * |M 2| := by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (∑ j, A j i [l, j]),
      Lp.coeFn_finsetSum Finset.univ (fun j => A j i [l, j])] with ω h1 h2 h
    rw [h1, Pi.smul_apply, h2, Finset.sum_apply, norm_smul]
    have hs : ‖∑ j, A j i [l, j] ω‖ ≤ (d : ℝ) * |M 2| := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => h j i [l, j] (by simp)).trans (le_of_eq ?_)
      simp
    have h12 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
    exact (mul_le_mul h12 hs (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  cases ν with
  | inl i =>
      refine ⟨fun l => (1 / 2 : ℂ) • ∑ j, A j i [l, j] +
        ζ • A ⟨0, by omega⟩ i [l], fun l => ?_,
        fun M hM hζ => ae_all_iff.mpr fun l => ?_⟩
      swap
      · filter_upwards [hjet M hM, hhalf M i l,
          Lp.coeFn_add ((1 / 2 : ℂ) • ∑ j, A j i [l, j]) (ζ • A ⟨0, by omega⟩ i [l]),
          Lp.coeFn_smul ζ (A ⟨0, by omega⟩ i [l])] with ω h h1 h2 h3
        rw [h2, Pi.add_apply, h3, Pi.smul_apply]
        refine (norm_add_le _ _).trans (add_le_add (h1 h.1) ?_)
        rw [smul_eq_mul, norm_mul]
        exact mul_le_mul hζ (h.1 _ _ [l] (by simp)) (norm_nonneg _) zero_le_two
      have hU : indexedEndpoint hd Q (.inl i) ζ P Pdag β a μ 0 =
          centeredComplexLp Q (β i + ζ • a ⟨0, by omega⟩ i) := by
        unfold indexedEndpoint velocityEndpoint
        dsimp only
        rw [h0, ContinuousLinearMap.id_apply]
      rw [hU]
      apply hasComplexHorizontalDerivative_centered
      refine (hβd i l).add ?_
      rw [haA]
      exact (hAd _ _ [] l).smul ζ
  | inr b =>
      cases b with
      | true =>
          refine ⟨fun l => (1 / 2 : ℂ) • ∑ j, A j ⟨0, by omega⟩ [l, j], fun l => ?_,
            fun M hM _ => ae_all_iff.mpr fun l => ?_⟩
          swap
          · filter_upwards [hjet M hM, hhalf M ⟨0, by omega⟩ l] with ω h h1
            exact (h1 h.1).trans (le_add_of_nonneg_right (by positivity))
          have hU : indexedEndpoint hd Q (.inr true) ζ P Pdag β a μ 0 =
              β ⟨0, by omega⟩ := by
            unfold indexedEndpoint transposeEndpoint
            dsimp only
            rw [h0', ContinuousLinearMap.id_apply]
          rw [hU]
          exact hβd _ l
      | false =>
          refine ⟨fun l => ζ • B [l], fun l => ?_,
            fun M hM hζ => ae_all_iff.mpr fun l => ?_⟩
          swap
          · filter_upwards [hjet M hM, Lp.coeFn_smul ζ (B [l])] with ω h h1
            rw [h1, Pi.smul_apply, norm_smul]
            exact (mul_le_mul hζ (h.2 [l] (by simp)) (norm_nonneg _) zero_le_two).trans
              (le_add_of_nonneg_left (by positivity))
          have hU : indexedEndpoint hd Q (.inr false) ζ P Pdag β a μ 0 =
              ζ • centeredComplexLp Q μ := by
            unfold indexedEndpoint clockEndpoint
            dsimp only
            rw [h0, ContinuousLinearMap.id_apply]
          rw [hU]
          apply HasComplexHorizontalDerivative.smul
          apply hasComplexHorizontalDerivative_centered
          rw [hμB]
          exact hBd [] l

/-- For every index, every force of absolute value at most two and every time the
evolved field has a gradient and a flux. -/
theorem exists_endpoint_weakFlux (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)) (hobs : Dec19.IsObservationTriple Q hQ β a μ)
    (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (hP : Dec19.IsEvolutionPair hd Q P Pdag)
    (ν : EndpointIndex d) (ζ : ℂ) (t : ℝ≥0) :
    ∃ G J : Fin d → Lp ℂ 2 (reducedLaw Q), IsEndpointWeakFlux hd Q ν ζ a
      (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) G J := by
  have hPζ : IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ (P ζ) := hP.forward ζ
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · obtain ⟨G, hG, _⟩ := exists_gradient_indexedEndpoint_zero hd D Q hQ β a μ hobs.drift
      hobs.coefficient hobs.clock ν ζ (P ζ) (Pdag ζ) hPζ (hP.transpose ζ)
    obtain ⟨J, hJ⟩ := exists_weakFlux_of_gradient hd Q ν ζ a hobs.coefficient _ G hG
    exact ⟨G, J, hJ⟩
  · obtain ⟨_, _, _, _, _, h⟩ := Frozen.forced_weak_flux d hd D
    obtain ⟨_, _, _, _, _, _, hflux, _⟩ := h 2 le_rfl
    obtain ⟨G, J, hGJ, _⟩ := hflux Q hQ β a μ hobs.drift hobs.coefficient hobs.clock ζ
      (P ζ) (Pdag ζ) hPζ (hP.transpose ζ) ν
    exact ⟨G t, J t, hGJ t (by exact_mod_cast ht)⟩

end EinsteinFull
