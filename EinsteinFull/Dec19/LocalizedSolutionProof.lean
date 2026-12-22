import EinsteinFull.Dec19.LocalizedSolutionLemmas
import EinsteinFull.Dec19.UncenteredEndpointBound
import EinsteinFull.Dec19.GradientDifference
import EinsteinFull.Dec19.PointwiseBoundDifference
import EinsteinFull.Dec19.StaticCaccioppoli
import EinsteinFull.Calculus.ComplexSemigroupCenteringSupport
import EinsteinFull.Calculus.C1CrudeEnergyLargeTime
import EinsteinRelation.TimeChange.EuclideanTransport

/-!
The uncentered evolved observables are close, near a point, to the solution for coefficients
localized around that point. The stationary solution is realized on almost every environment as a
limit of evolutions of smooth compactly supported data, and the difference bounds for two
coefficient fields are applied to these.
-/

noncomputable section

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull.Blueprint MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

variable {d : ℕ}

/-! ### The initial datum on an orbit -/

theorem datumExcess_translate (hd : 2 ≤ d) (ν : EndpointIndex d) (ζ : ℂ) (ω : FieldPair d)
    (z y : Vec d) :
    datumExcess hd ν ζ (translate z ω) y = datumExcess hd ν ζ ω (z + y) := by
  have hder (j i : Fin d) : coordinateDerivative j (fun x => (translate z ω).1 x j i) y =
      coordinateDerivative j (fun x => ω.1 x j i) (z + y) := by
    unfold coordinateDerivative
    have h := fderiv_comp_add_left (𝕜 := ℝ) (f := fun w : Vec d => ω.1 w j i) (x := y) z
    exact congrArg (fun L => L (unitVector j)) h
  unfold datumExcess
  rcases ν with i | b
  · simp only [spatialInitialDatum, hder]
    rfl
  · cases b <;> (simp only [spatialInitialDatum, hder]; try rfl)

theorem datumExcess_congr (hd : 2 ≤ d) (ν : EndpointIndex d) (ζ : ℂ) {b b' : FieldPair d}
    {y : Vec d} (h : ∀ᶠ z in 𝓝 y, b.1 z = b'.1 z ∧ b.2 z = b'.2 z) :
    datumExcess hd ν ζ b y = datumExcess hd ν ζ b' y := by
  have hy := h.self_of_nhds
  have hder (j i : Fin d) : coordinateDerivative j (fun x => b.1 x j i) y =
      coordinateDerivative j (fun x => b'.1 x j i) y := by
    have he : (fun x => b.1 x j i) =ᶠ[𝓝 y] fun x => b'.1 x j i := by
      filter_upwards [h] with z hz
      rw [hz.1]
    unfold coordinateDerivative
    rw [he.fderiv_eq]
  unfold datumExcess
  rcases ν with i | c
  · simp only [spatialInitialDatum, hder, hy.1]
  · cases c <;> simp only [spatialInitialDatum, hder, hy.2]

theorem localizedPair_eq_on_ball {χ : C(Vec d, ℝ)} (hχ : IsUnitCutoff χ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Vec d) (ω : FieldPair d) {y : Vec d} (hy : euclideanNorm (y - x) < ρ) :
    (localizedPair χ ρ x ω).1 y = ω.1 y ∧ (localizedPair χ ρ x ω).2 y = ω.2 y := by
  have h1 : locCutoff χ ρ x y = 1 := by
    rw [locCutoff_apply]
    refine hχ.eq_one _ ?_
    rw [euclideanNorm_smul_vec, abs_of_pos (inv_pos.2 hρ), inv_mul_eq_div, div_le_one hρ]
    exact hy.le
  rw [localizedPair_eq_retained]
  exact ForcedLocality.retainedPair_eq_at _ ω h1

theorem datumExcess_localizedPair (hd : 2 ≤ d) (ν : EndpointIndex d) (ζ : ℂ)
    {χ : C(Vec d, ℝ)} (hχ : IsUnitCutoff χ) {ρ : ℝ} (hρ : 0 < ρ) (x : Vec d) (ω : FieldPair d)
    {y : Vec d} (hy : euclideanNorm (y - x) < ρ) :
    datumExcess hd ν ζ (localizedPair χ ρ x ω) y = datumExcess hd ν ζ ω y := by
  refine datumExcess_congr hd ν ζ ?_
  filter_upwards [(isOpen_openBall x ρ).mem_nhds hy] with z hz
  exact localizedPair_eq_on_ball hχ hρ x ω hz

/-! ### The gradient of a constant shift -/

theorem hasComplexHorizontalGradient_sub_const (Q : Measure (FieldPair d)) [IsFiniteMeasure Q]
    (hQ : IsStationary Q) {f : Lp ℂ 2 Q} {G : Fin d → Lp ℂ 2 Q}
    (hG : HasComplexHorizontalGradient Q hQ f G) (c : ℂ) :
    HasComplexHorizontalGradient Q hQ (f - Lp.const 2 Q c) G := by
  intro i
  have h := hG i
  unfold HasComplexHorizontalDerivative at h ⊢
  refine h.congr fun s => ?_
  rw [map_sub, complexTranslation_const]
  congr 1
  abel

/-! ### Smooth compactly supported data -/

/-- A smooth compactly supported datum is in the domain of the forward and of the transpose
generator, with bounded values. -/
theorem smooth_datum_pairs (ω : FieldPair d) (i : Fin d) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 4)
    {H B : ℝ} (hac : ∀ j k, ContDiff ℝ (⊤ : ℕ∞) (fun x => ω.1 x j k))
    (hader : ∀ j k, DerivBound 1 H (fun z => ω.1 z j k)) {φ : Vec d → ℂ}
    (hφ : DerivBound 2 B φ) (hc : HasCompactSupport φ) :
    ∃ u V W : Lp ℂ 2 (volume : Measure (Vec d)),
      (u : Vec d → ℂ) =ᵐ[volume] φ ∧
      (∀ᵐ y ∂volume, ‖u y‖ ≤ B) ∧
      (∀ᵐ y ∂volume, ‖V y‖ ≤ (d * d + 8 * d) * (H * B)) ∧
      (∀ᵐ y ∂volume, ‖W y‖ ≤ (d * d + 8 * d) * (H * B)) ∧
      IsPhysicalComplexGeneratorPair (fun y => ω.1 y) i ζ u V ∧
      IsPhysicalComplexTransposeGeneratorPair (fun y => ω.1 y) i ζ u W := by
  obtain ⟨u, V, W, hu, hV, hW, hpair, hpairT⟩ :=
    physical_generator_pairs_of_smooth_compact (fun y => ω.1 y) hac i ζ φ hφ.1 hc
  have hH : 0 ≤ H := (hader i i).nonneg
  have hB : 0 ≤ B := hφ.nonneg
  refine ⟨u, V, W, hu, ?_, ?_, ?_, hpair, hpairT⟩
  · filter_upwards [hu] with y hy
    rw [hy]
    exact hφ.norm_le y
  · filter_upwards [hV] with y hy
    rw [hy]
    refine (norm_forward_expression_le (fun z => ω.1 z) i hζ hader hφ y).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hH hB)
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  · filter_upwards [hW] with y hy
    rw [hy]
    exact norm_transpose_expression_le (fun z => ω.1 z) i hζ hader hφ y

/-! ### The comparison on one environment -/

/-- The comparison on one environment, for an evolution `R` under the field itself and an
evolution `R'` under the localized field, given the difference bounds between them. -/
theorem realization_comparison (x : Vec d) (ρ : ℝ) (hρ : 1 ≤ ρ) (t : ℝ≥0)
    (Dat : Vec d → ℂ)
    (R R' : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Vec d)))
    (hR0 : R 0 = ContinuousLinearMap.id ℂ _) (hR'0 : R' 0 = ContinuousLinearMap.id ℂ _)
    (Pair Pair' : Lp ℂ 2 (volume : Measure (Vec d)) → Lp ℂ 2 (volume : Measure (Vec d)) → Prop)
    (hgraph : ∀ f h, Pair f h → ∃ G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
      IsPhysicalH1Graph volume (Or.inl rfl) (R t f) G)
    (a K B E : ℝ) (_ha : 0 ≤ a) (hK : 0 ≤ K) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hbd : ∀ s ≤ t, ∀ f : Lp ℂ 2 (volume : Measure (Vec d)), (∀ᵐ y ∂volume, ‖f y‖ ≤ B) →
      ∀ᵐ y ∂volume, ‖R s f y‖ ≤ K * Real.exp (K * a) * B)
    (hbd' : ∀ s ≤ t, ∀ f : Lp ℂ 2 (volume : Measure (Vec d)), (∀ᵐ y ∂volume, ‖f y‖ ≤ B) →
      ∀ᵐ y ∂volume, ‖R' s f y‖ ≤ K * Real.exp (K * a) * B)
    (Cp cp Cg cg : ℝ) (hCp : 0 < Cp) (hcp : 0 < cp) (_hCg : 0 < Cg) (hcg : 0 < cg)
    (hPW : 0 < t → ∀ (N : ℝ), 0 ≤ N → ∀ f f' : Lp ℂ 2 (volume : Measure (Vec d)),
      (∀ᵐ y ∂volume, euclideanNorm (y - x) < ρ → f y = f' y) →
      (∀ s ≤ t, ∀ᵐ y ∂volume, euclideanNorm (y - x) < ρ → ‖R s f y - R' s f' y‖ ≤ N) →
      ∀ᵐ y ∂volume, euclideanNorm (y - x) < ρ / 8 →
        ‖R t f y - R' t f' y‖ ≤ Cp * N * Real.exp (Cp * a - cp * (ρ ^ 2 / t)))
    (hPW0 : 0 < t → ∀ (σ N : ℝ), 0 < σ → 0 ≤ N →
      ∀ f f' : Lp ℂ 2 (volume : Measure (Vec d)),
      (∀ᵐ y ∂volume, euclideanNorm (y - 0) < σ → f y = f' y) →
      (∀ s ≤ t, ∀ᵐ y ∂volume, euclideanNorm (y - 0) < σ → ‖R s f y - R s f' y‖ ≤ N) →
      ∀ᵐ y ∂volume, euclideanNorm (y - 0) < σ / 8 →
        ‖R t f y - R t f' y‖ ≤ Cp * N * Real.exp (Cp * a - cp * (σ ^ 2 / t)))
    (hGD : ∀ (f f' h h' : Lp ℂ 2 (volume : Measure (Vec d))) (M : ℝ), 0 ≤ M →
      Pair f h → Pair' f' h' →
      (∀ᵐ y ∂volume, ‖f y‖ ≤ M) → (∀ᵐ y ∂volume, ‖f' y‖ ≤ M) →
      (∀ᵐ y ∂volume, ‖h y‖ ≤ M) → (∀ᵐ y ∂volume, ‖h' y‖ ≤ M) →
      (∀ᵐ y ∂volume, euclideanNorm (y - x) < ρ → f y = f' y) →
      ∀ G G' : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
        IsPhysicalH1Graph volume (Or.inl rfl) (R t f) G →
        IsPhysicalH1Graph volume (Or.inl rfl) (R' t f') G' →
        Real.sqrt (∫ y in openBall x 1, ∑ j, ‖G j y - G' j y‖ ^ 2) ≤
          Cg * M * Real.exp (Cg * a - cg * (ρ ^ 2 / (1 + t))))
    (hGD0 : ∀ (σ : ℝ), 0 ≤ σ → ∀ (f f' h h' : Lp ℂ 2 (volume : Measure (Vec d))) (M : ℝ), 0 ≤ M →
      Pair f h → Pair f' h' →
      (∀ᵐ y ∂volume, ‖f y‖ ≤ M) → (∀ᵐ y ∂volume, ‖f' y‖ ≤ M) →
      (∀ᵐ y ∂volume, ‖h y‖ ≤ M) → (∀ᵐ y ∂volume, ‖h' y‖ ≤ M) →
      (∀ᵐ y ∂volume, euclideanNorm (y - x) < σ → f y = f' y) →
      ∀ G G' : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
        IsPhysicalH1Graph volume (Or.inl rfl) (R t f) G →
        IsPhysicalH1Graph volume (Or.inl rfl) (R t f') G' →
        Real.sqrt (∫ y in openBall x 1, ∑ j, ‖G j y - G' j y‖ ^ 2) ≤
          Cg * M * Real.exp (Cg * a - cg * (σ ^ 2 / (1 + t))))
    (u V : ℕ → Lp ℂ 2 (volume : Measure (Vec d))) (hPair : ∀ n, Pair (u n) (V n))
    (hu : ∀ n : ℕ, ∀ᵐ y ∂volume, euclideanNorm (y - 0) < (n : ℝ) + 1 → u n y = Dat y)
    (hub : ∀ n, ∀ᵐ y ∂volume, ‖u n y‖ ≤ B) (hVb : ∀ n, ∀ᵐ y ∂volume, ‖V n y‖ ≤ E)
    (g Wg : Lp ℂ 2 (volume : Measure (Vec d))) (hPg : Pair' g Wg)
    (hg : ∀ᵐ y ∂volume, euclideanNorm (y - x) < ρ → g y = Dat y)
    (hgb : ∀ᵐ y ∂volume, ‖g y‖ ≤ B) (hWb : ∀ᵐ y ∂volume, ‖Wg y‖ ≤ E)
    (U : Vec d → ℂ) (Gs : Fin d → Vec d → ℂ)
    (hU : ∀ S : Set (Vec d), IsCompact S → MemLp U 2 (volume.restrict S))
    (hGs : ∀ S : Set (Vec d), IsCompact S → ∀ j, MemLp (Gs j) 2 (volume.restrict S))
    (hweak : ∀ (j : Fin d) (φ : Vec d → ℝ), IsSpatialTest univ φ →
      (∫ y, U y * (coordinateDerivative j φ y : ℂ)) = -∫ y, Gs j y * (φ y : ℂ))
    (happ : 0 < t → ∃ I : ℕ → Lp ℂ 2 (volume : Measure (Vec d)),
      (∀ n : ℕ, ∀ᵐ y ∂volume, euclideanNorm (y - 0) < (n : ℝ) → I n y = Dat y) ∧
      (∀ n, ∀ᵐ y ∂volume, ‖I n y‖ ≤ B) ∧
      ∀ S : Set (Vec d), IsCompact S →
        Tendsto (fun n => eLpNorm (fun y => R t (I n) y - U y) 2 (volume.restrict S))
          atTop (𝓝 0))
    (hU0 : t = 0 → U =ᵐ[volume] Dat)
    (Gw : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hGw : IsPhysicalH1Graph volume (Or.inl rfl) (R' t g) Gw) :
    (∀ᵐ y ∂volume, euclideanNorm (y - x) < ρ / 8 →
      ‖U y - R' t g y‖ ≤
        Cp * (2 * (K * Real.exp (K * a) * B)) *
          Real.exp (Cp * a - cp * (ρ ^ 2 / (1 + t)))) ∧
    Real.sqrt (∫ y in openBall x 1, ∑ j, ‖Gs j y - Gw j y‖ ^ 2) ≤
      Cg * (B + E) * Real.exp (Cg * a - cg * (ρ ^ 2 / (1 + t))) := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  set N : ℝ := 2 * (K * Real.exp (K * a) * B) with hN
  have hN0 : 0 ≤ N := by positivity
  set M : ℝ := B + E with hM
  have hM0 : 0 ≤ M := add_nonneg hB hE
  have hBM : B ≤ M := le_add_of_nonneg_right hE
  have hEM : E ≤ M := le_add_of_nonneg_left hB
  choose Z hZ using fun n => hgraph _ _ (hPair n)
  have htri (y : Vec d) : euclideanNorm (y - 0) ≤ euclideanNorm (y - x) + euclideanNorm x := by
    rw [sub_zero]
    simpa using EinsteinRelation.TimeChange.euclideanNorm_add_le (y - x) x
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlarge : ∀ A : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ (n : ℝ) := fun A =>
    hcast.eventually (eventually_ge_atTop A)
  -- differences of two bounded solutions
  have hdiff : ∀ (s : ℝ≥0), s ≤ t → ∀ (T T' : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d))) (f f' : Lp ℂ 2 (volume : Measure (Vec d))),
      (∀ᵐ y ∂volume, ‖T s f y‖ ≤ K * Real.exp (K * a) * B) →
      (∀ᵐ y ∂volume, ‖T' s f' y‖ ≤ K * Real.exp (K * a) * B) →
      ∀ᵐ y ∂volume, ‖T s f y - T' s f' y‖ ≤ N := by
    intro s _ T T' f f' h1 h2
    filter_upwards [h1, h2] with y hy1 hy2
    refine (norm_sub_le _ _).trans ?_
    rw [hN, two_mul]
    exact add_le_add hy1 hy2
  -- the value bound for the approximations
  have hval : ∀ᶠ n in atTop, ∀ᵐ y ∂volume, euclideanNorm (y - x) < ρ / 8 →
      ‖R t (u n) y - R' t g y‖ ≤ Cp * N * Real.exp (Cp * a - cp * (ρ ^ 2 / (1 + t))) := by
    filter_upwards [hlarge (ρ + euclideanNorm x)] with n hn
    have hag : ∀ᵐ y ∂volume, euclideanNorm (y - x) < ρ → u n y = g y := by
      filter_upwards [hu n, hg] with y h1 h2 hy
      rw [h2 hy]
      exact h1 (by linarith [htri y])
    rcases eq_zero_or_pos t with ht | ht
    · rw [ht, hR0, hR'0]
      filter_upwards [hag] with y hy hlt
      rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hy (by linarith),
        sub_self, norm_zero]
      positivity
    · have h := hPW ht N hN0 (u n) g hag (fun s hs => by
        filter_upwards [hdiff s hs R R' (u n) g (hbd s hs _ (hub n)) (hbd' s hs _ hgb)]
          with y hy _
        exact hy)
      filter_upwards [h] with y hy hlt
      refine (hy hlt).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
      have htr : (0 : ℝ) < t := NNReal.coe_pos.2 ht
      have : ρ ^ 2 / (1 + (t : ℝ)) ≤ ρ ^ 2 / (t : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg _) htr (by linarith)
      linarith [mul_le_mul_of_nonneg_left this hcp.le]
  -- the gradient bound for the approximations
  have hgrad : ∀ᶠ n in atTop,
      Real.sqrt (∫ y in openBall x 1, ∑ j, ‖Z n j y - Gw j y‖ ^ 2) ≤
        Cg * M * Real.exp (Cg * a - cg * (ρ ^ 2 / (1 + t))) := by
    filter_upwards [hlarge (ρ + euclideanNorm x)] with n hn
    have hag : ∀ᵐ y ∂volume, euclideanNorm (y - x) < ρ → u n y = g y := by
      filter_upwards [hu n, hg] with y h1 h2 hy
      rw [h2 hy]
      exact h1 (by linarith [htri y])
    exact hGD (u n) g (V n) Wg M hM0 (hPair n) hPg
      ((hub n).mono fun y h => h.trans hBM) (hgb.mono fun y h => h.trans hBM)
      ((hVb n).mono fun y h => h.trans hEM) (hWb.mono fun y h => h.trans hEM) hag
      (Z n) Gw (hZ n) hGw
  have hcau : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m ≥ n₀,
      Real.sqrt (∫ y in openBall x 1, ∑ j, ‖Z n j y - Z m j y‖ ^ 2) ≤ ε := by
    intro ε hε
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) - euclideanNorm x) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-euclideanNorm x) hcast
    have h2 : Tendsto (fun k : ℕ => cg * (((k : ℝ) - euclideanNorm x) ^ 2 / (1 + t)))
        atTop atTop :=
      (((tendsto_pow_atTop two_ne_zero).comp h1).atTop_div_const
        (by positivity : (0 : ℝ) < 1 + t)).const_mul_atTop hcg
    have h3 : Tendsto (fun k : ℕ => Cg * M *
        Real.exp (Cg * a - cg * (((k : ℝ) - euclideanNorm x) ^ 2 / (1 + t)))) atTop (𝓝 0) := by
      have h4 := Real.tendsto_exp_atBot.comp
        (tendsto_atBot_add_const_left atTop (Cg * a) (tendsto_neg_atTop_atBot.comp h2))
      simpa only [Function.comp_def, ← sub_eq_add_neg, mul_zero] using h4.const_mul (Cg * M)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
      ((h3.eventually (ge_mem_nhds hε)).and (hlarge (euclideanNorm x)))
    refine ⟨n₀, fun n hn m hm => ?_⟩
    have hσ : 0 ≤ (n₀ : ℝ) - euclideanNorm x := sub_nonneg.2 (hn₀ n₀ le_rfl).2
    have hag : ∀ᵐ y ∂volume, euclideanNorm (y - x) < (n₀ : ℝ) - euclideanNorm x →
        u n y = u m y := by
      filter_upwards [hu n, hu m] with y h1 h2 hy
      have hn' : (n₀ : ℝ) ≤ n := Nat.cast_le.2 hn
      have hm' : (n₀ : ℝ) ≤ m := Nat.cast_le.2 hm
      rw [h1 (by linarith [htri y]), h2 (by linarith [htri y])]
    exact (hGD0 _ hσ (u n) (u m) (V n) (V m) M hM0 (hPair n) (hPair m)
      ((hub n).mono fun y h => h.trans hBM) ((hub m).mono fun y h => h.trans hBM)
      ((hVb n).mono fun y h => h.trans hEM) ((hVb m).mono fun y h => h.trans hEM) hag
      (Z n) (Z m) (hZ n) (hZ m)).trans (hn₀ n₀ le_rfl).1
  -- approximations of the stationary solution
  obtain ⟨v, hv, hzv⟩ : ∃ v : ℕ → Lp ℂ 2 (volume : Measure (Vec d)),
      (∀ S : Set (Vec d), IsCompact S →
        Tendsto (fun n => eLpNorm (fun y => v n y - U y) 2 (volume.restrict S)) atTop (𝓝 0)) ∧
      ∀ r ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ y ∂volume,
        euclideanNorm (y - x) < r → ‖R t (u n) y - v n y‖ ≤ ε := by
    rcases eq_zero_or_pos t with ht | ht
    · refine ⟨u, fun S hS => ?_, fun r ε hε => Eventually.of_forall fun n => ?_⟩
      · obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall 0
        have hbound : ∀ y ∈ S, euclideanNorm (y - 0) ≤ Real.sqrt d * r := by
          intro y hy
          have h1 : ‖y‖ ≤ r := by simpa [dist_eq_norm] using hr hy
          rw [sub_zero]
          exact (euclideanNorm_le_sqrt_mul_norm y).trans
            (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlarge (Real.sqrt d * r)] with n hn
        have h0 : (fun y => u n y - U y) =ᵐ[volume.restrict S] 0 := by
          rw [Filter.EventuallyEq, ae_restrict_iff' hS.measurableSet]
          filter_upwards [hu n, hU0 ht] with y h1 h2 hy
          rw [h1 (lt_of_le_of_lt ((hbound y hy).trans hn) (lt_add_one _)), h2]
          simp
        rw [eLpNorm_congr_ae h0, eLpNorm_zero]
      · rw [ht, hR0]
        refine Eventually.of_forall fun y _ => ?_
        rw [ContinuousLinearMap.id_apply, sub_self, norm_zero]
        exact hε.le
    · obtain ⟨I, hI, hIb, hIlim⟩ := happ ht
      refine ⟨fun n => R t (I n), hIlim, fun r ε hε => ?_⟩
      have htr : (0 : ℝ) < t := NNReal.coe_pos.2 ht
      have h2 : Tendsto (fun n : ℕ => cp * ((n : ℝ) ^ 2 / t)) atTop atTop :=
        (((tendsto_pow_atTop two_ne_zero).comp hcast).atTop_div_const htr).const_mul_atTop hcp
      have h3 : Tendsto (fun n : ℕ => Cp * N * Real.exp (Cp * a - cp * ((n : ℝ) ^ 2 / t)))
          atTop (𝓝 0) := by
        have h4 := Real.tendsto_exp_atBot.comp
          (tendsto_atBot_add_const_left atTop (Cp * a) (tendsto_neg_atTop_atBot.comp h2))
        simpa only [Function.comp_def, ← sub_eq_add_neg, mul_zero] using h4.const_mul (Cp * N)
      filter_upwards [h3.eventually (ge_mem_nhds hε), hlarge (8 * (r + euclideanNorm x)),
        hlarge 1] with n hn1 hn2 hn3
      have hag : ∀ᵐ y ∂volume, euclideanNorm (y - 0) < (n : ℝ) → u n y = I n y := by
        filter_upwards [hu n, hI n] with y h1 h2 hy
        rw [h1 (hy.trans (lt_add_one _)), h2 hy]
      have h := hPW0 ht n N (lt_of_lt_of_le zero_lt_one hn3) hN0 (u n) (I n) hag (fun s hs => by
        filter_upwards [hdiff s hs R R (u n) (I n) (hbd s hs _ (hub n)) (hbd s hs _ (hIb n))]
          with y hy _
        exact hy)
      filter_upwards [h] with y hy hlt
      exact (hy (by linarith [htri y])).trans hn1
  exact comparison_limit x ρ _ _ U Gs hU hGs hweak v (fun n => R t (u n)) Z (R' t g) Gw
    hZ hv hzv hval hgrad hcau

/-! ### From the two comparisons to the bound of the statement -/

/-- If two functions are close almost everywhere near a point, their point values there, taken as
limits of averages, are close. -/
theorem norm_sub_le_of_averages (x : Vec d) {ρ E : ℝ} (hρ : 0 < ρ) (cinf value ux : ℂ)
    (U : Vec d → ℂ) (W : Lp ℂ 2 (volume : Measure (Vec d))) (r : ℕ → ℝ) (hr0 : ∀ k, 0 < r k)
    (hr1 : Tendsto r atTop (𝓝 0))
    (hU : ∀ S : Set (Vec d), IsCompact S → MemLp U 2 (volume.restrict S))
    (hUx : Tendsto (fun k => ⨍ y in openBall x (r k), U y) atTop (𝓝 ux))
    (hpv : HasPointValue (fun y => cinf + W y) x value)
    (hb : ∀ᵐ y ∂volume, euclideanNorm (y - x) < ρ → ‖U y - W y‖ ≤ E) :
    ‖ux + cinf - value‖ ≤ E := by
  have h1 : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hr1, Eventually.of_forall hr0⟩
  have h2 : Tendsto (fun k => ⨍ y in openBall x (r k), (cinf + W y)) atTop (𝓝 value) :=
    hpv.comp h1
  refine le_of_tendsto ((hUx.add_const cinf).sub h2).norm ?_
  filter_upwards [hr1.eventually (gt_mem_nhds hρ)] with k hk
  have hV0 : volume (openBall x (r k)) ≠ 0 := (volume_openBall_pos x (hr0 k)).ne'
  have hVt : volume (openBall x (r k)) ≠ ⊤ := (volume_openBall_lt_top x (r k)).ne
  have hfin : IsFiniteMeasure (volume.restrict (openBall x (r k))) :=
    isFiniteMeasure_restrict.2 hVt
  have hVr : 0 < volume.real (openBall x (r k)) := ENNReal.toReal_pos hV0 hVt
  have hUi : IntegrableOn U (openBall x (r k)) :=
    ((hU _ (isCompact_closedBall x (r k))).mono_measure
      (Measure.restrict_mono (openBall_subset_closedBall x (r k)) le_rfl)).integrable
      (by norm_num)
  have hWi : IntegrableOn (fun y => W y) (openBall x (r k)) :=
    ((Lp.memLp W).restrict _).integrable (by norm_num)
  have he : (⨍ y in openBall x (r k), U y) + cinf -
        (⨍ y in openBall x (r k), (cinf + W y)) =
      (volume.real (openBall x (r k)))⁻¹ • ∫ y in openBall x (r k), (U y - W y) := by
    rw [setAverage_eq, setAverage_eq, integral_add (integrable_const _) hWi, integral_sub hUi hWi,
      setIntegral_const, smul_add, smul_smul, inv_mul_cancel₀ hVr.ne', one_smul, smul_sub]
    ring
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hVr), inv_mul_le_iff₀ hVr, mul_comm]
  refine norm_setIntegral_le_of_norm_le_const_ae' (volume_openBall_lt_top x (r k)) ?_
  filter_upwards [hb] with y hy hmem
  exact hy (lt_trans hmem hk)

theorem add_le_exp_bound {P Q K Cp Cg cp cg c C A q v1 v2 : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hA : 0 ≤ A) (hq : 0 ≤ q) (hcp : c ≤ cp) (hcg : c ≤ cg) (h1 : K + Cp ≤ C) (h2 : Cg ≤ C)
    (hsum : P + Q ≤ C)
    (hv1 : v1 ≤ P * (Real.exp (K * A) * Real.exp (Cp * A - cp * q)))
    (hv2 : v2 ≤ Q * Real.exp (Cg * A - cg * q)) :
    v1 + v2 ≤ C * Real.exp (C * A - c * q) := by
  have e1 : Real.exp (K * A) * Real.exp (Cp * A - cp * q) ≤ Real.exp (C * A - c * q) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 := mul_le_mul_of_nonneg_right h1 hA
    have h4 := mul_le_mul_of_nonneg_right hcp hq
    linarith
  have e2 : Real.exp (Cg * A - cg * q) ≤ Real.exp (C * A - c * q) := by
    refine Real.exp_le_exp.2 ?_
    have h3 := mul_le_mul_of_nonneg_right h2 hA
    have h4 := mul_le_mul_of_nonneg_right hcg hq
    linarith
  calc v1 + v2
      ≤ P * Real.exp (C * A - c * q) + Q * Real.exp (C * A - c * q) :=
        add_le_add (hv1.trans (mul_le_mul_of_nonneg_left e1 hP))
          (hv2.trans (mul_le_mul_of_nonneg_left e2 hQ))
    _ = (P + Q) * Real.exp (C * A - c * q) := by ring
    _ ≤ C * Real.exp (C * A - c * q) := mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le

/-! ### The statement -/

/-- The bound for the derivatives of the coefficients up to order three. -/
private def jetBound (d : ℕ) (M : ℕ → ℝ) (F : ℝ) : ℝ :=
  |F| + ∑ n ∈ Finset.range (3 + 1), |M n| * Real.sqrt d ^ n

set_option maxHeartbeats 2000000 in
theorem localizedSolution_proved : LocalizedSolutionStatement := by
  intro d hd D χ hχ
  have : Fact (2 ≤ d) := ⟨hd⟩
  obtain ⟨C1, hC1, h1⟩ := uncenteredEndpoint_local_bound d hd D
  obtain ⟨C2, _, h2⟩ := localized_solution_bounds d hd D χ hχ
  obtain ⟨Λ, F₀, M, hΛ, hF₀, hae⟩ := reducedLaw_ae_bounds d D
  obtain ⟨M', hM'⟩ := localizedPair_smooth hχ M F₀
  obtain ⟨Cf, hCf, hfb⟩ := forward_bounded_data d hd Λ hΛ
  obtain ⟨Ct, hCt, htb⟩ := transpose_bounded_data d hd Λ hΛ
  obtain ⟨Cp, cp, hCp, hcp, hpw⟩ := pointwise_bound_difference_on_ball d hd Λ hΛ
  obtain ⟨Cq, cq, hCq, hcq, hqw⟩ := transpose_pointwise_bound_difference_on_ball d hd Λ hΛ
  obtain ⟨Cg, cg, hCg, hcg, hgd⟩ := gradient_difference_on_unit_ball d hd Λ hΛ
  obtain ⟨Ch, ch, hCh, hch, hhd⟩ := transpose_gradient_difference_on_unit_ball d hd Λ hΛ
  set H : ℝ := max (jetBound d M F₀) (jetBound d M' (F₀ + 1)) with hH
  have hjet (M : ℕ → ℝ) (F : ℝ) : 0 ≤ jetBound d M F :=
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun n _ => by positivity)
  have hH0 : 0 ≤ H := (hjet M F₀).trans (le_max_left _ _)
  set B : ℝ := (d + 4) * H + 4 with hB
  have hB0 : 0 ≤ B := by positivity
  set E : ℝ := (d * d + 8 * d) * (H * B) with hE
  have hE0 : 0 ≤ E := by positivity
  set K : ℝ := max Cf Ct with hK
  have hK0 : 0 < K := lt_max_of_lt_left hCf
  set T : ℝ := 2 * Cp * K * B + 2 * Cq * K * B + Cg * (B + E) + Ch * (B + E) with hT
  have hT1 : 0 ≤ 2 * Cp * K * B := by positivity
  have hT2 : 0 ≤ 2 * Cq * K * B := by positivity
  have hT3 : 0 ≤ Cg * (B + E) := by positivity
  have hT4 : 0 ≤ Ch * (B + E) := by positivity
  set C : ℝ := C1 + T + Cp + Cq + Cg + Ch + K with hC
  set c : ℝ := min (min cp cq) (min cg ch) with hc
  have hT0 : 0 ≤ T := by rw [hT]; linarith
  have hC0 : 0 < C := by rw [hC]; linarith
  have hc0 : 0 < c := lt_min (lt_min hcp hcq) (lt_min hcg hch)
  refine ⟨C, c, hC0, hc0, ?_⟩
  intro Q hQ β a μ hobs P Pdag hpair ν ζ hζ t
  obtain ⟨G, hG, hbound⟩ := h1 Q hQ β a μ hobs P Pdag hpair ν ζ hζ t
  set A : ℝ := ‖ζ‖ ^ 2 * (t : ℝ) with hA
  have hA0 : 0 ≤ A := mul_nonneg (sq_nonneg _) t.coe_nonneg
  have hmulA (r : ℝ) : r * ‖ζ‖ ^ 2 * (t : ℝ) = r * A := by rw [hA, mul_assoc]
  refine ⟨G, hG, ?_, ?_⟩
  · intro x
    filter_upwards [hbound x] with ω hω
    refine ⟨hω.1, hω.2.trans ?_⟩
    have hC1C : C1 ≤ C := by rw [hC]; linarith
    rw [hmulA, hmulA]
    exact mul_le_mul hC1C (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC1C hA0))
      (Real.exp_pos _).le hC0.le
  intro ρ hρ x
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  obtain ⟨value, hvm, hv⟩ := h2 Q hQ ν ζ hζ t ρ hρ x
  refine ⟨value, hvm, ?_⟩
  have := reducedLaw_probability Q
  set i0 : Fin d := firstDir hd with hi0
  have hPs : IsComplexEnvironmentSemigroup Q i0 ζ (P ζ) := hpair.forward ζ
  have hPt : IsComplexTransposeSemigroup Q (P ζ) (Pdag ζ) := hpair.transpose ζ
  -- the initial observable, the evolution which acts on it and the value at infinity
  obtain ⟨f, Rs, cinf, hend, hRs, hcinf, hf⟩ :
      ∃ (f : Lp ℂ 2 (reducedLaw Q))
        (Rs : Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)) (cinf : ℂ),
        uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t = Rs f ∧
        Rs = (if ν = .inr true then Pdag ζ t else P ζ t) ∧
        cinf = initialDatumAtInfinity hd ν ζ ∧
        ∀ᵐ ω ∂reducedLaw Q,
          (f - Lp.const 2 (reducedLaw Q) cinf : Lp ℂ 2 (reducedLaw Q)) ω =
            datumExcess hd ν ζ ω 0 := by
    have hsub (g : Lp ℂ 2 (reducedLaw Q)) (z : ℂ) : ∀ᵐ ω ∂reducedLaw Q,
        (g - Lp.const 2 (reducedLaw Q) z : Lp ℂ 2 (reducedLaw Q)) ω = g ω - z := by
      filter_upwards [Lp.coeFn_sub g (Lp.const 2 (reducedLaw Q) z),
        Lp.coeFn_const 2 (reducedLaw Q) z] with ω h1 h2
      rw [h1, Pi.sub_apply, h2, Function.const_apply]
    rcases ν with i | b
    · refine ⟨β i + ζ • a i0 i, P ζ t, initialDatumAtInfinity hd (.inl i) ζ, rfl,
        (ite_eq_right (by simp)).symm, rfl, ?_⟩
      filter_upwards [hsub (β i + ζ • a i0 i) (initialDatumAtInfinity hd (.inl i) ζ),
        Lp.coeFn_add (β i) (ζ • a i0 i), Lp.coeFn_smul ζ (a i0 i), hobs.drift i,
        hobs.coefficient i0 i] with ω h1 h2 h3 h4 h5
      rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, smul_eq_mul]
      rfl
    · cases b
      · refine ⟨ζ • μ, P ζ t, initialDatumAtInfinity hd (.inr false) ζ,
          (map_smul (P ζ t) ζ μ).symm, (ite_eq_right (by simp)).symm, rfl, ?_⟩
        filter_upwards [hsub (ζ • μ) (initialDatumAtInfinity hd (.inr false) ζ),
          Lp.coeFn_smul ζ μ, hobs.clock] with ω h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
        rfl
      · refine ⟨β i0, Pdag ζ t, initialDatumAtInfinity hd (.inr true) ζ, rfl,
          (ite_eq_left rfl).symm, rfl, ?_⟩
        filter_upwards [hsub (β i0) (initialDatumAtInfinity hd (.inr true) ζ),
          hobs.drift i0] with ω h1 h2
        rw [h1, h2]
        rfl
  set f0 : Lp ℂ 2 (reducedLaw Q) := f - Lp.const 2 (reducedLaw Q) cinf with hf0
  have hRc : Rs (Lp.const 2 (reducedLaw Q) cinf) = Lp.const 2 (reducedLaw Q) cinf := by
    by_cases hν : ν = .inr true
    · have h0 : cinf = 0 := by rw [hcinf, hν]; rfl
      rw [h0, map_zero, map_zero]
    · rw [hRs, ite_eq_right hν]
      exact hPs.map_const t cinf
  set u0 : Lp ℂ 2 (reducedLaw Q) := Rs f0 with hu0
  have hu0' : u0 = uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t -
      Lp.const 2 (reducedLaw Q) cinf := by
    rw [hu0, hf0, map_sub, hRc, hend]
  have hG0 : HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) u0 G := by
    rw [hu0']
    exact hasComplexHorizontalGradient_sub_const _ _ hG cinf
  have hue : ∀ᵐ ω ∂reducedLaw Q,
      uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t ω = u0 ω + cinf := by
    filter_upwards [Lp.coeFn_sub (uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t)
        (Lp.const 2 (reducedLaw Q) cinf),
      Lp.coeFn_const 2 (reducedLaw Q) cinf] with ω h3 h4
    rw [hu0', h3, Pi.sub_apply, h4, Function.const_apply, sub_add_cancel]
  have huex : ∀ᵐ ω ∂reducedLaw Q,
      uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t (translate x ω) =
        u0 (translate x ω) + cinf :=
    (measurePreserving_translate (reducedLaw Q) (reducedLaw_stationary Q) x).quasiMeasurePreserving.ae
      hue
  have horbit := Correctors.ae_ae_translate_of_ae (reducedLaw Q) (reducedLaw_stationary Q) hf
  obtain ⟨r, hr0, hr1, hleb⟩ :=
    ae_tendsto_average_orbit (reducedLaw Q) (reducedLaw_stationary Q) u0 x
  -- evolutions on almost every environment and the approximation of the stationary solution
  let : MeasurableSpace (Lp ℂ 2 (volume : Measure (Vec d))) := borel _
  obtain ⟨S, Sdag, hphys, _, hSm, hSdm⟩ := crudeEnergy_ae_exists_measurable_physical_pair Q i0 ζ
  set Rv : FieldPair d → ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Vec d)) :=
    fun ω => if ν = .inr true then Sdag ω else S ω with hRv
  obtain ⟨F, hF, happ⟩ : ∃ F : ℕ → FieldPair d → Lp ℂ 2 (volume : Measure (Vec d)),
      (∀ᵐ ω ∂reducedLaw Q, ∀ n, (F n ω : Vec d → ℂ) =ᵐ[volume]
        {z : Vec d | euclideanNorm (z - 0) ≤ (n : ℝ)}.indicator
          (fun z => f0 (translate z ω))) ∧
      (0 < t → ∀ᵐ ω ∂reducedLaw Q,
        (∀ n, Integrable (fun z => Real.exp (-euclideanSq z /
              (64 * (Real.exp (2 * D.ellipticity) * D.ellipticity) ^ 3)) ^ 2 *
            ‖u0 (translate z ω) - Rv ω t (F n ω) z‖ ^ 2) volume) ∧
          Tendsto (fun n => ∫ z, Real.exp (-euclideanSq z /
              (64 * (Real.exp (2 * D.ellipticity) * D.ellipticity) ^ 3)) ^ 2 *
            ‖u0 (translate z ω) - Rv ω t (F n ω) z‖ ^ 2) atTop (𝓝 0)) := by
    by_cases hν : ν = .inr true
    · obtain ⟨F, _, hF, hconv⟩ :=
        crudeEnergy_exists_transpose_cutoff_gaussian_approximation_allLp hPs hPt f0 S Sdag
          (hphys.mono fun _ h => h.2) hSdm
      refine ⟨F, hF, fun ht => ?_⟩
      have h := hconv (t : ℝ) _ (NNReal.coe_pos.2 ht) le_rfl
      simpa only [Real.toNNReal_coe, hu0, hRs, hRv, ite_eq_left hν] using h
    · obtain ⟨F, _, hF, hconv⟩ :=
        crudeEnergy_exists_forward_cutoff_gaussian_approximation_allLp hPs f0 S
          (hphys.mono fun _ h => h.1) hSm
      refine ⟨F, hF, fun ht => ?_⟩
      have h := hconv (t : ℝ) _ (NNReal.coe_pos.2 ht) le_rfl
      simpa only [Real.toNNReal_coe, hu0, hRs, hRv, ite_eq_right hν] using h
  have happ' : ∀ᵐ ω ∂reducedLaw Q, 0 < t →
      (∀ n, Integrable (fun z => Real.exp (-euclideanSq z /
            (64 * (Real.exp (2 * D.ellipticity) * D.ellipticity) ^ 3)) ^ 2 *
          ‖u0 (translate z ω) - Rv ω t (F n ω) z‖ ^ 2) volume) ∧
        Tendsto (fun n => ∫ z, Real.exp (-euclideanSq z /
            (64 * (Real.exp (2 * D.ellipticity) * D.ellipticity) ^ 3)) ^ 2 *
          ‖u0 (translate z ω) - Rv ω t (F n ω) z‖ ^ 2) atTop (𝓝 0) := by
    by_cases ht : 0 < t
    · exact (happ ht).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h ht
  have hL : 0 < 64 * (Real.exp (2 * D.ellipticity) * D.ellipticity) ^ 3 := by
    have := lt_of_lt_of_le zero_lt_one D.one_le_ellipticity
    positivity
  filter_upwards [hv, hae Q hQ, hphys, horbit, huex, hleb, hF, happ',
    (hG0.ae_spatial_test), ae_complex_orbit_memLp_on_all_compacts (reducedLaw Q)
      (reducedLaw_stationary Q) u0,
    ae_all_iff.2 (fun j => ae_complex_orbit_memLp_on_all_compacts (reducedLaw Q)
      (reducedLaw_stationary Q) (G j))]
    with ω hω ⟨hell, hsm, hentry, hclock⟩ hS horb hux hlb hFω happω htest hUm hGm
  obtain ⟨w, Gw, hw, hGw, hpv, _⟩ := hω
  refine ⟨w, Gw, hw, hGw, hpv, ?_⟩
  set ω' : FieldPair d := localizedPair χ ρ x ω with hω'
  have hell' : IsElliptic Λ ω'.1 := localizedPair_elliptic hχ hΛ hell ρ x
  have hsm' : IsSmoothWithBounds M' ω' := hM' ω hsm hentry hclock ρ hρ x
  obtain ⟨S', Sdag', g, hS', hSd', hg, hwt⟩ := hw
  -- derivative bounds for the coefficients and the data
  have hder (N : ℕ → ℝ) (F' : ℝ) (b : FieldPair d) (hb : IsSmoothWithBounds N b)
      (ha : ∀ y i j, |b.1 y i j| ≤ F') (hμ : ∀ y, |b.2 y| ≤ F') (hle : jetBound d N F' ≤ H) :
      (∀ i j, DerivBound 3 H (fun z => b.1 z i j)) ∧ DerivBound 3 H (fun z => b.2 z) := by
    have h := derivBound_of_smoothWithBounds N F' 3 b hb ha hμ
    exact ⟨fun i j => (h.1 i j).mono le_rfl hle, h.2.mono le_rfl hle⟩
  have hderω := hder M F₀ ω hsm hentry hclock (le_max_left _ _)
  have hdat (b : FieldPair d) (hb : IsSmoothWithBounds M' b)
      (hbe : (∀ y i j, |b.1 y i j| ≤ F₀ + 1) ∧ ∀ y, |b.2 y| ≤ F₀ + 1) :
      DerivBound 2 B (datumExcess hd ν ζ b) := by
    have h := hder M' (F₀ + 1) b hb hbe.1 hbe.2 (le_max_right _ _)
    exact derivBound_datumExcess hd ν hζ b h.1 h.2
  have hader : ∀ j k, DerivBound 1 H (fun z => ω.1 z j k) := fun j k =>
    (hderω.1 j k).mono (by norm_num) le_rfl
  have hader' : ∀ j k, DerivBound 1 H (fun z => ω'.1 z j k) := fun j k =>
    ((hder M' (F₀ + 1) ω' hsm' (localizedPair_entry_bound hχ hF₀ hentry hclock ρ x).1
      (localizedPair_entry_bound hχ hF₀ hentry hclock ρ x).2 (le_max_right _ _)).1 j k).mono
      (by norm_num) le_rfl
  -- the smooth compactly supported data for the field itself
  have hseq : ∀ n : ℕ, ∃ u V W : Lp ℂ 2 (volume : Measure (Vec d)),
      (u : Vec d → ℂ) =ᵐ[volume] datumExcess hd ν ζ (localizedPair χ ((n : ℝ) + 1) 0 ω) ∧
      (∀ᵐ y ∂volume, ‖u y‖ ≤ B) ∧ (∀ᵐ y ∂volume, ‖V y‖ ≤ E) ∧ (∀ᵐ y ∂volume, ‖W y‖ ≤ E) ∧
      IsPhysicalComplexGeneratorPair (fun y => ω.1 y) i0 ζ u V ∧
      IsPhysicalComplexTransposeGeneratorPair (fun y => ω.1 y) i0 ζ u W := by
    intro n
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact smooth_datum_pairs ω i0 hζ hsm.1.1 hader
      (hdat _ (hM' ω hsm hentry hclock _ hn 0)
        (localizedPair_entry_bound hχ hF₀ hentry hclock _ 0))
      (hasCompactSupport_datumExcess_localized hd ν ζ hχ (lt_of_lt_of_le zero_lt_one hn) 0 ω)
  choose un Vn Wn hun hunb hVnb hWnb hPn hPTn using hseq
  have hunD : ∀ n : ℕ, ∀ᵐ y ∂volume, euclideanNorm (y - 0) < (n : ℝ) + 1 →
      un n y = datumExcess hd ν ζ ω y := by
    intro n
    filter_upwards [hun n] with y hy hlt
    rw [hy]
    exact datumExcess_localizedPair hd ν ζ hχ (by positivity) 0 ω hlt
  -- the datum of the localized solution
  obtain ⟨g', Vg, Wg, hg'', hgb, hVgb, hWgb, hPg, hPTg⟩ :=
    smooth_datum_pairs ω' i0 hζ hsm'.1.1 hader'
      (hdat _ hsm' (localizedPair_entry_bound hχ hF₀ hentry hclock ρ x))
      (hasCompactSupport_datumExcess_localized hd ν ζ hχ hρ0 x ω)
  have hgg : g' = g := Lp.ext (hg''.trans hg.symm)
  rw [hgg] at hg'' hgb hPg hPTg
  have hgD : ∀ᵐ y ∂volume, euclideanNorm (y - x) < ρ → g y = datumExcess hd ν ζ ω y := by
    filter_upwards [hg''] with y hy hlt
    rw [hy]
    exact datumExcess_localizedPair hd ν ζ hχ hρ0 x ω hlt
  have hagree : ∀ y, euclideanNorm (y - x) < ρ → ω.1 y = ω'.1 y := fun y hy =>
    (localizedPair_eq_on_ball hχ hρ0 x ω hy).1.symm
  -- the stationary solution on the orbit of the environment
  have hf0D : ∀ᵐ z ∂(volume : Measure (Vec d)),
      f0 (translate z ω) = datumExcess hd ν ζ ω z := by
    filter_upwards [horb] with z hz
    rw [hz, datumExcess_translate, add_zero]
  have hf0b : ∀ᵐ z ∂(volume : Measure (Vec d)), ‖f0 (translate z ω)‖ ≤ B := by
    have hDb := derivBound_datumExcess hd ν hζ ω hderω.1 hderω.2
    filter_upwards [hf0D] with z hz
    rw [hz]
    exact hDb.norm_le z
  set U : Vec d → ℂ := fun y => u0 (translate y ω) with hUdef
  have hweak : ∀ (j : Fin d) (φ : Vec d → ℝ), IsSpatialTest univ φ →
      (∫ y, U y * (coordinateDerivative j φ y : ℂ)) =
        -∫ y, G j (translate y ω) * (φ y : ℂ) := htest
  have hI : 0 < t → ∃ I : ℕ → Lp ℂ 2 (volume : Measure (Vec d)),
      (∀ n : ℕ, ∀ᵐ y ∂volume, euclideanNorm (y - 0) < (n : ℝ) →
        I n y = datumExcess hd ν ζ ω y) ∧
      (∀ n, ∀ᵐ y ∂volume, ‖I n y‖ ≤ B) ∧
      ∀ T : Set (Vec d), IsCompact T →
        Tendsto (fun n => eLpNorm (fun y => Rv ω t (I n) y - U y) 2 (volume.restrict T))
          atTop (𝓝 0) := by
    intro ht
    refine ⟨fun n => F n ω, fun n => ?_, fun n => ?_, fun T hTc => ?_⟩
    · filter_upwards [hFω n, hf0D] with y h1 h2 hlt
      rw [h1, indicator_of_mem (by exact hlt.le), h2]
    · filter_upwards [hFω n, hf0b] with y h1 h2
      rw [h1]
      exact (norm_indicator_le_norm_self _ _).trans h2
    · set L : ℝ := 64 * (Real.exp (2 * D.ellipticity) * D.ellipticity) ^ 3 with hLdef
      obtain ⟨R, hR⟩ := hTc.isBounded.subset_closedBall 0
      set δ : ℝ := Real.exp (-((Real.sqrt d * R) ^ 2) / L) ^ 2 with hδ
      have hδ0 : 0 < δ := by positivity
      have hweight : ∀ y ∈ T, δ ≤ Real.exp (-euclideanSq y / L) ^ 2 := by
        intro y hy
        have h1 : ‖y‖ ≤ R := by simpa [dist_eq_norm] using hR hy
        have h2 : euclideanNorm y ≤ Real.sqrt d * R :=
          (euclideanNorm_le_sqrt_mul_norm y).trans
            (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
        have h3 : euclideanSq y = euclideanNorm y ^ 2 :=
          (Real.sq_sqrt (euclideanSq_nonneg_coords y)).symm
        have h4 : euclideanSq y ≤ (Real.sqrt d * R) ^ 2 := by
          rw [h3]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
        refine pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) 2
        exact div_le_div_of_nonneg_right (neg_le_neg h4) hL.le
      obtain ⟨hint, hlim⟩ := happω ht
      have hsq : ∀ n, eLpNorm (fun y => Rv ω t (F n ω) y - U y) 2 (volume.restrict T) ≤
          ENNReal.ofReal (Real.sqrt (δ⁻¹ * ∫ z, Real.exp (-euclideanSq z / L) ^ 2 *
            ‖u0 (translate z ω) - Rv ω t (F n ω) z‖ ^ 2)) := by
        intro n
        have hm : MemLp (fun y => Rv ω t (F n ω) y - U y) 2 (volume.restrict T) :=
          ((Lp.memLp (Rv ω t (F n ω))).restrict T).sub (hUm T hTc)
        have hnorm : eLpNorm (fun y => Rv ω t (F n ω) y - U y) 2 (volume.restrict T) =
            ENNReal.ofReal (Real.sqrt
              (∫ y in T, ‖Rv ω t (F n ω) y - U y‖ ^ 2)) := by
          rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
            Real.sqrt_eq_rpow]
          congr 2
          · exact integral_congr_ae (ae_of_all _ fun y => by norm_num)
          · norm_num
        rw [hnorm]
        refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
        rw [← integral_const_mul]
        have hi1 : IntegrableOn (fun y => ‖Rv ω t (F n ω) y - U y‖ ^ 2) T :=
          hm.norm.integrable_sq
        refine (setIntegral_mono_on hi1 (((hint n).const_mul δ⁻¹).integrableOn)
          hTc.measurableSet fun y hy => ?_).trans (setIntegral_le_integral
            ((hint n).const_mul δ⁻¹) (ae_of_all _ fun y => by positivity))
        rw [norm_sub_rev, ← mul_assoc]
        refine le_mul_of_one_le_left (sq_nonneg _) ?_
        rw [le_inv_mul_iff₀ hδ0, mul_one]
        exact hweight y hy
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ => zero_le) hsq
      have h := ENNReal.tendsto_ofReal ((hlim.const_mul δ⁻¹).sqrt)
      simpa using h
  have hU0 : t = 0 → U =ᵐ[volume] datumExcess hd ν ζ ω := by
    intro ht
    have h0 : u0 = f0 := by
      rw [hu0, hRs, ht]
      split
      · rw [hPt.zero hPs]
        rfl
      · rw [hPs.1]
        rfl
    filter_upwards [hf0D] with z hz
    rw [hUdef]
    simp only [h0, hz]
  -- the comparison, for the forward and for the transpose evolution
  set e : ℝ := Real.exp (K * A) with he
  have hbdd : ∀ (C' : ℝ), 0 < C' → C' ≤ K → ∀ s ≤ t, ∀ N : ℝ, 0 ≤ N →
      C' * Real.exp (C' * ‖ζ‖ ^ 2 * (s : ℝ)) * N ≤ K * e * N := by
    intro C' h0 hC' s hs N hN
    refine mul_le_mul_of_nonneg_right (mul_le_mul hC' (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      hK0.le) hN
    rw [mul_assoc, hA]
    exact mul_le_mul hC' (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) s.coe_nonneg) hK0.le
  have hell5 := s5Elliptic_of_isElliptic hΛ hell
  have hq : 0 ≤ ρ ^ 2 / (1 + (t : ℝ)) := by positivity
  -- the two comparisons give the bound of the statement
  have hfinish : ∀ (Cp cp Cg cg : ℝ), 0 < Cp → 0 < Cg → c ≤ cp → c ≤ cg →
      2 * Cp * K * B + Cg * (B + E) ≤ C → K + Cp ≤ C → Cg ≤ C →
      (∀ᵐ y ∂volume, euclideanNorm (y - x) < ρ / 8 →
        ‖U y - w t y‖ ≤ Cp * (2 * (K * e * B)) *
          Real.exp (Cp * A - cp * (ρ ^ 2 / (1 + t)))) →
      Real.sqrt (∫ y in openBall x 1, ∑ j, ‖G j (translate y ω) - Gw j y‖ ^ 2) ≤
        Cg * (B + E) * Real.exp (Cg * A - cg * (ρ ^ 2 / (1 + t))) →
      ‖uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t (translate x ω) - value ω‖ +
          Real.sqrt (∫ y in openBall x 1, ∑ j, ‖G j (translate y ω) - Gw j y‖ ^ 2) ≤
        C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ) - c * ρ ^ 2 / (1 + (t : ℝ))) := by
    intro Cp cp Cg cg hCp' hCg' hccp hccg hsum hCpK hCgC hvalue hgradient
    rw [hux, hmulA, mul_div_assoc]
    rw [← hcinf] at hpv
    have h1 := norm_sub_le_of_averages x (by positivity : 0 < ρ / 8) cinf (value ω)
      (u0 (translate x ω)) U (w t) r hr0 hr1 hUm hlb hpv hvalue
    refine add_le_exp_bound (P := 2 * Cp * K * B) (Q := Cg * (B + E)) (by positivity)
      (by positivity) hA0 hq hccp hccg hCpK hCgC hsum (h1.trans_eq ?_) hgradient
    rw [he]
    ring
  have hsumP : 2 * Cp * K * B + Cg * (B + E) ≤ C := by rw [hC, hT]; linarith
  have hsumQ : 2 * Cq * K * B + Ch * (B + E) ≤ C := by rw [hC, hT]; linarith
  have hKP : K + Cp ≤ C := by rw [hC]; linarith
  have hKQ : K + Cq ≤ C := by rw [hC]; linarith
  have hgC : Cg ≤ C := by rw [hC]; linarith
  have hhC : Ch ≤ C := by rw [hC]; linarith
  have hPmul (r : ℝ) : r * ‖ζ‖ ^ 2 * (t : ℝ) = r * A := hmulA r
  by_cases hν : ν = .inr true
  · have hwt' : w t = Sdag' t g := by
      rw [hwt t, hν]
    have hRvω : Rv ω = Sdag ω := ite_eq_left hν
    have h := realization_comparison x ρ hρ t (datumExcess hd ν ζ ω) (Sdag ω) Sdag'
      hS.2.1 hSd'.1
      (IsPhysicalComplexTransposeGeneratorPair (fun y => ω.1 y) i0 ζ)
      (IsPhysicalComplexTransposeGeneratorPair (fun y => ω'.1 y) i0 ζ)
      (fun f h hfh => by
        obtain ⟨G', hG', _⟩ := transposeGeneratorPair_semigroup hS.2 hfh t
        exact ⟨G', hG'⟩)
      A K B E hA0 hK0.le hB0 hE0
      (fun s hs f hf => by
        filter_upwards [htb ω.1 hell5 i0 ζ hζ (S ω) (Sdag ω) hS.2 s B hB0 f hf] with y hy
        exact hy.trans (hbdd Ct hCt (le_max_right _ _) s hs B hB0))
      (fun s hs f hf => by
        filter_upwards [htb ω'.1 (s5Elliptic_of_isElliptic hΛ hell') i0 ζ hζ S' Sdag' hSd' s B
          hB0 f hf] with y hy
        exact hy.trans (hbdd Ct hCt (le_max_right _ _) s hs B hB0))
      Cq cq Ch ch hCq hcq hCh hch
      (fun ht N hN f f' hff hbound' => by
        rw [← hPmul]
        exact hqw M M' ω ω' hell hell' hsm hsm' i0 ζ (S ω) (Sdag ω) S' Sdag' hS.1 hS.2 hS' hSd'
          x ρ N t hρ0 ht hN hagree f f' hff hbound')
      (fun ht σ N hσ hN f f' hff hbound' => by
        rw [← hPmul]
        exact hqw M M ω ω hell hell hsm hsm i0 ζ (S ω) (Sdag ω) (S ω) (Sdag ω) hS.1 hS.2 hS.1
          hS.2 0 σ N t hσ ht hN (fun _ _ => rfl) f f' hff hbound')
      (fun f f' k k' N hN hp hp' b1 b2 b3 b4 hff G1 G2 hG1 hG2 => by
        rw [← hPmul]
        exact hhd M M' ω ω' hell hell' hsm hsm' i0 ζ hζ (S ω) (Sdag ω) S' Sdag' hS.1 hS.2 hS'
          hSd' x ρ hρ0.le hagree f f' k k' N hN hp hp' b1 b2 b3 b4 hff t G1 G2 hG1 hG2)
      (fun σ hσ f f' k k' N hN hp hp' b1 b2 b3 b4 hff G1 G2 hG1 hG2 => by
        rw [← hPmul]
        exact hhd M M ω ω hell hell hsm hsm i0 ζ hζ (S ω) (Sdag ω) (S ω) (Sdag ω) hS.1 hS.2 hS.1
          hS.2 x σ hσ (fun _ _ => rfl) f f' k k' N hN hp hp' b1 b2 b3 b4 hff t G1 G2 hG1 hG2)
      un Wn hPTn hunD hunb hWnb g Wg hPTg hgD hgb hWgb U (fun j y => G j (translate y ω)) hUm
      (fun T' hT' j => hGm j T' hT') hweak (by rw [← hRvω]; exact hI) hU0 Gw (hwt' ▸ hGw)
    rw [← hwt'] at h
    exact hfinish Cq cq Ch ch hCq hCh
      (le_trans (min_le_left _ _) (min_le_right _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _)) hsumQ hKQ hhC h.1 h.2
  · have hwt' : w t = S' t g := by
      rw [hwt t]
      rcases ν with i | b
      · rfl
      · cases b
        · rfl
        · exact absurd rfl hν
    have hRvω : Rv ω = S ω := ite_eq_right hν
    have h := realization_comparison x ρ hρ t (datumExcess hd ν ζ ω) (S ω) S'
      hS.1.1 hS'.1
      (IsPhysicalComplexGeneratorPair (fun y => ω.1 y) i0 ζ)
      (IsPhysicalComplexGeneratorPair (fun y => ω'.1 y) i0 ζ)
      (fun f h hfh => by
        obtain ⟨G', hG', _⟩ := generatorPair_semigroup hS.1 hfh t
        exact ⟨G', hG'⟩)
      A K B E hA0 hK0.le hB0 hE0
      (fun s hs f hf => by
        filter_upwards [hfb ω.1 hell5 i0 ζ hζ (S ω) (Sdag ω) hS.1 hS.2 s B hB0 f hf] with y hy
        exact hy.trans (hbdd Cf hCf (le_max_left _ _) s hs B hB0))
      (fun s hs f hf => by
        filter_upwards [hfb ω'.1 (s5Elliptic_of_isElliptic hΛ hell') i0 ζ hζ S' Sdag' hS' hSd' s
          B hB0 f hf] with y hy
        exact hy.trans (hbdd Cf hCf (le_max_left _ _) s hs B hB0))
      Cp cp Cg cg hCp hcp hCg hcg
      (fun ht N hN f f' hff hbound' => by
        rw [← hPmul]
        exact hpw M M' ω ω' hell hell' hsm hsm' i0 ζ (S ω) (Sdag ω) S' Sdag' hS.1 hS.2 hS' hSd'
          x ρ N t hρ0 ht hN hagree f f' hff hbound')
      (fun ht σ N hσ hN f f' hff hbound' => by
        rw [← hPmul]
        exact hpw M M ω ω hell hell hsm hsm i0 ζ (S ω) (Sdag ω) (S ω) (Sdag ω) hS.1 hS.2 hS.1
          hS.2 0 σ N t hσ ht hN (fun _ _ => rfl) f f' hff hbound')
      (fun f f' k k' N hN hp hp' b1 b2 b3 b4 hff G1 G2 hG1 hG2 => by
        rw [← hPmul]
        exact hgd M M' ω ω' hell hell' hsm hsm' i0 ζ hζ (S ω) (Sdag ω) S' Sdag' hS.1 hS.2 hS'
          hSd' x ρ hρ0.le hagree f f' k k' N hN hp hp' b1 b2 b3 b4 hff t G1 G2 hG1 hG2)
      (fun σ hσ f f' k k' N hN hp hp' b1 b2 b3 b4 hff G1 G2 hG1 hG2 => by
        rw [← hPmul]
        exact hgd M M ω ω hell hell hsm hsm i0 ζ hζ (S ω) (Sdag ω) (S ω) (Sdag ω) hS.1 hS.2 hS.1
          hS.2 x σ hσ (fun _ _ => rfl) f f' k k' N hN hp hp' b1 b2 b3 b4 hff t G1 G2 hG1 hG2)
      un Vn hPn hunD hunb hVnb g Vg hPg hgD hgb hVgb U (fun j y => G j (translate y ω)) hUm
      (fun T' hT' j => hGm j T' hT') hweak (by rw [← hRvω]; exact hI) hU0 Gw (hwt' ▸ hGw)
    rw [← hwt'] at h
    exact hfinish Cp cp Cg cg hCp hCg
      (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_left _ _)) hsumP hKP hgC h.1 h.2

end EinsteinFull.Dec19
