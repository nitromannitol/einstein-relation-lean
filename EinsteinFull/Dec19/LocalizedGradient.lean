import EinsteinFull.Dec19.StaticCaccioppoli
import EinsteinFull.Dec19.LocalizedDerivatives
import EinsteinFull.Dec19.SmoothGeneratorPairs

/-!
# Sup and gradient bounds for the evolution of the localized field

The datum lies in the domain of the generator and its image is bounded. The semigroup maps both
to bounded functions, so the static gradient inequality applies at every time.
-/

open MeasureTheory Filter
open scoped Topology NNReal ENNReal BigOperators

namespace EinsteinFull.Dec19

open EinsteinRelation

variable {d : ℕ}

/-- The entries and the second component of the localized field are bounded. -/
theorem localizedPair_entry_bound {χ : C(Vec d, ℝ)} (hχ : IsUnitCutoff χ) {F₀ : ℝ}
    (hF₀ : 0 ≤ F₀) {ω : FieldPair d} (ha : ∀ y i j, |ω.1 y i j| ≤ F₀) (hμ : ∀ y, |ω.2 y| ≤ F₀)
    (ρ : ℝ) (x : Vec d) :
    (∀ y i j, |(localizedPair χ ρ x ω).1 y i j| ≤ F₀ + 1) ∧
      ∀ y, |(localizedPair χ ρ x ω).2 y| ≤ F₀ + 1 := by
  set χc : C(Vec d, ℝ) := locCutoff χ ρ x with hχc
  have hs : ∀ y, 0 ≤ χc y ∧ χc y ≤ 1 := fun y => hχ.mem_unit _
  constructor
  · intro y i j
    have hone : |(1 : Mat d) i j| ≤ 1 := by
      rw [Matrix.one_apply]
      split <;> simp
    have hval : (localizedPair χ ρ x ω).1 y i j =
        χc y * ω.1 y i j + (1 - χc y) * (1 : Mat d) i j := rfl
    rw [hval]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (hs y).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hs y).2).trans (ha y i j)
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hs y).2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hs y).1])).trans hone
  · intro y
    have hval : (localizedPair χ ρ x ω).2 y = χc y * ω.2 y + (1 - χc y) := rfl
    rw [hval]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (hs y).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hs y).2).trans (hμ y)
    · rw [abs_of_nonneg (sub_nonneg.2 (hs y).2)]
      linarith [(hs y).1]

/-- For the localized field the datum minus its value at infinity has compact support. -/
theorem hasCompactSupport_datumExcess_localized (hd : 2 ≤ d) (ν : EndpointIndex d) (ζ : ℂ)
    {χ : C(Vec d, ℝ)} (hχ : IsUnitCutoff χ) {ρ : ℝ} (hρ : 0 < ρ) (x : Vec d) (ω : FieldPair d) :
    HasCompactSupport (datumExcess hd ν ζ (localizedPair χ ρ x ω)) := by
  refine HasCompactSupport.intro (isCompact_closedBall x (2 * ρ)) fun y hy => ?_
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
  refine datumExcess_eq_zero hd ν ζ ?_
  filter_upwards [locCutoff_eventually_zero hχ hρ
    (hy.le.trans (norm_le_euclideanNorm_vec _))] with z hz
  set χc : C(Vec d, ℝ) := locCutoff χ ρ x with hχc
  have hz' : χc z = 0 := hz
  constructor
  · change χc z • ω.1 z + (1 - χc z) • (1 : Mat d) = 1
    rw [hz']
    simp
  · change χc z * ω.2 z + (1 - χc z) = 1
    rw [hz']
    simp

/-- Sup bound and gradient bound on unit balls for the evolution of a smooth field whose datum has
compact support. -/
theorem spatial_evolution_gradient (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) (M : ℕ → ℝ) (F : ℝ)
    (χ : C(Vec d, ℝ)) (hχ : IsUnitCutoff χ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ b : FieldPair d, IsElliptic Λ b.1 → IsSmoothWithBounds M b →
      (∀ y i j, |b.1 y i j| ≤ F) → (∀ y, |b.2 y| ≤ F) →
    ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 4 → HasCompactSupport (datumExcess hd ν ζ b) →
    ∀ w : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)), IsSpatialEvolution hd b ν ζ w →
    ∀ t : ℝ≥0,
      (∀ᵐ y ∂volume, ‖w t y‖ ≤ C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ))) ∧
      ∃ G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
        IsPhysicalH1Graph volume (Or.inl rfl) (w t) G ∧
        ∀ x₀ : Vec d, Real.sqrt (∫ y in openBall x₀ 1, ∑ j, ‖G j y‖ ^ 2) ≤
          C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) := by
  obtain ⟨CF, hCF, hfwd⟩ := forward_bounded_data d hd Λ hΛ
  obtain ⟨CT, hCT, htr⟩ := transpose_bounded_data d hd Λ hΛ
  obtain ⟨CS, hCS, hcac⟩ := static_caccioppoli d Λ hΛ χ hχ
  obtain ⟨CS', hCS', hcac'⟩ := static_caccioppoli_transpose d Λ hΛ χ hχ
  set H : ℝ := |F| + ∑ n ∈ Finset.range (3 + 1), |M n| * Real.sqrt d ^ n with hH
  have hH0 : 0 ≤ H :=
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun n _ => by positivity)
  set B : ℝ := (d + 4) * H + 4 with hB
  have hB0 : 0 ≤ B := by positivity
  set E : ℝ := (d * d + 8 * d) * (H * B) with hE
  have hE0 : 0 ≤ E := by positivity
  set K : ℝ := max CF CT with hK
  have hK0 : 0 < K := lt_max_of_lt_left hCF
  set S0 : ℝ := Real.sqrt (max CS CS') with hS0
  have hS00 : 0 ≤ S0 := Real.sqrt_nonneg _
  set C : ℝ := K + K * B + S0 * (K * (B + E)) with hC
  have hBE : 0 ≤ S0 * (K * (B + E)) :=
    mul_nonneg hS00 (mul_nonneg hK0.le (add_nonneg hB0 hE0))
  have hKB : 0 ≤ K * B := mul_nonneg hK0.le hB0
  have hC0 : 0 < C := by rw [hC]; linarith
  refine ⟨C, hC0, fun b hell hsm ha hμ ν ζ hζ hcs w hw t => ?_⟩
  obtain ⟨S, Sdag, g, hS, hSd, hg, hwt⟩ := hw
  have hg' : (g : Vec d → ℂ) =ᵐ[volume] datumExcess hd ν ζ b := hg
  have hbS5 : ∀ y, S5Elliptic (b.1 y) Λ := s5Elliptic_of_isElliptic hΛ hell
  have hac : ∀ j k, Continuous (fun x => b.1 x j k) := fun j k => (hsm.1.1 j k).continuous
  have hder := derivBound_of_smoothWithBounds M F 3 b hsm ha hμ
  have hdat : DerivBound 2 B (datumExcess hd ν ζ b) :=
    derivBound_datumExcess hd ν hζ b hder.1 hder.2
  have hader : ∀ j k, DerivBound 1 H (fun z => b.1 z j k) := fun j k =>
    (hder.1 j k).mono (by norm_num) le_rfl
  obtain ⟨u, V, W, hu, hV, hW, hpair, hpairT⟩ :=
    physical_generator_pairs_of_smooth_compact (fun y => b.1 y) (fun j k => hsm.1.1 j k)
      (firstDir hd) ζ _ hdat.1 hcs
  have hug : u = g := Lp.ext (hu.trans hg'.symm)
  rw [hug] at hpair hpairT
  have hgb : ∀ᵐ y ∂volume, ‖g y‖ ≤ B := by
    filter_upwards [hg'] with y hy
    rw [hy]
    exact hdat.norm_le y
  have hVb : ∀ᵐ y ∂volume, ‖V y‖ ≤ E := by
    filter_upwards [hV] with y hy
    rw [hy]
    refine (norm_forward_expression_le (fun z => b.1 z) (firstDir hd) hζ hader hdat y).trans ?_
    rw [hE]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hH0 hB0)
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hWb : ∀ᵐ y ∂volume, ‖W y‖ ≤ E := by
    filter_upwards [hW] with y hy
    rw [hy]
    exact norm_transpose_expression_le (fun z => b.1 z) (firstDir hd) hζ hader hdat y
  set z : ℝ := ‖ζ‖ ^ 2 * (t : ℝ) with hz
  have hz0 : 0 ≤ z := mul_nonneg (sq_nonneg _) t.coe_nonneg
  have hexp : ∀ r : ℝ, r ≤ C → Real.exp (r * ‖ζ‖ ^ 2 * (t : ℝ)) ≤ Real.exp (C * z) := by
    intro r hr
    rw [mul_assoc]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hr hz0)
  have hKC : K ≤ C := by rw [hC]; linarith
  have hCexp : C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) = C * Real.exp (C * z) := by
    rw [mul_assoc C]
  rw [hCexp]
  set e : ℝ := Real.exp (K * ‖ζ‖ ^ 2 * (t : ℝ)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have heC : e ≤ Real.exp (C * z) := hexp K hKC
  have hmono : ∀ (C' D : ℝ), 0 < C' → C' ≤ K → 0 ≤ D →
      C' * Real.exp (C' * ‖ζ‖ ^ 2 * (t : ℝ)) * D ≤ K * e * D := by
    intro C' D h0 h1 hD
    have h2 : Real.exp (C' * ‖ζ‖ ^ 2 * (t : ℝ)) ≤ e := Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) t.coe_nonneg)
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.exp_pos _).le hK0.le) hD
  have hfin : ∀ v V' : Lp ℂ 2 (volume : Measure (Vec d)),
      (∀ᵐ y ∂volume, ‖v y‖ ≤ K * e * B) → (∀ᵐ y ∂volume, ‖V' y‖ ≤ K * e * E) →
      (∀ x₀ : Vec d, ∀ N : ℝ, 0 ≤ N → (∀ᵐ y ∂volume, y ∈ openBall x₀ 2 → ‖v y‖ ≤ N) →
        (∀ᵐ y ∂volume, y ∈ openBall x₀ 2 → ‖V' y‖ ≤ N) →
        ∃ G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
          IsPhysicalH1Graph volume (Or.inl rfl) v G ∧
          (∫ y in openBall x₀ 1, ∑ j, ‖G j y‖ ^ 2) ≤ max CS CS' * N ^ 2) →
      (∀ᵐ y ∂volume, ‖v y‖ ≤ C * Real.exp (C * z)) ∧
      ∀ x₀ : Vec d, ∃ G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
        IsPhysicalH1Graph volume (Or.inl rfl) v G ∧
        Real.sqrt (∫ y in openBall x₀ 1, ∑ j, ‖G j y‖ ^ 2) ≤ C * Real.exp (C * z) := by
    intro v V' hv hV' hgrad
    constructor
    · filter_upwards [hv] with y hy
      refine hy.trans ?_
      rw [mul_right_comm]
      exact mul_le_mul (by rw [hC]; linarith) heC he0 hC0.le
    · intro x₀
      set N : ℝ := K * e * (B + E) with hN
      have hN0 : 0 ≤ N := mul_nonneg (mul_nonneg hK0.le he0) (add_nonneg hB0 hE0)
      have hKe : 0 ≤ K * e := mul_nonneg hK0.le he0
      obtain ⟨G, hG, hint⟩ := hgrad x₀ N hN0
        (hv.mono fun y hy _ => hy.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE0) hKe))
        (hV'.mono fun y hy _ => hy.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hB0) hKe))
      refine ⟨G, hG, ?_⟩
      have h1 : Real.sqrt (∫ y in openBall x₀ 1, ∑ j, ‖G j y‖ ^ 2) ≤ S0 * N := by
        refine (Real.sqrt_le_sqrt hint).trans_eq ?_
        rw [Real.sqrt_mul (le_max_of_le_left hCS.le), Real.sqrt_sq hN0]
      refine h1.trans ?_
      have h2 : S0 * N = S0 * (K * (B + E)) * e := by rw [hN]; ring
      rw [h2]
      exact mul_le_mul (by rw [hC]; linarith) heC he0 hC0.le
  have hforward : (∀ᵐ y ∂volume, ‖(S t g) y‖ ≤ C * Real.exp (C * z)) ∧
      ∀ x₀ : Vec d, ∃ G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
        IsPhysicalH1Graph volume (Or.inl rfl) (S t g) G ∧
        Real.sqrt (∫ y in openBall x₀ 1, ∑ j, ‖G j y‖ ^ 2) ≤ C * Real.exp (C * z) := by
    refine hfin (S t g) (S t V) ?_ ?_ fun x₀ N hN hb1 hb2 => ?_
    · filter_upwards [hfwd b.1 hbS5 (firstDir hd) ζ hζ S Sdag hS hSd t B hB0 g hgb] with y hy
      exact hy.trans (hmono CF B hCF (le_max_left _ _) hB0)
    · filter_upwards [hfwd b.1 hbS5 (firstDir hd) ζ hζ S Sdag hS hSd t E hE0 V hVb] with y hy
      exact hy.trans (hmono CF E hCF (le_max_left _ _) hE0)
    · obtain ⟨G, hG, hint⟩ := hcac _ hell hac (firstDir hd) ζ hζ _ _
        (generatorPair_semigroup hS hpair t) x₀ N hN hb1 hb2
      exact ⟨G, hG, hint.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  have htranspose : (∀ᵐ y ∂volume, ‖(Sdag t g) y‖ ≤ C * Real.exp (C * z)) ∧
      ∀ x₀ : Vec d, ∃ G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
        IsPhysicalH1Graph volume (Or.inl rfl) (Sdag t g) G ∧
        Real.sqrt (∫ y in openBall x₀ 1, ∑ j, ‖G j y‖ ^ 2) ≤ C * Real.exp (C * z) := by
    refine hfin (Sdag t g) (Sdag t W) ?_ ?_ fun x₀ N hN hb1 hb2 => ?_
    · filter_upwards [htr b.1 hbS5 (firstDir hd) ζ hζ S Sdag hSd t B hB0 g hgb] with y hy
      exact hy.trans (hmono CT B hCT (le_max_right _ _) hB0)
    · filter_upwards [htr b.1 hbS5 (firstDir hd) ζ hζ S Sdag hSd t E hE0 W hWb] with y hy
      exact hy.trans (hmono CT E hCT (le_max_right _ _) hE0)
    · obtain ⟨G, hG, hint⟩ := hcac' _ hell hac (firstDir hd) ζ hζ _ _
        (transposeGeneratorPair_semigroup hSd hpairT t) x₀ N hN hb1 hb2
      exact ⟨G, hG, hint.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
  have hone : ∀ v : Lp ℂ 2 (volume : Measure (Vec d)),
      ((∀ᵐ y ∂volume, ‖v y‖ ≤ C * Real.exp (C * z)) ∧
        ∀ x₀ : Vec d, ∃ G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
          IsPhysicalH1Graph volume (Or.inl rfl) v G ∧
          Real.sqrt (∫ y in openBall x₀ 1, ∑ j, ‖G j y‖ ^ 2) ≤ C * Real.exp (C * z)) →
      (∀ᵐ y ∂volume, ‖v y‖ ≤ C * Real.exp (C * z)) ∧
        ∃ G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)),
          IsPhysicalH1Graph volume (Or.inl rfl) v G ∧
          ∀ x₀ : Vec d, Real.sqrt (∫ y in openBall x₀ 1, ∑ j, ‖G j y‖ ^ 2) ≤
            C * Real.exp (C * z) := by
    intro v hv
    obtain ⟨G, hG, -⟩ := hv.2 0
    refine ⟨hv.1, G, hG, fun x₀ => ?_⟩
    obtain ⟨G', hG', hb⟩ := hv.2 x₀
    rwa [physicalH1Graph_gradient_unique volume (Or.inl rfl) v G G' hG hG']
  rw [hwt t]
  rcases ν with i | q
  · exact hone _ hforward
  · cases q
    · exact hone _ hforward
    · exact hone _ htranspose

/-- The localized solution: it exists, its value at the centre is measurable for the field in the
ball of radius `2ρ`, and the value and the gradient on the unit ball are bounded. -/
theorem localized_solution_bounds (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) (χ : C(Vec d, ℝ))
    (hχ : IsUnitCutoff χ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Q : EnvironmentLaw d D.ellipticity D.dependenceRange, HasSmoothBounds D Q →
    ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 4 → ∀ t : ℝ≥0, ∀ ρ : ℝ, 1 ≤ ρ → ∀ x : Vec d,
      ∃ value : FieldPair d → ℂ,
        @Measurable _ _ (localSigma (openBall x (2 * ρ))) inferInstance value ∧
        ∀ᵐ ω ∂reducedLaw Q, ∃ (w : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)))
          (Gw : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
          IsSpatialEvolution hd (localizedPair χ ρ x ω) ν ζ w ∧
          IsPhysicalH1Graph volume (Or.inl rfl) (w t) Gw ∧
          HasPointValue (fun y => initialDatumAtInfinity hd ν ζ + w t y) x (value ω) ∧
          ‖value ω‖ + Real.sqrt (∫ y in openBall x 1, ∑ j, ‖Gw j y‖ ^ 2) ≤
            C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) := by
  obtain ⟨Λ, F₀, M, hΛ, hF₀, hae⟩ := reducedLaw_ae_bounds d D
  obtain ⟨M', hM'⟩ := localizedPair_smooth hχ M F₀
  obtain ⟨C₁, hC₁, hpoint⟩ := localized_point_value d hd D χ hχ
  obtain ⟨C₂, hC₂, hgrad⟩ := spatial_evolution_gradient d hd Λ hΛ M' (F₀ + 1) χ hχ
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun Q hQ ν ζ hζ t ρ hρ x => ?_⟩
  obtain ⟨value, hvm, hv⟩ := hpoint Q hQ ν ζ hζ t ρ hρ x
  refine ⟨value, hvm, ?_⟩
  filter_upwards [hv, hae Q hQ] with ω hω ⟨hell, hsm, ha, hμ⟩
  obtain ⟨w, hw, hval, -, hvb⟩ := hω
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hb := localizedPair_entry_bound hχ hF₀ ha hμ ρ x
  obtain ⟨-, G, hG, hGb⟩ := hgrad _ (localizedPair_elliptic hχ hΛ hell ρ x)
    (hM' ω hsm ha hμ ρ hρ x) hb.1 hb.2 ν ζ hζ
    (hasCompactSupport_datumExcess_localized hd ν ζ hχ hρ0 x ω) w hw t
  refine ⟨w, G, hw, hG, hval, ?_⟩
  have hz : 0 ≤ ‖ζ‖ ^ 2 * (t : ℝ) := mul_nonneg (sq_nonneg _) t.coe_nonneg
  have hexp : ∀ r : ℝ, r ≤ C₁ + C₂ →
      Real.exp (r * ‖ζ‖ ^ 2 * (t : ℝ)) ≤ Real.exp ((C₁ + C₂) * ‖ζ‖ ^ 2 * (t : ℝ)) := by
    intro r hr
    rw [mul_assoc, mul_assoc]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hr hz)
  rw [add_mul]
  exact add_le_add
    (hvb.trans (mul_le_mul_of_nonneg_left (hexp C₁ (le_add_of_nonneg_right hC₂.le)) hC₁.le))
    ((hGb x).trans (mul_le_mul_of_nonneg_left (hexp C₂ (le_add_of_nonneg_left hC₁.le)) hC₂.le))

end EinsteinFull.Dec19

#print axioms EinsteinFull.Dec19.spatial_evolution_gradient
#print axioms EinsteinFull.Dec19.localized_solution_bounds
