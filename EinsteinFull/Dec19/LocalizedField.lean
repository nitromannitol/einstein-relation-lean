import EinsteinFull.Dec19.Definitions
import EinsteinFull.Blueprint.Foundation.Proofs.ReducedBounds
import EinsteinFull.Blueprint.Foundation.Proofs.ReducedDerivatives
import EinsteinFull.Calculus.C4PhysicalLocalEnergy
import EinsteinFull.Calculus.S4ReducedCoefficientSupport
import EinsteinFull.Calculus.S5EnergySupport

/-!
# The localized field

The field cut off at distance of order `ρ` around a point has ellipticity, size and derivative
bounds which do not depend on `ρ ≥ 1` or on the point.
-/

open MeasureTheory Filter
open scoped Topology NNReal ENNReal BigOperators

namespace EinsteinFull.Dec19

open EinsteinRelation

variable {d : ℕ}

/-- The cutoff of scale `ρ` around `x`. -/
noncomputable def locCutoff (χ : C(Vec d, ℝ)) (ρ : ℝ) (x : Vec d) : C(Vec d, ℝ) :=
  ⟨fun y => χ (ρ⁻¹ • (y - x)),
    χ.continuous.comp ((continuous_id.sub continuous_const).const_smul ρ⁻¹)⟩

theorem locCutoff_apply (χ : C(Vec d, ℝ)) (ρ : ℝ) (x y : Vec d) :
    locCutoff χ ρ x y = χ (ρ⁻¹ • (y - x)) := rfl

theorem localizedPair_eq_retained (χ : C(Vec d, ℝ)) (ρ : ℝ) (x : Vec d) (ω : FieldPair d) :
    localizedPair χ ρ x ω = ForcedLocality.retainedPair (locCutoff χ ρ x) ω := rfl

theorem norm_le_euclideanNorm_vec (v : Vec d) : ‖v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs]
    exact abs_apply_le_euclideanNorm v i

theorem euclideanNorm_smul_vec (c : ℝ) (v : Vec d) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  have h : euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
    unfold euclideanSq dot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Pi.smul_apply, smul_eq_mul]
      ring
  unfold euclideanNorm
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- The cutoff of scale `ρ` vanishes on a neighbourhood of every point at distance at least
`2ρ` from the centre. -/
theorem locCutoff_eventually_zero {χ : C(Vec d, ℝ)} (hχ : IsUnitCutoff χ) {ρ : ℝ} (hρ : 0 < ρ)
    {x y : Vec d} (hy : 2 * ρ ≤ euclideanNorm (y - x)) :
    ∀ᶠ z in 𝓝 y, locCutoff χ ρ x z = 0 := by
  have hout : ρ⁻¹ • (y - x) ∉ tsupport (χ : Vec d → ℝ) := by
    intro h
    have h2 : euclideanNorm (ρ⁻¹ • (y - x)) < 2 := hχ.tsupport_subset h
    rw [euclideanNorm_smul_vec, abs_of_pos (inv_pos.2 hρ), inv_mul_eq_div, div_lt_iff₀ hρ] at h2
    exact absurd h2 (not_lt.2 hy)
  have hcont : Continuous (fun z : Vec d => ρ⁻¹ • (z - x)) :=
    (continuous_id.sub continuous_const).const_smul ρ⁻¹
  exact (hcont.tendsto y).eventually (notMem_tsupport_iff_eventuallyEq.1 hout)

theorem locCutoff_eq_zero {χ : C(Vec d, ℝ)} (hχ : IsUnitCutoff χ) {ρ : ℝ} (hρ : 0 < ρ)
    (x y : Vec d) (hy : y ∉ openBall x (2 * ρ)) : locCutoff χ ρ x y = 0 :=
  (locCutoff_eventually_zero hχ hρ (not_lt.1 hy)).self_of_nhds

theorem unitCutoff_hasCompactSupport {χ : C(Vec d, ℝ)} (hχ : IsUnitCutoff χ) :
    HasCompactSupport (χ : Vec d → ℝ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) 2) fun z hz => ?_
  refine image_eq_zero_of_notMem_tsupport fun h => hz ?_
  have h2 : euclideanNorm z < 2 := hχ.tsupport_subset h
  rw [mem_closedBall_zero_iff]
  exact (norm_le_euclideanNorm_vec z).trans h2.le

/-- Every derivative of the cutoff of scale `ρ ≥ 1` is bounded, uniformly in `ρ` and the
centre. -/
theorem locCutoff_iteratedFDeriv_bound {χ : C(Vec d, ℝ)} (hχ : IsUnitCutoff χ) :
    ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧ ∀ (k : ℕ) (ρ : ℝ), 1 ≤ ρ → ∀ x y : Vec d,
      ‖iteratedFDeriv ℝ k (locCutoff χ ρ x : Vec d → ℝ) y‖ ≤ K k := by
  have hb : ∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k (χ : Vec d → ℝ) z‖ ≤ C := fun k =>
    ((unitCutoff_hasCompactSupport hχ).iteratedFDeriv k).exists_bound_of_continuous
      (hχ.smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose K hK using hb
  have hK0 : ∀ k, 0 ≤ K k := fun k => (norm_nonneg _).trans (hK k 0)
  refine ⟨K, hK0, fun k ρ hρ x y => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hg : ContDiff ℝ k (fun z : Vec d => χ (ρ⁻¹ • z)) :=
    (hχ.smooth.of_le (by exact_mod_cast le_top)).comp (contDiff_id.const_smul ρ⁻¹)
  have h1 : (locCutoff χ ρ x : Vec d → ℝ) = fun z => (fun w => χ (ρ⁻¹ • w)) (z + -x) := by
    funext z
    rw [locCutoff_apply, sub_eq_add_neg]
  rw [h1, congrFun (iteratedFDeriv_comp_add_right' (𝕜 := ℝ) (f := fun w => χ (ρ⁻¹ • w)) k (-x)) y,
    congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (f := (χ : Vec d → ℝ)) (i := k) ρ⁻¹
      (hχ.smooth.of_le (by exact_mod_cast le_top))) (y + -x), norm_smul, norm_pow,
    Real.norm_of_nonneg (inv_nonneg.2 hρ0.le)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (inv_nonneg.2 hρ0.le) (inv_le_one_of_one_le₀ hρ))).trans (hK k _)

/-- Derivatives of `ψ (f - c) + c`, from bounds of the derivatives of `ψ` and `f`. -/
theorem cutoff_combination_deriv_bound {ψ f : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {c : ℝ} (hc : |c| ≤ 1) {K F : ℕ → ℝ} (hK0 : ∀ k, 0 ≤ K k)
    (hK : ∀ k y, ‖iteratedFDeriv ℝ k ψ y‖ ≤ K k) (hF0 : ∀ y, |f y| ≤ F 0)
    (hF : ∀ k, 1 ≤ k → ∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ F k) {k : ℕ} (hk : 1 ≤ k) (y : Vec d) :
    ‖iteratedFDeriv ℝ k (fun z => ψ z * (f z - c) + c) y‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * K i * (F (k - i) + 1) := by
  have htop : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun z => f z - c) := hf.sub contDiff_const
  have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun z => ψ z * (f z - c)) := hψ.mul hg
  have h1 : iteratedFDeriv ℝ k (fun z => ψ z * (f z - c) + c) y =
      iteratedFDeriv ℝ k (fun z => ψ z * (f z - c)) y := by
    have hsplit : (fun z => ψ z * (f z - c) + c) = (fun z => ψ z * (f z - c)) + fun _ => c := rfl
    rw [hsplit, iteratedFDeriv_add_apply (hmul.of_le htop).contDiffAt contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : k ≠ 0)]
    simp
  rw [h1]
  refine (norm_iteratedFDeriv_mul_le hψ hg y htop).trans (Finset.sum_le_sum fun i _ => ?_)
  have hbound : ‖iteratedFDeriv ℝ (k - i) (fun z => f z - c) y‖ ≤ F (k - i) + 1 := by
    rcases Nat.eq_zero_or_pos (k - i) with h0 | h0
    · rw [h0, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (hF0 y) hc)
    · have h2 : iteratedFDeriv ℝ (k - i) (fun z => f z - c) y =
          iteratedFDeriv ℝ (k - i) f y := by
        have hle : ((k - i : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
          (Nat.cast_le.2 (Nat.sub_le k i)).trans htop
        have hsplit : (fun z => f z - c) = f + fun _ => -c := funext fun z => sub_eq_add_neg _ _
        rw [hsplit, iteratedFDeriv_add_apply (hf.of_le hle).contDiffAt contDiffAt_const,
          iteratedFDeriv_const_of_ne (by omega : k - i ≠ 0)]
        simp
      rw [h2]
      exact (hF _ h0 y).trans (le_add_of_nonneg_right zero_le_one)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hK i y) (Nat.cast_nonneg _)) hbound (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (hK0 i))

/-- The derivative bounds of `IsSmoothWithBounds`, entry by entry and for the supremum norm. -/
theorem smoothWithBounds_entry_deriv {M : ℕ → ℝ} {ω : FieldPair d} (h : IsSmoothWithBounds M ω)
    {k : ℕ} (hk : 1 ≤ k) (y : Vec d) :
    (∀ i j, ‖iteratedFDeriv ℝ k (fun z => ω.1 z i j) y‖ ≤ |M k| * Real.sqrt d ^ k) ∧
      ‖iteratedFDeriv ℝ k (fun z => ω.2 z) y‖ ≤ |M k| * Real.sqrt d ^ k := by
  obtain ⟨A, B, hA, hB, hAB, hmat, hsc⟩ := h.2 k hk
  have hAM : A ≤ |M k| := le_trans (by linarith) (le_abs_self _)
  have hBM : B ≤ |M k| := le_trans (by linarith) (le_abs_self _)
  have hprod : ∀ v : Fin k → Vec d,
      ∏ j, euclideanNorm (v j) ≤ Real.sqrt d ^ k * ∏ j, ‖v j‖ := by
    intro v
    have hv := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun j => euclideanNorm (v j))
      (g := fun j => Real.sqrt d * ‖v j‖) (fun j _ => Real.sqrt_nonneg _)
      (fun j _ => euclideanNorm_le_sqrt_mul_norm (v j))
    rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hv
  have hprod0 : ∀ v : Fin k → Vec d, 0 ≤ ∏ j, euclideanNorm (v j) := fun v =>
    Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _
  refine ⟨fun i j => ?_, ?_⟩
  · refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    have hunit : euclideanNorm (unitVector j : Vec d) = 1 := by
      unfold euclideanNorm euclideanSq dot unitVector
      simp [Pi.single_apply]
    have h1 := hmat y v (unitVector j)
    rw [hunit, mul_one] at h1
    have h2 := (abs_apply_le_euclideanNorm _ i).trans h1
    have h3 : (Matrix.mulVec (fun i j => iteratedFDeriv ℝ k (fun z => ω.1 z i j) y v)
        (unitVector j)) i = iteratedFDeriv ℝ k (fun z => ω.1 z i j) y v := by
      simp [Matrix.mulVec, dotProduct, unitVector, Pi.single_apply]
    rw [h3] at h2
    rw [Real.norm_eq_abs]
    refine h2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul hAM (hprod v) (hprod0 v) (abs_nonneg _)
  · refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    rw [Real.norm_eq_abs]
    refine (hsc y v).trans ?_
    rw [mul_assoc]
    exact mul_le_mul hBM (hprod v) (hprod0 v) (abs_nonneg _)

/-- Bounds for all derivatives of all entries give `IsSmoothWithBounds`, with constants which
depend only on the dimension and the bounds. -/
theorem smoothWithBounds_of_entry_deriv (H : ℕ → ℝ) (hH : ∀ k, 0 ≤ H k) {ω : FieldPair d}
    (h1 : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun z => ω.1 z i j))
    (h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z => ω.2 z))
    (hm : ∀ k, 1 ≤ k → ∀ y i j, ‖iteratedFDeriv ℝ k (fun z => ω.1 z i j) y‖ ≤ H k)
    (hs : ∀ k, 1 ≤ k → ∀ y, ‖iteratedFDeriv ℝ k (fun z => ω.2 z) y‖ ≤ H k) :
    IsSmoothWithBounds (fun k => Real.sqrt d * d * H k + H k) ω := by
  refine ⟨⟨h1, h2⟩, fun k hk => ⟨Real.sqrt d * d * H k, H k, ?_, hH k, le_rfl, ?_, ?_⟩⟩
  · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) (hH k)
  all_goals
    intro y v
    have hprod : ∏ j, ‖v j‖ ≤ ∏ j, euclideanNorm (v j) :=
      Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => norm_le_euclideanNorm_vec (v j))
    have hprod0 : 0 ≤ ∏ j, euclideanNorm (v j) :=
      Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _
  · intro ξ
    set N : Mat d := fun i j => iteratedFDeriv ℝ k (fun z => ω.1 z i j) y v with hN
    set P : ℝ := H k * ∏ j, euclideanNorm (v j) with hP
    have hP0 : 0 ≤ P := mul_nonneg (hH k) hprod0
    have hNle : ∀ i j, |N i j| ≤ P := by
      intro i j
      rw [← Real.norm_eq_abs]
      exact ((iteratedFDeriv ℝ k (fun z => ω.1 z i j) y).le_of_opNorm_le (hm k hk y i j) v).trans
        (mul_le_mul_of_nonneg_left hprod (hH k))
    have hcoord : ∀ i, ‖(N.mulVec ξ) i‖ ≤ d * P * euclideanNorm ξ := by
      intro i
      rw [Real.norm_eq_abs]
      calc |∑ j, N i j * ξ j| ≤ ∑ j, |N i j * ξ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, P * euclideanNorm ξ := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            exact mul_le_mul (hNle i j) (abs_apply_le_euclideanNorm ξ j) (abs_nonneg _) hP0
        _ = d * P * euclideanNorm ξ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hnorm : ‖N.mulVec ξ‖ ≤ d * P * euclideanNorm ξ :=
      (pi_norm_le_iff_of_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hP0) (Real.sqrt_nonneg _))).2 hcoord
    refine (euclideanNorm_le_sqrt_mul_norm _).trans ?_
    refine (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)).trans_eq ?_
    rw [hP]
    ring
  · rw [← Real.norm_eq_abs]
    exact ((iteratedFDeriv ℝ k (fun z => ω.2 z) y).le_of_opNorm_le (hs k hk y) v).trans
      (mul_le_mul_of_nonneg_left hprod (hH k))

/-- The localized fields of a bounded smooth field are bounded smooth fields, with constants
which do not depend on the scale `ρ ≥ 1` or the centre. -/
theorem localizedPair_smooth {χ : C(Vec d, ℝ)} (hχ : IsUnitCutoff χ) (M : ℕ → ℝ) (F₀ : ℝ) :
    ∃ M' : ℕ → ℝ, ∀ ω : FieldPair d, IsSmoothWithBounds M ω →
      (∀ y i j, |ω.1 y i j| ≤ F₀) → (∀ y, |ω.2 y| ≤ F₀) →
      ∀ ρ : ℝ, 1 ≤ ρ → ∀ x : Vec d, IsSmoothWithBounds M' (localizedPair χ ρ x ω) := by
  obtain ⟨K, hK0, hK⟩ := locCutoff_iteratedFDeriv_bound hχ
  set F : ℕ → ℝ := fun k => if k = 0 then |F₀| else |M k| * Real.sqrt d ^ k with hF
  have hF0 : ∀ k, 0 ≤ F k := by
    intro k
    simp only [hF]
    split <;> positivity
  set H : ℕ → ℝ := fun k =>
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * K i * (F (k - i) + 1) with hHdef
  have hH : ∀ k, 0 ≤ H k := fun k => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK0 i)) (add_nonneg (hF0 _) zero_le_one)
  refine ⟨fun k => Real.sqrt d * d * H k + H k, fun ω hω ha hμ ρ hρ x => ?_⟩
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (locCutoff χ ρ x : Vec d → ℝ) :=
    hχ.smooth.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹)
  have hentry : ∀ i j, (fun z => (localizedPair χ ρ x ω).1 z i j) = fun z =>
      locCutoff χ ρ x z * (ω.1 z i j - (1 : Mat d) i j) + (1 : Mat d) i j := by
    intro i j
    funext z
    change locCutoff χ ρ x z * ω.1 z i j + (1 - locCutoff χ ρ x z) * (1 : Mat d) i j = _
    ring
  have hscalar : (fun z => (localizedPair χ ρ x ω).2 z) = fun z =>
      locCutoff χ ρ x z * (ω.2 z - 1) + 1 := by
    funext z
    change locCutoff χ ρ x z * ω.2 z + (1 - locCutoff χ ρ x z) = _
    ring
  have hone : ∀ i j : Fin d, |(1 : Mat d) i j| ≤ 1 := by
    intro i j
    rw [Matrix.one_apply]
    split <;> simp
  have hbound : ∀ (f : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → ∀ c : ℝ, |c| ≤ 1 →
      (∀ y, |f y| ≤ F₀) →
      (∀ k, 1 ≤ k → ∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ |M k| * Real.sqrt d ^ k) →
      ∀ k, 1 ≤ k → ∀ y,
        ‖iteratedFDeriv ℝ k (fun z => locCutoff χ ρ x z * (f z - c) + c) y‖ ≤ H k := by
    intro f hf c hc hf0 hfk k hk y
    refine cutoff_combination_deriv_bound hψ hf hc hK0 (fun m y => hK m ρ hρ x y)
      (F := F) (fun y => ?_) (fun m hm y => ?_) hk y
    · simp only [hF, ite_true]
      exact (hf0 y).trans (le_abs_self _)
    · simp only [hF, if_neg (by omega : m ≠ 0)]
      exact hfk m hm y
  refine smoothWithBounds_of_entry_deriv H hH (fun i j => ?_) ?_ (fun k hk y i j => ?_)
    (fun k hk y => ?_)
  · rw [hentry i j]
    exact (hψ.mul ((hω.1.1 i j).sub contDiff_const)).add contDiff_const
  · rw [hscalar]
    exact (hψ.mul (hω.1.2.sub contDiff_const)).add contDiff_const
  · rw [hentry i j]
    exact hbound _ (hω.1.1 i j) _ (hone i j) (fun y => ha y i j)
      (fun m hm y => (smoothWithBounds_entry_deriv hω hm y).1 i j) k hk y
  · rw [hscalar]
    exact hbound _ hω.1.2 1 (by simp) hμ
      (fun m hm y => (smoothWithBounds_entry_deriv hω hm y).2) k hk y

/-- The localized field of an elliptic field is elliptic with the same constant. -/
theorem localizedPair_elliptic {χ : C(Vec d, ℝ)} (hχ : IsUnitCutoff χ) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {ω : FieldPair d} (h : IsElliptic Λ ω.1) (ρ : ℝ) (x : Vec d) :
    IsElliptic Λ (localizedPair χ ρ x ω).1 := by
  intro y
  set s : ℝ := χ (ρ⁻¹ • (y - x)) with hs
  have hs01 : 0 ≤ s ∧ s ≤ 1 := hχ.mem_unit _
  have hval : (localizedPair χ ρ x ω).1 y = s • ω.1 y + (1 - s) • (1 : Mat d) := rfl
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  rw [hval]
  refine ⟨?_, fun ξ => ?_⟩
  · rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, (h y).1,
      Matrix.transpose_one]
  · have hq : dot ξ ((s • ω.1 y + (1 - s) • (1 : Mat d)).mulVec ξ) =
        s * dot ξ ((ω.1 y).mulVec ξ) + (1 - s) * euclideanSq ξ := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      unfold euclideanSq dot
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h0 : 0 ≤ euclideanSq ξ := by
      unfold euclideanSq dot
      exact Finset.sum_nonneg fun j _ => mul_self_nonneg (ξ j)
    have hlow := ((h y).2 ξ).1
    have hup := ((h y).2 ξ).2
    have hinv : Λ⁻¹ * euclideanSq ξ ≤ euclideanSq ξ :=
      mul_le_of_le_one_left h0 (inv_le_one_of_one_le₀ hΛ)
    have hbig : euclideanSq ξ ≤ Λ * euclideanSq ξ := le_mul_of_one_le_left h0 hΛ
    have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs01.2
    rw [hq]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hlow hs01.1, mul_le_mul_of_nonneg_left hinv h1s]
    · nlinarith [mul_le_mul_of_nonneg_left hup hs01.1, mul_le_mul_of_nonneg_left hbig h1s]

/-- One event of the reduced law on which the coefficient is elliptic, the field is smooth and
all entries are bounded, with constants from the structural data. -/
theorem reducedLaw_ae_bounds (d : ℕ) (D : StructuralData d) :
    ∃ (Λ F₀ : ℝ) (M : ℕ → ℝ), 1 ≤ Λ ∧ 0 ≤ F₀ ∧
    ∀ Q : EnvironmentLaw d D.ellipticity D.dependenceRange, HasSmoothBounds D Q →
      ∀ᵐ ω ∂reducedLaw Q, IsElliptic Λ ω.1 ∧ IsSmoothWithBounds M ω ∧
        (∀ y i j, |ω.1 y i j| ≤ F₀) ∧ ∀ y, |ω.2 y| ≤ F₀ := by
  obtain ⟨M, -, hsmooth⟩ :=
    Blueprint.node_eq_u2E_reduced_u2D_bounds_u23_derivatives_of_deps
      Blueprint.node_eq_u2E_reduced_u2D_bounds_of_deps d D
  set Λ : ℝ := Real.exp (2 * D.ellipticity) * D.ellipticity with hΛdef
  have h1e : 1 ≤ Real.exp (2 * D.ellipticity) :=
    Real.one_le_exp (by linarith [D.one_le_ellipticity])
  have hΛ : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le h1e D.one_le_ellipticity
  refine ⟨Λ, max Λ (Real.exp (2 * D.ellipticity)), M, hΛ,
    (zero_le_one.trans hΛ).trans (le_max_left _ _), fun Q hQ => ?_⟩
  have hclock : ∀ᵐ ω ∂reducedLaw Q, ∀ y, |ω.2 y| ≤ Real.exp (2 * D.ellipticity) := by
    apply (Probability.measurableEmbedding_reduce d).ae_map_iff.mpr
    filter_upwards [Q.regular] with ω hω y
    change |clockDensity ω y| ≤ _
    unfold clockDensity
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have := (abs_le.1 (hω.2.1 y)).1
    linarith
  filter_upwards [c4_ae_reduced_physical_elliptic Q, hsmooth Q hQ, hclock] with ω hell hs hc
  refine ⟨hell, hs, fun y i j => ?_, fun y => (hc y).trans (le_max_right _ _)⟩
  exact ((s5Elliptic_of_isElliptic hΛ hell y).entry_abs_le i j).trans (le_max_left _ _)

end EinsteinFull.Dec19

#print axioms EinsteinFull.Dec19.localizedPair_smooth
#print axioms EinsteinFull.Dec19.reducedLaw_ae_bounds
