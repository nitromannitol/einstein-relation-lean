import EinsteinFull.Work.W6.PhysicalLocalEnergySupport
import EinsteinFull.Calculus.C4PhysicalLocalEnergy
import EinsteinFull.Calculus.S5WeightSupport

/-!
# Exponentially weighted energy estimate in a ball

A solution of the forced evolution equation in a ball, with zero initial data
in the ball and bounded by `K` there, has exponentially small weighted `L²`
mass in the half ball. The rate `q` of the weight is free.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace

noncomputable section
namespace EinsteinFull
open EinsteinRelation

variable {d : ℕ}

/-- A differential inequality `E' ≤ α E + β` with `E 0 = 0`. -/
theorem le_mul_exp_of_deriv_le_linear {E E' : ℝ → ℝ} {α β t : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (ht : 0 ≤ t) (hc : ContinuousOn E (Icc 0 t))
    (hD : ∀ s ∈ Ioo 0 t, HasDerivAt E (E' s) s)
    (hle : ∀ s ∈ Ioo 0 t, E' s ≤ α * E s + β) (h0 : E 0 = 0) :
    E t ≤ β * t * Real.exp (α * t) := by
  have hF : AntitoneOn (fun s => Real.exp (-(α * s)) * E s - β * s) (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (f' := fun s => Real.exp (-(α * s)) * (-α) * E s + Real.exp (-(α * s)) * E' s - β)
      ?_ ?_ ?_
    · have he : Continuous fun s : ℝ => Real.exp (-(α * s)) := by fun_prop
      exact (he.continuousOn.mul hc).sub (continuous_const.mul continuous_id).continuousOn
    · intro s hs
      rw [interior_Icc] at hs
      have h1 : HasDerivAt (fun r : ℝ => Real.exp (-(α * r)))
          (Real.exp (-(α * s)) * (-α)) s := by
        have := ((hasDerivAt_id s).const_mul α).neg.exp
        simpa only [id_eq, mul_one, Pi.neg_apply] using this
      have h2 : HasDerivAt (fun r : ℝ => β * r) β s := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul β
      exact ((h1.mul (hD s hs)).sub h2).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have h1 : E' s - α * E s ≤ β := by linarith [hle s hs]
      have h2 : Real.exp (-(α * s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα hs.1.le))
      have h3 : Real.exp (-(α * s)) * (E' s - α * E s) ≤ β :=
        (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans
          (mul_le_of_le_one_left hβ h2)
      linear_combination h3
  have h := hF (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [mul_zero, neg_zero, Real.exp_zero, h0, sub_zero] at h
  have h' : Real.exp (-(α * t)) * E t ≤ β * t := by linarith
  have h'' := mul_le_mul_of_nonneg_left h' (Real.exp_pos (α * t)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h''
  linarith

/-- The smoothed distance to `x₀`. -/
def smoothDist (x₀ : Vec d) (ε : ℝ) (y : Vec d) : ℝ :=
  Real.sqrt (euclideanSq (y - x₀) + ε ^ 2)

theorem euclideanSq_nonneg' (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem smoothDist_arg_pos (x₀ : Vec d) {ε : ℝ} (hε : 0 < ε) (y : Vec d) :
    0 < euclideanSq (y - x₀) + ε ^ 2 :=
  add_pos_of_nonneg_of_pos (euclideanSq_nonneg' _) (by positivity)

theorem contDiff_smoothDist (x₀ : Vec d) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothDist x₀ ε) := by
  refine ContDiff.sqrt ?_ fun y => (smoothDist_arg_pos x₀ hε y).ne'
  unfold euclideanSq dot
  refine ContDiff.add (ContDiff.sum fun i _ => ?_) contDiff_const
  have : ContDiff ℝ (⊤ : ℕ∞) fun y : Vec d => (y - x₀) i :=
    (contDiff_apply ℝ ℝ i).comp (contDiff_id.sub contDiff_const)
  exact this.mul this

theorem euclideanNorm_le_smoothDist (x₀ : Vec d) (ε : ℝ) (y : Vec d) :
    euclideanNorm (y - x₀) ≤ smoothDist x₀ ε y :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))

theorem smoothDist_le (x₀ : Vec d) {ε : ℝ} (hε : 0 ≤ ε) (y : Vec d) :
    smoothDist x₀ ε y ≤ euclideanNorm (y - x₀) + ε := by
  have h0 := euclideanSq_nonneg' (y - x₀)
  refine (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) hε)).mpr ?_
  show _ ≤ (Real.sqrt (euclideanSq (y - x₀)) + ε) ^ 2
  nlinarith [Real.sq_sqrt h0, mul_nonneg (Real.sqrt_nonneg (euclideanSq (y - x₀))) hε]

theorem coordinateDerivative_smoothDist (x₀ : Vec d) {ε : ℝ} (hε : 0 < ε) (j : Fin d)
    (y : Vec d) :
    coordinateDerivative j (smoothDist x₀ ε) y = (y - x₀) j / smoothDist x₀ ε y := by
  have hcoord (i : Fin d) : HasFDerivAt (fun z : Vec d => (z - x₀) i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) y := by
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt
      (x := y)
    simpa only [ContinuousLinearMap.proj_apply, Pi.sub_apply] using h.sub_const (x₀ i)
  have hsq : HasFDerivAt (fun z : Vec d => euclideanSq (z - x₀) + ε ^ 2)
      (∑ i : Fin d, ((y - x₀) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i +
        (y - x₀) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)) y := by
    unfold euclideanSq dot
    exact (HasFDerivAt.fun_sum fun i _ => (hcoord i).mul (hcoord i)).add_const _
  have h := hsq.sqrt (smoothDist_arg_pos x₀ hε y).ne'
  have hD : fderiv ℝ (smoothDist x₀ ε) y = _ := h.fderiv
  unfold coordinateDerivative
  rw [hD]
  simp only [smul_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.proj_apply,
    unitVector, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
  simp only [Finset.mem_univ, if_true]
  unfold smoothDist
  have : Real.sqrt (euclideanSq (y - x₀) + ε ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (smoothDist_arg_pos x₀ hε y)).ne'
  field_simp
  ring

theorem sum_sq_coordinateDerivative_smoothDist (x₀ : Vec d) {ε : ℝ} (hε : 0 < ε) (y : Vec d) :
    ∑ j, (coordinateDerivative j (smoothDist x₀ ε) y) ^ 2 ≤ 1 := by
  have hpos := smoothDist_arg_pos x₀ hε y
  have hsq : smoothDist x₀ ε y ^ 2 = euclideanSq (y - x₀) + ε ^ 2 := Real.sq_sqrt hpos.le
  simp_rw [coordinateDerivative_smoothDist x₀ hε, div_pow]
  rw [← Finset.sum_div, hsq, div_le_one hpos]
  have : ∑ j : Fin d, (y - x₀) j ^ 2 = euclideanSq (y - x₀) := by
    unfold euclideanSq dot
    exact Finset.sum_congr rfl fun j _ => sq _
  rw [this]
  exact le_add_of_nonneg_right (sq_nonneg ε)

/-- The volume of a Euclidean ball is at most that of the circumscribed cube. -/
theorem volume_euclidean_ball_le (x₀ : Vec d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (volume {y : Vec d | euclideanNorm (y - x₀) < ρ}) ≤ ENNReal.ofReal ((2 * ρ) ^ d) := by
  have hsub : {y : Vec d | euclideanNorm (y - x₀) < ρ} ⊆ Metric.closedBall x₀ ρ := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hρ]
    intro i
    have h1 : ((y - x₀) i) ^ 2 ≤ euclideanSq (y - x₀) := by
      unfold euclideanSq dot
      rw [sq]
      exact Finset.single_le_sum (f := fun j => (y - x₀) j * (y - x₀) j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    have h2 : |(y - x₀) i| ≤ euclideanNorm (y - x₀) := by
      unfold euclideanNorm
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h1
    exact h2.trans (le_of_lt hy)
  refine (measure_mono hsub).trans (le_of_eq ?_)
  rw [Real.volume_pi_closedBall x₀ hρ, Fintype.card_fin]

set_option maxHeartbeats 1000000 in
/-- The weighted estimate, from the energy inequality at each time against
smooth compactly supported cutoffs. It does not depend on the form of the
equation. -/
theorem weighted_energy_on_ball_of_cutoff_inequality (hd : 2 ≤ d) (c : ℝ) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (ζ : ℂ) (x₀ : Vec d) (ρ t q K : ℝ), 0 < ρ → 0 ≤ t → 0 ≤ q → 0 ≤ K →
    ∀ (w w' : ℝ → Lp ℂ 2 (volume : Measure (Vec d))),
      ContinuousOn w (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s) →
      (∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → w 0 y = 0) →
      (∀ s ∈ Ioo 0 t, ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        Function.support φ ⊆ {y | euclideanNorm (y - x₀) < ρ} →
        (∫ y, (φ y : ℂ) ^ 2 * star (w s y) * w' s y).re ≤
          c * ∫ y, (‖ζ‖ ^ 2 * φ y ^ 2 +
            ∑ j, (coordinateDerivative j φ y) ^ 2) * ‖w s y‖ ^ 2) →
      (∀ s ∈ Icc 0 t, ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → ‖w s y‖ ≤ K) →
      (∫ y in {y | euclideanNorm (y - x₀) ≤ ρ / 2},
          Real.exp (-(2 * q * euclideanNorm (y - x₀))) * ‖w t y‖ ^ 2) ≤
        C * t * ρ ^ (d - 2) * K ^ 2 *
          Real.exp (C * (q ^ 2 + ‖ζ‖ ^ 2) * t - q * ρ) := by
  obtain ⟨B, hB, hcut⟩ := exists_physical_euclidean_cutoff d
  set M₀ : ℝ := 4 * (d : ℝ) * B ^ 2 * 2 ^ d with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  set C : ℝ := 4 * c * M₀ + 4 * c + 1 with hC
  have hC0 : 0 < C := by
    have : 0 ≤ 4 * c * M₀ := by positivity
    linarith
  refine ⟨C, hC0, ?_⟩
  intro ζ x₀ ρ t q K hρ ht hq hK w w' hwc hwd hw0 hineq hwK
  set U : Set (Vec d) := {y | euclideanNorm (y - x₀) < ρ} with hU
  obtain ⟨η, ⟨hηs, hηc, -⟩, hη01, hη1, hη0, hηD⟩ := hcut x₀ (ρ / 2) (by positivity)
  have h2ρ : 2 * (ρ / 2) = ρ := by ring
  rw [h2ρ] at hη0
  set N : ℝ := M₀ * K ^ 2 * Real.exp (-(q * ρ)) * ρ ^ (d - 2) with hN
  have hN0 : 0 ≤ N := by positivity
  set α : ℝ := 2 * c * (‖ζ‖ ^ 2 + 2 * q ^ 2) with hα
  have hα0 : 0 ≤ α := by positivity
  set β : ℝ := 4 * c * N with hβ
  have hβ0 : 0 ≤ β := by positivity
  set I : ℝ := ∫ y in {y | euclideanNorm (y - x₀) ≤ ρ / 2},
    Real.exp (-(2 * q * euclideanNorm (y - x₀))) * ‖w t y‖ ^ 2 with hI
  have hnormc : Continuous fun y : Vec d => euclideanNorm (y - x₀) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  -- the bound for the smoothed weight
  have key : ∀ ε : ℝ, 0 < ε → I ≤ Real.exp (2 * q * ε) * (β * t * Real.exp (α * t)) := by
    intro ε hε
    set φ : Vec d → ℝ := fun y => η y * Real.exp (-q * smoothDist x₀ ε y) with hφ
    have hψs := contDiff_smoothDist x₀ hε
    have hes : ContDiff ℝ (⊤ : ℕ∞) fun y : Vec d => Real.exp (-q * smoothDist x₀ ε y) :=
      (contDiff_const.mul hψs).exp
    have hφs : ContDiff ℝ (⊤ : ℕ∞) φ := hηs.mul hes
    have hφc : HasCompactSupport φ := hηc.mul_right
    have hηU : ∀ y, y ∉ U → η y = 0 := fun y hy => hη0 y (not_lt.mp hy)
    have hφU : Function.support φ ⊆ U := by
      intro y hy
      by_contra h
      exact hy (by simp only [hφ, hηU y h, zero_mul])
    have hexp1 : ∀ y, Real.exp (-q * smoothDist x₀ ε y) ≤ 1 := fun y => by
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ smoothDist x₀ ε y := Real.sqrt_nonneg _
      nlinarith
    have hφb : ∀ y, |φ y| ≤ 1 := fun y => by
      have h0 : 0 ≤ φ y := mul_nonneg (hη01 y).1 (Real.exp_pos _).le
      rw [abs_of_nonneg h0]
      exact mul_le_one₀ (hη01 y).2 (Real.exp_pos _).le (hexp1 y)
    set Mφ := s5Mul (volume : Measure (Vec d)) hφs.continuous.measurable zero_le_one hφb
      with hMφ
    have hcoe : ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
        (Mφ f : Vec d → ℂ) =ᵐ[volume] fun y => (φ y : ℂ) * f y := fun f =>
      s5Mul_coe _ _ _ _ f
    have hnorm : ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
        ‖Mφ f‖ ^ 2 = ∫ y, φ y ^ 2 * ‖f y‖ ^ 2 := by
      intro f
      rw [physicalL2_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hcoe f] with y hy
      rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hinner : ∀ f g : Lp ℂ 2 (volume : Measure (Vec d)),
        ⟪Mφ f, Mφ g⟫_ℂ = ∫ y, (φ y : ℂ) ^ 2 * star (f y) * g y := by
      intro f g
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hcoe f, hcoe g] with y h1 h2
      rw [RCLike.inner_apply, h1, h2, map_mul, Complex.conj_ofReal, Complex.star_def]
      ring
    set E : ℝ → ℝ := fun s => (⟪Mφ (w s), Mφ (w s)⟫_ℂ).re with hE
    set E' : ℝ → ℝ := fun s => 2 * (⟪Mφ (w s), Mφ (w' s)⟫_ℂ).re with hE'
    have hEn : ∀ s, E s = ‖Mφ (w s)‖ ^ 2 := fun s => by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      rfl
    have hEi : ∀ s, E s = ∫ y, φ y ^ 2 * ‖w s y‖ ^ 2 := fun s => (hEn s).trans (hnorm _)
    have hEc : ContinuousOn E (Icc 0 t) := by
      have h : ContinuousOn (fun s => Mφ (w s)) (Icc 0 t) := Mφ.continuous.comp_continuousOn hwc
      exact Complex.continuous_re.comp_continuousOn (h.inner h)
    have hED : ∀ s ∈ Ioo 0 t, HasDerivAt E (E' s) s := by
      intro s hs
      have h : HasDerivAt (fun r => Mφ (w r)) (Mφ (w' s)) s :=
        (Mφ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hwd s hs)
      have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (h.inner ℂ h)
      refine h2.congr_deriv ?_
      have hsym : (⟪Mφ (w' s), Mφ (w s)⟫_ℂ).re = (⟪Mφ (w s), Mφ (w' s)⟫_ℂ).re :=
        inner_re_symm (𝕜 := ℂ) _ _
      simp only [Complex.reCLM_apply, Complex.add_re, hsym, hE']
      ring
    have hE0 : E 0 = 0 := by
      rw [hEi 0]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hw0] with y hy
      by_cases h : y ∈ U
      · simp [hy h]
      · simp [hφ, hηU y h]
    have hstep : ∀ s ∈ Ioo 0 t, E' s ≤ α * E s + β := by
      intro s hs
      have h1 := hineq s hs φ hφs hφc hφU
      set u := w s with hu
      -- derivative of the weight
      have hηd : Differentiable ℝ η := hηs.differentiable (by simp)
      have hψd : Differentiable ℝ (smoothDist x₀ ε) := hψs.differentiable (by simp)
      have hder : ∀ (j : Fin d) (y : Vec d), coordinateDerivative j φ y =
          Real.exp (-q * smoothDist x₀ ε y) * coordinateDerivative j η y -
            q * φ y * coordinateDerivative j (smoothDist x₀ ε) y := by
        intro j y
        have h2 : HasFDerivAt (fun z => Real.exp (-q * smoothDist x₀ ε z))
            (Real.exp (-q * smoothDist x₀ ε y) • ((-q) • fderiv ℝ (smoothDist x₀ ε) y)) y :=
          (((hψd y).hasFDerivAt).const_mul (-q)).exp
        have h3 : HasFDerivAt φ _ y := ((hηd y).hasFDerivAt).mul h2
        unfold coordinateDerivative
        rw [h3.fderiv]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
          hφ]
        ring
      set g : Vec d → ℝ := fun y => Real.exp (-q * smoothDist x₀ ε y) ^ 2 *
        (∑ j, (coordinateDerivative j η y) ^ 2) * ‖u y‖ ^ 2 with hg
      have hpt : ∀ y, ∑ j, (coordinateDerivative j φ y) ^ 2 ≤
          2 * (Real.exp (-q * smoothDist x₀ ε y) ^ 2 *
            ∑ j, (coordinateDerivative j η y) ^ 2) + 2 * q ^ 2 * φ y ^ 2 := by
        intro y
        have hψ1 := sum_sq_coordinateDerivative_smoothDist x₀ hε y
        calc ∑ j, (coordinateDerivative j φ y) ^ 2
            ≤ ∑ j, (2 * (Real.exp (-q * smoothDist x₀ ε y) ^ 2 *
                (coordinateDerivative j η y) ^ 2) +
              2 * q ^ 2 * φ y ^ 2 * (coordinateDerivative j (smoothDist x₀ ε) y) ^ 2) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [hder j y]
              nlinarith [sq_nonneg (Real.exp (-q * smoothDist x₀ ε y) *
                coordinateDerivative j η y +
                  q * φ y * coordinateDerivative j (smoothDist x₀ ε) y)]
          _ = 2 * (Real.exp (-q * smoothDist x₀ ε y) ^ 2 *
                ∑ j, (coordinateDerivative j η y) ^ 2) +
              2 * q ^ 2 * φ y ^ 2 *
                ∑ j, (coordinateDerivative j (smoothDist x₀ ε) y) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ _ := by
              have : 0 ≤ 2 * q ^ 2 * φ y ^ 2 := by positivity
              nlinarith [mul_le_mul_of_nonneg_left hψ1 this]
      -- the derivative of the cutoff lives outside the half ball
      have hηDzero : ∀ y, (euclideanNorm (y - x₀) < ρ / 2 ∨ ρ ≤ euclideanNorm (y - x₀)) →
          ∀ j, coordinateDerivative j η y = 0 := by
        intro y hy j
        have hext : IsLocalMax η y ∨ IsLocalMin η y := by
          rcases hy with hy | hy
          · left
            have : ∀ᶠ z in 𝓝 y, η z = 1 := by
              filter_upwards [hnormc.continuousAt.eventually_lt_const hy] with z hz
              exact hη1 z hz.le
            exact this.mono fun z hz => by
              show η z ≤ η y
              rw [hz, hη1 y hy.le]
          · right
            exact Eventually.of_forall fun z => by
              show η y ≤ η z
              rw [hη0 y hy]
              exact (hη01 z).1
        have h0 : fderiv ℝ η y = 0 :=
          hext.elim IsLocalMax.fderiv_eq_zero IsLocalMin.fderiv_eq_zero
        unfold coordinateDerivative
        rw [h0]
        rfl
      set m : ℝ := Real.exp (-(q * ρ)) * ((d : ℝ) * (2 * B / ρ) ^ 2) * K ^ 2 with hm
      have hm0 : 0 ≤ m := by positivity
      have hUm : MeasurableSet U := hnormc.measurable measurableSet_Iio
      have hUv : volume U ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_euclidean_ball_le x₀ hρ.le)
      have hgle : ∀ᵐ y ∂volume, g y ≤ U.indicator (fun _ => m) y := by
        filter_upwards [hwK s (Ioo_subset_Icc_self hs)] with y hy
        by_cases hcase : euclideanNorm (y - x₀) < ρ / 2 ∨ ρ ≤ euclideanNorm (y - x₀)
        · have : g y = 0 := by
            simp only [hg, hηDzero y hcase, zero_pow two_ne_zero, Finset.sum_const_zero,
              mul_zero, zero_mul]
          rw [this]
          exact Set.indicator_nonneg (fun _ _ => hm0) y
        · rw [not_or, not_lt, not_le] at hcase
          have hyU : y ∈ U := hcase.2
          rw [Set.indicator_of_mem hyU]
          have he : Real.exp (-q * smoothDist x₀ ε y) ^ 2 ≤ Real.exp (-(q * ρ)) := by
            rw [sq, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have h5 : ρ / 2 ≤ smoothDist x₀ ε y :=
              hcase.1.trans (euclideanNorm_le_smoothDist x₀ ε y)
            nlinarith [mul_le_mul_of_nonneg_left h5 hq]
          have hD : ∑ j, (coordinateDerivative j η y) ^ 2 ≤ (d : ℝ) * (2 * B / ρ) ^ 2 := by
            have h6 : ∀ j, (coordinateDerivative j η y) ^ 2 ≤ (2 * B / ρ) ^ 2 := by
              intro j
              have h7 : |coordinateDerivative j η y| ≤ 2 * B / ρ :=
                (hηD j y).trans (le_of_eq (by field_simp))
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) h7 2
            refine (Finset.sum_le_sum fun j _ => h6 j).trans (le_of_eq ?_)
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hu2 : ‖u y‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hy hyU) 2
          exact mul_le_mul (mul_le_mul he hD (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Real.exp_pos _).le) hu2 (sq_nonneg _) (by positivity)
      have hgm : AEStronglyMeasurable g volume := by
        have hc1 : Continuous fun y => Real.exp (-q * smoothDist x₀ ε y) ^ 2 *
            (∑ j, (coordinateDerivative j η y) ^ 2) := by
          refine (hes.continuous.pow 2).mul (continuous_finsetSum _ fun j _ => ?_)
          exact (((contDiff_infty_iff_fderiv.mp hηs).2.clm_apply contDiff_const).continuous).pow 2
        exact hc1.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable u).norm.pow 2)
      have hindi : Integrable (U.indicator fun _ => m) volume :=
        (integrableOn_const hUv).integrable_indicator hUm
      have hgi : Integrable g volume := by
        refine hindi.mono' hgm ?_
        filter_upwards [hgle] with y hy
        rw [Real.norm_of_nonneg (by positivity)]
        exact hy
      have hgint : ∫ y, g y ≤ N := by
        refine (integral_mono_ae hgi hindi hgle).trans ?_
        rw [integral_indicator_const _ hUm, smul_eq_mul]
        have hvol : volume.real U ≤ (2 * ρ) ^ d :=
          ENNReal.toReal_le_of_le_ofReal (by positivity) (volume_euclidean_ball_le x₀ hρ.le)
        refine (mul_le_mul_of_nonneg_right hvol hm0).trans (le_of_eq ?_)
        have hρd : ρ ^ d = ρ ^ (d - 2) * ρ ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel hd]
        rw [hN, hm, hM₀, mul_pow, hρd]
        field_simp
        ring
      have hφu : Integrable (fun y => φ y ^ 2 * ‖u y‖ ^ 2) volume := by
        refine (Lp.memLp u).norm.integrable_sq.bdd_mul (c := 1)
          (hφs.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hφb y)
      have hrhs : ∫ y, (‖ζ‖ ^ 2 * φ y ^ 2 + ∑ j, (coordinateDerivative j φ y) ^ 2) * ‖u y‖ ^ 2
          ≤ (‖ζ‖ ^ 2 + 2 * q ^ 2) * E s + 2 * N := by
        have hR : Integrable (fun y => (‖ζ‖ ^ 2 + 2 * q ^ 2) * (φ y ^ 2 * ‖u y‖ ^ 2) +
            2 * g y) volume := (hφu.const_mul _).add (hgi.const_mul 2)
        have h8 : ∫ y, (‖ζ‖ ^ 2 * φ y ^ 2 + ∑ j, (coordinateDerivative j φ y) ^ 2) * ‖u y‖ ^ 2
            ≤ ∫ y, ((‖ζ‖ ^ 2 + 2 * q ^ 2) * (φ y ^ 2 * ‖u y‖ ^ 2) + 2 * g y) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) hR
            (Eventually.of_forall fun y => ?_)
          · exact mul_nonneg (add_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
          · have h9 := mul_le_mul_of_nonneg_right (hpt y) (sq_nonneg ‖u y‖)
            simp only [hg]
            linear_combination h9
        rw [integral_add (hφu.const_mul _) (hgi.const_mul 2), integral_const_mul,
          integral_const_mul] at h8
        rw [hEi s]
        exact h8.trans (by linarith)
      have h10 : E' s = 2 * (∫ y, (φ y : ℂ) ^ 2 * star (u y) * w' s y).re := by
        simp only [hE', hu, hinner]
      rw [h10]
      have h11 := h1.trans (mul_le_mul_of_nonneg_left hrhs hc)
      calc 2 * (∫ y, (φ y : ℂ) ^ 2 * star (u y) * w' s y).re
          ≤ 2 * (c * ((‖ζ‖ ^ 2 + 2 * q ^ 2) * E s + 2 * N)) := by linarith
        _ = α * E s + β := by rw [hα, hβ]; ring
    have hEt := le_mul_exp_of_deriv_le_linear hα0 hβ0 ht hEc hED hstep hE0
    -- compare the weights on the half ball
    have hIE : I ≤ Real.exp (2 * q * ε) * E t := by
      have hHm : MeasurableSet {y : Vec d | euclideanNorm (y - x₀) ≤ ρ / 2} :=
        hnormc.measurable measurableSet_Iic
      have hφu : Integrable (fun y => φ y ^ 2 * ‖w t y‖ ^ 2) volume := by
        refine (Lp.memLp (w t)).norm.integrable_sq.bdd_mul (c := 1)
          (hφs.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hφb y)
      rw [hEi t, ← integral_const_mul, hI, ← integral_indicator hHm]
      refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) (hφu.const_mul _)
        (Eventually.of_forall fun y => ?_)
      · exact Set.indicator_nonneg (fun _ _ => by positivity) y
      · by_cases hz : y ∈ {y : Vec d | euclideanNorm (y - x₀) ≤ ρ / 2}
        swap
        · rw [Set.indicator_of_notMem hz]
          positivity
        rw [Set.indicator_of_mem hz]
        obtain ⟨z, rfl⟩ : ∃ z, z = y := ⟨y, rfl⟩
        have h12 : η z = 1 := hη1 z hz
        have h13 : Real.exp (-(2 * q * euclideanNorm (z - x₀))) ≤
            Real.exp (2 * q * ε) * φ z ^ 2 := by
          simp only [hφ, h12, one_mul]
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          nlinarith [mul_le_mul_of_nonneg_left (smoothDist_le x₀ hε.le z) hq]
        have h14 := mul_le_mul_of_nonneg_right h13 (sq_nonneg ‖w t z‖)
        exact h14.trans (le_of_eq (mul_assoc _ _ _))
    exact hIE.trans (mul_le_mul_of_nonneg_left hEt (Real.exp_pos _).le)
  -- remove the smoothing
  have hlim : I ≤ β * t * Real.exp (α * t) := by
    have hcont : Continuous fun ε : ℝ => Real.exp (2 * q * ε) * (β * t * Real.exp (α * t)) := by
      fun_prop
    have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [mul_zero, Real.exp_zero, one_mul] at h
    exact ge_of_tendsto h (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
  refine hlim.trans ?_
  have hαC : α ≤ C * (q ^ 2 + ‖ζ‖ ^ 2) := by
    have h4c : 4 * c ≤ C := by
      have : 0 ≤ 4 * c * M₀ := by positivity
      linarith
    have : α ≤ 4 * c * (q ^ 2 + ‖ζ‖ ^ 2) := by
      rw [hα]
      nlinarith [mul_nonneg hc (sq_nonneg ‖ζ‖)]
    exact this.trans (mul_le_mul_of_nonneg_right h4c (by positivity))
  have hβC : β ≤ C * (K ^ 2 * Real.exp (-(q * ρ)) * ρ ^ (d - 2)) := by
    have h1 : 4 * c * M₀ ≤ C := by linarith
    have h2 : β = 4 * c * M₀ * (K ^ 2 * Real.exp (-(q * ρ)) * ρ ^ (d - 2)) := by
      rw [hβ, hN]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hexp : Real.exp (C * (q ^ 2 + ‖ζ‖ ^ 2) * t - q * ρ) =
      Real.exp (-(q * ρ)) * Real.exp (C * (q ^ 2 + ‖ζ‖ ^ 2) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  calc β * t * Real.exp (α * t)
      ≤ (C * (K ^ 2 * Real.exp (-(q * ρ)) * ρ ^ (d - 2))) * t *
          Real.exp (C * (q ^ 2 + ‖ζ‖ ^ 2) * t) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hβC ht)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hαC ht)) (Real.exp_pos _).le ?_
        exact mul_nonneg (mul_nonneg hC0.le (by positivity)) ht
    _ = _ := by ring

/-- Weighted energy estimate for the forward equation in a ball, with zero
initial data in the ball and a free rate `q`. -/
theorem weighted_energy_on_ball (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 0 < Λ) (hΛ1 : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a : Vec d → Mat d) (hEll : IsElliptic Λ a)
      (hc : ∀ j k, Continuous (fun x => a x j k)) (i : Fin d) (ζ : ℂ)
      (x₀ : Vec d) (ρ t q K : ℝ), 0 < ρ → 0 ≤ t → 0 ≤ q → 0 ≤ K →
    ∀ (w w' : ℝ → Lp ℂ 2 (volume : Measure (Vec d)))
      (G : ℝ → Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      ContinuousOn w (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s) →
      (∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → w 0 y = 0) →
      (∀ s ∈ Ioo 0 t, IsPhysicalH1Graph volume (Or.inl rfl) (w s) (G s)) →
      (∀ s ∈ Ioo 0 t, ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
          (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
        IsPhysicalH1Graph volume (Or.inl rfl) v J →
        (∀ᵐ y ∂volume, y ∉ {y | euclideanNorm (y - x₀) < ρ} → v y = 0) →
        (∫ y, v y * w' s y) + physicalBilinearForm volume a
            (memLp_complex_elliptic_entry volume a Λ hΛ hEll hc) i 0 0 v J (w s) (G s) -
          ζ * (∫ y, v y * (∑ j, (a y j i : ℂ) * G s j y)) = 0) →
      (∀ s ∈ Icc 0 t, ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → ‖w s y‖ ≤ K) →
      (∫ y in {y | euclideanNorm (y - x₀) ≤ ρ / 2},
          Real.exp (-(2 * q * euclideanNorm (y - x₀))) * ‖w t y‖ ^ 2) ≤
        C * t * ρ ^ (d - 2) * K ^ 2 *
          Real.exp (C * (q ^ 2 + ‖ζ‖ ^ 2) * t - q * ρ) := by
  have hc0 : (0 : ℝ) ≤ 2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 := by positivity
  obtain ⟨C, hC, h⟩ := weighted_energy_on_ball_of_cutoff_inequality hd _ hc0
  refine ⟨C, hC, ?_⟩
  intro a hEll hc i ζ x₀ ρ t q K hρ ht hq hK w w' G hwc hwd hw0 hgraph hweak hwK
  refine h ζ x₀ ρ t q K hρ ht hq hK w w' hwc hwd hw0 (fun s hs φ hφ hφc hφU => ?_) hwK
  have hF : ∀ v : Lp ℂ 2 (volume : Measure (Vec d)),
      (∫ x, v x * (0 : Lp ℂ 2 (volume : Measure (Vec d))) x) = 0 := by
    intro v
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Vec d))] with x hx
    simp only [hx, Pi.zero_apply, mul_zero]
  have hen := physicalLocalEnergy_compactCutoff a Λ hΛ hEll hc i ζ
    {y | euclideanNorm (y - x₀) < ρ} φ hφ hφc hφU (w s) (w' s) 0 (G s) (hgraph s hs)
    (fun v J hv hvU => by rw [hF]; exact hweak s hs v J hv hvU)
  have hFV : (∫ x, (φ x : ℂ) ^ 2 * star (w s x) *
      ((0 : Lp ℂ 2 (volume : Measure (Vec d))) x - w' s x)) =
      -(∫ x, (φ x : ℂ) ^ 2 * star (w s x) * w' s x) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Vec d))] with x hx
    rw [hx, Pi.zero_apply, zero_sub, mul_neg]
  rw [hFV, Complex.neg_re] at hen
  have hpos : 0 ≤ (Λ⁻¹ / 4) * (∫ x, φ x ^ 2 * (∑ j, ‖G s j x‖ ^ 2)) :=
    mul_nonneg (by positivity) (integral_nonneg fun x =>
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  linarith

/-- The cutoff energy inequality at one time for the adjoint equation, where
the force term is in divergence form. -/
theorem transpose_cutoff_energy_inequality {d : ℕ}
    (a : Vec d → Mat d) (Λ : ℝ) (hΛ : 0 < Λ) (hEll : IsElliptic Λ a)
    (hc : ∀ j k, Continuous (fun x => a x j k)) (i : Fin d) (ζ : ℂ)
    (U : Set (Vec d)) (φ : Vec d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφU : Function.support φ ⊆ U)
    (u V : Lp ℂ 2 (volume : Measure (Vec d)))
    (G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hu : IsPhysicalH1Graph volume (Or.inl rfl) u G)
    (hweak : ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
      (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) v J →
      (∀ᵐ x ∂volume, x ∉ U → v x = 0) →
      (∫ x, v x * V x) + physicalBilinearForm volume a
        (memLp_complex_elliptic_entry volume a Λ hΛ hEll hc) i 0 0 v J u G -
        ζ * (∫ x, u x * (∑ j, (a x j i : ℂ) * J j x)) = 0) :
    (∫ x, (φ x : ℂ) ^ 2 * star (u x) * V x).re ≤
      (2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 + (d : ℝ) * (Λ ^ 3 + Λ)) *
        ∫ x, (‖ζ‖ ^ 2 * φ x ^ 2 +
          (∑ j, (coordinateDerivative j φ x) ^ 2)) * ‖u x‖ ^ 2 := by
  obtain ⟨hφb, hDφ⟩ := physicalLocalEnergy_cutoff_bounds φ hφ hφc
  have ha := memLp_complex_elliptic_entry volume a Λ hΛ hEll hc
  have hlower : ∀ᵐ x ∂volume, ∀ ξ : Vec d,
      Λ⁻¹ * euclideanSq ξ ≤ dot ξ ((a x).mulVec ξ) :=
    Filter.Eventually.of_forall fun x ξ => ((hEll x).2 ξ).1
  have hA : ∀ x j k, |a x j k| ≤ Λ := fun x j k =>
    Correctors.IsElliptic.entry_abs_le hΛ hEll x j k
  obtain ⟨v, J, hv, hvr, hJr⟩ := physicalH1Graph_cutoff_test φ hφ hφb hDφ u G hu
  have hvU : ∀ᵐ x ∂volume, x ∉ U → v x = 0 := by
    filter_upwards [hvr] with x hx hxU
    have hz : φ x = 0 := by
      by_contra hn
      exact hxU (hφU hn)
    simp only [hx, hz, Complex.ofReal_zero, zero_pow (two_ne_zero), zero_mul]
  have heq := hweak v J hv hvU
  have hlow := physicalLocalEnergy_form_lowerBound a ha i Λ⁻¹ Λ (inv_pos.mpr hΛ) hlower
    (Filter.Eventually.of_forall hA) 0 φ hφb hDφ u v G J hvr hJr
  simp only [zero_mul, sub_zero, norm_zero, zero_pow (two_ne_zero), zero_add] at hlow
  have hconst : 2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 2 / Λ⁻¹ =
      2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 := by
    rw [div_inv_eq_mul]
    ring
  rw [hconst] at hlow
  have hVt : (∫ x, v x * V x) = ∫ x, (φ x : ℂ) ^ 2 * star (u x) * V x := by
    refine integral_congr_ae ?_
    filter_upwards [hvr] with x hx
    rw [hx]
  rw [← hVt]
  -- integrability of the three densities
  obtain ⟨hE, -⟩ := physicalLocalEnergy_integrable φ hφb hDφ ζ u G
  obtain ⟨-, hM⟩ := physicalLocalEnergy_integrable φ hφb hDφ ζ u G
  obtain ⟨-, hM0⟩ := physicalLocalEnergy_integrable φ hφb hDφ 0 u G
  simp only [norm_zero, zero_pow (two_ne_zero), zero_mul, zero_add] at hM0
  set T : Vec d → ℂ := fun x => u x * (∑ j, (a x j i : ℂ) * J j x) with hT
  have hTi : Integrable T volume := by
    have h := integrable_finsetSum Finset.univ fun j _ =>
      ((Lp.memLp u).mul' (r := 2) (ha j i)).integrable_mul (Lp.memLp (J j))
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [hT, Finset.mul_sum, Pi.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  set c1 : ℝ := (d : ℝ) * (Λ ^ 3 + Λ) with hc1
  have hΛ3 : 0 ≤ Λ ^ 3 := by positivity
  have hcross : (ζ * ∫ x, T x).re ≤
      (Λ⁻¹ / 4) * (∫ x, φ x ^ 2 * (∑ j, ‖G j x‖ ^ 2)) +
      c1 * (∫ x, (‖ζ‖ ^ 2 * φ x ^ 2 +
        (∑ j, (coordinateDerivative j φ x) ^ 2)) * ‖u x‖ ^ 2) := by
    have hpt : ∀ᵐ x ∂volume, ‖ζ * T x‖ ≤
        (Λ⁻¹ / 4) * (φ x ^ 2 * (∑ j, ‖G j x‖ ^ 2)) +
        c1 * ((‖ζ‖ ^ 2 * φ x ^ 2 +
          (∑ j, (coordinateDerivative j φ x) ^ 2)) * ‖u x‖ ^ 2) := by
      filter_upwards [ae_all_iff.mpr hJr] with x hJx
      set X : ℝ := ‖ζ‖ * |φ x| * ‖u x‖ with hX
      set Y : Fin d → ℝ := fun j => |φ x| * ‖G j x‖ with hY
      set Z : Fin d → ℝ := fun j => |coordinateDerivative j φ x| * ‖u x‖ with hZ
      have hX0 : 0 ≤ X := by positivity
      have hJn : ∀ j, ‖J j x‖ ≤ |φ x| * Y j + 2 * |φ x| * Z j := by
        intro j
        rw [hJx j]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul, norm_pow, norm_star, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_ofNat, hY, hZ]
        ring
      have h1 : ‖ζ * T x‖ ≤ ∑ j, (Λ * X * Y j + 2 * Λ * X * Z j) := by
        have h2 : ‖∑ j, (a x j i : ℂ) * J j x‖ ≤
            ∑ j, Λ * (|φ x| * Y j + 2 * |φ x| * Z j) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hA x j i) (hJn j) (norm_nonneg _) hΛ.le
        have h3 : ‖ζ * T x‖ ≤
            ‖ζ‖ * ‖u x‖ * ∑ j, Λ * (|φ x| * Y j + 2 * |φ x| * Z j) := by
          simp only [hT, norm_mul]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
        refine h3.trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hX]
        ring
      have h4 : ∀ j, Λ * X * Y j + 2 * Λ * X * Z j ≤
          (Λ⁻¹ / 4) * (Y j) ^ 2 + (Λ ^ 3 + Λ) * X ^ 2 + Λ * (Z j) ^ 2 := by
        intro j
        have h5 : Λ * X * Y j ≤ (Λ⁻¹ / 4) * (Y j) ^ 2 + Λ ^ 3 * X ^ 2 := by
          have h6 : (Λ⁻¹ / 4) * (Y j) ^ 2 + Λ ^ 3 * X ^ 2 - Λ * X * Y j =
              (Λ⁻¹ / 4) * (Y j - 2 * Λ ^ 2 * X) ^ 2 := by
            field_simp
            ring
          have h7 : 0 ≤ (Λ⁻¹ / 4) * (Y j - 2 * Λ ^ 2 * X) ^ 2 :=
            mul_nonneg (by positivity) (sq_nonneg _)
          linarith
        have h8 : 2 * Λ * X * Z j ≤ Λ * X ^ 2 + Λ * (Z j) ^ 2 := by
          nlinarith [mul_nonneg hΛ.le (sq_nonneg (X - Z j))]
        linear_combination h5 + h8
      refine h1.trans ((Finset.sum_le_sum fun j _ => h4 j).trans ?_)
      have hY2 : ∑ j, (Y j) ^ 2 = φ x ^ 2 * ∑ j, ‖G j x‖ ^ 2 := by
        simp only [hY, mul_pow, sq_abs, ← Finset.mul_sum]
      have hZ2 : ∑ j, (Z j) ^ 2 = (∑ j, (coordinateDerivative j φ x) ^ 2) * ‖u x‖ ^ 2 := by
        simp only [hZ, mul_pow, sq_abs, ← Finset.sum_mul]
      have hX2 : X ^ 2 = ‖ζ‖ ^ 2 * φ x ^ 2 * ‖u x‖ ^ 2 := by
        simp only [hX, mul_pow, sq_abs]
      have hsum : ∑ j, ((Λ⁻¹ / 4) * (Y j) ^ 2 + (Λ ^ 3 + Λ) * X ^ 2 + Λ * (Z j) ^ 2) =
          (Λ⁻¹ / 4) * (∑ j, (Y j) ^ 2) + (d : ℝ) * ((Λ ^ 3 + Λ) * X ^ 2) +
            Λ * ∑ j, (Z j) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum, hY2, hZ2, hX2, hc1]
      have hS : 0 ≤ (∑ j, (coordinateDerivative j φ x) ^ 2) * ‖u x‖ ^ 2 :=
        mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      have hX20 : 0 ≤ ‖ζ‖ ^ 2 * φ x ^ 2 * ‖u x‖ ^ 2 := by positivity
      have hΛd : Λ ≤ (d : ℝ) * (Λ ^ 3 + Λ) := by
        have hd1 : (1 : ℝ) ≤ d := by
          exact_mod_cast lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
        calc Λ ≤ Λ ^ 3 + Λ := le_add_of_nonneg_left hΛ3
          _ = 1 * (Λ ^ 3 + Λ) := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hd1 (add_nonneg hΛ3 hΛ.le)
      linear_combination mul_le_mul_of_nonneg_right hΛd hS
    have h9 : (ζ * ∫ x, T x).re = ∫ x, (ζ * T x).re := by
      rw [← integral_const_mul]
      exact (Complex.reCLM.integral_comp_comm (hTi.const_mul ζ)).symm
    have h10 : Integrable (fun x => (Λ⁻¹ / 4) * (φ x ^ 2 * (∑ j, ‖G j x‖ ^ 2)) +
        c1 * ((‖ζ‖ ^ 2 * φ x ^ 2 +
          (∑ j, (coordinateDerivative j φ x) ^ 2)) * ‖u x‖ ^ 2)) volume :=
      (hE.const_mul _).add (hM.const_mul _)
    rw [h9, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hE.const_mul _) (hM.const_mul _)]
    refine integral_mono_ae (Complex.reCLM.integrable_comp (hTi.const_mul ζ)) h10 ?_
    filter_upwards [hpt] with x hx
    exact (Complex.re_le_norm _).trans hx
  have hmono : (∫ x, (∑ j, (coordinateDerivative j φ x) ^ 2) * ‖u x‖ ^ 2) ≤
      ∫ x, (‖ζ‖ ^ 2 * φ x ^ 2 +
        (∑ j, (coordinateDerivative j φ x) ^ 2)) * ‖u x‖ ^ 2 := by
    refine integral_mono hM0 hM fun x => ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)
  have hc0 : (0 : ℝ) ≤ 2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 := by positivity
  have h11 := mul_le_mul_of_nonneg_left hmono hc0
  have h12 := congrArg Complex.re heq
  simp only [Complex.sub_re, Complex.add_re, Complex.zero_re] at h12
  rw [add_mul]
  linarith

/-- Weighted energy estimate for the adjoint equation in a ball, with zero
initial data in the ball and a free rate `q`. -/
theorem transpose_weighted_energy_on_ball (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a : Vec d → Mat d) (hEll : IsElliptic Λ a)
      (hc : ∀ j k, Continuous (fun x => a x j k)) (i : Fin d) (ζ : ℂ)
      (x₀ : Vec d) (ρ t q K : ℝ), 0 < ρ → 0 ≤ t → 0 ≤ q → 0 ≤ K →
    ∀ (w w' : ℝ → Lp ℂ 2 (volume : Measure (Vec d)))
      (G : ℝ → Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      ContinuousOn w (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s) →
      (∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → w 0 y = 0) →
      (∀ s ∈ Ioo 0 t, IsPhysicalH1Graph volume (Or.inl rfl) (w s) (G s)) →
      (∀ s ∈ Ioo 0 t, ∀ (v : Lp ℂ 2 (volume : Measure (Vec d)))
          (J : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
        IsPhysicalH1Graph volume (Or.inl rfl) v J →
        (∀ᵐ y ∂volume, y ∉ {y | euclideanNorm (y - x₀) < ρ} → v y = 0) →
        (∫ y, v y * w' s y) + physicalBilinearForm volume a
            (memLp_complex_elliptic_entry volume a Λ hΛ hEll hc) i 0 0 v J (w s) (G s) -
          ζ * (∫ y, w s y * (∑ j, (a y j i : ℂ) * J j y)) = 0) →
      (∀ s ∈ Icc 0 t, ∀ᵐ y ∂volume, euclideanNorm (y - x₀) < ρ → ‖w s y‖ ≤ K) →
      (∫ y in {y | euclideanNorm (y - x₀) ≤ ρ / 2},
          Real.exp (-(2 * q * euclideanNorm (y - x₀))) * ‖w t y‖ ^ 2) ≤
        C * t * ρ ^ (d - 2) * K ^ 2 *
          Real.exp (C * (q ^ 2 + ‖ζ‖ ^ 2) * t - q * ρ) := by
  have hc0 : (0 : ℝ) ≤ 2 * (d : ℝ) * ((d : ℝ) + 1) * Λ ^ 3 + (d : ℝ) * (Λ ^ 3 + Λ) := by
    positivity
  obtain ⟨C, hC, h⟩ := weighted_energy_on_ball_of_cutoff_inequality hd _ hc0
  refine ⟨C, hC, ?_⟩
  intro a hEll hc i ζ x₀ ρ t q K hρ ht hq hK w w' G hwc hwd hw0 hgraph hweak hwK
  refine h ζ x₀ ρ t q K hρ ht hq hK w w' hwc hwd hw0 (fun s hs φ hφ hφc hφU => ?_) hwK
  exact transpose_cutoff_energy_inequality a Λ hΛ hEll hc i ζ
    {y | euclideanNorm (y - x₀) < ρ} φ hφ hφc hφU (w s) (w' s) (G s) (hgraph s hs) (hweak s hs)

end EinsteinFull

