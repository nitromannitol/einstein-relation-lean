import EinsteinFull.StroockVaradhan.BoundedTests
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Mollification on `Vec d`

Convolution with the normalized smooth bump of radius `1 / (n + 1)`: pointwise bounds, the
Hölder bound by an `Lᵖ` norm, the commutator bound for multiplication by a uniformly continuous
function, smoothness, uniform convergence for uniformly continuous functions, and density of
compactly supported smooth functions in `Lᵖ`.
-/

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology Convolution Pointwise

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The mollification scale `1 / (n + 1)`. -/
noncomputable def mollScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem mollScale_pos (n : ℕ) : 0 < mollScale n := by
  unfold mollScale
  positivity

theorem mollScale_le_one (n : ℕ) : mollScale n ≤ 1 := by
  unfold mollScale
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem tendsto_mollScale : Tendsto mollScale atTop (𝓝 0) := by
  unfold mollScale
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The smooth bump of radius `1 / (n + 1)` centred at the origin. -/
noncomputable def mollBump (d n : ℕ) : ContDiffBump (0 : Vec d) :=
  ⟨mollScale n / 2, mollScale n, half_pos (mollScale_pos n), half_lt_self (mollScale_pos n)⟩

/-- The normalized mollifier of radius `1 / (n + 1)`. -/
noncomputable def moll (d n : ℕ) : Vec d → ℝ := (mollBump d n).normed volume

/-- Mollification at scale `1 / (n + 1)`. -/
noncomputable def mollify (n : ℕ) (F : Vec d → ℝ) : Vec d → ℝ :=
  moll d n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F

theorem mollify_apply (n : ℕ) (F : Vec d → ℝ) (x : Vec d) :
    mollify n F x = ∫ t, moll d n t * F (x - t) := by
  simp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

theorem moll_nonneg (n : ℕ) (t : Vec d) : 0 ≤ moll d n t := (mollBump d n).nonneg_normed t

theorem integral_moll (n : ℕ) : ∫ t, moll d n t = 1 := (mollBump d n).integral_normed

theorem continuous_moll (n : ℕ) : Continuous (moll d n) := (mollBump d n).continuous_normed

theorem hasCompactSupport_moll (n : ℕ) : HasCompactSupport (moll d n) :=
  (mollBump d n).hasCompactSupport_normed

theorem integrable_moll (n : ℕ) : Integrable (moll d n) :=
  (continuous_moll n).integrable_of_hasCompactSupport (hasCompactSupport_moll n)

theorem moll_eq_zero_of_le (n : ℕ) {t : Vec d} (ht : mollScale n ≤ ‖t‖) : moll d n t = 0 := by
  have hsupp := (mollBump d n).support_normed_eq (μ := volume)
  by_contra hne
  have hmem : t ∈ Function.support (moll d n) := hne
  rw [moll, hsupp] at hmem
  have h1 : ‖t‖ < (mollBump d n).rOut := by simpa [mem_ball, dist_zero_right] using hmem
  change ‖t‖ < mollScale n at h1
  linarith

/-- The integrand of a bounded measurable function against the mollifier is integrable. -/
theorem integrable_moll_mul {F : Vec d → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ y, |F y| ≤ C) (n : ℕ) (x : Vec d) :
    Integrable fun t => moll d n t * F (x - t) := by
  refine Integrable.mono' ((integrable_moll n).mul_const C) ?_
    (Eventually.of_forall fun t => ?_)
  · exact (continuous_moll n).aestronglyMeasurable.mul
      (hF.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (moll_nonneg n t)]
    exact mul_le_mul_of_nonneg_left (hC _) (moll_nonneg n t)

/-- A mollified function obeys the same pointwise bound. -/
theorem abs_mollify_le {F : Vec d → ℝ} {C : ℝ} (hC : ∀ y, |F y| ≤ C)
    (n : ℕ) (x : Vec d) : |mollify n F x| ≤ C := by
  rw [mollify_apply, ← Real.norm_eq_abs]
  calc ‖∫ t, moll d n t * F (x - t)‖ ≤ ∫ t, moll d n t * C := by
        refine norm_integral_le_of_norm_le ((integrable_moll n).mul_const C)
          (Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (moll_nonneg n t)]
        exact mul_le_mul_of_nonneg_left (hC _) (moll_nonneg n t)
    _ = C := by rw [integral_mul_const, integral_moll, one_mul]

/-- Mollification is monotone on bounded measurable functions. -/
theorem mollify_mono {F G : Vec d → ℝ} (hF : Measurable F) (hG : Measurable G) {C : ℝ}
    (hFC : ∀ y, |F y| ≤ C) (hGC : ∀ y, |G y| ≤ C) (hFG : ∀ y, F y ≤ G y) (n : ℕ)
    (x : Vec d) : mollify n F x ≤ mollify n G x := by
  rw [mollify_apply, mollify_apply]
  exact integral_mono (integrable_moll_mul hF hFC n x) (integrable_moll_mul hG hGC n x)
    fun t => mul_le_mul_of_nonneg_left (hFG _) (moll_nonneg n t)

/-- The absolute value of a mollification is at most the mollification of the absolute value. -/
theorem abs_mollify_le_mollify_abs {F : Vec d → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ y, |F y| ≤ C) (n : ℕ) (x : Vec d) :
    |mollify n F x| ≤ mollify n (fun y => |F y|) x := by
  have hC' : ∀ y, |(fun y => |F y|) y| ≤ C := fun y => by simpa using hC y
  have hFa : Measurable fun y => |F y| := continuous_abs.measurable.comp hF
  rw [abs_le]
  constructor
  · have h := mollify_mono (F := fun y => -F y) (hF.neg) hFa (C := C)
      (fun y => by simpa using hC y) hC' (fun y => neg_le_abs (F y)) n x
    have hneg : mollify n (fun y => -F y) x = -mollify n F x := by
      rw [mollify_apply, mollify_apply, ← integral_neg]
      congr 1
      funext t
      ring
    linarith
  · exact mollify_mono hF hFa hC hC' (fun y => le_abs_self (F y)) n x

/-- Hölder's inequality for a mollification. -/
theorem enorm_mollify_le {p q : ℝ≥0∞} [hpq : q.HolderConjugate p] {F : Vec d → ℝ}
    (hF : AEStronglyMeasurable F volume) (n : ℕ) (x : Vec d) :
    ‖mollify n F x‖ₑ ≤ eLpNorm (moll d n) q volume * eLpNorm F p volume := by
  have h := enorm_convolution_le (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (p := q) (q := p) (continuous_moll (d := d) n).aestronglyMeasurable hF x
  refine h.trans ?_
  calc ‖ContinuousLinearMap.lsmul ℝ ℝ‖ₑ * eLpNorm (moll d n) q volume * eLpNorm F p volume
      ≤ 1 * eLpNorm (moll d n) q volume * eLpNorm F p volume := by
        gcongr
        rw [enorm_eq_nnnorm]
        exact_mod_cast ContinuousLinearMap.opNorm_lsmul_le
    _ = eLpNorm (moll d n) q volume * eLpNorm F p volume := by rw [one_mul]

/-- Commutator of mollification and multiplication by a function of small oscillation. -/
theorem abs_mul_mollify_sub_le {A G : Vec d → ℝ} (hA : Measurable A) (hG : Measurable G)
    {CA CG : ℝ} (hAC : ∀ y, |A y| ≤ CA) (hGC : ∀ y, |G y| ≤ CG) {n : ℕ} {ω : ℝ}
    (hω : ∀ y z, ‖y - z‖ < mollScale n → |A y - A z| ≤ ω) (x : Vec d) :
    |A x * mollify n G x - mollify n (fun y => A y * G y) x| ≤
      ω * mollify n (fun y => |G y|) x := by
  have hAG : ∀ y, |A y * G y| ≤ CA * CG := fun y => by
    rw [abs_mul]
    exact mul_le_mul (hAC y) (hGC y) (abs_nonneg _) ((abs_nonneg _).trans (hAC y))
  have hGabs : ∀ y, |(fun y => |G y|) y| ≤ CG := fun y => by simpa using hGC y
  have i1 := integrable_moll_mul hG hGC n x
  have i2 := integrable_moll_mul (F := fun y => A y * G y) (hA.mul hG) hAG n x
  have i3 := integrable_moll_mul (F := fun y => |G y|) (continuous_abs.measurable.comp hG)
    hGabs n x
  rw [mollify_apply, mollify_apply, mollify_apply, ← integral_const_mul, ← integral_sub
    (i1.const_mul _) i2, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (i3.const_mul ω) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  have hm := moll_nonneg (d := d) n t
  by_cases ht : ‖t‖ < mollScale n
  · have hosc : |A x - A (x - t)| ≤ ω := hω x (x - t) (by simpa using ht)
    calc |A x * (moll d n t * G (x - t)) - moll d n t * (A (x - t) * G (x - t))|
        = moll d n t * |G (x - t)| * |A x - A (x - t)| := by
          rw [show A x * (moll d n t * G (x - t)) - moll d n t * (A (x - t) * G (x - t)) =
            moll d n t * G (x - t) * (A x - A (x - t)) by ring, abs_mul, abs_mul,
            abs_of_nonneg hm]
      _ ≤ moll d n t * |G (x - t)| * ω := by gcongr
      _ = ω * (moll d n t * |G (x - t)|) := by ring
  · rw [moll_eq_zero_of_le n (not_lt.mp ht)]
    simp

/-- A mollification of a bounded measurable function is continuous. -/
theorem continuous_mollify {F : Vec d → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ y, |F y| ≤ C)
    (n : ℕ) : Continuous (mollify n F) := by
  have hloc : LocallyIntegrable F volume := by
    refine (memLp_top_of_bound hF.aestronglyMeasurable C
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hC y)).locallyIntegrable
      le_top
  exact (hasCompactSupport_moll n).continuous_convolution_left _ (continuous_moll n) hloc

/-- A mollification of a compactly supported smooth function is compactly supported and smooth. -/
theorem contDiff_mollify {g : Vec d → ℝ} (hg : Continuous g) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify n g) :=
  (hasCompactSupport_moll n).contDiff_convolution_left _ ((mollBump d n).contDiff_normed)
    hg.locallyIntegrable

theorem hasCompactSupport_mollify {g : Vec d → ℝ} (hgc : HasCompactSupport g) (n : ℕ) :
    HasCompactSupport (mollify n g) :=
  (hasCompactSupport_moll n).convolution _ hgc

/-- Mollification converges uniformly for uniformly continuous functions. -/
theorem eventually_abs_mollify_sub_le {g : Vec d → ℝ} (hg : UniformContinuous g)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x, |mollify n g x - g x| ≤ ε := by
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.mp hg ε hε
  filter_upwards [tendsto_mollScale.eventually (gt_mem_nhds hδ)] with n hn x
  have h := (mollBump d n).dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := ε)
    hg.continuous.aestronglyMeasurable fun y hy => by
      refine (hδε ?_).le
      exact lt_of_lt_of_le (mem_ball.mp hy) (le_of_lt hn)
  rw [Real.dist_eq] at h
  exact h

/-- Compactly supported smooth functions are dense in `Lᵖ`. -/
theorem exists_contDiff_eLpNorm_sub_le {p : ℝ≥0∞} (hp : p ≠ ∞) (hp1 : 1 ≤ p)
    {F : Vec d → ℝ} (hF : MemLp F p volume) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      eLpNorm (F - g) p volume ≤ ε := by
  have hε2 : ε / 2 ≠ 0 := (ENNReal.div_pos hε ENNReal.ofNat_ne_top).ne'
  obtain ⟨g₀, hg₀c, hg₀, hg₀cont, hg₀mem⟩ := hF.exists_hasCompactSupport_eLpNorm_sub_le hp hε2
  have huc : UniformContinuous g₀ := hg₀c.uniformContinuous_of_continuous hg₀cont
  set K : Set (Vec d) := tsupport g₀ + closedBall (0 : Vec d) 1 with hK
  have hKc : IsCompact K := hg₀c.isCompact.add (isCompact_closedBall (0 : Vec d) 1)
  have hKfin : volume K < ∞ := hKc.measure_lt_top
  set c : ℝ≥0∞ := volume K ^ p.toReal⁻¹ with hc
  have hctop : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    hKfin.ne
  have hlim : Tendsto (fun η : ℝ => c * ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun η : ℝ => ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr hctop)
  have hpos : (0 : ℝ≥0∞) < ε / 2 := pos_iff_ne_zero.mpr hε2
  obtain ⟨η, hηc, hηpos⟩ := ((hlim.eventually (gt_mem_nhds hpos)).and
    self_mem_nhdsWithin).exists
  obtain ⟨n, hn⟩ := (eventually_abs_mollify_sub_le huc hηpos).exists
  refine ⟨mollify n g₀, contDiff_mollify hg₀cont n, hasCompactSupport_mollify hg₀c n, ?_⟩
  have hsupp : Function.support (g₀ - mollify n g₀) ⊆ K := by
    intro x hx
    by_cases hg0 : g₀ x = 0
    · have hm : mollify n g₀ x ≠ 0 := by
        intro hm
        apply hx
        simp [hg0, hm]
      have hmem := support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ)
        (μ := volume) (f := moll d n) (g := g₀) hm
      obtain ⟨t, ht, y, hy, rfl⟩ := hmem
      have ht' : ‖t‖ < mollScale n := by
        by_contra hle
        exact ht (moll_eq_zero_of_le n (not_lt.mp hle))
      refine ⟨y, subset_tsupport _ hy, t, ?_, add_comm _ _⟩
      rw [mem_closedBall, dist_zero_right]
      exact ht'.le.trans (mollScale_le_one n)
    · exact ⟨x, subset_tsupport _ hg0, 0, mem_closedBall_self zero_le_one, add_zero x⟩
  have hmeas : AEStronglyMeasurable (g₀ - mollify n g₀) volume :=
    (hg₀cont.sub (contDiff_mollify hg₀cont n).continuous).aestronglyMeasurable
  have hbound : eLpNorm (g₀ - mollify n g₀) p volume ≤ ε / 2 := by
    rw [← eLpNorm_restrict_eq_of_support_subset hmeas hsupp]
    refine (eLpNorm_le_of_ae_bound hmeas.restrict (C := η)
      (Eventually.of_forall fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm]
      exact hn x
    · rw [Measure.restrict_apply_univ]
      exact hηc.le
  calc eLpNorm (F - mollify n g₀) p volume = eLpNorm ((F - g₀) + (g₀ - mollify n g₀)) p volume := by
        congr 1
        abel
    _ ≤ eLpNorm (F - g₀) p volume + eLpNorm (g₀ - mollify n g₀) p volume := eLpNorm_add_le hp1
    _ ≤ ε / 2 + ε / 2 := add_le_add hg₀ hbound
    _ = ε := ENNReal.add_halves ε

end EinsteinFull.StroockVaradhan
