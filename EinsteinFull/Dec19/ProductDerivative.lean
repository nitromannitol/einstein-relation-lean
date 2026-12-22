import EinsteinFull.Calculus.ComplexLpChainSupport
import EinsteinFull.Calculus.ComplexTranslationSupport
import EinsteinFull.Frozen.ComplexHorizontalDerivative

/-!
# Product rule for the horizontal derivative

If `f` has the strong `L²` horizontal derivative `g` in direction `e_i`, and the multiplier `m`
is bounded and differentiable along every orbit with bounded orbit derivative `m'`, then `m f`
has the strong `L²` horizontal derivative `m g + m' f`.

The difference quotient of `m f` splits into `m_t (D_t f - g)`, where `m_t` is the translated
multiplier and `D_t f` the difference quotient of `f`, plus a remainder. The first part tends to
zero because `m_t` is uniformly bounded. The remainder tends to zero pointwise along orbits, and
the mean value inequality dominates it by a fixed square integrable function.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace EinsteinFull
open EinsteinRelation

/-- The pointwise remainder of the product rule along one orbit is bounded: if `φ` is
differentiable on the line with `‖φ‖ ≤ K` and `‖φ'‖ ≤ K'`, then the remainder at a nonzero
time is at most `2 K ‖G‖ + 2 K' ‖F‖`. -/
theorem norm_productRemainder_le {φ φ' : ℝ → ℂ} {K K' : ℝ}
    (h : ∀ t, HasDerivAt φ (φ' t) t ∧ ‖φ t‖ ≤ K ∧ ‖φ' t‖ ≤ K') (G F : ℂ) {t : ℝ}
    (ht : t ≠ 0) :
    ‖(φ t - φ 0) * G + ((t : ℂ)⁻¹ * (φ t - φ 0) - φ' 0) * F‖ ≤
      2 * K * ‖G‖ + 2 * K' * ‖F‖ := by
  -- The mean value inequality on the whole line.
  have hmv : ‖φ t - φ 0‖ ≤ K' * ‖t - 0‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (h x).1.hasDerivWithinAt) (fun x _ => (h x).2.2) (mem_univ 0) (mem_univ t)
  rw [sub_zero, Real.norm_eq_abs] at hmv
  have h1 : ‖φ t - φ 0‖ ≤ 2 * K :=
    calc ‖φ t - φ 0‖ ≤ ‖φ t‖ + ‖φ 0‖ := norm_sub_le _ _
      _ ≤ K + K := add_le_add (h t).2.1 (h 0).2.1
      _ = 2 * K := by ring
  have h2 : ‖(t : ℂ)⁻¹ * (φ t - φ 0)‖ ≤ K' := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      inv_mul_le_iff₀ (abs_pos.mpr ht)]
    exact hmv.trans_eq (mul_comm _ _)
  have h3 : ‖(t : ℂ)⁻¹ * (φ t - φ 0) - φ' 0‖ ≤ 2 * K' :=
    calc _ ≤ ‖(t : ℂ)⁻¹ * (φ t - φ 0)‖ + ‖φ' 0‖ := norm_sub_le _ _
      _ ≤ K' + K' := add_le_add h2 (h 0).2.2
      _ = 2 * K' := by ring
  calc _ ≤ ‖(φ t - φ 0) * G‖ + ‖((t : ℂ)⁻¹ * (φ t - φ 0) - φ' 0) * F‖ := norm_add_le _ _
    _ = ‖φ t - φ 0‖ * ‖G‖ + ‖(t : ℂ)⁻¹ * (φ t - φ 0) - φ' 0‖ * ‖F‖ := by
      rw [norm_mul, norm_mul]
    _ ≤ 2 * K * ‖G‖ + 2 * K' * ‖F‖ :=
      add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))

/-- The pointwise remainder of the product rule along one orbit tends to zero: `φ` is
continuous at `0` and its slope at `0` tends to the derivative. -/
theorem tendsto_productRemainder {φ : ℝ → ℂ} {c : ℂ} (hφ : HasDerivAt φ c 0) (G F : ℂ) :
    Tendsto (fun t : ℝ => (φ t - φ 0) * G + ((t : ℂ)⁻¹ * (φ t - φ 0) - c) * F)
      (𝓝[≠] 0) (𝓝 0) := by
  have hc : Tendsto (fun t => φ t - φ 0) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have := hφ.continuousAt.tendsto.sub_const (φ 0)
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * (φ t - φ 0)) (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
    have := hasDerivAt_iff_tendsto_slope_zero.mp hφ
    simpa only [zero_add, Complex.real_smul, Complex.ofReal_inv] using this
  have := (hc.mul_const G).add ((hs.sub_const c).mul_const F)
  simpa only [zero_mul, sub_self, add_zero] using this

/-- The translated multiplier times the error of the difference quotient of `f` tends to zero
in `L²`, because the translated multiplier is bounded by `K` uniformly in time. -/
theorem exists_tendsto_multiplier_mul_quotient_sub {d : ℕ} {Q : Measure (FieldPair d)}
    {hQ : IsStationary Q} {i : Fin d} {f g : Lp ℂ 2 Q}
    (hf : HasComplexHorizontalDerivative Q hQ i f g) (m : FieldPair d → ℂ)
    (hm : AEStronglyMeasurable m Q) (K : ℝ)
    (hmK : ∀ t : ℝ, ∀ᵐ ω ∂Q, ‖m (translate (t • unitVector i) ω)‖ ≤ K) :
    ∃ S : ℝ → Lp ℂ 2 Q, Tendsto S (𝓝[≠] 0) (𝓝 0) ∧ ∀ t : ℝ,
      (S t : FieldPair d → ℂ) =ᵐ[Q] fun ω => m (translate (t • unitVector i) ω) *
        ((t : ℂ)⁻¹ * (f (translate (t • unitVector i) ω) - f ω) - g ω) := by
  have hf' : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ •
      (complexTranslation Q hQ (t • unitVector i) f - f)) (𝓝[≠] (0 : ℝ)) (𝓝 g) := hf
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun ω => m (translate (t • unitVector i) ω)) Q :=
    fun t => hm.comp_measurePreserving (measurePreserving_translate Q hQ _)
  have hmem : ∀ t : ℝ, MemLp (fun ω => m (translate (t • unitVector i) ω) *
      ((t : ℂ)⁻¹ • (complexTranslation Q hQ (t • unitVector i) f - f) - g) ω) 2 Q := fun t =>
    (Lp.memLp _).of_le_mul (c := K) ((hmeas t).mul (Lp.aestronglyMeasurable _)) (by
      filter_upwards [hmK t] with ω hω
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hω (norm_nonneg _))
  refine ⟨fun t => (hmem t).toLp _, ?_, ?_⟩
  · have hle : ∀ t : ℝ, ‖(hmem t).toLp _‖ ≤ K *
        ‖(t : ℂ)⁻¹ • (complexTranslation Q hQ (t • unitVector i) f - f) - g‖ := fun t => by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(hmem t).coeFn_toLp, hmK t] with ω h1 h2
      rw [h1, norm_mul]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    have hD := ((hf'.sub_const g).norm).const_mul K
    rw [sub_self, norm_zero, mul_zero] at hD
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun t => norm_nonneg _) hle hD
  · intro t
    filter_upwards [(hmem t).coeFn_toLp,
      Lp.coeFn_sub ((t : ℂ)⁻¹ • (complexTranslation Q hQ (t • unitVector i) f - f)) g,
      Lp.coeFn_smul ((t : ℂ)⁻¹) (complexTranslation Q hQ (t • unitVector i) f - f),
      Lp.coeFn_sub (complexTranslation Q hQ (t • unitVector i) f) f,
      coeFn_complexTranslation Q hQ (t • unitVector i) f] with ω h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, Pi.sub_apply, h5, smul_eq_mul]

/-- Product rule for a multiplier that is bounded and differentiable along every orbit. -/
theorem hasComplexHorizontalDerivative_mul_bounded {d : ℕ} {Q : Measure (FieldPair d)}
    [IsFiniteMeasure Q] {hQ : IsStationary Q} {i : Fin d} {f g u v w : Lp ℂ 2 Q}
    (hf : HasComplexHorizontalDerivative Q hQ i f g) (m m' : FieldPair d → ℂ)
    (hm : AEStronglyMeasurable m Q) (K K' : ℝ)
    (hmm : ∀ᵐ ω ∂Q, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => m (translate (s • unitVector i) ω))
        (m' (translate (t • unitVector i) ω)) t ∧
      ‖m (translate (t • unitVector i) ω)‖ ≤ K ∧ ‖m' (translate (t • unitVector i) ω)‖ ≤ K')
    (hu : (u : FieldPair d → ℂ) =ᵐ[Q] fun ω => m ω * f ω)
    (hv : (v : FieldPair d → ℂ) =ᵐ[Q] fun ω => m ω * g ω)
    (hw : (w : FieldPair d → ℂ) =ᵐ[Q] fun ω => m' ω * f ω) :
    HasComplexHorizontalDerivative Q hQ i u (v + w) := by
  have hmK : ∀ t : ℝ, ∀ᵐ ω ∂Q, ‖m (translate (t • unitVector i) ω)‖ ≤ K := fun t => by
    filter_upwards [hmm] with ω hω using (hω t).2.1
  obtain ⟨S, hS, hSeq⟩ := exists_tendsto_multiplier_mul_quotient_sub hf m hm K hmK
  -- The remainder of the difference quotient of `m f` after removing `v + w` and `S t`.
  have hR : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ •
      (complexTranslation Q hQ (t • unitVector i) u - u) - (v + w) - S t)
      (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_complexLp_of_dominated
      (F := fun t ω => (m (translate (t • unitVector i) ω) - m ω) * g ω +
        ((t : ℂ)⁻¹ * (m (translate (t • unitVector i) ω) - m ω) - m' ω) * f ω)
      (f := fun _ => 0) ?_ (Lp.coeFn_zero _ _ _)
      (b := fun ω => 2 * K * ‖g ω‖ + 2 * K' * ‖f ω‖) ?_ ?_ ?_
    · intro t
      have hτ := (measurePreserving_translate Q hQ (t • unitVector i)).quasiMeasurePreserving
      have hu' : ∀ᵐ ω ∂Q, u (translate (t • unitVector i) ω) =
          m (translate (t • unitVector i) ω) * f (translate (t • unitVector i) ω) := hτ.ae hu
      filter_upwards [hu', hu, hv, hw, hSeq t,
        Lp.coeFn_sub ((t : ℂ)⁻¹ • (complexTranslation Q hQ (t • unitVector i) u - u) - (v + w))
          (S t),
        Lp.coeFn_sub ((t : ℂ)⁻¹ • (complexTranslation Q hQ (t • unitVector i) u - u)) (v + w),
        Lp.coeFn_smul ((t : ℂ)⁻¹) (complexTranslation Q hQ (t • unitVector i) u - u),
        Lp.coeFn_sub (complexTranslation Q hQ (t • unitVector i) u) u,
        Lp.coeFn_add v w,
        coeFn_complexTranslation Q hQ (t • unitVector i) u]
        with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      rw [h6, Pi.sub_apply, h7, Pi.sub_apply, h8, Pi.smul_apply, h9, Pi.sub_apply, h11, h10,
        Pi.add_apply, h5, h1, h2, h3, h4, smul_eq_mul]
      ring
    · have hb : MemLp (fun ω => 2 * K * ‖g ω‖ + 2 * K' * ‖f ω‖) 2 Q :=
        ((Lp.memLp g).norm.const_mul (2 * K)).add ((Lp.memLp f).norm.const_mul (2 * K'))
      exact hb.integrable_sq
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hmm] with ω hω
      have hb := norm_productRemainder_le
        (φ := fun s : ℝ => m (translate (s • unitVector i) ω))
        (φ' := fun s : ℝ => m' (translate (s • unitVector i) ω)) hω (g ω) (f ω) ht
      simp only [zero_smul, translate_zero] at hb
      simpa only [sub_zero] using hb
    · filter_upwards [hmm] with ω hω
      have hl := tendsto_productRemainder
        (φ := fun s : ℝ => m (translate (s • unitVector i) ω)) (hω 0).1 (g ω) (f ω)
      simp only [zero_smul, translate_zero] at hl
      exact hl
  have h2 := (hR.add hS).add_const (v + w)
  simp only [sub_add_cancel, zero_add] at h2
  exact h2

end EinsteinFull
