import EinsteinFull.Calculus.C2EndpointTransposeLocalObservation
import EinsteinFull.Calculus.S5OffDiagonalSupport
import EinsteinFull.Calculus.CLSpatialDilation
import EinsteinFull.Calculus.C19FirstUnitGradientProjection

/-! Local maximum estimate for the physical transpose evolution of one fixed
continuous elliptic field, at every space scale `R` with `R² ≤ t` and
`R ‖ζ‖ ≤ 1`. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace EinsteinFull
open EinsteinRelation

variable {d : ℕ}

/-- Lebesgue measure under an affine dilation. -/
theorem adj_map_affine (x₀ : Vec d) {R : ℝ} (hR : 0 < R) :
    Measure.map (fun z : Vec d => x₀ + R • z) volume =
      ENNReal.ofReal (R ^ d)⁻¹ • volume := by
  have h1 : (fun z : Vec d => x₀ + R • z) = (fun y => x₀ + y) ∘ (fun z => R • z) := rfl
  rw [h1, ← Measure.map_map (measurable_const_add x₀) (measurable_const_smul R),
    Measure.map_addHaar_smul volume hR.ne', Measure.map_smul,
    (measurePreserving_add_left volume x₀).map_eq]
  rw [Module.finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos hR d))]
  all_goals exact (measurable_const_add x₀).aemeasurable

theorem adj_qmp (x₀ : Vec d) {R : ℝ} (hR : 0 < R) :
    Measure.QuasiMeasurePreserving (fun z : Vec d => x₀ + R • z) volume volume :=
  ⟨(measurable_const_add x₀).comp (measurable_const_smul R), by
    rw [adj_map_affine x₀ hR]
    exact Measure.smul_absolutelyContinuous⟩

theorem adj_integral_affine (x₀ : Vec d) {R : ℝ} (hR : 0 < R) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Vec d → E) :
    (∫ z, h (x₀ + R • z)) = (R ^ d)⁻¹ • ∫ y, h y := by
  rw [Measure.integral_comp_smul volume (fun y => h (x₀ + y)) R, integral_add_left_eq_self,
    Module.finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos hR d))]

/-- The pullback `f ↦ f (x₀ + R ·)` on `L²`. -/
def adjPull (x₀ : Vec d) (R : ℝ) (hR : 0 < R) :
    Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Vec d)) :=
  (clrDil R hR.ne').comp
    (Lp.compMeasurePreservingₗᵢ ℂ (fun y : Vec d => x₀ + y)
      (measurePreserving_add_left volume x₀)).toContinuousLinearMap

theorem adjPull_coe (x₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (f : Lp ℂ 2 (volume : Measure (Vec d))) :
    (adjPull x₀ R hR f : Vec d → ℂ) =ᵐ[volume] fun z => f (x₀ + R • z) := by
  have h1 := clrDil_coe R hR.ne'
    ((Lp.compMeasurePreservingₗᵢ ℂ (fun y : Vec d => x₀ + y)
      (measurePreserving_add_left volume x₀)).toContinuousLinearMap f)
  have h2 := (clr_dil_qmp (d := d) R hR.ne').ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_add_left volume x₀))
  exact h1.trans h2

/-- Weak derivatives under an affine dilation, tested on any set. -/
theorem adj_weakPartial (x₀ : Vec d) {R : ℝ} (hR : 0 < R) (j : Fin d)
    {f g F G : Vec d → ℝ} {m : ℝ}
    (h : HasWeakPartialDerivative Set.univ j f g)
    (hF : F =ᵐ[volume] fun z => m * f (x₀ + R • z))
    (hG : G =ᵐ[volume] fun z => m * R * g (x₀ + R • z))
    (hFl : LocallyIntegrable F volume) (hGl : LocallyIntegrable G volume)
    (K : Set (Vec d)) : HasWeakPartialDerivative K j F G := by
  refine ⟨hFl.locallyIntegrableOn _, hGl.locallyIntegrableOn _, fun φ hφ => ?_⟩
  obtain ⟨hφs, hφc, hφK⟩ := hφ
  have hd0 (x : Vec d) (hx : x ∉ K) : coordinateDerivative j φ x = 0 := by
    unfold coordinateDerivative
    rw [fderiv_of_notMem_tsupport ℝ (fun hm => hx (hφK hm))]
    rfl
  have h0 (x : Vec d) (hx : x ∉ K) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hx (hφK hm))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hd0 x hx, mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [h0 x hx, mul_zero])]
  set ψ : Vec d → ℝ := fun y => φ (R⁻¹ • (y - x₀)) with hψdef
  have hψs : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    hφs.comp ((contDiff_id.sub contDiff_const).const_smul R⁻¹)
  have hψc : HasCompactSupport ψ :=
    hφc.comp_homeomorph ((Homeomorph.addRight (-x₀)).trans
      (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne')))
  have key := h.2.2 ψ ⟨hψs, hψc, Set.subset_univ _⟩
  simp only [Measure.restrict_univ] at key
  have hinv (z : Vec d) : R⁻¹ • (x₀ + R • z - x₀) = z := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hψv (z : Vec d) : ψ (x₀ + R • z) = φ z := by
    simp only [hψdef, hinv]
  have hψd (z : Vec d) :
      coordinateDerivative j ψ (x₀ + R • z) = R⁻¹ * coordinateDerivative j φ z := by
    have hin : HasFDerivAt (fun y : Vec d => R⁻¹ • (y - x₀))
        (R⁻¹ • ContinuousLinearMap.id ℝ (Vec d)) (x₀ + R • z) :=
      ((hasFDerivAt_id _).sub_const x₀).const_smul R⁻¹
    have hout : HasFDerivAt φ (fderiv ℝ φ z) (R⁻¹ • (x₀ + R • z - x₀)) := by
      rw [hinv]
      exact ((hφs.differentiable (by simp)) z).hasFDerivAt
    have hc := (hout.comp (x₀ + R • z) hin).fderiv
    change fderiv ℝ (φ ∘ fun y => R⁻¹ • (y - x₀)) (x₀ + R • z) (unitVector j) = _
    rw [hc]
    simp [coordinateDerivative]
  have hL : (∫ x, F x * coordinateDerivative j φ x) =
      m * R * (R ^ d)⁻¹ * ∫ y, f y * coordinateDerivative j ψ y := by
    have hae : (fun x => F x * coordinateDerivative j φ x) =ᵐ[volume]
        fun x => (fun y => (m * R) * (f y * coordinateDerivative j ψ y)) (x₀ + R • x) := by
      filter_upwards [hF] with x hx
      rw [hx, hψd]
      field_simp
    rw [integral_congr_ae hae,
      adj_integral_affine x₀ hR (fun y => (m * R) * (f y * coordinateDerivative j ψ y)),
      integral_const_mul, smul_eq_mul]
    ring
  have hR' : (∫ x, G x * φ x) = m * R * (R ^ d)⁻¹ * ∫ y, g y * ψ y := by
    have hae : (fun x => G x * φ x) =ᵐ[volume]
        fun x => (fun y => (m * R) * (g y * ψ y)) (x₀ + R • x) := by
      filter_upwards [hG] with x hx
      rw [hx, hψv]
      ring
    rw [integral_congr_ae hae, adj_integral_affine x₀ hR (fun y => (m * R) * (g y * ψ y)),
      integral_const_mul, smul_eq_mul]
    ring
  rw [hL, hR', key]
  ring

/-- Weak divergence under an affine dilation, tested on any set. -/
theorem adj_weakDiv (x₀ : Vec d) {R : ℝ} (hR : 0 < R)
    {S F : Vec d → Vec d} {q Q : Vec d → ℝ} {m : ℝ}
    (h : HasWeakDivergence Set.univ S q)
    (hF : ∀ j, (fun z => F z j) =ᵐ[volume] fun z => m * S (x₀ + R • z) j)
    (hQ : Q =ᵐ[volume] fun z => m * R * q (x₀ + R • z))
    (hFl : ∀ j, LocallyIntegrable (fun z => F z j) volume)
    (hQl : LocallyIntegrable Q volume)
    (K : Set (Vec d)) : HasWeakDivergence K F Q := by
  refine ⟨fun j => (hFl j).locallyIntegrableOn _, hQl.locallyIntegrableOn _, fun φ hφ => ?_⟩
  obtain ⟨hφs, hφc, hφK⟩ := hφ
  have hd0 (x : Vec d) (hx : x ∉ K) : gradient φ x = 0 := by
    funext j
    unfold gradient coordinateDerivative
    rw [fderiv_of_notMem_tsupport ℝ (fun hm => hx (hφK hm))]
    rfl
  have h0 (x : Vec d) (hx : x ∉ K) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hx (hφK hm))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hd0 x hx]; simp [dot]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [h0 x hx, mul_zero])]
  set ψ : Vec d → ℝ := fun y => φ (R⁻¹ • (y - x₀)) with hψdef
  have hψs : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    hφs.comp ((contDiff_id.sub contDiff_const).const_smul R⁻¹)
  have hψc : HasCompactSupport ψ :=
    hφc.comp_homeomorph ((Homeomorph.addRight (-x₀)).trans
      (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne')))
  have key := h.2.2 ψ ⟨hψs, hψc, Set.subset_univ _⟩
  simp only [Measure.restrict_univ] at key
  have hinv (z : Vec d) : R⁻¹ • (x₀ + R • z - x₀) = z := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hψv (z : Vec d) : ψ (x₀ + R • z) = φ z := by
    simp only [hψdef, hinv]
  have hψd (z : Vec d) (j : Fin d) :
      gradient ψ (x₀ + R • z) j = R⁻¹ * gradient φ z j := by
    have hin : HasFDerivAt (fun y : Vec d => R⁻¹ • (y - x₀))
        (R⁻¹ • ContinuousLinearMap.id ℝ (Vec d)) (x₀ + R • z) :=
      ((hasFDerivAt_id _).sub_const x₀).const_smul R⁻¹
    have hout : HasFDerivAt φ (fderiv ℝ φ z) (R⁻¹ • (x₀ + R • z - x₀)) := by
      rw [hinv]
      exact ((hφs.differentiable (by simp)) z).hasFDerivAt
    have hc := (hout.comp (x₀ + R • z) hin).fderiv
    change fderiv ℝ (φ ∘ fun y => R⁻¹ • (y - x₀)) (x₀ + R • z) (unitVector j) = _
    rw [hc]
    simp [gradient, coordinateDerivative]
  have hL : (∫ x, dot (F x) (gradient φ x)) =
      m * R * (R ^ d)⁻¹ * ∫ y, dot (S y) (gradient ψ y) := by
    have hae : (fun x => dot (F x) (gradient φ x)) =ᵐ[volume]
        fun x => (fun y => (m * R) * dot (S y) (gradient ψ y)) (x₀ + R • x) := by
      filter_upwards [ae_all_iff.mpr hF] with x hx
      simp only [dot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hx j, hψd]
      field_simp
    rw [integral_congr_ae hae,
      adj_integral_affine x₀ hR (fun y => (m * R) * dot (S y) (gradient ψ y)),
      integral_const_mul, smul_eq_mul]
    ring
  have hR' : (∫ x, Q x * φ x) = m * R * (R ^ d)⁻¹ * ∫ y, q y * ψ y := by
    have hae : (fun x => Q x * φ x) =ᵐ[volume]
        fun x => (fun y => (m * R) * (q y * ψ y)) (x₀ + R • x) := by
      filter_upwards [hQ] with x hx
      rw [hx, hψv]
      ring
    rw [integral_congr_ae hae, adj_integral_affine x₀ hR (fun y => (m * R) * (q y * ψ y)),
      integral_const_mul, smul_eq_mul]
    ring
  rw [hL, hR', key]
  ring

theorem adj_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : Lp ℂ 2 μ) : ‖w‖ ^ 2 = ∫ z, ‖w z‖ ^ 2 ∂μ := by
  let : InnerProductSpace ℝ ℂ := InnerProductSpace.complexToReal
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- A joint representative of a continuous `L²` curve on a compact time set is
square integrable in space and time. -/
theorem adj_memLp_joint {I : Set ℝ} (hI : IsCompact I)
    {w : ℝ → Lp ℂ 2 (volume : Measure (Vec d))} (hw : Continuous w)
    {W : ℝ × Vec d → ℂ} (hW : Measurable W)
    (hrep : ∀ σ ∈ I, (fun z => W (σ, z)) =ᵐ[volume] w σ) :
    MemLp W 2 ((volume.restrict I).prod volume) := by
  apply (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mpr
  apply (integrable_prod_iff (hW.norm.pow_const 2).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem hI.measurableSet] with σ hσ
    exact ((Lp.memLp (w σ)).norm.integrable_sq).congr
      ((hrep σ hσ).symm.mono fun z h => congrArg (fun y : ℂ => ‖y‖ ^ 2) h)
  · have hc : IntegrableOn (fun σ => ‖w σ‖ ^ 2) I volume :=
      (hw.norm.pow 2).continuousOn.integrableOn_compact hI
    apply Integrable.congr hc
    filter_upwards [ae_restrict_mem hI.measurableSet] with σ hσ
    rw [adj_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [hrep σ hσ] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _), hz]

/-- The conservative real lift of a transpose solution on the time window
`[-1,1]`, from slices which are strongly continuous in `L²` on compact sets. -/
theorem adj_transpose_lift
    (K U : Set (Vec d)) (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K)
    (V : Set (PDE.Vec 2)) (hV : IsOpen V) (hVfinite : volume V < ⊤)
    (r : ℝ) (hr : ∀ y ∈ V, y 0 ≤ r)
    (A : Vec d → Mat d) (hA : Continuous A) (hAsym : ∀ x j k, A x j k = A x k j)
    (i : Fin d) (ζ : ℂ) (X Y : ℝ × Vec d → ℂ)
    (J : ℝ → Vec d → Fin d → ℂ)
    (hX2 : MemLp X 2 ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict K)))
    (hY2 : MemLp Y 2 ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict K)))
    (hJ2 : ∀ j, MemLp (fun p : ℝ × Vec d => J p.1 p.2 j) 2
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict K)))
    (hslice : ∀ s ∈ Icc (-1 : ℝ) 1,
      MemLp (fun x => X (s, x)) 2 (volume.restrict K))
    (hcont : ∀ t ∈ Icc (-1 : ℝ) 1,
      Tendsto (fun s => ∫ x in K, ‖X (s, x) - X (t, x)‖ ^ 2)
        (𝓝[Icc (-1 : ℝ) 1] t) (𝓝 0))
    (htime : ∀ᵐ x ∂volume.restrict K, ∀ L : ℂ →L[ℝ] ℝ,
      ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ (-1) = 0 → ψ 1 = 0 →
        (∫ s in (-1 : ℝ)..1,
          deriv ψ s * L (X (s, x)) + ψ s * L (Y (s, x))) = 0)
    (hgrad : ∀ s ∈ Icc (-1 : ℝ) 1,
      HasWeakGradient U (fun x => (X (s, x)).re) (fun x j => (J s x j).re) ∧
      HasWeakGradient U (fun x => (X (s, x)).im) (fun x j => (J s x j).im))
    (hspace : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ L : ℂ →L[ℝ] ℝ,
      HasWeakDivergence K
        (fun x j => L ((∑ k, (A x j k : ℂ) * J s x k) -
          2 * ζ * (A x j i : ℂ) * X (s, x)))
        (fun x => L (2 * Y (s, x)))) :
    ∃ w : PDE.ParH1Function (PDE.vecAppendEquiv d 2 ⁻¹' (U ×ˢ V))
        (Icc (-1 : ℝ) 1),
      (∀ z, w.toFun z = (Complex.exp
        ⟨z.1 (Fin.natAdd d (0 : Fin 2)), z.1 (Fin.natAdd d (1 : Fin 2))⟩ *
          X (z.2, (PDE.vecAppendEquiv d 2 z.1).1)).re) ∧
      ∀ M : ℝ, PDE.IsParabolicWeakSolution
        (fun z => Blueprint.shortTimeTransposeLiftMatrix
          (A (PDE.vecAppendEquiv d 2 z.1).1) i ζ M)
        (PDE.vecAppendEquiv d 2 ⁻¹' (U ×ˢ V)) (Icc (-1 : ℝ) 1) w := by
  have hm : (volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict U) ≤
      (volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict K) :=
    Measure.prod_mono le_rfl (Measure.restrict_mono_set volume hUK)
  have hst {f : ℝ × Vec d → ℂ}
      (hf : MemLp f 2 ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict U))) :
      MemLp (fun p : Vec d × ℝ => f (p.2, p.1)) 2
        (volume.restrict (U ×ˢ Icc (-1 : ℝ) 1)) := by
    have hs := hf.comp_measurePreserving
      (Measure.measurePreserving_swap
        (μ := volume.restrict U) (ν := volume.restrict (Icc (-1 : ℝ) 1)))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hs
  have hweak : ∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 1),
      PDE.HasWeakGradientOn U (fun x => (X (t, x)).re) (fun x j => (J t x j).re) ∧
      PDE.HasWeakGradientOn U (fun x => (X (t, x)).im) (fun x j => (J t x j).im) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    constructor
    · intro j φ hφ hφc hφU
      simpa only [coordinateDerivative, unitVector, PDE.basisVec] using
        ((hgrad t ht).1 j).2.2 φ ⟨hφ, hφc, hφU⟩
    · intro j φ hφ hφc hφU
      simpa only [coordinateDerivative, unitVector, PDE.basisVec] using
        ((hgrad t ht).2 j).2.2 φ ⟨hφ, hφc, hφU⟩
  obtain ⟨w, hw, hD, h0, h1⟩ := Blueprint.short_time_complex_lift_ParH1
    hU hV measurableSet_Icc hVfinite r hr
    (fun p => X (p.2, p.1)) (fun j p => J p.2 p.1 j)
    (hst (hX2.mono_measure hm)) (fun j => hst ((hJ2 j).mono_measure hm)) hweak
    (fun t ht L _ hLU => (hslice t ht).mono_measure
      (Measure.restrict_mono_set volume (hLU.trans hUK))) (by
      intro t ht L _ hLU
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hcont t ht)
      · exact Eventually.of_forall fun s => integral_nonneg (fun x => sq_nonneg _)
      · filter_upwards [eventually_mem_nhdsWithin] with s hs
        exact setIntegral_mono_set (((hslice s hs).sub (hslice t ht)).norm.integrable_sq)
          (ae_of_all _ (fun x => sq_nonneg _)) (Eventually.of_forall (hLU.trans hUK)))
  refine ⟨w, hw, ?_⟩
  intro M
  let μ := (volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict K)
  let : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hu : Integrable X μ := hX2.integrable (by norm_num)
  have hmul {f g : ℝ × Vec d → ℂ} (hf : Continuous f) (hg : Integrable g μ) :
      Integrable (fun p => f p * g p) μ := by
    dsimp only [μ] at hg ⊢
    rw [Measure.prod_restrict] at hg ⊢
    exact IntegrableOn.continuousOn_mul hf.continuousOn hg (isCompact_Icc.prod hK)
  have ha (j k : Fin d) : Continuous (fun p : ℝ × Vec d => (A p.2 j k : ℂ)) :=
    Complex.continuous_ofReal.comp ((hA.matrix_elem j k).comp continuous_snd)
  have hp (j : Fin d) : Integrable (fun p : ℝ × Vec d =>
      (1 / 2 : ℂ) * ∑ k, (A p.2 k j : ℂ) * J p.1 p.2 k -
        ζ * (A p.2 j i : ℂ) * X p) μ := by
    apply Integrable.congr
      (((integrable_finsetSum Finset.univ fun k _ =>
        hmul (ha k j) ((hJ2 k).integrable (by norm_num))).const_mul (1 / 2 : ℂ)).sub
          ((hmul (ha j i) hu).const_mul ζ))
    exact ae_of_all _ fun p => by simp only [Pi.sub_apply, mul_assoc]
  have hswap {f : ℝ × Vec d → ℂ} (hf : Integrable f μ) :
      IntegrableOn (fun z : Vec d × ℝ => f (z.2, z.1))
        (U ×ˢ Icc (-1 : ℝ) 1) := by
    change Integrable (fun z : Vec d × ℝ => f (z.2, z.1))
      (volume.restrict (U ×ˢ Icc (-1 : ℝ) 1))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (Measure.measurePreserving_swap
      (μ := volume.restrict U) (ν := volume.restrict (Icc (-1 : ℝ) 1))).integrable_comp_of_integrable
        (hf.mono_measure hm)
  apply Blueprint.short_time_transpose_lift_isParabolicWeakSolution hU.measurableSet
    hV.measurableSet measurableSet_Icc hVfinite r hr A i (fun p => X (p.2, p.1))
    (fun j p => J p.2 p.1 j) ζ M (hswap hu) (fun j => hswap (hp j)) ?_ w hw hD h0 h1
  intro ψ e
  have hsp : ∀ᵐ s ∂volume.restrict (Ioo (-1 : ℝ) 1), ∀ L : ℂ →L[ℝ] ℝ,
      HasWeakDivergence K
        (fun x j => L ((∑ k, (A x j k : ℂ) * J s x k) -
          2 * ζ * (A x j i : ℂ) * X (s, x)))
        (fun x => L (2 * Y (s, x))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hspace s (Ioo_subset_Icc_self hs)
  have he := Blueprint.short_time_transpose_conservative_parabolic_test
    K U hK hU hUK A hA i ζ X Y J hX2 hY2 hJ2 htime hsp ψ e
  convert he using 1
  congr 1
  funext z
  congr 2
  funext j
  rw [show (∑ k, (A z.1 j k : ℂ) * J z.2 z.1 k) =
      ∑ k, (A z.1 k j : ℂ) * J z.2 z.1 k from
    Finset.sum_congr rfl (fun k _ => by rw [hAsym z.1 j k])]

/-- The weak time identity for a primitive in time. -/
theorem adj_time_weak {g : ℝ → ℝ} (hg : IntervalIntegrable g volume (-1) 1) (c : ℝ)
    {X : ℝ → ℝ} (hX : ∀ s ∈ Icc (-1 : ℝ) 1, X s = c + ∫ τ in (-1 : ℝ)..s, g τ)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψa : ψ (-1) = 0) (hψb : ψ 1 = 0) :
    (∫ s in (-1 : ℝ)..1, deriv ψ s * X s + ψ s * g s) = 0 := by
  set G : ℝ → ℝ := fun s => ∫ τ in (-1 : ℝ)..s, g τ with hGdef
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  have huI : uIcc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := uIcc_of_le h11
  have hGac : AbsolutelyContinuousOnInterval G (-1) 1 :=
    hg.absolutelyContinuousOnInterval_intervalIntegral (by rw [huI]; exact ⟨le_rfl, h11⟩)
  have hψac : AbsolutelyContinuousOnInterval ψ (-1) 1 := by
    obtain ⟨C, hC⟩ := hψ.contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_uIcc (-1 : ℝ) 1) isCompact_uIcc
    exact hC.absolutelyContinuousOnInterval
  have hmain := hψac.integral_deriv_mul_eq_sub hGac
  have hdG : ∀ᵐ s, s ∈ uIoc (-1 : ℝ) 1 → deriv G s = g s := by
    filter_upwards [hg.ae_hasDerivAt_integral] with s hs hmem
    exact (hs (uIoc_subset_uIcc hmem) (-1) (by rw [huI]; exact ⟨le_rfl, h11⟩)).deriv
  have hdψc : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  have hGc : ContinuousOn G (uIcc (-1 : ℝ) 1) := hGac.continuousOn
  have h1 : IntervalIntegrable (fun s => deriv ψ s * G s) volume (-1) 1 :=
    (hdψc.continuousOn.mul hGc).intervalIntegrable
  have h2 : IntervalIntegrable (fun s => ψ s * g s) volume (-1) 1 :=
    hg.continuousOn_mul hψ.continuous.continuousOn
  have h3 : IntervalIntegrable (fun s => deriv ψ s * c) volume (-1) 1 :=
    (hdψc.mul continuous_const).intervalIntegrable _ _
  have hzero : (∫ s in (-1 : ℝ)..1, deriv ψ s * G s + ψ s * g s) = 0 := by
    rw [hψa, hψb, zero_mul, zero_mul, sub_zero] at hmain
    rw [← hmain]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hdG] with s hs hmem
    rw [hs hmem]
  have hdint : (∫ s in (-1 : ℝ)..1, deriv ψ s) = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun s _ => (hψ.differentiable one_ne_zero) s) (hdψc.intervalIntegrable _ _),
      hψa, hψb, sub_zero]
  have heq : (∫ s in (-1 : ℝ)..1, deriv ψ s * X s + ψ s * g s) =
      ∫ s in (-1 : ℝ)..1, deriv ψ s * c + (deriv ψ s * G s + ψ s * g s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [huI] at hs
    simp only [hX s hs, hGdef]
    ring
  rw [heq, intervalIntegral.integral_add h3 (h1.add h2),
    intervalIntegral.integral_mul_const, hdint, hzero, zero_mul, add_zero]

end EinsteinFull
