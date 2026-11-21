import EinsteinFull.StroockVaradhan.BallScaling
import PDEFoundation.PDE.LocalLaplacianEstimate

/-!
# A global Calderón–Zygmund bound for smooth functions

For a smooth `w` with square-integrable second derivatives and `Δ w ∈ Lᵖ`, `p ≥ 4`,
`‖∂ᵢ∂ₖ w‖_p ≤ K p ‖Δ w‖_p`. The local Laplacian estimate on the unit ball
(`PDE.exists_localLaplacianLp_constants`) is applied to `y ↦ ∂ₖ w(R y)`, which solves
`-Δ u = div F` with `F = -R (Δ w)(R ·) eₖ`; rescaling gives
`‖∇∂ₖ w‖_{L^p(B_{R/2})} ≤ C R^{d/p - d/2} ‖∇∂ₖ w‖_{L²} + K p ‖Δ w‖_p`, and `R → ∞`.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Pointwise

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem vecEuclideanNorm_smul (R : ℝ) (v : Vec d) :
    PDE.vecEuclideanNorm (R • v) = |R| * PDE.vecEuclideanNorm v := by
  unfold PDE.vecEuclideanNorm
  rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq_eq_abs]

theorem abs_apply_le_vecEuclideanNorm (v : Vec d) (i : Fin d) :
    |v i| ≤ PDE.vecEuclideanNorm v := by
  unfold PDE.vecEuclideanNorm PDE.vecNormSq PDE.vecDot
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- The rescaled gradient is the rescaled gradient of `∂ₖ w`. -/
theorem classicalGradient_scaledD1 {w : Vec d → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (R : ℝ)
    (k : Fin d) (y : Vec d) :
    PDE.classicalGradient (scaledD1 w R k) y = R • PDE.classicalGradient (D1 w k) (R • y) := by
  funext i
  change D1 (scaledD1 w R k) i y = R * D1 (D1 w k) i (R • y)
  rw [D1_scaledD1 hw R i k y]
  rfl

theorem vecEuclideanNorm_scaledForcing (w : Vec d → ℝ) (R : ℝ) (k : Fin d) (y : Vec d) :
    PDE.vecEuclideanNorm (scaledForcing w R k y) = |R| * |lap w (R • y)| := by
  have h : scaledForcing w R k y = (-(R * lap w (R • y))) • PDE.basisVec k := by
    funext i
    by_cases hik : i = k
    · subst hik
      simp [scaledForcing, PDE.basisVec]
    · simp [scaledForcing, PDE.basisVec, hik]
  rw [h, vecEuclideanNorm_smul, abs_neg, abs_mul]
  have hb : PDE.vecEuclideanNorm (PDE.basisVec k : Vec d) = 1 := by
    unfold PDE.vecEuclideanNorm PDE.vecNormSq PDE.vecDot
    rw [Finset.sum_eq_single k]
    · simp [PDE.basisVec]
    · intro j _ hj
      simp [PDE.basisVec, hj]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hb, mul_one]

theorem smul_euclideanBall {R : ℝ} (hR : 0 < R) (r : ℝ) :
    R • PDE.euclideanBall (0 : Vec d) r = PDE.euclideanBall (0 : Vec d) (R * r) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_euclideanBall_smul_iff hR y).mpr hy
  · intro hx
    refine ⟨R⁻¹ • x, ?_, show R • (R⁻¹ • x) = x from smul_inv_smul₀ hR.ne' x⟩
    rw [← mem_euclideanBall_smul_iff hR, smul_inv_smul₀ hR.ne']
    exact hx

/-- The rescaled local Laplacian estimate, before dividing by the scaling factor. -/
theorem scaled_local_estimate {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hest : ∀ (p : ℝ), 4 ≤ p → ∀ (s t : ℝ), 0 < s → s < t → t ≤ 1 →
      ∀ (u : PDE.H1Function (PDE.euclideanBall (0 : Vec d) t)) (G : Vec d → Vec d),
      (∀ i, AEStronglyMeasurable (fun x => G x i)
        (PDE.volumeOn (PDE.euclideanBall (0 : Vec d) t))) →
      MemLp (fun x => PDE.vecEuclideanNorm (G x)) (ENNReal.ofReal p)
        (PDE.volumeOn (PDE.euclideanBall (0 : Vec d) t)) →
      PDE.IsWeakDivergenceFormSolutionOn (fun _ => (1 : Mat d))
        (PDE.euclideanBall (0 : Vec d) t) u 0 G →
      MemLp (fun x => PDE.vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
        (PDE.volumeOn (PDE.euclideanBall (0 : Vec d) s)) ∧
      eLpNorm (fun x => PDE.vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
          ((volume (PDE.euclideanBall (0 : Vec d) 1))⁻¹ •
            PDE.volumeOn (PDE.euclideanBall (0 : Vec d) s)) ≤
        ENNReal.ofReal (A * (t - s) ^ (-(d : ℝ) / 2) *
          Real.sqrt ((∫ x in PDE.euclideanBall (0 : Vec d) t, PDE.vecNormSq (u.grad x)) /
            (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal)) +
        ENNReal.ofReal (K * p) *
          eLpNorm (fun x => PDE.vecEuclideanNorm (G x)) (ENNReal.ofReal p)
            ((volume (PDE.euclideanBall (0 : Vec d) 1))⁻¹ •
              PDE.volumeOn (PDE.euclideanBall (0 : Vec d) t)))
    {p : ℝ} (hp : 4 ≤ p) {w : Vec d → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hlap : MemLp (lap w) (ENNReal.ofReal p) volume) {R : ℝ} (hR : 0 < R) (k : Fin d) :
    ((volume (PDE.euclideanBall (0 : Vec d) 1))⁻¹ ^ (1 / ENNReal.ofReal p).toReal).toReal *
        (R * ((ENNReal.ofReal (|R ^ d|⁻¹) ^ (1 / (ENNReal.ofReal p).toReal)).toReal *
          (eLpNorm (fun x => PDE.vecEuclideanNorm (PDE.classicalGradient (D1 w k) x))
            (ENNReal.ofReal p)
            (volume.restrict (PDE.euclideanBall (0 : Vec d) (R * (1 / 2))))).toReal)) ≤
      A * (1 - 1 / 2) ^ (-(d : ℝ) / 2) *
          Real.sqrt ((∫ x in PDE.euclideanBall (0 : Vec d) 1,
            PDE.vecNormSq (PDE.classicalGradient (scaledD1 w R k) x)) /
            (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal) +
        K * p * (((volume (PDE.euclideanBall (0 : Vec d) 1))⁻¹ ^
            (1 / ENNReal.ofReal p).toReal).toReal *
          (R * ((ENNReal.ofReal (|R ^ d|⁻¹) ^ (1 / (ENNReal.ofReal p).toReal)).toReal *
            (eLpNorm (lap w) (ENNReal.ofReal p)
              (volume.restrict (PDE.euclideanBall (0 : Vec d) (R * 1)))).toReal))) := by
  set P := ENNReal.ofReal p with hPdef
  have hp0 : 0 < p := by linarith
  have hP0 : P ≠ 0 := by rw [hPdef]; exact (ENNReal.ofReal_pos.mpr hp0).ne'
  have hPtop : P ≠ ∞ := ENNReal.ofReal_ne_top
  set B1 := PDE.euclideanBall (0 : Vec d) 1
  have hB1pos : volume B1 ≠ 0 := (PDE.volume_euclideanBall_pos (0 : Vec d) one_pos).ne'
  have hB1top : volume B1 ≠ ∞ := PDE.volume_euclideanBall_ne_top (0 : Vec d) zero_le_one
  set c : ℝ≥0∞ := (volume B1)⁻¹ with hc
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr hB1top
  have hctop : c ≠ ∞ := ENNReal.inv_ne_top.mpr hB1pos
  set ψ : Vec d → ℝ := fun x => PDE.vecEuclideanNorm (PDE.classicalGradient (D1 w k) x)
  have hD1c : Continuous (D1 w k) := (contDiff_D1 hw k).continuous
  have hψc : Continuous ψ := by
    have hg : Continuous (PDE.classicalGradient (D1 w k)) :=
      continuous_pi fun i => ((contDiff_D1 hw k).continuous_fderiv (by simp)).clm_apply
        continuous_const
    unfold ψ PDE.vecEuclideanNorm PDE.vecNormSq PDE.vecDot
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hg).mul ((continuous_apply i).comp hg))
  have hlapc : Continuous (lap w) := (contDiff_lap hw).continuous
  -- the weak solution and its data
  set u := PDE.H1Function.ofContDiffOnIsOpenBoundedConvexDomain
    (PDE.isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos)
    ((contDiff_scaledD1 hw R k).of_le (by exact_mod_cast le_top)) with hu
  have hsol := isWeakSolution_scaledD1 hw R k
  have hgradu : ∀ x, PDE.vecEuclideanNorm (u.grad x) = R * ψ (R • x) := by
    intro x
    rw [hu, PDE.H1Function.ofContDiffOnIsOpenBoundedConvexDomain_grad,
      classicalGradient_scaledD1 hw R k x, vecEuclideanNorm_smul, abs_of_pos hR]
  have hGnorm : ∀ x, PDE.vecEuclideanNorm (scaledForcing w R k x) = R * |lap w (R • x)| := by
    intro x
    rw [vecEuclideanNorm_scaledForcing, abs_of_pos hR]
  have hGm : ∀ i, AEStronglyMeasurable (fun x => scaledForcing w R k x i) (PDE.volumeOn B1) :=
    fun i => (contDiff_scaledForcing hw R k i).continuous.aestronglyMeasurable
  -- rescaled norms
  have hscaleG : eLpNorm (fun x => PDE.vecEuclideanNorm (scaledForcing w R k x)) P
      (volume.restrict B1) = ENNReal.ofReal R * (ENNReal.ofReal (|R ^ d|⁻¹) ^ (1 / P.toReal) *
        eLpNorm (lap w) P (volume.restrict (PDE.euclideanBall (0 : Vec d) (R * 1)))) := by
    have hfun : (fun x => PDE.vecEuclideanNorm (scaledForcing w R k x)) =
        R • fun x => |lap w (R • x)| := by
      funext x
      rw [hGnorm, Pi.smul_apply, smul_eq_mul]
    rw [hfun, eLpNorm_const_smul, Real.enorm_eq_ofReal hR.le]
    congr 1
    have h := eLpNorm_euclideanBall_comp_smul hR 1 hP0 hPtop (f := fun y => |lap w y|)
      (continuous_abs.comp hlapc).measurable
    rw [h]
    congr 1
    have habs : (fun y => |lap w y|) = fun y => ‖lap w y‖ :=
      funext fun y => (Real.norm_eq_abs _).symm
    rw [habs, eLpNorm_norm]
    exact hlapc.aestronglyMeasurable
  have hscaleU : eLpNorm (fun x => PDE.vecEuclideanNorm (u.grad x)) P
      (volume.restrict (PDE.euclideanBall (0 : Vec d) (1 / 2))) =
      ENNReal.ofReal R * (ENNReal.ofReal (|R ^ d|⁻¹) ^ (1 / P.toReal) *
        eLpNorm ψ P (volume.restrict (PDE.euclideanBall (0 : Vec d) (R * (1 / 2))))) := by
    have hfun : (fun x => PDE.vecEuclideanNorm (u.grad x)) = R • fun x => ψ (R • x) := by
      funext x
      rw [hgradu, Pi.smul_apply, smul_eq_mul]
    rw [hfun, eLpNorm_const_smul, Real.enorm_eq_ofReal hR.le,
      eLpNorm_euclideanBall_comp_smul hR (1 / 2) hP0 hPtop hψc.measurable]
  have hlapR : eLpNorm (lap w) P (volume.restrict (PDE.euclideanBall (0 : Vec d) (R * 1))) < ∞ :=
    lt_of_le_of_lt (eLpNorm_mono_measure _ Measure.restrict_le_self) hlap
  have hGLp : MemLp (fun x => PDE.vecEuclideanNorm (scaledForcing w R k x)) P (PDE.volumeOn B1) := by
    show eLpNorm _ P (volume.restrict B1) < ∞
    rw [hscaleG]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) hlapR)
  obtain ⟨-, h2⟩ := hest p hp (1 / 2) 1 (by norm_num) (by norm_num) le_rfl u
    (scaledForcing w R k) hGm hGLp hsol
  rw [eLpNorm_smul_measure_of_ne_zero hc0, eLpNorm_smul_measure_of_ne_zero hc0] at h2
  change c ^ (1 / P).toReal • eLpNorm _ P (volume.restrict (PDE.euclideanBall (0 : Vec d) (1 / 2)))
    ≤ _ + _ * (c ^ (1 / P).toReal • eLpNorm _ P (volume.restrict B1)) at h2
  rw [hscaleU, hscaleG] at h2
  simp only [hu, PDE.H1Function.ofContDiffOnIsOpenBoundedConvexDomain_grad] at h2
  have hρtop : ENNReal.ofReal (|R ^ d|⁻¹) ^ (1 / P.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hctop' : c ^ (1 / P).toReal ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hctop
  have hfin2 : c ^ (1 / P).toReal • (ENNReal.ofReal R * (ENNReal.ofReal (|R ^ d|⁻¹) ^ (1 / P.toReal)
      * eLpNorm (lap w) P (volume.restrict (PDE.euclideanBall (0 : Vec d) (R * 1))))) ≠ ∞ := by
    rw [smul_eq_mul]
    exact ENNReal.mul_ne_top hctop' (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hρtop hlapR.ne))
  have hfin : ENNReal.ofReal (A * (1 - 1 / 2) ^ (-(d : ℝ) / 2) *
      Real.sqrt ((∫ x in B1, PDE.vecNormSq (PDE.classicalGradient (scaledD1 w R k) x)) /
        (volume B1).toReal)) + ENNReal.ofReal (K * p) * (c ^ (1 / P).toReal •
          (ENNReal.ofReal R * (ENNReal.ofReal (|R ^ d|⁻¹) ^ (1 / P.toReal) *
            eLpNorm (lap w) P (volume.restrict (PDE.euclideanBall (0 : Vec d) (R * 1)))))) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2⟩
  have h3 := ENNReal.toReal_mono hfin h2
  have hA' : 0 ≤ A * (1 - 1 / 2) ^ (-(d : ℝ) / 2) *
      Real.sqrt ((∫ x in B1, PDE.vecNormSq (PDE.classicalGradient (scaledD1 w R k) x)) /
        (volume B1).toReal) := by positivity
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2),
    ENNReal.toReal_ofReal hA', ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
  simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.le] at h3
  have hPr : P.toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ K * p)] at h3
  rw [hPr]
  exact h3

theorem euclideanBall_mono {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') :
    PDE.euclideanBall (0 : Vec d) r ⊆ PDE.euclideanBall (0 : Vec d) r' := by
  intro x hx
  simp only [PDE.euclideanBall, Set.mem_ofPred_eq] at hx ⊢
  exact lt_of_lt_of_le hx (pow_le_pow_left₀ hr hrr 2)

theorem iUnion_euclideanBall_half :
    ⋃ n : ℕ, PDE.euclideanBall (0 : Vec d) ((n : ℝ) * (1 / 2)) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.sqrt (PDE.euclideanSqDist x 0) + 1)
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  simp only [PDE.euclideanBall, Set.mem_ofPred_eq]
  have h0 : 0 ≤ PDE.euclideanSqDist x 0 := by
    unfold PDE.euclideanSqDist PDE.vecNormSq PDE.vecDot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hs := Real.sq_sqrt h0
  have hsq0 := Real.sqrt_nonneg (PDE.euclideanSqDist x 0)
  nlinarith

/-- `Lᵖ` norms over growing balls converge to the global norm. -/
theorem tendsto_eLpNorm_euclideanBall {f : Vec d → ℝ} (hf : Measurable f) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    Tendsto (fun n : ℕ => eLpNorm f p
      (volume.restrict (PDE.euclideanBall (0 : Vec d) ((n : ℝ) * (1 / 2))))) atTop
      (𝓝 (eLpNorm f p volume)) := by
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hf.aestronglyMeasurable]
  refine ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto _).comp ?_
  have hG : Measurable fun x => ‖f x‖ₑ ^ p.toReal := hf.enorm.pow_const _
  have hmono : Monotone fun n : ℕ => PDE.euclideanBall (0 : Vec d) ((n : ℝ) * (1 / 2)) :=
    fun m n hmn => euclideanBall_mono (by positivity) (by gcongr)
  have h := tendsto_measure_iUnion_atTop (μ := volume.withDensity fun x => ‖f x‖ₑ ^ p.toReal) hmono
  rw [iUnion_euclideanBall_half, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [withDensity_apply _ (measurableSet_euclideanBall _ _)]

/-- A continuous function has finite `Lᵖ` norm on a Euclidean ball. -/
theorem eLpNorm_euclideanBall_lt_top {f : Vec d → ℝ} (hf : Continuous f) (p : ℝ≥0∞) {r : ℝ}
    (hr : 0 ≤ r) : eLpNorm f p (volume.restrict (PDE.euclideanBall (0 : Vec d) r)) < ∞ := by
  obtain ⟨C, hC⟩ := (PDE.isCompact_euclideanClosedBall (0 : Vec d) hr).exists_bound_of_continuousOn
    hf.continuousOn
  have hfin : IsFiniteMeasure (volume.restrict (PDE.euclideanBall (0 : Vec d) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact
      (PDE.volume_euclideanBall_ne_top (0 : Vec d) hr).lt_top⟩
  refine lt_of_le_of_lt (eLpNorm_le_of_ae_bound (C := C) hf.aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_euclideanBall _ _)).mpr (Eventually.of_forall fun x hx =>
      hC x (PDE.euclideanBall_subset_euclideanClosedBall _ _ hx)))) ?_
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (measure_ne_top _ _)) ENNReal.ofReal_lt_top

/-- The rescaling factor `E(R) = const · R^{d/p - d/2}` of the `L²` term tends to zero. -/
theorem tendsto_scaling_factor {p : ℝ} (hp : 2 < p) (hd : 0 < d) (M : ℝ) :
    Tendsto (fun R : ℝ => M * (Real.sqrt ((R ^ d)⁻¹) / ((R ^ d)⁻¹) ^ (1 / p))) atTop (𝓝 0) := by
  have hκ : 0 < (d : ℝ) / 2 - d / p := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have : (d : ℝ) / p < d / 2 := div_lt_div_of_pos_left hd' (by norm_num) hp
    linarith
  have h := (tendsto_rpow_neg_atTop hκ).const_mul M
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  congr 1
  have h1 : (R ^ d)⁻¹ = R ^ (-(d : ℝ)) := by rw [Real.rpow_neg hR.le, Real.rpow_natCast]
  rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le,
    ← Real.rpow_sub hR]
  congr 1
  ring

/-- The global Calderón–Zygmund bound `‖∂ᵢ∂ₖ w‖_p ≤ K p ‖Δ w‖_p` for smooth `w` whose second
derivatives are square integrable. -/
theorem exists_eLpNorm_D2_le (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : ℝ, 4 ≤ p → ∀ w : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) w →
      (∀ k, Integrable (fun x => PDE.vecNormSq (PDE.classicalGradient (D1 w k) x))) →
      MemLp (lap w) (ENNReal.ofReal p) volume → ∀ i k,
        eLpNorm (D2 w i k) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (K * p) * eLpNorm (lap w) (ENNReal.ofReal p) volume := by
  obtain ⟨A, K, hA, hK, hest⟩ := PDE.exists_localLaplacianLp_constants d hd
  refine ⟨K, hK, fun p hp w hw hJ hlap i k => ?_⟩
  set P := ENNReal.ofReal p with hPdef
  have hp0 : 0 < p := by linarith
  have hP0 : P ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hPtop : P ≠ ∞ := ENNReal.ofReal_ne_top
  have hPr : P.toReal = p := ENNReal.toReal_ofReal hp0.le
  set B1 := PDE.euclideanBall (0 : Vec d) 1
  set ψ : Vec d → ℝ := fun x => PDE.vecEuclideanNorm (PDE.classicalGradient (D1 w k) x)
  have hg : Continuous (PDE.classicalGradient (D1 w k)) :=
    continuous_pi fun i => ((contDiff_D1 hw k).continuous_fderiv (by simp)).clm_apply
      continuous_const
  have hψc : Continuous ψ := by
    unfold ψ PDE.vecEuclideanNorm PDE.vecNormSq PDE.vecDot
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hg).mul ((continuous_apply i).comp hg))
  set V := (volume B1).toReal with hVdef
  have hV : 0 < V := PDE.volume_euclideanBall_toReal_pos (0 : Vec d) one_pos
  set J := ∫ x, PDE.vecNormSq (PDE.classicalGradient (D1 w k) x) with hJdef
  have hnn : ∀ x, 0 ≤ PDE.vecNormSq (PDE.classicalGradient (D1 w k) x) := fun x => by
    unfold PDE.vecNormSq PDE.vecDot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hJ0 : 0 ≤ J := integral_nonneg hnn
  set b := (eLpNorm (lap w) P volume).toReal with hbdef
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  set c' := (((volume B1)⁻¹) ^ (1 / P).toReal).toReal with hc'def
  have hc'0 : 0 < c' := by
    refine ENNReal.toReal_pos ?_ ?_
    · exact (ENNReal.rpow_pos (ENNReal.inv_pos.mpr (PDE.volume_euclideanBall_ne_top (0 : Vec d)
        zero_le_one)) (ENNReal.inv_ne_top.mpr (PDE.volume_euclideanBall_pos (0 : Vec d)
          one_pos).ne')).ne'
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.inv_ne_top.mpr (PDE.volume_euclideanBall_pos (0 : Vec d) one_pos).ne')
  set M := A * (1 - 1 / 2) ^ (-(d : ℝ) / 2) * Real.sqrt (J / V) / c' with hMdef
  -- the bound on each ball
  have hbound : ∀ R : ℝ, 0 < R →
      (eLpNorm ψ P (volume.restrict (PDE.euclideanBall (0 : Vec d) (R * (1 / 2))))).toReal ≤
        M * (Real.sqrt ((R ^ d)⁻¹) / ((R ^ d)⁻¹) ^ (1 / p)) + K * p * b := by
    intro R hR
    have hst := scaled_local_estimate hA hK hest hp hw hlap hR k
    set X : ℝ := (R ^ d)⁻¹ with hXdef
    have hX0 : 0 < X := inv_pos.mpr (pow_pos hR d)
    set ρ : ℝ := X ^ (1 / p) with hρdef
    have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hX0 _
    have hρeq : (ENNReal.ofReal (|R ^ d|⁻¹) ^ (1 / P.toReal)).toReal = ρ := by
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)),
        abs_of_pos (pow_pos hR d), hPr]
    rw [hρeq] at hst
    set a := (eLpNorm ψ P (volume.restrict (PDE.euclideanBall (0 : Vec d) (R * (1 / 2))))).toReal
    have hbR : (eLpNorm (lap w) P (volume.restrict (PDE.euclideanBall (0 : Vec d) (R * 1)))).toReal
        ≤ b := ENNReal.toReal_mono hlap.ne (eLpNorm_mono_measure _ Measure.restrict_le_self)
    -- the square-integrable term
    have hI : ∫ x in B1, PDE.vecNormSq (PDE.classicalGradient (scaledD1 w R k) x) ≤
        R ^ 2 * (X * J) := by
      have hpt : ∀ x, PDE.vecNormSq (PDE.classicalGradient (scaledD1 w R k) x) =
          R ^ 2 * PDE.vecNormSq (PDE.classicalGradient (D1 w k) (R • x)) := fun x => by
        rw [classicalGradient_scaledD1 hw R k x, vecNormSq_smul]
      simp_rw [hpt]
      rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume
        (fun y => PDE.vecNormSq (PDE.classicalGradient (D1 w k) y)) B1 hR,
        Module.finrank_fin_fun, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hX0.le) (sq_nonneg R)
      exact setIntegral_le_integral (hJ k) (Eventually.of_forall hnn)
    have hsq : Real.sqrt ((∫ x in B1, PDE.vecNormSq (PDE.classicalGradient (scaledD1 w R k) x)) /
        V) ≤ R * Real.sqrt X * Real.sqrt (J / V) := by
      calc Real.sqrt ((∫ x in B1, PDE.vecNormSq (PDE.classicalGradient (scaledD1 w R k) x)) / V)
          ≤ Real.sqrt (R ^ 2 * (X * (J / V))) := by
            refine Real.sqrt_le_sqrt ?_
            rw [show R ^ 2 * (X * (J / V)) = R ^ 2 * (X * J) / V by ring]
            exact div_le_div_of_nonneg_right hI hV.le
        _ = R * Real.sqrt X * Real.sqrt (J / V) := by
            rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le,
              Real.sqrt_mul hX0.le, mul_assoc]
    have hA' : 0 ≤ A * (1 - 1 / 2) ^ (-(d : ℝ) / 2) := by positivity
    have key : c' * (R * (ρ * a)) ≤ A * (1 - 1 / 2) ^ (-(d : ℝ) / 2) *
        (R * Real.sqrt X * Real.sqrt (J / V)) + K * p * (c' * (R * (ρ * b))) := by
      refine hst.trans (add_le_add (mul_le_mul_of_nonneg_left hsq hA') ?_)
      have hKp : 0 ≤ K * p := by positivity
      gcongr
    have hpos : 0 < c' * (R * ρ) := by positivity
    rw [← mul_le_mul_iff_of_pos_left hpos]
    calc c' * (R * ρ) * a = c' * (R * (ρ * a)) := by ring
      _ ≤ _ := key
      _ = c' * (R * ρ) * (M * (Real.sqrt X / ρ) + K * p * b) := by
          rw [hMdef]
          field_simp
  have hfinR : ∀ n : ℕ, eLpNorm ψ P
      (volume.restrict (PDE.euclideanBall (0 : Vec d) ((n : ℝ) * (1 / 2)))) ≠ ∞ := fun n =>
    (eLpNorm_euclideanBall_lt_top hψc P (by positivity)).ne
  have hlim := tendsto_eLpNorm_euclideanBall hψc.measurable hP0 hPtop
  have hE := tendsto_scaling_factor (p := p) (by linarith) hd M
  have hRHS : Tendsto (fun n : ℕ => ENNReal.ofReal (M * (Real.sqrt (((n : ℝ) ^ d)⁻¹) /
      (((n : ℝ) ^ d)⁻¹) ^ (1 / p)) + K * p * b)) atTop (𝓝 (ENNReal.ofReal (K * p * b))) := by
    have h1 := (hE.comp tendsto_natCast_atTop_atTop).add_const (K * p * b)
    rw [zero_add] at h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp h1
  have hle : ∀ᶠ n : ℕ in atTop, eLpNorm ψ P
      (volume.restrict (PDE.euclideanBall (0 : Vec d) ((n : ℝ) * (1 / 2)))) ≤
        ENNReal.ofReal (M * (Real.sqrt (((n : ℝ) ^ d)⁻¹) / (((n : ℝ) ^ d)⁻¹) ^ (1 / p)) +
          K * p * b) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← ENNReal.ofReal_toReal (hfinR n)]
    exact ENNReal.ofReal_le_ofReal (hbound n hn0)
  have hψ : eLpNorm ψ P volume ≤ ENNReal.ofReal (K * p * b) :=
    le_of_tendsto_of_tendsto hlim hRHS hle
  have hD2 : eLpNorm (D2 w i k) P volume ≤ eLpNorm ψ P volume :=
    eLpNorm_mono_real ((contDiff_D2 hw i k).continuous.aestronglyMeasurable) fun x => by
      rw [Real.norm_eq_abs]
      exact abs_apply_le_vecEuclideanNorm (PDE.classicalGradient (D1 w k) x) i
  refine hD2.trans (hψ.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul (by positivity), hbdef, ENNReal.ofReal_toReal hlap.ne]

end EinsteinFull.StroockVaradhan
