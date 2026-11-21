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

end EinsteinFull.StroockVaradhan
