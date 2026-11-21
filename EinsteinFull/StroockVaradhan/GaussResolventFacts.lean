import EinsteinFull.StroockVaradhan.GaussResolvent
import EinsteinFull.StroockVaradhan.Krylov

/-!
# Algebraic properties of the resolvent of `½ Δ`

For compactly supported smooth `g`: `gaussRes λ g` is smooth with bounded first and second
derivatives, `λ gaussRes λ g - ½ Σᵢ ∂ᵢ∂ᵢ gaussRes λ g = g`, and the resolvent and its coordinate
derivatives commute with mollification.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Convolution

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem AllDerivBounded.boundedC2 {g : Vec d → ℝ} (hg : AllDerivBounded g) :
    ∃ m, BoundedC2 m g := by
  obtain ⟨C0, hC0⟩ := hg.2 0
  obtain ⟨C1, hC1⟩ := hg.2 1
  obtain ⟨C2, hC2⟩ := hg.2 2
  refine ⟨max C0 (max C1 C2), hg.1, fun n hn x => ?_⟩
  interval_cases n
  · exact (hC0 x).trans (le_max_left _ _)
  · exact (hC1 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC2 x).trans ((le_max_right _ _).trans (le_max_right _ _))

section

variable {lam : ℝ} (hlam : 0 < lam)
include hlam

theorem boundedC2_gaussRes {g : Vec d → ℝ} (hg : AllDerivBounded g) :
    ∃ m, BoundedC2 m (gaussRes lam g) := by
  have := isFiniteMeasure_resMeasure (d := d) hlam
  set ρ := resMeasure d lam
  obtain ⟨C0, hC0⟩ := hg.norm_le
  obtain ⟨C1, hC1⟩ := hg.fderiv.norm_le
  obtain ⟨C2, hC2⟩ := hg.fderiv.fderiv.norm_le
  refine ⟨max (ρ.real univ * C0) (max (ρ.real univ * C1) (ρ.real univ * C2)),
    contDiff_tavg hg, fun n hn x => ?_⟩
  interval_cases n
  · rw [norm_iteratedFDeriv_zero]
    exact (norm_tavg_le hC0 x).trans (le_max_left _ _)
  · rw [norm_iteratedFDeriv_one]
    change ‖fderiv ℝ (tavg ρ g) x‖ ≤ _
    rw [fderiv_tavg hg]
    exact (norm_tavg_le hC1 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    change ‖fderiv ℝ (fderiv ℝ (tavg ρ g)) x‖ ≤ _
    rw [fderiv_tavg hg, fderiv_tavg hg.fderiv]
    exact (norm_tavg_le hC2 x).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem gaussRes_lap_eq {g : Vec d → ℝ} (hg : AllDerivBounded g) (x : Vec d) :
    lam * gaussRes lam g x - (1 / 2 : ℝ) * ∑ i, D2 (gaussRes lam g) i i x = g x := by
  have := isFiniteMeasure_resMeasure (d := d) hlam
  obtain ⟨m, hm⟩ := hg.boundedC2
  have hD2 : ∀ i, D2 (gaussRes lam g) i i x = gaussRes lam (D2 g i i) x := fun i =>
    D2_tavg hg i i x
  simp_rw [hD2]
  have hint (f : Vec d → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ y, |f y| ≤ C) :
      Integrable (fun w => f (x + w)) (resMeasure d lam) :=
    integrable_translate hf (fun y => by simpa only [Real.norm_eq_abs] using hC y) x
  have hgc : Continuous g := hg.1.continuous
  have hlc : Continuous (lap g) := hm.continuous_lap
  have hsum : ∑ i, gaussRes lam (D2 g i i) x = gaussRes lam (lap g) x := by
    unfold gaussRes tavg lap
    rw [integral_finsetSum _ fun i _ => hint _ (hm.continuous_D2' i i) m (hm.abs_D2_le i i)]
  rw [hsum, ← gaussRes_resolvent hlam hm x]
  unfold gaussRes tavg
  rw [integral_sub ((hint g hgc m hm.abs_le).const_mul lam)
    ((hint (lap g) hlc _ hm.abs_lap_le).const_mul _), integral_const_mul, integral_const_mul]

theorem gaussRes_mollify {g : Vec d → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ y, |g y| ≤ C)
    (n : ℕ) : gaussRes lam (mollify n g) = mollify n (gaussRes lam g) := by
  have := isFiniteMeasure_resMeasure (d := d) hlam
  funext x
  unfold gaussRes tavg
  simp_rw [mollify_apply]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hint : Integrable (Function.uncurry fun (w t : Vec d) => moll d n t * g (x + w - t))
      ((resMeasure d lam).prod volume) := by
    refine Integrable.mono' ((integrable_const C).mul_prod (integrable_moll n)) ?_
      (Eventually.of_forall fun p => ?_)
    · exact ((continuous_moll n).comp continuous_snd |>.mul (hg.comp (by fun_prop))).aestronglyMeasurable
    · obtain ⟨w, t⟩ := p
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (moll_nonneg n t)]
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC _) (moll_nonneg n t)
  have hswap := integral_integral_swap hint
  rw [hswap]
  congr 1
  funext t
  rw [integral_const_mul]
  congr 1
  congr 1
  funext w
  congr 1
  abel

end

end EinsteinFull.StroockVaradhan
