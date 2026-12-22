import EinsteinFull.Dec19.AdjointGradientBound
import EinsteinFull.Calculus.C6HolderGaussianIncrement
import EinsteinFull.Calculus.ComplexForcedSmoothingSupport

/-!
# Error of the Gaussian average of the evolutions in `L²`

A horizontal gradient controls the translation increments of an element of `L²` of a stationary
law. With the gradient bounds at one time this shows that the Gaussian average at variance
parameter `b t` changes the evolution at time `7 t / 8` by at most `C √b exp (C |ζ|² t)` times
the norm of the datum, for the forward and for the transpose evolution.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

noncomputable section

namespace EinsteinFull

open EinsteinRelation EinsteinFull.Blueprint

/-- A translation along one coordinate direction moves an `L²` element by at most the length
of the translation times the norm of the derivative. -/
theorem HasComplexHorizontalDerivative.norm_translation_sub_le {d : ℕ}
    {Q : Measure (FieldPair d)} [IsProbabilityMeasure Q] {hQ : IsStationary Q}
    {i : Fin d} {f g : Lp ℂ 2 Q} (hf : HasComplexHorizontalDerivative Q hQ i f g)
    (t : ℝ) :
    ‖complexTranslation Q hQ (t • unitVector i) f - f‖ ≤ |t| * ‖g‖ := by
  rw [← hf.integral_orbit t]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := fun s : ℝ => complexTranslation Q hQ (s • unitVector i) g) (C := ‖g‖)
    (fun s _ => le_of_eq (norm_complexTranslation Q hQ (s • unitVector i) g))
  simpa only [sub_zero, mul_comm] using hb

/-- A horizontal gradient bounds every translation increment by the Euclidean length of the
translation times the Euclidean norm of the gradient. -/
theorem HasComplexHorizontalGradient.norm_translation_sub_le {d : ℕ}
    {Q : Measure (FieldPair d)} [IsProbabilityMeasure Q] {hQ : IsStationary Q}
    {f : Lp ℂ 2 Q} {G : Fin d → Lp ℂ 2 Q} (hf : HasComplexHorizontalGradient Q hQ f G)
    (x : Vec d) :
    ‖complexTranslation Q hQ x f - f‖ ≤ euclideanNorm x * ‖WithLp.toLp 2 G‖ := by
  have hsum : ∀ S : Finset (Fin d),
      ‖complexTranslation Q hQ (∑ j ∈ S, x j • unitVector j) f - f‖ ≤
        ∑ j ∈ S, |x j| * ‖G j‖ := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [complexTranslation_zero]
    | insert k S hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, add_comm (x k • unitVector k),
        complexTranslation_add]
      set y := ∑ j ∈ S, x j • unitVector j
      have hsplit : complexTranslation Q hQ y (complexTranslation Q hQ (x k • unitVector k) f) - f =
          complexTranslation Q hQ y (complexTranslation Q hQ (x k • unitVector k) f - f) +
            (complexTranslation Q hQ y f - f) := by
        rw [map_sub]; abel
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ ih)
      rw [norm_complexTranslation]
      exact (hf k).norm_translation_sub_le (x k)
  have hx : (∑ j, x j • unitVector j) = x := by
    funext k
    simp [unitVector, Finset.sum_apply, Pi.single_apply]
  have h := hsum Finset.univ
  rw [hx] at h
  refine h.trans ?_
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => |x j|) (fun j => ‖G j‖)
  have h₁ : Real.sqrt (∑ j, |x j| ^ 2) = euclideanNorm x := by
    unfold euclideanNorm euclideanSq dot
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [sq_abs, sq]
  have h₂ : Real.sqrt (∑ j, ‖G j‖ ^ 2) = ‖WithLp.toLp 2 G‖ := by
    rw [PiLp.norm_eq_of_L2]
  rwa [h₁, h₂] at hcs

/-- A horizontal gradient bounds the error of the Gaussian average at variance parameter `s`
by `√s` times the norm of the gradient. The constant depends on the structural data only. -/
theorem norm_sub_gaussianAverage_le_of_gradient (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange)
      (f : Lp ℂ 2 (reducedLaw Q)) (G : Fin d → Lp ℂ 2 (reducedLaw Q)),
      HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) f G →
      ∀ (s : ℝ) (hs : 0 < s),
        ‖f - gaussianAverage hd Q s hs f‖ ≤ C * Real.sqrt s * ‖WithLp.toLp 2 G‖ := by
  obtain ⟨C, hC, h⟩ := holder_gaussian_unsmoothing_of_increment_bound d hd D 2 1 le_rfl
    one_pos le_rfl
  refine ⟨C, hC, fun Q f G hf s hs => ?_⟩
  let : IsProbabilityMeasure (reducedLaw Q) := reducedLaw_probability Q
  have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hmem : MemLp (f : FieldPair d → ℂ) (ENNReal.ofReal 2) (reducedLaw Q) := by
    rw [h2]; exact Lp.memLp f
  have hinc (x : Vec d) :
      eLpNorm (fun ω => f (translate x ω) - f ω) (ENNReal.ofReal 2) (reducedLaw Q) ≤
        ENNReal.ofReal (‖WithLp.toLp 2 G‖ * euclideanNorm x ^ (1 : ℝ)) := by
    set u := complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) x f - f with hu
    have hae : (fun ω => f (translate x ω) - f ω) =ᵐ[reducedLaw Q] u := by
      filter_upwards [Lp.coeFn_sub (complexTranslation (reducedLaw Q)
        (reducedLaw_stationary Q) x f) f, coeFn_complexTranslation (reducedLaw Q)
        (reducedLaw_stationary Q) x f] with ω h₁ h₂
      rw [hu, h₁, Pi.sub_apply, h₂]
    rw [eLpNorm_congr_ae hae, h2, ← Lp.enorm_def, ← ofReal_norm, Real.rpow_one, mul_comm]
    exact ENNReal.ofReal_le_ofReal (hf.norm_translation_sub_le x)
  have hb := h Q f ‖WithLp.toLp 2 G‖ (norm_nonneg _) hmem hinc s hs
  have hae : ((f : FieldPair d → ℂ) - (gaussianAverage hd Q s hs f : FieldPair d → ℂ))
      =ᵐ[reducedLaw Q] (f - gaussianAverage hd Q s hs f : Lp ℂ 2 (reducedLaw Q)) :=
    (Lp.coeFn_sub _ _).symm
  rw [eLpNorm_congr_ae hae, h2, ← Lp.enorm_def, ← ofReal_norm] at hb
  have h0 : 0 ≤ C * ‖WithLp.toLp 2 G‖ * s ^ ((1 : ℝ) / 2) := by positivity
  have hb' := (ENNReal.ofReal_le_ofReal_iff h0).mp hb
  rw [Real.sqrt_eq_rpow]
  linarith only [hb']

/-- **Gaussian average of the evolutions at one time, in `L²`.** For the forward and for the
transpose evolution at time `7 t / 8`, and every datum in `L²`, the Gaussian average at
variance parameter `b t` makes an error of at most `C √b exp (C |ζ|² t)` times the norm of
the datum. -/
theorem evolution_sub_gaussianAverage_bound (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (i : Fin d) (ζ : ℂ)
      (P T : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)),
      IsComplexEnvironmentSemigroup Q i ζ P → IsComplexTransposeSemigroup Q P T →
    ∀ t : ℝ≥0, 0 < (t : ℝ) → ∀ (b : ℝ) (_ : 0 < b) (hbt : 0 < b * (t : ℝ))
      (f : Lp ℂ 2 (reducedLaw Q)),
      ‖P (7 * t / 8) f - gaussianAverage hd Q (b * (t : ℝ)) hbt (P (7 * t / 8) f)‖ ≤
          C * Real.sqrt b * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * ‖f‖ ∧
      ‖T (7 * t / 8) f - gaussianAverage hd Q (b * (t : ℝ)) hbt (T (7 * t / 8) f)‖ ≤
          C * Real.sqrt b * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * ‖f‖ := by
  haveI : Fact (2 ≤ d) := ⟨hd⟩
  obtain ⟨A, hA, hunsm⟩ := norm_sub_gaussianAverage_le_of_gradient d hd D
  obtain ⟨B, hB, htr⟩ := transpose_gradient_bound d D.ellipticity D.one_le_ellipticity
  set E := Real.exp (2 * D.ellipticity) * D.ellipticity with hEdef
  have hE : 0 < E :=
    mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one D.one_le_ellipticity)
  set c := E * ((d : ℝ) * E) ^ 2 with hcdef
  have hc : 0 ≤ c := by positivity
  set B' := max B (2 * Real.sqrt E) with hB'def
  have hB' : 0 < B' := lt_of_lt_of_le hB (le_max_left _ _)
  set C := 2 * A * B' + B + 65 * c with hCdef
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  intro Q i ζ P T hP hT t ht b hb hbt f
  set s := 7 * t / 8 with hsdef
  have hs : (s : ℝ) = 7 * (t : ℝ) / 8 := by rw [hsdef]; push_cast; ring
  have hs0 : 0 < (s : ℝ) := by rw [hs]; positivity
  have hshift : complexForceShift d D.ellipticity ζ = c * ‖ζ‖ ^ 2 := by
    rw [complexForceShift, hcdef, hEdef]; ring
  have hsqrt : Real.sqrt (b * (t : ℝ)) / Real.sqrt (s : ℝ) ≤ 2 * Real.sqrt b := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hs0), Real.sqrt_mul hb.le]
    have h : Real.sqrt (t : ℝ) ≤ 2 * Real.sqrt (s : ℝ) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by rw [hs]; linarith)
    have h' := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg b)
    linarith only [h']
  -- one estimate that covers both evolutions
  have key : ∀ (u : Lp ℂ 2 (reducedLaw Q)) (G : Fin d → Lp ℂ 2 (reducedLaw Q)) (e : ℝ),
      HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q) u G →
      e ≤ C * ‖ζ‖ ^ 2 * (t : ℝ) →
      ‖WithLp.toLp 2 G‖ ≤ B' / Real.sqrt (s : ℝ) * Real.exp e * ‖f‖ →
      ‖u - gaussianAverage hd Q (b * (t : ℝ)) hbt u‖ ≤
        C * Real.sqrt b * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * ‖f‖ := by
    intro u G e hG he hGn
    have h₁ := hunsm Q u G hG (b * (t : ℝ)) hbt
    refine h₁.trans ?_
    calc A * Real.sqrt (b * (t : ℝ)) * ‖WithLp.toLp 2 G‖
        ≤ A * Real.sqrt (b * (t : ℝ)) * (B' / Real.sqrt (s : ℝ) * Real.exp e * ‖f‖) :=
          mul_le_mul_of_nonneg_left hGn (by positivity)
      _ = A * B' * (Real.sqrt (b * (t : ℝ)) / Real.sqrt (s : ℝ)) * Real.exp e * ‖f‖ := by ring
      _ ≤ A * B' * (2 * Real.sqrt b) * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * ‖f‖ := by
          gcongr
      _ = 2 * A * B' * Real.sqrt b * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * ‖f‖ := by ring
      _ ≤ C * Real.sqrt b * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * ‖f‖ := by
          have h : 2 * A * B' ≤ C := by
            rw [hCdef]; linarith only [hB, hc]
          gcongr
  have hz : 0 ≤ ‖ζ‖ ^ 2 * (t : ℝ) := by positivity
  have hzs : ‖ζ‖ ^ 2 * (s : ℝ) ≤ ‖ζ‖ ^ 2 * (t : ℝ) :=
    mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (sq_nonneg _)
  have h2AB : 0 ≤ 2 * A * B' := by positivity
  constructor
  · obtain ⟨G, hG, hGn⟩ := hP.exists_gradient_forced f s (by exact_mod_cast hs0)
    refine key _ G (65 * complexForceShift d D.ellipticity ζ * (s : ℝ)) hG ?_ ?_
    · rw [hshift]
      have h₁ := mul_le_mul_of_nonneg_left hzs (by positivity : 0 ≤ 65 * c)
      have h₂ := mul_le_mul_of_nonneg_right
        (show 65 * c ≤ C by rw [hCdef]; linarith only [h2AB, hB]) hz
      linarith only [h₁, h₂]
    · refine hGn.trans ?_
      rw [← hEdef]
      gcongr
      exact le_max_right _ _
  · obtain ⟨G, hG, hGn⟩ := htr hP hT s hs0 f
    refine key _ G (B * ‖ζ‖ ^ 2 * (s : ℝ)) hG ?_ ?_
    · have h₁ := mul_le_mul_of_nonneg_left hzs hB.le
      have h₂ := mul_le_mul_of_nonneg_right
        (show B ≤ C by rw [hCdef]; linarith only [h2AB, hc]) hz
      linarith only [h₁, h₂]
    · refine hGn.trans ?_
      gcongr
      exact le_max_left _ _

end EinsteinFull
