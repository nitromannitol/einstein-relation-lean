import EinsteinFull.Dec19.Definitions
import EinsteinFull.Calculus.ComplexTranslationSupport
import EinsteinFull.Calculus.C3AnalyticClockSupport
import EinsteinFull.Work.W2.CorrectorReuseSupport
import EinsteinFull.Work.W3.AnisotropicGaussianSupport
import EinsteinFull.Work.W3.GaussianConvolutionSupport

/-!
# Spatial averages of a stationary field whose Gaussian averages decay

A stationary field in `L²` whose Gaussian averages at variance `s` are bounded by `A s^(-d/4)`
has rescaled spatial averages bounded uniformly in the scale. The bound uses a representation of
the test function by Gaussian averages of `(I - L)^n F`, where `L` is half the generator with the
homogenized matrix; this representation is a hypothesis here.
-/

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal SchwartzMap LineDeriv Convolution

namespace EinsteinFull

open EinsteinRelation EinsteinFull.Dec19

section Words

variable {d : ℕ}

/-- The successive derivatives of a Schwartz function in the coordinate directions of a list. -/
private noncomputable def derivativeWord (l : List (Fin d)) (H : 𝓢(Vec d, ℂ)) : 𝓢(Vec d, ℂ) :=
  l.foldr (fun i h => LineDeriv.lineDerivOp (unitVector i) h) H

private lemma derivativeWord_eq_iterated (l : List (Fin d)) (H : 𝓢(Vec d, ℂ)) :
    derivativeWord l H =
      LineDeriv.iteratedLineDerivOp (fun j : Fin l.length => unitVector (l.get j)) H := by
  induction l with
  | nil => rfl
  | cons i t ih =>
      change LineDeriv.lineDerivOp (unitVector i) (derivativeWord t H) = _
      rw [ih]
      rfl

private lemma integral_norm_derivativeWord_le (N : ℕ) (l : List (Fin d)) (hl : l.length ≤ N)
    (F : 𝓢(Vec d, ℂ)) :
    (∫ x, ‖derivativeWord l F x‖) ≤ derivativeL1Norm N F := by
  have hval : (fun x => ‖derivativeWord l F x‖) =
      fun x => ‖iteratedFDeriv ℝ l.length F x (fun j => unitVector (l.get j))‖ := by
    funext x
    rw [derivativeWord_eq_iterated, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  rw [hval]
  unfold derivativeL1Norm
  have hk : l.length ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun k => ∑ dirs : Fin k → Fin d,
      ∫ x : Vec d, ‖iteratedFDeriv ℝ k F x (fun j => unitVector (dirs j))‖)
    (fun k _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _) hk)
  exact Finset.single_le_sum
    (f := fun dirs : Fin l.length → Fin d =>
      ∫ x : Vec d, ‖iteratedFDeriv ℝ l.length F x (fun j => unitVector (dirs j))‖)
    (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ l.get)

/-- The operator `I - L` on Schwartz functions, with `L` half the generator with matrix `A`. -/
private noncomputable def oneSubGenerator (A : Mat d) (G : 𝓢(Vec d, ℂ)) : 𝓢(Vec d, ℂ) :=
  G - (1 / 2 : ℂ) • ∑ i, ∑ j, (A i j : ℂ) •
    LineDeriv.lineDerivOp (unitVector i) (LineDeriv.lineDerivOp (unitVector j) G)

private lemma derivativeWord_oneSubGenerator (A : Mat d) (l : List (Fin d)) (H : 𝓢(Vec d, ℂ))
    (x : Vec d) :
    derivativeWord l (oneSubGenerator A H) x =
      derivativeWord l H x -
        (1 / 2 : ℂ) * ∑ i, ∑ j, (A i j : ℂ) * derivativeWord (l ++ [i, j]) H x := by
  have happ : ∀ i j : Fin d, derivativeWord (l ++ [i, j]) H =
      derivativeWord l
        (LineDeriv.lineDerivOp (unitVector i) (LineDeriv.lineDerivOp (unitVector j) H)) := by
    intro i j
    simp only [derivativeWord, List.foldr_append, List.foldr_cons, List.foldr_nil]
  have hlin : ∃ T : 𝓢(Vec d, ℂ) →ₗ[ℂ] 𝓢(Vec d, ℂ), ∀ G, T G = derivativeWord l G := by
    clear happ
    induction l with
    | nil => exact ⟨LinearMap.id, fun G => rfl⟩
    | cons i t ih =>
        obtain ⟨T, hT⟩ := ih
        refine ⟨(LineDeriv.lineDerivOpCLM ℂ 𝓢(Vec d, ℂ) (unitVector i)).toLinearMap.comp T,
          fun G => ?_⟩
        change LineDeriv.lineDerivOp (unitVector i) (T G) = _
        rw [hT]
        rfl
  obtain ⟨T, hT⟩ := hlin
  have key : derivativeWord l (oneSubGenerator A H) =
      derivativeWord l H -
        (1 / 2 : ℂ) • ∑ i, ∑ j, (A i j : ℂ) • derivativeWord (l ++ [i, j]) H := by
    simp only [happ, ← hT, oneSubGenerator, map_sub, map_smul, map_sum]
  rw [key]
  simp only [sub_apply, smul_apply, sum_apply, smul_eq_mul]

private lemma integral_norm_derivativeWord_iterate_le {A : Mat d} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j, |A i j| ≤ M) (F : 𝓢(Vec d, ℂ)) (n : ℕ) :
    ∀ (l : List (Fin d)) (B : ℝ),
      (∀ l' : List (Fin d), l'.length ≤ l.length + 2 * n → (∫ x, ‖derivativeWord l' F x‖) ≤ B) →
      (∫ x, ‖derivativeWord l ((oneSubGenerator A)^[n] F) x‖) ≤
        (1 + (d : ℝ) ^ 2 * M / 2) ^ n * B := by
  induction n with
  | zero =>
      intro l B h
      simpa using h l (by omega)
  | succ n ih =>
      intro l B h
      set K : ℝ := 1 + (d : ℝ) ^ 2 * M / 2 with hK
      set H := (oneSubGenerator A)^[n] F with hH
      have h0 : (∫ x, ‖derivativeWord l H x‖) ≤ K ^ n * B :=
        ih l B fun l' hl' => h l' (by omega)
      have h2 : ∀ i j : Fin d, (∫ x, ‖derivativeWord (l ++ [i, j]) H x‖) ≤ K ^ n * B := by
        intro i j
        refine ih _ B fun l' hl' => h l' ?_
        simp only [List.length_append, List.length_cons, List.length_nil] at hl'
        omega
      have hint : ∀ w : List (Fin d), Integrable (fun x => ‖derivativeWord w H x‖) :=
        fun w => (derivativeWord w H).integrable.norm
      have hsum : Integrable (fun x => ∑ i : Fin d, ∑ j : Fin d,
          M * ‖derivativeWord (l ++ [i, j]) H x‖) :=
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          (hint _).const_mul M
      have hpt : ∀ x, ‖derivativeWord l (oneSubGenerator A H) x‖ ≤
          ‖derivativeWord l H x‖ +
            (1 / 2) * ∑ i : Fin d, ∑ j : Fin d, M * ‖derivativeWord (l ++ [i, j]) H x‖ := by
        intro x
        rw [derivativeWord_oneSubGenerator]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]
        have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [hhalf]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)
      rw [Function.iterate_succ_apply', ← hH]
      calc (∫ x, ‖derivativeWord l (oneSubGenerator A H) x‖)
          ≤ ∫ x, (‖derivativeWord l H x‖ +
              (1 / 2) * ∑ i : Fin d, ∑ j : Fin d, M * ‖derivativeWord (l ++ [i, j]) H x‖) :=
            integral_mono (derivativeWord l _).integrable.norm
              ((hint l).add (hsum.const_mul _)) hpt
        _ = (∫ x, ‖derivativeWord l H x‖) +
              (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
                M * ∫ x, ‖derivativeWord (l ++ [i, j]) H x‖ := by
            rw [integral_add (hint l) (hsum.const_mul _), integral_const_mul,
              integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
                (hint _).const_mul M]
            congr 2
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_finsetSum _ fun j _ => (hint _).const_mul M]
            exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
        _ ≤ K ^ n * B + (1 / 2) * ∑ _i : Fin d, ∑ _j : Fin d, M * (K ^ n * B) := by
            refine add_le_add h0 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (h2 i j) hM
        _ = K ^ (n + 1) * B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [pow_succ, hK]
            ring

end Words

section Averages

variable {d : ℕ}

/-- Averaging against a convolution is averaging the translated field against the kernel. -/
private lemma integral_convolution_smul_translation
    (P : Measure (FieldPair d)) [IsProbabilityMeasure P] (hP : IsStationary P)
    (Θ : Lp ℂ 2 P) {g G : Vec d → ℂ} (hg : Integrable g) (hG : Integrable G) :
    (∫ x, (∫ z, g z * G (x - z)) • complexTranslation P hP x Θ) =
      ∫ u, G u • complexTranslation P hP u (∫ z, g z • complexTranslation P hP z Θ) := by
  have hT : Continuous (fun x : Vec d => complexTranslation P hP x Θ) :=
    (continuous_complexTranslation P hP).comp (continuous_id.prodMk continuous_const)
  have hbdd : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} (c : α → ℂ) (p : α → Vec d),
      Integrable c μ → AEStronglyMeasurable (fun a => complexTranslation P hP (p a) Θ) μ →
      Integrable (fun a => c a • complexTranslation P hP (p a) Θ) μ := by
    intro α _ μ c p hc hp
    refine Integrable.mono' (hc.norm.mul_const ‖Θ‖) (hc.aestronglyMeasurable.smul hp) ?_
    exact Eventually.of_forall fun a => by
      rw [norm_smul, norm_complexTranslation]
  have h1 : Integrable (Function.uncurry fun (x z : Vec d) =>
      (g z * G (x - z)) • complexTranslation P hP x Θ) (volume.prod volume) := by
    refine hbdd (fun p : Vec d × Vec d => g p.2 * G (p.1 - p.2)) Prod.fst ?_ ?_
    · exact hg.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hG
    · exact (hT.comp continuous_fst).aestronglyMeasurable
  have h2 : Integrable (Function.uncurry fun (z u : Vec d) =>
      (g z * G u) • complexTranslation P hP (u + z) Θ) (volume.prod volume) := by
    refine hbdd (fun p : Vec d × Vec d => g p.1 * G p.2) (fun p => p.2 + p.1) ?_ ?_
    · exact hg.mul_prod hG
    · exact (hT.comp (continuous_snd.add continuous_fst)).aestronglyMeasurable
  have hgT : Integrable (fun z => g z • complexTranslation P hP z Θ) :=
    hbdd g id hg hT.aestronglyMeasurable
  calc (∫ x, (∫ z, g z * G (x - z)) • complexTranslation P hP x Θ)
      = ∫ x, ∫ z, (g z * G (x - z)) • complexTranslation P hP x Θ := by
        simp_rw [integral_smul_const]
    _ = ∫ z, ∫ x, (g z * G (x - z)) • complexTranslation P hP x Θ := integral_integral_swap h1
    _ = ∫ z, ∫ u, (g z * G u) • complexTranslation P hP (u + z) Θ := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [← integral_add_right_eq_self
          (fun x => (g z * G (x - z)) • complexTranslation P hP x Θ) z]
        simp only [add_sub_cancel_right]
    _ = ∫ u, ∫ z, (g z * G u) • complexTranslation P hP (u + z) Θ := integral_integral_swap h2
    _ = ∫ u, G u • complexTranslation P hP u (∫ z, g z • complexTranslation P hP z Θ) := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        have hcomm := (complexTranslation P hP u).toContinuousLinearMap.integral_comp_comm hgT
        simp only [LinearIsometry.coe_toContinuousLinearMap, map_smul] at hcomm
        rw [← hcomm, ← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [complexTranslation_add, smul_smul, mul_comm (G u)]

private lemma anisotropicGaussian_inv_smul (A : Mat d) (v : ℝ) (hv : 0 < v) {R : ℝ} (hR : 0 < R)
    (z : Vec d) :
    anisotropicGaussian A v (R⁻¹ • z) = R ^ d * anisotropicGaussian A (R ^ 2 * v) z := by
  have hq : (∑ j, ∑ k, (R⁻¹ • z) j * (A⁻¹) j k * (R⁻¹ • z) k) =
      (R⁻¹) ^ 2 * ∑ j, ∑ k, z j * (A⁻¹) j k * z k := by
    simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hc : (2 * Real.pi * (R ^ 2 * v)) ^ (-(d : ℝ) / 2) =
      (R ^ d)⁻¹ * (2 * Real.pi * v) ^ (-(d : ℝ) / 2) := by
    rw [show 2 * Real.pi * (R ^ 2 * v) = R ^ 2 * (2 * Real.pi * v) by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast R 2,
      ← Real.rpow_mul hR.le, show ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by push_cast; ring,
      Real.rpow_neg hR.le, Real.rpow_natCast]
  unfold anisotropicGaussian
  rw [hq, hc]
  have he : -((R⁻¹) ^ 2 * ∑ j, ∑ k, z j * (A⁻¹) j k * z k) / (2 * v) =
      -(∑ j, ∑ k, z j * (A⁻¹) j k * z k) / (2 * (R ^ 2 * v)) := by
    field_simp
  rw [he]
  have hRd : R ^ d ≠ 0 := pow_ne_zero _ hR.ne'
  field_simp

private lemma gaussianAverage_inv_smul (A : Mat d) (v : ℝ) (hv : 0 < v) {R : ℝ} (hR : 0 < R)
    (G : Vec d → ℂ) (x : Vec d) :
    (∫ y, (anisotropicGaussian A v y : ℂ) * G (R⁻¹ • x - y)) =
      ∫ z, (anisotropicGaussian A (R ^ 2 * v) z : ℂ) * G (R⁻¹ • (x - z)) := by
  have h := Measure.integral_comp_inv_smul (volume : Measure (Vec d))
    (fun y => (anisotropicGaussian A v y : ℂ) * G (R⁻¹ • x - y)) R
  rw [Module.finrank_fin_fun, abs_of_pos (pow_pos hR d)] at h
  have hl : (∫ z, (anisotropicGaussian A v (R⁻¹ • z) : ℂ) * G (R⁻¹ • x - R⁻¹ • z)) =
      R ^ d • ∫ z, (anisotropicGaussian A (R ^ 2 * v) z : ℂ) * G (R⁻¹ • (x - z)) := by
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [anisotropicGaussian_inv_smul A v hv hR, smul_sub, Complex.real_smul]
    push_cast
    ring
  rw [hl] at h
  exact (smul_right_injective ℂ (pow_ne_zero d hR.ne') h).symm

end Averages

/-- The rescaled pairing of a stationary field with a test function is bounded, uniformly in the
scale, by the decay constant of the Gaussian averages of the field and by the derivatives of the
test function in `L¹`. The representation of Schwartz functions by Gaussian averages is assumed. -/
theorem norm_rescaled_pairing_le_of_representation
    (hrep : ∀ (d : ℕ) (A : Mat d), A.PosDef → ∀ (F : 𝓢(Vec d, ℂ)) (n : ℕ), 1 ≤ n →
      ∀ x : Vec d,
      F x = ((n - 1).factorial : ℝ)⁻¹ • ∫ v in Ioi (0 : ℝ), (v ^ (n - 1) * Real.exp (-v)) •
        ∫ y, (anisotropicGaussian A v y : ℂ) *
          ((fun G : 𝓢(Vec d, ℂ) => G - (1 / 2 : ℂ) • ∑ i, ∑ j, (A i j : ℂ) •
            LineDeriv.lineDerivOp (unitVector i) (LineDeriv.lineDerivOp (unitVector j) G))^[n] F)
            (x - y))
    (d : ℕ) (hd : 2 ≤ d) (Λ₀ r₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q : EnvironmentLaw d Λ₀ r₀) (Θ : Lp ℂ 2 (reducedLaw Q)) (A : ℝ),
        (∀ s : ℝ≥0, 0 < s → ‖gaussianSemigroup hd Q s Θ‖ ≤ A * (s : ℝ) ^ (-((d : ℝ) / 4))) →
        ∀ R : ℝ, 0 < R → ∀ F : 𝓢(Vec d, ℂ),
          ‖((R ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • ∫ x : Vec d, F (R⁻¹ • x) •
              complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) x Θ‖ ≤
            C * A * derivativeL1Norm (d + 1) F := by
  set n : ℕ := d / 4 + 1 with hndef
  have hn : 1 ≤ n := by omega
  have h2n : 2 * n ≤ d + 1 := by omega
  have hsn : 0 < (n : ℝ) - (d : ℝ) / 4 := by
    have h : d < 4 * n := by omega
    have h' : (d : ℝ) < 4 * (n : ℝ) := by exact_mod_cast h
    linarith
  set M : ℝ := |sourceReducedBound Λ₀| with hMdef
  set K : ℝ := 1 + (d : ℝ) ^ 2 * M / 2 with hKdef
  have hK : 0 < K := by
    have : 0 ≤ M := abs_nonneg _
    positivity
  set c : ℝ := ((n - 1).factorial : ℝ)⁻¹ with hcdef
  have hc : 0 < c := inv_pos.2 (by exact_mod_cast Nat.factorial_pos _)
  set Γ : ℝ := Real.Gamma ((n : ℝ) - (d : ℝ) / 4) with hΓdef
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos hsn
  refine ⟨c * Γ * K ^ n, by positivity, ?_⟩
  intro Q Θ A hdecay R hR F
  let : IsProbabilityMeasure (reducedLaw Q) := reducedLaw_probability Q
  set H : Mat d := homogenizedCoefficient Q with hHdef
  have hH : H.PosDef := posDef_homogenizedCoefficient Q
  have hentry : ∀ i j, |H i j| ≤ M := by
    intro i j
    have h1 : |H i j| ≤ euclideanNorm (H.mulVec (unitVector j)) := by
      have h2 : (H.mulVec (unitVector j)) i = H i j := by
        simp [unitVector, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
      rw [← h2, TimeChange.euclideanNorm_eq_norm_toLp]
      exact PiLp.norm_apply_le (WithLp.toLp 2 (H.mulVec (unitVector j)) :
        EuclideanSpace ℝ (Fin d)) i
    exact (h1.trans (homogenizedCoefficient_column_bound Q j)).trans (le_abs_self _)
  -- the decay constant is nonnegative
  have hA : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hdecay 1 one_pos)
    simpa using h
  set G : 𝓢(Vec d, ℂ) := (oneSubGenerator H)^[n] F with hGdef
  -- the `L¹` norm of `(I - L)^n F`
  have hD : 0 ≤ derivativeL1Norm (d + 1) F :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
  have hGD : (∫ x, ‖G x‖) ≤ K ^ n * derivativeL1Norm (d + 1) F := by
    have h := integral_norm_derivativeWord_iterate_le (M := M) (abs_nonneg _) hentry F n
      [] (derivativeL1Norm (d + 1) F) (fun l' hl' => by
        refine integral_norm_derivativeWord_le (d + 1) l' ?_ F
        simp only [List.length_nil, zero_add] at hl'
        omega)
    exact h
  have hG1 : 0 ≤ ∫ x, ‖G x‖ := integral_nonneg fun _ => norm_nonneg _
  set T : Vec d → Lp ℂ 2 (reducedLaw Q) := fun x =>
    complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) x Θ with hTdef
  have hT : Continuous T :=
    (continuous_complexTranslation (reducedLaw Q) (reducedLaw_stationary Q)).comp
      (continuous_id.prodMk continuous_const)
  set w : ℝ → ℝ := fun v => v ^ (n - 1) * Real.exp (-v) with hwdef
  set h : ℝ → Vec d → ℂ := fun v X => ∫ y, (anisotropicGaussian H v y : ℂ) * G (X - y) with hhdef
  have hrepF : ∀ X, F X = c • ∫ v in Ioi (0 : ℝ), w v • h v X := by
    intro X
    exact hrep d H hH F n hn X
  have hRd : 0 < R ^ d := pow_pos hR d
  have hGR : Integrable (fun u : Vec d => G (R⁻¹ • u)) :=
    G.integrable.comp_smul (inv_ne_zero hR.ne')
  have hGRnorm : (∫ u : Vec d, ‖G (R⁻¹ • u)‖) = R ^ d * ∫ x, ‖G x‖ := by
    rw [Measure.integral_comp_inv_smul (volume : Measure (Vec d)) (fun x => ‖G x‖) R,
      Module.finrank_fin_fun, abs_of_pos hRd, smul_eq_mul]
  have hgauss : ∀ s : ℝ, 0 < s → Integrable (fun y => (anisotropicGaussian H s y : ℂ)) :=
    fun s hs => (integrable_anisotropicGaussian H hH s hs).ofReal
  -- the Gaussian average of `G` in `L¹`
  have hgn : ∀ s : ℝ, 0 < s → ∀ y, 0 ≤ anisotropicGaussian H s y := by
    intro s hs y
    unfold anisotropicGaussian
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _))
      (Real.exp_pos _).le
  have hmeas : StronglyMeasurable (fun p : Vec d × ℝ => h p.2 (R⁻¹ • p.1)) := by
    have hF : StronglyMeasurable (fun q : (Vec d × ℝ) × Vec d =>
        (anisotropicGaussian H q.1.2 q.2 : ℂ) * G (R⁻¹ • q.1.1 - q.2)) := by
      refine (Complex.measurable_ofReal.comp ?_).stronglyMeasurable.mul
        (G.continuous.comp (by fun_prop)).stronglyMeasurable
      unfold anisotropicGaussian
      fun_prop
    exact hF.integral_prod_right' (ν := (volume : Measure (Vec d)))
  have hhL1 : ∀ v : ℝ, 0 < v → Integrable (fun x => h v (R⁻¹ • x)) ∧
      (∫ x, ‖h v (R⁻¹ • x)‖) ≤ R ^ d * ∫ x, ‖G x‖ := by
    intro v hv
    have hgi := integrable_anisotropicGaussian H hH v hv
    have hconv := hgi.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) G.integrable.norm
    have hbound : ∀ X, ‖h v X‖ ≤
        (anisotropicGaussian H v ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun x => ‖G x‖) X := by
      intro X
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      rw [convolution_def]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hgn v hv y),
        ContinuousLinearMap.mul_apply']
    have hmv : AEStronglyMeasurable (fun x : Vec d => h v (R⁻¹ • x)) volume :=
      (hmeas.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have hcR := hconv.comp_smul (inv_ne_zero hR.ne')
    refine ⟨hcR.mono' hmv (Eventually.of_forall fun x => hbound _), ?_⟩
    have hint : Integrable (fun x : Vec d => h v (R⁻¹ • x)) :=
      hcR.mono' hmv (Eventually.of_forall fun x => hbound _)
    refine (integral_mono hint.norm hcR fun x => hbound _).trans (le_of_eq ?_)
    rw [Measure.integral_comp_inv_smul (volume : Measure (Vec d))
      (anisotropicGaussian H v ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun x => ‖G x‖) R,
      Module.finrank_fin_fun, abs_of_pos hRd, smul_eq_mul,
      integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hgi G.integrable.norm,
      ContinuousLinearMap.mul_apply', integral_anisotropicGaussian H hH v hv, one_mul]
  -- one value of the time variable
  have hone : ∀ v : ℝ, 0 < v →
      ‖∫ x, h v (R⁻¹ • x) • T x‖ ≤
        R ^ d * (∫ x, ‖G x‖) * (A * (R ^ 2 * v) ^ (-((d : ℝ) / 4))) := by
    intro v hv
    have hs : 0 < R ^ 2 * v := mul_pos (pow_pos hR 2) hv
    have hrw : (∫ x, h v (R⁻¹ • x) • T x) =
        ∫ u, G (R⁻¹ • u) • complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) u
          (∫ z, (anisotropicGaussian H (R ^ 2 * v) z : ℂ) • T z) := by
      rw [← integral_convolution_smul_translation (reducedLaw Q) (reducedLaw_stationary Q) Θ
        (hgauss _ hs) hGR]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [show h v (R⁻¹ • x) = _ from gaussianAverage_inv_smul H v hv hR G x]
    have hsemi : (∫ z, (anisotropicGaussian H (R ^ 2 * v) z : ℂ) • T z) =
        gaussianSemigroup hd Q ⟨R ^ 2 * v, hs.le⟩ Θ := by
      unfold gaussianSemigroup
      split_ifs with hpos
      · unfold gaussianAverage
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [homogenizedGaussianKernel_zero_eq_ofReal]
        rfl
      · exact absurd hs hpos
    have hdec : ‖gaussianSemigroup hd Q ⟨R ^ 2 * v, hs.le⟩ Θ‖ ≤
        A * (R ^ 2 * v) ^ (-((d : ℝ) / 4)) :=
      hdecay ⟨R ^ 2 * v, hs.le⟩ (by exact_mod_cast hs)
    rw [hrw, hsemi]
    have hnorm : ‖∫ u, G (R⁻¹ • u) • complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) u
          (gaussianSemigroup hd Q ⟨R ^ 2 * v, hs.le⟩ Θ)‖ ≤
        ∫ u, ‖G (R⁻¹ • u)‖ * ‖gaussianSemigroup hd Q ⟨R ^ 2 * v, hs.le⟩ Θ‖ :=
      norm_integral_le_of_norm_le (hGR.norm.mul_const _)
        (Eventually.of_forall fun u => by rw [norm_smul, norm_complexTranslation])
    rw [integral_mul_const, hGRnorm] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left hdec (mul_nonneg hRd.le hG1))
  -- exchange of the integrals in space and time
  have hw0 : ∀ v : ℝ, 0 < v → 0 ≤ w v := fun v hv =>
    mul_nonneg (pow_nonneg hv.le _) (Real.exp_pos _).le
  have hwint : IntegrableOn w (Ioi 0) := by
    have hg := Real.GammaIntegral_convergent (s := (n : ℝ)) (by exact_mod_cast hn)
    refine IntegrableOn.congr_fun hg (fun v hv => ?_) measurableSet_Ioi
    have hcast : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    simp only [hwdef, hcast, Real.rpow_natCast, mul_comm]
  have hmeasP : AEStronglyMeasurable (fun p : Vec d × ℝ => w p.2 • (h p.2 (R⁻¹ • p.1) • T p.1))
      (volume.prod (volume.restrict (Ioi 0))) := by
    have hwm : Measurable (fun p : Vec d × ℝ => w p.2) := by
      simp only [hwdef]
      fun_prop
    exact hwm.aestronglyMeasurable.smul
      (hmeas.aestronglyMeasurable.smul (hT.comp continuous_fst).aestronglyMeasurable)
  have hprod : Integrable (Function.uncurry fun (x : Vec d) (v : ℝ) =>
      w v • (h v (R⁻¹ • x) • T x)) (volume.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff' hmeasP).2 ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
      have hi := (hhL1 v hv).1
      have : Integrable (fun x => h v (R⁻¹ • x) • T x) :=
        Integrable.mono' (hi.norm.mul_const ‖Θ‖)
          (hi.aestronglyMeasurable.smul hT.aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [norm_smul, hTdef, norm_complexTranslation])
      exact this.smul (w v)
    · refine Integrable.mono' (hwint.mul_const (R ^ d * (∫ x, ‖G x‖) * ‖Θ‖))
        hmeasP.norm.prod_swap.integral_prod_right' ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have heq : (fun x => ‖w v • (h v (R⁻¹ • x) • T x)‖) =
          fun x => w v * (‖h v (R⁻¹ • x)‖ * ‖Θ‖) := by
        funext x
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hw0 v hv), hTdef, norm_complexTranslation]
      change (∫ x, ‖w v • (h v (R⁻¹ • x) • T x)‖) ≤ _
      rw [heq, integral_const_mul, integral_mul_const]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hhL1 v hv).2 (norm_nonneg _)) (hw0 v hv)
  have hswap : (∫ x, F (R⁻¹ • x) • T x) =
      c • ∫ v in Ioi (0 : ℝ), w v • ∫ x, h v (R⁻¹ • x) • T x := by
    have h1 : ∀ x, F (R⁻¹ • x) • T x =
        c • ∫ v in Ioi (0 : ℝ), w v • (h v (R⁻¹ • x) • T x) := by
      intro x
      rw [hrepF, smul_assoc, ← integral_smul_const]
      simp_rw [smul_assoc]
    simp_rw [h1]
    rw [integral_smul, integral_integral_swap hprod]
    simp_rw [integral_smul]
  -- integration in time
  set B : ℝ := R ^ d * (∫ x, ‖G x‖) * A * R ^ (-((d : ℝ) / 2)) with hBdef
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg hRd.le hG1) hA)
    (Real.rpow_nonneg hR.le _)
  have htime : ‖∫ v in Ioi (0 : ℝ), w v • ∫ x, h v (R⁻¹ • x) • T x‖ ≤ B * Γ := by
    have hg := Real.GammaIntegral_convergent hsn
    refine (norm_integral_le_of_norm_le (hg.const_mul B)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_))).trans
      (le_of_eq ?_)
    · have hv' : 0 < v := hv
      rw [norm_smul, Real.norm_of_nonneg (hw0 v hv')]
      refine (mul_le_mul_of_nonneg_left (hone v hv') (hw0 v hv')).trans (le_of_eq ?_)
      have hpow : (R ^ 2 * v) ^ (-((d : ℝ) / 4)) =
          R ^ (-((d : ℝ) / 2)) * v ^ (-((d : ℝ) / 4)) := by
        rw [Real.mul_rpow (by positivity) hv'.le, ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
        congr 2
        push_cast
        ring
      have hvpow : v ^ (n - 1) * v ^ (-((d : ℝ) / 4)) = v ^ ((n : ℝ) - (d : ℝ) / 4 - 1) := by
        rw [← Real.rpow_natCast v (n - 1), ← Real.rpow_add hv', Nat.cast_sub hn, Nat.cast_one]
        congr 1
        ring
      rw [hpow, hBdef, ← hvpow]
      simp only [hwdef]
      ring
    · rw [integral_const_mul, hΓdef, Real.Gamma_eq_integral hsn]
  have hscale : R ^ (-(d : ℝ) / 2) * (R ^ d * R ^ (-((d : ℝ) / 2))) = 1 := by
    rw [← Real.rpow_natCast R d, ← Real.rpow_add hR, ← Real.rpow_add hR]
    rw [show -(d : ℝ) / 2 + ((d : ℝ) + -((d : ℝ) / 2)) = 0 by ring, Real.rpow_zero]
  change ‖((R ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • ∫ x : Vec d, F (R⁻¹ • x) • T x‖ ≤ _
  have hr0 : 0 ≤ R ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hR.le _
  rw [hswap, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_smul,
    Real.norm_of_nonneg hc.le]
  calc R ^ (-(d : ℝ) / 2) * (c * ‖∫ v in Ioi (0 : ℝ), w v • ∫ x, h v (R⁻¹ • x) • T x‖)
      ≤ R ^ (-(d : ℝ) / 2) * (c * (B * Γ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htime hc.le) hr0
    _ = (R ^ (-(d : ℝ) / 2) * (R ^ d * R ^ (-((d : ℝ) / 2)))) *
          (c * Γ * A * ∫ x, ‖G x‖) := by
        rw [hBdef]; ring
    _ = c * Γ * A * ∫ x, ‖G x‖ := by rw [hscale, one_mul]
    _ ≤ c * Γ * A * (K ^ n * derivativeL1Norm (d + 1) F) :=
        mul_le_mul_of_nonneg_left hGD (mul_nonneg (mul_nonneg hc.le hΓ.le) hA)
    _ = c * Γ * K ^ n * A * derivativeL1Norm (d + 1) F := by ring

end EinsteinFull
