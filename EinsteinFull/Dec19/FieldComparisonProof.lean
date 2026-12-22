import EinsteinFull.Dec19.FieldComparisonIdentification
import EinsteinFull.Dec19.ComparisonSplitting
import EinsteinFull.Dec19.EvolvedFieldAnalyticProof
import EinsteinFull.Dec19.WeakFluxExistence
import EinsteinFull.Calculus.C3SmoothedDuhamelClosureSupport
import EinsteinFull.Dec19.DriftDivergence
import EinsteinFull.Dec19.SchwarzForce
import EinsteinFull.Dec19.ZeroForceFlux
import EinsteinFull.Dec19.WeakDuhamel

/-!
# Comparison of the evolved fields with the homogenized evolution of the joint field

The Duhamel formula writes the difference between an evolved field at time `t / 2` and the
homogenized evolution of its initial value as an integral of the source operator applied to the
centered flux.  The flux at force `ζ` is replaced by the flux at force zero with Schwarz's lemma in
the force, and the integral is split at the time `t / 4`.

The last theorem has no hypothesis: it applies the proofs of these inputs.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull.Blueprint

/-- A family of square integrable functions that is holomorphic in the pairings and bounded on a
disc differs from its value at the center by at most twice the bound times the relative radius. -/
def PairingDifferenceBound : Prop :=
  ∀ (d : ℕ) (μ : Measure (FieldPair d)) (F : ℂ → Fin d → Lp ℂ 2 μ),
    (∀ g : Fin d → Lp ℂ 2 μ, Differentiable ℂ (fun w => ∑ j, ∫ x, F w j x * g j x ∂μ)) →
    ∀ ρ M : ℝ, 0 < ρ → (∀ w : ℂ, ‖w‖ ≤ ρ → Real.sqrt (∑ j, ‖F w j‖ ^ 2) ≤ M) →
    ∀ z : ℂ, ‖z‖ ≤ ρ → Real.sqrt (∑ j, ‖F z j - F 0 j‖ ^ 2) ≤ 2 * M * ‖z‖ / ρ

/-- The Duhamel formula for an evolved field against the homogenized evolution. -/
def WeakDuhamelFormula : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
    ∀ (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)),
      IsEvolutionPair hd Q P Pdag →
    ∀ (ν : EndpointIndex d) (ζ : ℂ) (G J : ℝ≥0 → Fin d → Lp ℂ 2 (reducedLaw Q)),
      (∀ t : ℝ≥0, 0 < (t : ℝ) → IsEndpointWeakFlux hd Q ν ζ a
        (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) (G t) (J t)) →
    ∀ T : ℝ, 0 < T →
    ∀ B : ℝ, (∀ t : ℝ≥0, 0 < (t : ℝ) → (t : ℝ) ≤ T → ∀ (j : Fin d) (s : ℝ≥0),
        ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J t j))‖ ≤ B) →
    ∀ S : ℝ → Lp ℂ 2 (reducedLaw Q),
      (∀ r : ℝ, 0 < r → ∀ hr : r < T, S r =
        (1 / 2 : ℂ) • ∑ j : Fin d,
            homogeneousDerivativeAverage Q (firstDir hd) (T - r) (sub_pos.mpr hr)
              ((endpointDriftSign ν : ℂ) * ζ) 1 (fun _ => j)
              (centeredComplexLp Q (J r.toNNReal j)) +
          c4EndpointSourceCoefficient ν ζ •
            homogeneousAverage Q (firstDir hd) (T - r) (sub_pos.mpr hr)
              ((endpointDriftSign ν : ℂ) * ζ)
              (centeredComplexLp Q (J r.toNNReal (firstDir hd)))) →
      IntegrableOn S (Ioo 0 T) ∧
        indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ T.toNNReal -
            homogeneousGaussianEvolution Q (firstDir hd) ((endpointDriftSign ν : ℂ) * ζ)
              T.toNNReal (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ 0) =
          ∫ r in Ioo (0 : ℝ) T, S r

/-- A nonpositive power of a number that is at least `t / b`. -/
theorem rpow_neg_le_of_div_le {t x b p : ℝ} (ht : 0 < t) (hb : 0 < b) (h : t / b ≤ x)
    (hp : 0 ≤ p) : x ^ (-p) ≤ b ^ p * t ^ (-p) := by
  refine (Real.rpow_le_rpow_of_nonpos (div_pos ht hb) h (neg_nonpos.mpr hp)).trans_eq ?_
  rw [Real.div_rpow ht.le hb.le, Real.rpow_neg hb.le, div_inv_eq_mul, mul_comm]

/-- Interpolation between the two decay rates of the smoothed flux. -/
theorem inv_mul_min_decay_le {x y δ D : ℝ} (hx : 0 < x) (hy : 0 < y) (hD : 2 ≤ D) :
    x ^ (-1 : ℝ) * min (x ^ (-(D / 4))) (x ^ (-δ) * y ^ (-(D / 4))) ≤
      y ^ (-(1 / 4 : ℝ)) * x ^ (-(3 / 4 : ℝ) - D / 4 - δ / D) := by
  have hD0 : 0 < D := by linarith
  have hD1 : 0 ≤ 1 - 1 / D := by
    rw [sub_nonneg, div_le_one hD0]
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = x ^ (-(D / 4)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = x ^ (-δ) * y ^ (-(D / 4)) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; exact Real.rpow_pos_of_pos hx _
  have hY0 : 0 < Y := by
    rw [hY]; exact mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
  have hm0 : 0 < min X Y := lt_min hX0 hY0
  have hm : min X Y ≤ X ^ (1 - 1 / D) * Y ^ (1 / D) := by
    calc min X Y = (min X Y) ^ (1 - 1 / D) * (min X Y) ^ (1 / D) := by
          rw [← Real.rpow_add hm0, sub_add_cancel, Real.rpow_one]
      _ ≤ X ^ (1 - 1 / D) * Y ^ (1 / D) :=
          mul_le_mul (Real.rpow_le_rpow hm0.le (min_le_left _ _) hD1)
            (Real.rpow_le_rpow hm0.le (min_le_right _ _) (by positivity))
            (Real.rpow_nonneg hm0.le _) (Real.rpow_nonneg hX0.le _)
  have hXp : X ^ (1 - 1 / D) = x ^ (-(D / 4) * (1 - 1 / D)) := by
    rw [hX, ← Real.rpow_mul hx.le]
  have hYp : Y ^ (1 / D) = x ^ (-δ * (1 / D)) * y ^ (-(1 / 4 : ℝ)) := by
    rw [hY, Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _),
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le]
    congr 2
    field_simp
  rw [← hX, ← hY]
  refine (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hx.le _)).trans_eq ?_
  rw [hXp, hYp]
  have hexp : x ^ (-(3 / 4 : ℝ) - D / 4 - δ / D) =
      x ^ (-1 : ℝ) * x ^ (-(D / 4) * (1 - 1 / D)) * x ^ (-δ * (1 / D)) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    field_simp
    ring
  rw [hexp]
  ring

set_option maxHeartbeats 1600000 in
-- The estimate is one long chain of bounds sharing the same constants.
/-- The comparison of the evolved fields with the model endpoints follows from the holomorphic
difference bound, the Duhamel formula and the three facts at force zero. -/
theorem fieldComparison_of_inputs (hSchwarz : PairingDifferenceBound)
    (hDrift : DriftDivergenceIdentity) (hTr : ZeroForceTranspose)
    (hInt : ZeroForceFluxIntegral) (hDuh : WeakDuhamelFormula) : FieldComparisonStatement := by
  intro d hd D δ C₀ hδ hδ' hC₀
  obtain ⟨C₁, hC₁, hsplit⟩ := norm_comparison_splitting_le.{0, 0} d hd δ hδ hδ'
  obtain ⟨C₂, hC₂, hsrc⟩ := exists_sourceOp_bounds d hd D.ellipticity D.one_le_ellipticity
  obtain ⟨hfieldC, _, hfield⟩ := evolvedFieldAnalytic_proved d hd D 2 le_rfl 0 0
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd4 : (0 : ℝ) ≤ (d : ℝ) / 4 := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 16 * (32 : ℝ) ^ ((d : ℝ) / 4) := ⟨_, rfl⟩
  have h32 : (1 : ℝ) ≤ (32 : ℝ) ^ ((d : ℝ) / 4) := Real.one_le_rpow (by norm_num) hd4
  have h16 : (16 : ℝ) ^ ((d : ℝ) / 4) ≤ (32 : ℝ) ^ ((d : ℝ) / 4) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) hd4
  have hN16 : (16 : ℝ) ≤ N := by rw [hN]; linarith
  have hN0 : 0 < N := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C₂ * C₀ * Real.exp C₀ * N := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    exact mul_pos (mul_pos (mul_pos hC₂ hC₀) (Real.exp_pos _)) hN0
  refine ⟨max (2 * C₁ * K) (C₂ + C₀ + 1), lt_max_of_lt_right (by linarith), ?_⟩
  intro Q hQ β a μ hobs P Pdag hPair hdec Z hZ ν ζ hζ t ht
  have := reducedLaw_probability Q
  choose G J hflux using fun (w : ℂ) (r : ℝ≥0) =>
    exists_endpoint_weakFlux hd D Q hQ β a μ hobs P Pdag hPair ν w r
  let F : ℂ → ℝ≥0 → Fin d → Lp ℂ 2 (reducedLaw Q) :=
    fun w r k => centeredComplexLp Q (J w r k)
  have htr : (0 : ℝ) < t := by linarith
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = (t : ℝ) / 2 := ⟨_, rfl⟩
  have hT : 0 < T := by rw [hTdef]; linarith
  have hζ0 : 0 ≤ ‖ζ‖ := norm_nonneg ζ
  -- the three bounds for the smoothed flux
  have hflux0 : ∀ (w : ℂ), ‖w‖ ≤ 2 → ∀ (r : ℝ≥0) (s : ℝ) (hs : 0 < s),
      Real.sqrt (∑ k : Fin d, ‖gaussianAverage hd Q s hs (F w r k)‖ ^ 2) ≤
        C₀ * Real.exp (C₀ * ‖w‖ ^ 2 * (r : ℝ)) * (1 + (r : ℝ)) ^ (-1 : ℝ) *
          min ((1 + (r : ℝ)) ^ (-((d : ℝ) / 4)))
            ((1 + (r : ℝ)) ^ (-δ) * (1 + s) ^ (-((d : ℝ) / 4))) := by
    intro w hw r s hs
    have h := (hdec ν w hw r).2 _ _ (hflux w r) ⟨s, hs.le⟩
    have e : ∀ H : Lp ℂ 2 (reducedLaw Q),
        gaussianSemigroup hd Q ⟨s, hs.le⟩ H = gaussianAverage hd Q s hs H := by
      intro H
      unfold gaussianSemigroup
      exact dite_eq_left hs
    simp only [e] at h
    exact h
  have hflux1 : ∀ (w : ℂ), ‖w‖ ≤ 2 → ∀ (r : ℝ≥0) (s : ℝ) (hs : 0 < s),
      Real.sqrt (∑ k : Fin d, ‖gaussianAverage hd Q s hs (F w r k)‖ ^ 2) ≤
        C₀ * Real.exp (C₀ * ‖w‖ ^ 2 * (r : ℝ)) * (1 + (r : ℝ)) ^ (-1 - δ) *
          (1 + s) ^ (-((d : ℝ) / 4)) := by
    intro w hw r s hs
    have hr1 : (0 : ℝ) < 1 + r := by positivity
    refine (hflux0 w hw r s hs).trans ?_
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (mul_nonneg (mul_nonneg hC₀.le (Real.exp_pos _).le)
        (Real.rpow_nonneg hr1.le _))).trans_eq ?_
    rw [show (-1 - δ : ℝ) = -1 + -δ by ring, Real.rpow_add hr1]
    ring
  have hflux2 : ∀ (w : ℂ), ‖w‖ ≤ 2 → ∀ (r : ℝ≥0) (s : ℝ) (hs : 0 < s),
      Real.sqrt (∑ k : Fin d, ‖gaussianAverage hd Q s hs (F w r k)‖ ^ 2) ≤
        C₀ * Real.exp (C₀ * ‖w‖ ^ 2 * (r : ℝ)) *
          ((1 + s) ^ (-(1 / 4 : ℝ)) * (1 + (r : ℝ)) ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ))) := by
    intro w hw r s hs
    have hr1 : (0 : ℝ) < 1 + r := by positivity
    have hs1 : (0 : ℝ) < 1 + s := by positivity
    refine (hflux0 w hw r s hs).trans ?_
    rw [mul_assoc (C₀ * Real.exp (C₀ * ‖w‖ ^ 2 * (r : ℝ)))]
    exact mul_le_mul_of_nonneg_left (inv_mul_min_decay_le hr1 hs1 hd2)
      (mul_nonneg hC₀.le (Real.exp_pos _).le)
  -- replacement of the force by zero
  have hga : ∀ (s : ℝ) (hs : 0 < s) (H H' : Lp ℂ 2 (reducedLaw Q)),
      gaussianAverage hd Q s hs (H - H') =
        gaussianAverage hd Q s hs H - gaussianAverage hd Q s hs H' :=
    fun s hs H H' => (homogeneousAverageCLM Q (firstDir hd) s hs 0).map_sub H H'
  have hdiff : ∀ (r : ℝ≥0) (s : ℝ) (hs : 0 < s),
      Real.sqrt (∑ k : Fin d, ‖gaussianAverage hd Q s hs (F ζ r k - F 0 r k)‖ ^ 2) ≤
        2 * C₀ * Real.exp C₀ * Real.exp (C₀ * ‖ζ‖ ^ 2 * (r : ℝ)) * ‖ζ‖ *
          (1 + (r : ℝ)) ^ (-(1 / 2 : ℝ) - δ) * (1 + s) ^ (-((d : ℝ) / 4)) := by
    intro r s hs
    have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
    have hr1 : (0 : ℝ) < 1 + r := by positivity
    have hs1 : (0 : ℝ) < 1 + s := by positivity
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (1 + (r : ℝ)) ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
    have hb0 : 0 < b := by rw [hb]; exact Real.rpow_pos_of_pos hr1 _
    have hb1 : b ≤ 1 := by
      rw [hb]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hb2 : b ^ 2 = (1 + (r : ℝ))⁻¹ := by
      rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hr1.le]
      norm_num [Real.rpow_neg_one]
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = max ‖ζ‖ b := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := by rw [hρ]; exact lt_max_of_lt_right hb0
    have hρ2 : ρ ≤ 2 := by rw [hρ]; exact max_le hζ (hb1.trans one_le_two)
    have hρr : ρ ^ 2 * (r : ℝ) ≤ ‖ζ‖ ^ 2 * (r : ℝ) + 1 := by
      have h1 : ρ ^ 2 ≤ ‖ζ‖ ^ 2 + b ^ 2 := by
        rw [hρ]
        rcases le_total ‖ζ‖ b with h | h
        · rw [max_eq_right h]; nlinarith
        · rw [max_eq_left h]; nlinarith
      have h2 : b ^ 2 * (r : ℝ) ≤ 1 := by
        rw [hb2, inv_mul_le_iff₀ hr1]
        linarith
      nlinarith [mul_le_mul_of_nonneg_right h1 hr0]
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C₀ * Real.exp (C₀ * (‖ζ‖ ^ 2 * (r : ℝ) + 1)) *
        (1 + (r : ℝ)) ^ (-1 - δ) * (1 + s) ^ (-((d : ℝ) / 4)) := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := by
      rw [hM]
      exact mul_nonneg (mul_nonneg (mul_nonneg hC₀.le (Real.exp_pos _).le)
        (Real.rpow_nonneg hr1.le _)) (Real.rpow_nonneg hs1.le _)
    have hbound : ∀ w : ℂ, ‖w‖ ≤ ρ →
        Real.sqrt (∑ k : Fin d, ‖gaussianAverage hd Q s hs (F w r k)‖ ^ 2) ≤ M := by
      intro w hw
      refine (hflux1 w (hw.trans hρ2) r s hs).trans ?_
      have he : C₀ * ‖w‖ ^ 2 * (r : ℝ) ≤ C₀ * (‖ζ‖ ^ 2 * (r : ℝ) + 1) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hρr) hC₀.le
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw 2) hr0
      rw [hM]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC₀.le)
        (Real.rpow_nonneg hr1.le _)) (Real.rpow_nonneg hs1.le _)
    have hhol : ∀ g : Fin d → Lp ℂ 2 (reducedLaw Q), Differentiable ℂ (fun w =>
        ∑ k, ∫ x, gaussianAverage hd Q s hs (F w r k) x * g k x ∂reducedLaw Q) := by
      intro g
      refine Differentiable.fun_sum fun k _ => ?_
      obtain ⟨_, _, hpair⟩ :=
        exists_smoothedFlux_pairing hd D Q hQ β a hobs.drift hobs.coefficient ν s hs k
      obtain ⟨A₁, A₂, _, _, hA⟩ := hpair (g k)
      have heq : (fun w => ∫ x, gaussianAverage hd Q s hs (F w r k) x * g k x ∂reducedLaw Q) =
          fun w => (fieldPairing Q).flip A₁
              (indexedEndpoint hd Q ν w (P w) (Pdag w) β a μ r) +
            w * (fieldPairing Q).flip A₂
              (indexedEndpoint hd Q ν w (P w) (Pdag w) β a μ r) := by
        funext w
        rw [← fieldPairing_apply Q (gaussianAverage hd Q s hs (F w r k)) (g k),
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
        exact hA w _ (G w r) (J w r) (hflux w r)
      rw [heq]
      have hU := (hfield Q hQ β a μ hobs P Pdag hPair ν r).1
      exact (((fieldPairing Q).flip A₁).differentiable.comp hU).add
        (differentiable_id.mul (((fieldPairing Q).flip A₂).differentiable.comp hU))
    have h := hSchwarz d (reducedLaw Q) (fun w k => gaussianAverage hd Q s hs (F w r k)) hhol
      ρ M hρ0 hbound ζ (by rw [hρ]; exact le_max_left _ _)
    simp_rw [hga]
    refine h.trans ?_
    have hinv : ρ⁻¹ ≤ (1 + (r : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 : ρ⁻¹ ≤ b⁻¹ := inv_anti₀ hb0 (by rw [hρ]; exact le_max_right _ _)
      rwa [hb, ← Real.rpow_neg hr1.le, neg_neg] at h1
    have hpow : (1 + (r : ℝ)) ^ (-(1 / 2 : ℝ) - δ) =
        (1 + (r : ℝ)) ^ (-1 - δ) * (1 + (r : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hr1]
      congr 1
      ring
    calc 2 * M * ‖ζ‖ / ρ = 2 * M * ‖ζ‖ * ρ⁻¹ := div_eq_mul_inv _ _
      _ ≤ 2 * M * ‖ζ‖ * (1 + (r : ℝ)) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hinv
            (mul_nonneg (mul_nonneg zero_le_two hM0) hζ0)
      _ = 2 * C₀ * Real.exp C₀ * Real.exp (C₀ * ‖ζ‖ ^ 2 * (r : ℝ)) * ‖ζ‖ *
            (1 + (r : ℝ)) ^ (-(1 / 2 : ℝ) - δ) * (1 + s) ^ (-((d : ℝ) / 4)) := by
          rw [hM, hpow, show C₀ * (‖ζ‖ ^ 2 * (r : ℝ) + 1) = C₀ + C₀ * ‖ζ‖ ^ 2 * (r : ℝ) by ring,
            Real.exp_add]
          ring
  -- the source operator
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ, σ = (endpointDriftSign ν : ℂ) * ζ := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℂ, c = c4EndpointSourceCoefficient ν ζ := ⟨_, rfl⟩
  have hσn : ‖σ‖ = ‖ζ‖ := by
    rw [hσ]
    rcases ν with i | (_ | _) <;> simp [endpointDriftSign]
  have hcn : ‖c‖ ≤ ‖σ‖ := by
    rw [hσn, hcdef]
    rcases ν with i | (_ | _) <;> simp [c4EndpointSourceCoefficient]
  have hsb : ∀ (v : ℝ) (hv : 0 < v) (H : Fin d → Lp ℂ 2 (reducedLaw Q)),
      ‖sourceOp hd Q σ c v H‖ ≤ C₂ * Real.exp (C₂ * ‖ζ‖ ^ 2 * v) * v ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (∑ j : Fin d, ‖gaussianAverage hd Q (v / 4) (by linarith) (H j)‖ ^ 2) := by
    intro v hv H
    have h := (hsrc _ Q σ c hcn H v hv).1
    rwa [hσn] at h
  have hsd : ∀ (v : ℝ) (hv : 0 < v) (H : Fin d → Lp ℂ 2 (reducedLaw Q)) (r : ℝ), 0 ≤ r →
      ‖sourceOp hd Q σ c (v + r) H - sourceOp hd Q σ c v H‖ ≤
        C₂ * r * v ^ (-(3 / 2 : ℝ)) * Real.exp (C₂ * ‖ζ‖ ^ 2 * (v + r)) *
          Real.sqrt (∑ j : Fin d, ‖gaussianAverage hd Q (v / 8) (by linarith) (H j)‖ ^ 2) := by
    intro v hv H r hr
    have h := (hsrc _ Q σ c hcn H v hv).2 r hr
    rwa [hσn] at h
  -- identification of the model endpoint
  obtain ⟨hj0, hmodel⟩ := model_eq_evolution_add_flux_integral hDrift hTr hInt hd D Q hQ β a μ
    hobs P Pdag hPair Z hZ ν ζ (G 0) (J 0) (fun r => hflux 0 r) T hT
  rw [← hσ, ← hcdef] at hmodel
  -- the Duhamel formula
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ → Lp ℂ 2 (reducedLaw Q),
      S = fun r => sourceOp hd Q σ c (T - r) (F ζ r.toNNReal) := ⟨_, rfl⟩
  have hBbound : ∀ r : ℝ≥0, 0 < (r : ℝ) → (r : ℝ) ≤ T → ∀ (j : Fin d) (s : ℝ≥0),
      ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J ζ r j))‖ ≤
        C₀ * Real.exp (C₀ * ‖ζ‖ ^ 2 * T) := by
    intro r _ hrT j s
    have hr1 : (1 : ℝ) ≤ 1 + r := le_add_of_nonneg_right r.coe_nonneg
    have h := (hdec ν ζ hζ r).2 _ _ (hflux ζ r) s
    have hj : ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J ζ r j))‖ ≤
        Real.sqrt (∑ k : Fin d, ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J ζ r k))‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (Finset.single_le_sum
        (f := fun k => ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J ζ r k))‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j))
    refine (hj.trans h).trans ?_
    have h1 : (1 + (r : ℝ)) ^ (-1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
    have h2 : min ((1 + (r : ℝ)) ^ (-((d : ℝ) / 4)))
        ((1 + (r : ℝ)) ^ (-δ) * (1 + (s : ℝ)) ^ (-((d : ℝ) / 4))) ≤ 1 :=
      (min_le_left _ _).trans
        (Real.rpow_le_one_of_one_le_of_nonpos hr1 (neg_nonpos.mpr hd4))
    have h3 : 0 ≤ min ((1 + (r : ℝ)) ^ (-((d : ℝ) / 4)))
        ((1 + (r : ℝ)) ^ (-δ) * (1 + (s : ℝ)) ^ (-((d : ℝ) / 4))) :=
      le_min (Real.rpow_nonneg (by positivity) _)
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
    have he : Real.exp (C₀ * ‖ζ‖ ^ 2 * (r : ℝ)) ≤ Real.exp (C₀ * ‖ζ‖ ^ 2 * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrT (by positivity))
    calc C₀ * Real.exp (C₀ * ‖ζ‖ ^ 2 * (r : ℝ)) * (1 + (r : ℝ)) ^ (-1 : ℝ) *
          min ((1 + (r : ℝ)) ^ (-((d : ℝ) / 4)))
            ((1 + (r : ℝ)) ^ (-δ) * (1 + (s : ℝ)) ^ (-((d : ℝ) / 4)))
        ≤ C₀ * Real.exp (C₀ * ‖ζ‖ ^ 2 * T) * 1 * 1 := by
          have hC := hC₀.le
          gcongr
      _ = C₀ * Real.exp (C₀ * ‖ζ‖ ^ 2 * T) := by ring
  have hduh := hDuh d hd D Q hQ β a μ hobs P Pdag hPair ν ζ (G ζ) (J ζ)
    (fun r _ => hflux ζ r) T hT _ hBbound S (by
      intro r _ hr
      rw [← hσ, ← hcdef, hSdef]
      exact sourceOp_apply hd Q σ c (T - r) (sub_pos.mpr hr) _)
  rw [← hσ] at hduh
  have hTN : T.toNNReal = t / 2 := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal T hT.le, NNReal.coe_div, NNReal.coe_ofNat, hTdef]
  have hevo : ∀ f : Lp ℂ 2 (reducedLaw Q),
      homogeneousGaussianEvolution Q (firstDir hd) σ T.toNNReal f =
        homogeneousAverage Q (firstDir hd) T hT σ f := by
    intro f
    rw [homogeneousGaussianEvolution_pos Q (firstDir hd) σ T.toNNReal
      (by rwa [Real.coe_toNNReal T hT.le]) f]
    simp only [Real.coe_toNNReal T hT.le]
  have hmain : indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ (t / 2) -
        modelEndpoint hd Q Z ν ((t : ℝ) / 2) (by linarith) ζ =
      (∫ r in Ioc (0 : ℝ) ((t : ℝ) / 2),
          sourceOp hd Q σ c ((t : ℝ) / 2 - r) (F ζ r.toNNReal)) -
        sourceOp hd Q σ c ((t : ℝ) / 2) (∫ r in Ioi (0 : ℝ), F 0 r.toNNReal) := by
    subst hTdef
    have h2 := hduh.2
    rw [hevo, hSdef] at h2
    rw [← hTN, hmodel, integral_Ioc_eq_integral_Ioo, ← h2]
    exact (sub_sub _ _ _).symm
  rw [hmain]
  -- the hypotheses of the splitting
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = K * Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact mul_nonneg hK0.le (Real.exp_pos _).le
  have hexp : ∀ v r : ℝ, v ≤ t → r ≤ t →
      Real.exp (C₂ * ‖ζ‖ ^ 2 * v) * Real.exp (C₀ * ‖ζ‖ ^ 2 * r) ≤
        Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) := by
    intro v r hv hr
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left hv (mul_nonneg hC₂.le (sq_nonneg ‖ζ‖))
    have h2 := mul_le_mul_of_nonneg_left hr (mul_nonneg hC₀.le (sq_nonneg ‖ζ‖))
    linear_combination h1 + h2
  have hexp' : ∀ v : ℝ, v ≤ t →
      Real.exp (C₂ * ‖ζ‖ ^ 2 * v) ≤ Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) := by
    intro v hv
    have h := hexp v 0 hv htr.le
    rwa [mul_zero, Real.exp_zero, mul_one] at h
  have hconst : ∀ x : ℝ, x ≤ N → C₂ * C₀ * x ≤ K := by
    intro x hx
    rw [hK]
    have h1 : (1 : ℝ) ≤ Real.exp C₀ := Real.one_le_exp hC₀.le
    calc C₂ * C₀ * x ≤ C₂ * C₀ * N :=
          mul_le_mul_of_nonneg_left hx (mul_nonneg hC₂.le hC₀.le)
      _ = C₂ * C₀ * 1 * N := by ring
      _ ≤ C₂ * C₀ * Real.exp C₀ * N := by
          have h2 := hC₂.le
          have h3 := hC₀.le
          have h4 := hN0.le
          gcongr
  have h4a : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ 4 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := (4 : ℝ)) (by norm_num)
      (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have h4b : (4 : ℝ) ^ (3 / 2 : ℝ) ≤ 16 := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := (4 : ℝ)) (by norm_num)
      (show (3 / 2 : ℝ) ≤ (2 : ℕ) by norm_num)
    rw [Real.rpow_natCast] at h
    exact h.trans_eq (by norm_num)
  have h4c : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := (4 : ℝ)) (by norm_num)
      (show (1 / 4 : ℝ) ≤ 1 by norm_num)
  have h2a : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
      (show (3 / 4 : ℝ) ≤ 1 by norm_num)
  -- integrability
  have hint1 : IntegrableOn (fun r => sourceOp hd Q σ c ((t : ℝ) / 2 - r) (F ζ r.toNNReal))
      (Ioc 0 ((t : ℝ) / 2)) := by
    have h := hduh.1
    rw [hSdef, hTdef] at h
    exact h.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hint2 : IntegrableOn (fun r => sourceOp hd Q σ c ((t : ℝ) / 2 - r) (F 0 r.toNNReal))
      (Ioc 0 ((t : ℝ) / 4)) := by
    have hj : IntegrableOn (fun r : ℝ => F 0 r.toNNReal) (Ioc 0 ((t : ℝ) / 4)) :=
      IntegrableOn.mono_set hj0 Ioc_subset_Ioi_self
    have hm1 : AEStronglyMeasurable (fun r => sourceOp hd Q σ c ((t : ℝ) / 2 - r))
        (volume.restrict (Ioc 0 ((t : ℝ) / 4))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine (continuousOn_sourceOp hd D.one_le_ellipticity Q σ c hcn).comp
        (continuous_const.sub continuous_id).continuousOn fun r hr => ?_
      have := hr.2
      exact mem_Ioi.mpr (show (0 : ℝ) < (t : ℝ) / 2 - r by linarith)
    have hm := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hm1.prodMk hj.aestronglyMeasurable)
    refine Integrable.mono' (hj.norm.const_mul (C₂ *
      Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) * ((t : ℝ) / 4) ^ (-(1 / 2 : ℝ)) *
        Real.sqrt d)) hm (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
    have hr1 := hr.1
    have hr2 := hr.2
    have hv : 0 < (t : ℝ) / 2 - r := by linarith
    refine (hsb _ hv _).trans ?_
    have hp : ((t : ℝ) / 2 - r) ^ (-(1 / 2 : ℝ)) ≤ ((t : ℝ) / 4) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have he := hexp' ((t : ℝ) / 2 - r) (by linarith)
    have hg := sqrt_sum_gaussianAverage_le hd Q (((t : ℝ) / 2 - r) / 4) (by linarith)
      (F 0 r.toNNReal)
    have h0 : (0 : ℝ) ≤ ((t : ℝ) / 2 - r) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hv.le _
    have h0' : (0 : ℝ) ≤ ((t : ℝ) / 4) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hC := hC₂.le
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he hC) hp h0
      (mul_nonneg hC (Real.exp_pos _).le)) hg (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) h0')).trans_eq ?_
    ring
  have htpow : ∀ p q : ℝ, (t : ℝ) ^ p * (t : ℝ) ^ q = (t : ℝ) ^ (p + q) :=
    fun p q => (Real.rpow_add htr p q).symm
  -- the four bounds
  have hbA : ∀ r ∈ Ioc 0 ((t : ℝ) / 4),
      ‖sourceOp hd Q σ c ((t : ℝ) / 2 - r) (F ζ r.toNNReal - F 0 r.toNNReal)‖ ≤
        A * ‖ζ‖ * (t : ℝ) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) * (1 + r) ^ (-(1 / 2 : ℝ) - δ) := by
    intro r hr
    have hr1 := hr.1
    have hr2 := hr.2
    have hrr : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr1.le
    obtain ⟨v, hvdef⟩ : ∃ v : ℝ, v = (t : ℝ) / 2 - r := ⟨_, rfl⟩
    have hv : 0 < v := by linarith
    rw [← hvdef]
    have hN4 := hdiff r.toNNReal (v / 4) (by linarith)
    rw [hrr] at hN4
    have hp1 : v ^ (-(1 / 2 : ℝ)) ≤ 4 ^ (1 / 2 : ℝ) * (t : ℝ) ^ (-(1 / 2 : ℝ)) :=
      rpow_neg_le_of_div_le htr (by norm_num) (by linarith) (by norm_num)
    have hp2 : (1 + v / 4) ^ (-((d : ℝ) / 4)) ≤
        16 ^ ((d : ℝ) / 4) * (t : ℝ) ^ (-((d : ℝ) / 4)) :=
      rpow_neg_le_of_div_le htr (by norm_num) (by linarith) hd4
    have he := hexp v r (by linarith) (by linarith)
    have hC := hC₂.le
    have hC' := hC₀.le
    have h1 : (0 : ℝ) ≤ v ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hv.le _
    have h2 : (0 : ℝ) ≤ (1 + v / 4) ^ (-((d : ℝ) / 4)) := Real.rpow_nonneg (by linarith) _
    have h3 : (0 : ℝ) ≤ (1 + r) ^ (-(1 / 2 : ℝ) - δ) := Real.rpow_nonneg (by linarith) _
    have h4 : (0 : ℝ) ≤ (t : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg htr.le _
    have h5 : (0 : ℝ) ≤ (t : ℝ) ^ (-((d : ℝ) / 4)) := Real.rpow_nonneg htr.le _
    have hx : 2 * 4 ^ (1 / 2 : ℝ) * 16 ^ ((d : ℝ) / 4) ≤ N := by
      rw [hN]
      have h6 : 2 * (4 : ℝ) ^ (1 / 2 : ℝ) ≤ 16 := by linarith
      exact mul_le_mul h6 h16 (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    calc ‖sourceOp hd Q σ c v (F ζ r.toNNReal - F 0 r.toNNReal)‖
        ≤ C₂ * Real.exp (C₂ * ‖ζ‖ ^ 2 * v) * v ^ (-(1 / 2 : ℝ)) *
            (2 * C₀ * Real.exp C₀ * Real.exp (C₀ * ‖ζ‖ ^ 2 * r) * ‖ζ‖ *
              (1 + r) ^ (-(1 / 2 : ℝ) - δ) * (1 + v / 4) ^ (-((d : ℝ) / 4))) :=
          (hsb v hv _).trans (mul_le_mul_of_nonneg_left hN4
            (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) h1))
      _ = (C₂ * C₀ * 2 * Real.exp C₀) *
            (Real.exp (C₂ * ‖ζ‖ ^ 2 * v) * Real.exp (C₀ * ‖ζ‖ ^ 2 * r)) *
            (v ^ (-(1 / 2 : ℝ)) * (1 + v / 4) ^ (-((d : ℝ) / 4))) *
            (‖ζ‖ * (1 + r) ^ (-(1 / 2 : ℝ) - δ)) := by ring
      _ ≤ (C₂ * C₀ * 2 * Real.exp C₀) * Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) *
            ((4 ^ (1 / 2 : ℝ) * (t : ℝ) ^ (-(1 / 2 : ℝ))) *
              (16 ^ ((d : ℝ) / 4) * (t : ℝ) ^ (-((d : ℝ) / 4)))) *
            (‖ζ‖ * (1 + r) ^ (-(1 / 2 : ℝ) - δ)) := by
          gcongr
      _ = (C₂ * C₀ * Real.exp C₀ * (2 * 4 ^ (1 / 2 : ℝ) * 16 ^ ((d : ℝ) / 4))) *
            Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) * ‖ζ‖ *
            ((t : ℝ) ^ (-(1 / 2 : ℝ)) * (t : ℝ) ^ (-((d : ℝ) / 4))) *
            (1 + r) ^ (-(1 / 2 : ℝ) - δ) := by ring
      _ ≤ A * ‖ζ‖ * (t : ℝ) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) * (1 + r) ^ (-(1 / 2 : ℝ) - δ) := by
          rw [htpow, ← sub_eq_add_neg, hA, hK]
          gcongr
  have hbB : ∀ r ∈ Ioc 0 ((t : ℝ) / 4),
      ‖sourceOp hd Q σ c ((t : ℝ) / 2 - r) (F 0 r.toNNReal) -
          sourceOp hd Q σ c ((t : ℝ) / 2) (F 0 r.toNNReal)‖ ≤
        A * r * (t : ℝ) ^ (-(3 / 2 : ℝ) - (d : ℝ) / 4) * (1 + r) ^ (-1 - δ) := by
    intro r hr
    have hr1 := hr.1
    have hr2 := hr.2
    have hrr : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr1.le
    obtain ⟨v, hvdef⟩ : ∃ v : ℝ, v = (t : ℝ) / 2 - r := ⟨_, rfl⟩
    have hv : 0 < v := by linarith
    have hvr : v + r = (t : ℝ) / 2 := by linarith
    rw [← hvdef, ← hvr, norm_sub_rev]
    have hN8 := hflux1 0 (by simp) r.toNNReal (v / 8) (div_pos hv (by norm_num))
    have e0 : Real.exp (C₀ * ‖(0 : ℂ)‖ ^ 2 * r) = 1 := by simp
    rw [hrr, e0, mul_one] at hN8
    have hp1 : v ^ (-(3 / 2 : ℝ)) ≤ 4 ^ (3 / 2 : ℝ) * (t : ℝ) ^ (-(3 / 2 : ℝ)) :=
      rpow_neg_le_of_div_le htr (by norm_num) (by linarith) (by norm_num)
    have hp2 : (1 + v / 8) ^ (-((d : ℝ) / 4)) ≤
        32 ^ ((d : ℝ) / 4) * (t : ℝ) ^ (-((d : ℝ) / 4)) :=
      rpow_neg_le_of_div_le htr (by norm_num) (by linarith) hd4
    have he := hexp' (v + r) (by linarith)
    have hC := hC₂.le
    have hC' := hC₀.le
    have h1 : (0 : ℝ) ≤ v ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hv.le _
    have h2 : (0 : ℝ) ≤ (1 + v / 8) ^ (-((d : ℝ) / 4)) := Real.rpow_nonneg (by linarith) _
    have h3 : (0 : ℝ) ≤ (1 + r) ^ (-1 - δ) := Real.rpow_nonneg (by linarith) _
    have h4 : (0 : ℝ) ≤ (t : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg htr.le _
    have h5 : (0 : ℝ) ≤ (t : ℝ) ^ (-((d : ℝ) / 4)) := Real.rpow_nonneg htr.le _
    have h6 : (0 : ℝ) ≤ r := hr1.le
    have hx : 4 ^ (3 / 2 : ℝ) * 32 ^ ((d : ℝ) / 4) ≤ N := by
      rw [hN]
      exact mul_le_mul_of_nonneg_right h4b (Real.rpow_nonneg (by norm_num) _)
    calc ‖sourceOp hd Q σ c (v + r) (F 0 r.toNNReal) - sourceOp hd Q σ c v (F 0 r.toNNReal)‖
        ≤ C₂ * r * v ^ (-(3 / 2 : ℝ)) * Real.exp (C₂ * ‖ζ‖ ^ 2 * (v + r)) *
            (C₀ * (1 + r) ^ (-1 - δ) * (1 + v / 8) ^ (-((d : ℝ) / 4))) :=
          (hsd v hv _ r h6).trans (mul_le_mul_of_nonneg_left hN8
            (mul_nonneg (mul_nonneg (mul_nonneg hC h6) h1) (Real.exp_pos _).le))
      _ = (C₂ * C₀) * Real.exp (C₂ * ‖ζ‖ ^ 2 * (v + r)) *
            (v ^ (-(3 / 2 : ℝ)) * (1 + v / 8) ^ (-((d : ℝ) / 4))) *
            (r * (1 + r) ^ (-1 - δ)) := by ring
      _ ≤ (C₂ * C₀) * Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) *
            ((4 ^ (3 / 2 : ℝ) * (t : ℝ) ^ (-(3 / 2 : ℝ))) *
              (32 ^ ((d : ℝ) / 4) * (t : ℝ) ^ (-((d : ℝ) / 4)))) *
            (r * (1 + r) ^ (-1 - δ)) := by
          gcongr
      _ = (C₂ * C₀ * (4 ^ (3 / 2 : ℝ) * 32 ^ ((d : ℝ) / 4))) *
            Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) * r *
            ((t : ℝ) ^ (-(3 / 2 : ℝ)) * (t : ℝ) ^ (-((d : ℝ) / 4))) * (1 + r) ^ (-1 - δ) := by
          ring
      _ ≤ A * r * (t : ℝ) ^ (-(3 / 2 : ℝ) - (d : ℝ) / 4) * (1 + r) ^ (-1 - δ) := by
          rw [htpow, ← sub_eq_add_neg, hA]
          have h7 := hconst _ hx
          gcongr
  -- the smoothed flux bound with the interpolated rate
  have hbS : ∀ (w : ℂ), ‖w‖ ≤ 2 → ∀ (r v : ℝ), 0 < r → ∀ hv : 0 < v,
      Real.exp (C₂ * ‖ζ‖ ^ 2 * v) * Real.exp (C₀ * ‖w‖ ^ 2 * r) ≤
        Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) →
      ‖sourceOp hd Q σ c v (F w r.toNNReal)‖ ≤
        (C₂ * C₀ * 4 ^ (1 / 4 : ℝ)) * Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) *
          v ^ (-(3 / 4 : ℝ)) * r ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
    intro w hw r v hr hv he
    have hrr : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr.le
    have hN4 := hflux2 w hw r.toNNReal (v / 4) (by linarith)
    rw [hrr] at hN4
    have hp1 : (1 + v / 4) ^ (-(1 / 4 : ℝ)) ≤ 4 ^ (1 / 4 : ℝ) * v ^ (-(1 / 4 : ℝ)) :=
      rpow_neg_le_of_div_le hv (by norm_num) (by linarith) (by norm_num)
    have hdd : (0 : ℝ) ≤ δ / (d : ℝ) := div_nonneg hδ.le (Nat.cast_nonneg d)
    have hp2 : (1 + r) ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) ≤
        r ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hr (by linarith) (by linarith)
    have hC := hC₂.le
    have hC' := hC₀.le
    have h1 : (0 : ℝ) ≤ v ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hv.le _
    have h2 : (0 : ℝ) ≤ (1 + v / 4) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have h3 : (0 : ℝ) ≤ (1 + r) ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) :=
      Real.rpow_nonneg (by linarith) _
    have h4 : (0 : ℝ) ≤ v ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hv.le _
    have hvv : v ^ (-(3 / 4 : ℝ)) = v ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hv]
      norm_num
    calc ‖sourceOp hd Q σ c v (F w r.toNNReal)‖
        ≤ C₂ * Real.exp (C₂ * ‖ζ‖ ^ 2 * v) * v ^ (-(1 / 2 : ℝ)) *
            (C₀ * Real.exp (C₀ * ‖w‖ ^ 2 * r) * ((1 + v / 4) ^ (-(1 / 4 : ℝ)) *
              (1 + r) ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)))) :=
          (hsb v hv _).trans (mul_le_mul_of_nonneg_left hN4
            (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) h1))
      _ = (C₂ * C₀) * (Real.exp (C₂ * ‖ζ‖ ^ 2 * v) * Real.exp (C₀ * ‖w‖ ^ 2 * r)) *
            (v ^ (-(1 / 2 : ℝ)) * (1 + v / 4) ^ (-(1 / 4 : ℝ))) *
            (1 + r) ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by ring
      _ ≤ (C₂ * C₀) * Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) *
            (v ^ (-(1 / 2 : ℝ)) * (4 ^ (1 / 4 : ℝ) * v ^ (-(1 / 4 : ℝ)))) *
            r ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
          gcongr
      _ = (C₂ * C₀ * 4 ^ (1 / 4 : ℝ)) * Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) *
            v ^ (-(3 / 4 : ℝ)) * r ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
          rw [hvv]
          ring
  have hbC : ∀ r ∈ Ioo ((t : ℝ) / 4) ((t : ℝ) / 2),
      ‖sourceOp hd Q σ c ((t : ℝ) / 2 - r) (F ζ r.toNNReal)‖ ≤
        A * ((t : ℝ) / 2 - r) ^ (-(3 / 4 : ℝ)) *
          r ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
    intro r hr
    have hr1 := hr.1
    have hr2 := hr.2
    have hv : 0 < (t : ℝ) / 2 - r := by linarith
    have hr0 : 0 < r := by linarith
    refine (hbS ζ hζ r _ hr0 hv (hexp _ _ (by linarith) (by linarith))).trans ?_
    have hx : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ N := h4c.trans (le_trans (by norm_num) hN16)
    have h1 : (0 : ℝ) ≤ ((t : ℝ) / 2 - r) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hv.le _
    have h2 : (0 : ℝ) ≤ r ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) :=
      Real.rpow_nonneg hr0.le _
    have h3 := hconst _ hx
    rw [hA]
    gcongr
  have hbD : ∀ r ∈ Ioi ((t : ℝ) / 4),
      ‖sourceOp hd Q σ c ((t : ℝ) / 2) (F 0 r.toNNReal)‖ ≤
        A * (t : ℝ) ^ (-(3 / 4 : ℝ)) * r ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
    intro r hr
    have hr1 : (t : ℝ) / 4 < r := hr
    have hv : 0 < (t : ℝ) / 2 := by linarith
    have hr0 : 0 < r := by linarith
    have he : Real.exp (C₂ * ‖ζ‖ ^ 2 * ((t : ℝ) / 2)) * Real.exp (C₀ * ‖(0 : ℂ)‖ ^ 2 * r) ≤
        Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) := by
      rw [norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
      exact hexp' _ (by linarith)
    refine (hbS 0 (by simp) r _ hr0 hv he).trans ?_
    have hp : ((t : ℝ) / 2) ^ (-(3 / 4 : ℝ)) ≤ 2 ^ (3 / 4 : ℝ) * (t : ℝ) ^ (-(3 / 4 : ℝ)) :=
      rpow_neg_le_of_div_le htr (by norm_num) le_rfl (by norm_num)
    have hx : (4 : ℝ) ^ (1 / 4 : ℝ) * 2 ^ (3 / 4 : ℝ) ≤ N :=
      (mul_le_mul h4c h2a (Real.rpow_nonneg (by norm_num) _) (by norm_num)).trans
        (le_trans (by norm_num) hN16)
    have h1 : (0 : ℝ) ≤ (t : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg htr.le _
    have h2 : (0 : ℝ) ≤ r ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) :=
      Real.rpow_nonneg hr0.le _
    have h3 := hconst _ hx
    have h5 : (0 : ℝ) ≤ C₂ * C₀ * 4 ^ (1 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg hC₂.le hC₀.le) (Real.rpow_nonneg (by norm_num) _)
    calc (C₂ * C₀ * 4 ^ (1 / 4 : ℝ)) * Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) *
          ((t : ℝ) / 2) ^ (-(3 / 4 : ℝ)) * r ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ))
        ≤ (C₂ * C₀ * 4 ^ (1 / 4 : ℝ)) * Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) *
            (2 ^ (3 / 4 : ℝ) * (t : ℝ) ^ (-(3 / 4 : ℝ))) *
              r ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
          gcongr
      _ = (C₂ * C₀ * (4 ^ (1 / 4 : ℝ) * 2 ^ (3 / 4 : ℝ))) *
            Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) * (t : ℝ) ^ (-(3 / 4 : ℝ)) *
              r ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by ring
      _ ≤ A * (t : ℝ) ^ (-(3 / 4 : ℝ)) * r ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
          rw [hA]
          gcongr
  have h := hsplit (t : ℝ) A ‖ζ‖ ht hA0 hζ0 (fun v => sourceOp hd Q σ c v)
    (fun r => F ζ r.toNNReal) (fun r => F 0 r.toNNReal) hint1 hint2 hj0 hbA hbB hbC hbD
  refine h.trans ?_
  -- the constants
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ‖ζ‖ ^ 2 * (t : ℝ) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (sq_nonneg _) htr.le
  have hsq : (‖ζ‖ * Real.sqrt t) ^ 2 = X := by
    rw [mul_pow, Real.sq_sqrt htr.le, hX]
  have hlin : 1 + ‖ζ‖ * Real.sqrt t ≤ 2 * Real.exp X := by
    have h1 := Real.add_one_le_exp X
    have h2 := Real.one_le_exp hX0
    have h3 : ‖ζ‖ * Real.sqrt t ≤ X + 1 := by
      rw [← hsq]
      nlinarith [sq_nonneg (‖ζ‖ * Real.sqrt t - 1 / 2)]
    linarith
  have hfinal : C₁ * A * (1 + ‖ζ‖ * Real.sqrt t) ≤
      max (2 * C₁ * K) (C₂ + C₀ + 1) *
        Real.exp (max (2 * C₁ * K) (C₂ + C₀ + 1) * ‖ζ‖ ^ 2 * (t : ℝ)) := by
    have hexpo : (C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ) + X = (C₂ + C₀ + 1) * X := by
      rw [hX]; ring
    calc C₁ * A * (1 + ‖ζ‖ * Real.sqrt t) ≤ C₁ * A * (2 * Real.exp X) :=
          mul_le_mul_of_nonneg_left hlin (mul_nonneg hC₁.le hA0)
      _ = (2 * C₁ * K) *
            (Real.exp ((C₂ + C₀) * ‖ζ‖ ^ 2 * (t : ℝ)) * Real.exp X) := by
          rw [hA]; ring
      _ = (2 * C₁ * K) * Real.exp ((C₂ + C₀ + 1) * X) := by rw [← Real.exp_add, hexpo]
      _ ≤ max (2 * C₁ * K) (C₂ + C₀ + 1) *
            Real.exp (max (2 * C₁ * K) (C₂ + C₀ + 1) * X) := by
          refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hX0)) (Real.exp_pos _).le ?_
          exact le_trans (by linarith) (le_max_right _ _)
      _ = max (2 * C₁ * K) (C₂ + C₀ + 1) *
            Real.exp (max (2 * C₁ * K) (C₂ + C₀ + 1) * ‖ζ‖ ^ 2 * (t : ℝ)) := by
          rw [hX, mul_assoc (max (2 * C₁ * K) (C₂ + C₀ + 1)) (‖ζ‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right hfinal (Real.rpow_nonneg htr.le _)

/-- The comparison of the evolved fields with the model endpoints follows from the Duhamel
formula. -/
theorem fieldComparison_of_weakDuhamel (hDuh : WeakDuhamelFormula) : FieldComparisonStatement :=
  fieldComparison_of_inputs
    (fun d μ F hF ρ M hρ hM z hz =>
      sqrt_sum_norm_sub_le_of_differentiable_pairing μ d F hF ρ M hρ hM z hz)
    (fun _ D Q hQ β a hβ ha e s hs w i =>
      homogeneousAverage_reducedDrift D Q hQ β a hβ ha e s hs w i)
    (fun _ hd D Q hQ β a μ hobs P Pdag hPair t =>
      indexedEndpoint_transpose_zeroForce hd D Q hQ β a μ hobs P Pdag hPair t)
    (fun _ hd D Q hQ β a μ hobs P Pdag hPair Z hZ i G J hflux j =>
      integral_centered_flux_zeroForce hd D Q hQ β a μ hobs P Pdag hPair Z hZ i G J hflux j)
    hDuh

/-- The comparison of the evolved fields with the model endpoints. -/
theorem fieldComparison_proved : FieldComparisonStatement :=
  fieldComparison_of_weakDuhamel
    (fun _ hd D Q hQ β a μ hobs P Pdag hPair ν ζ G J hflux T hT B hB S hS =>
      weak_duhamel hd D Q hQ β a μ hobs P Pdag hPair ν ζ G J hflux T hT B hB S hS)

end EinsteinFull.Dec19
