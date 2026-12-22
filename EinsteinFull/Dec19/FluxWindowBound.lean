import EinsteinFull.Dec19.Definitions
import EinsteinFull.Frozen.ForcedWeakFlux
import EinsteinFull.Frozen.ForcedScalarDecay
import EinsteinFull.Calculus.C3SmoothedDuhamelClosureSupport

/-!
# Gaussian averages of the centred weak flux in the window of small forces

At large times and small forces, the Gaussian average at scale `s ≥ 1` of the centred weak flux
of every evolved field is bounded by `C exp (C ‖ζ‖² t) t^(-1-ε) s^(-d/4) (1 + t/s)^L`. The bound
combines the estimate of the weak flux in terms of the evolved field at time `t / 8` with the
decay of the evolved scalar fields.
-/

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull

/-- The evolved field with index `ν` is one of the `d + 2` scalar fields of the endpoint
collection. -/
theorem indexedEndpoint_mem_endpointCollection {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (ν : EndpointIndex d) (ζ : ℂ)
    (P Pdag : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
    (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
    (μ : Lp ℂ 2 (reducedLaw Q)) (t : ℝ≥0) :
    indexedEndpoint hd Q ν ζ P Pdag β a μ t ∈
      endpointCollection Q ⟨0, by omega⟩ ζ P Pdag β a μ t := by
  rcases ν with j | b
  · exact Or.inl (Or.inr ⟨j, rfl⟩)
  · cases b
    · exact Or.inr rfl
    · exact Or.inl (Or.inl rfl)

/-- If `‖ζ‖ √t ≤ t^η` with `η ≤ η'/2` and `t ≥ 64`, then `‖ζ‖ √(t/8) ≤ (t/8)^η'`. -/
theorem window_eighth {t η η' z : ℝ} (ht : 64 ≤ t) (hη' : 0 ≤ η') (hη : η ≤ η' / 2)
    (hz : 0 ≤ z) (hw : z * Real.sqrt t ≤ t ^ η) :
    z * Real.sqrt (t / 8) ≤ (t / 8) ^ η' := by
  have ht0 : 0 < t := by linarith
  have h8 : (8 : ℝ) ≤ Real.sqrt t := by
    rw [show (8 : ℝ) = Real.sqrt 64 by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt ht
  have hsq : Real.sqrt t ≤ t / 8 := by
    nlinarith [Real.mul_self_sqrt ht0.le, Real.sqrt_nonneg t]
  calc z * Real.sqrt (t / 8) ≤ z * Real.sqrt t :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hz
    _ ≤ t ^ η := hw
    _ ≤ t ^ (η' / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) hη
    _ = Real.sqrt t ^ η' := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
        congr 1
        ring
    _ ≤ (t / 8) ^ η' := Real.rpow_le_rpow (Real.sqrt_nonneg t) hsq hη'

/-- Gaussian averages of the centred weak flux of the evolved fields at large times and small
forces: for `‖ζ‖ ≤ 1`, `‖ζ‖ √t ≤ t^η` and `s ≥ 1` the average at scale `s` of the `j`-th
component of the centred flux has `L²` norm at most
`C exp (C ‖ζ‖² t) t^(-1-ε) s^(-d/4) (1 + t/s)^L`, with constants depending on `d` and `D` only. -/
theorem smoothedFlux_window_bound (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ (ε η t₀ C : ℝ) (L : ℕ), 0 < ε ∧ 0 < η ∧ 1 ≤ t₀ ∧ 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
    ∀ P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsEvolutionPair hd Q P Pdag →
    ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 1 → ∀ t : ℝ≥0, t₀ ≤ (t : ℝ) →
      ‖ζ‖ * Real.sqrt (t : ℝ) ≤ (t : ℝ) ^ η →
    ∀ G J : Fin d → Lp ℂ 2 (reducedLaw Q),
      IsEndpointWeakFlux hd Q ν ζ a
        (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) G J →
    ∀ s : ℝ, 1 ≤ s → ∀ hs : 0 < s, ∀ j : Fin d,
      ‖gaussianAverage hd Q s hs (centeredComplexLp Q (J j))‖ ≤
        C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * (t : ℝ) ^ (-1 - ε) *
          s ^ (-(d : ℝ) / 4) * (1 + (t : ℝ) / s) ^ L := by
  obtain ⟨ε, ηf, L, hε, hηf, hfw⟩ := EinsteinFull.Frozen.forced_weak_flux d hd D
  obtain ⟨g₀, tf, Cder, hg₀, htf, hCder, hmain, -⟩ := hfw 2 le_rfl
  obtain ⟨a₀, ηs, -, -, hηs, hsd⟩ := EinsteinFull.Frozen.forced_scalar_decay d hd D
  obtain ⟨Cs, Dp, ts, Cders, -, hDp, hts, -, hsd2⟩ := hsd 2 le_rfl
  set K : ℝ := max 1 Cs with hKdef
  set growth : ℝ := max g₀ Dp with hgdef
  have hK : 1 ≤ K := le_max_left _ _
  have hgrowth : 0 ≤ growth := le_trans hg₀.le (le_max_left _ _)
  refine ⟨ε, min ηf (ηs / 2), max (max tf (8 * ts)) 64, Cder 0 * K + growth, L 0, hε,
    lt_min hηf (by linarith), le_trans (by norm_num) (le_max_right _ _),
    by have := mul_pos (hCder 0) (lt_of_lt_of_le one_pos hK); linarith, ?_⟩
  intro Q hQ β a μ hO P Pdag hP ν ζ hζ t ht hwin G J hW s hs1 hs j
  have ht64 : (64 : ℝ) ≤ t := le_trans (le_max_right _ _) ht
  have htf' : tf ≤ (t : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have hts' : 8 * ts ≤ (t : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht0 : (0 : ℝ) < t := by linarith
  have h8 : ((t / 8 : ℝ≥0) : ℝ) = (t : ℝ) / 8 := by simp
  -- The estimate of the weak flux.
  obtain ⟨G', J', hGJ, hbd⟩ := hmain Q hQ β a μ hO.drift hO.coefficient hO.clock ζ (P ζ)
    (Pdag ζ) (hP.forward ζ) (hP.transpose ζ) ν
  -- The decay of the scalar fields.
  obtain ⟨-, hdecay⟩ := hsd2 Q hQ β a μ hO.drift hO.coefficient hO.clock ζ (P ζ) (Pdag ζ)
    (hP.forward ζ) (hP.transpose ζ)
  obtain ⟨⟨hmem, hnorm⟩, -⟩ := hdecay (t / 8) (by rw [h8]; linarith) hζ
    (by
      rw [h8]
      exact window_eighth ht64 hηs.le (min_le_right _ _) (norm_nonneg ζ)
        (le_trans hwin (Real.rpow_le_rpow_of_exponent_le (by linarith) le_rfl)))
    (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ (t / 8))
    (indexedEndpoint_mem_endpointCollection hd Q ν ζ (P ζ) (Pdag ζ) β a μ (t / 8))
  rw [h8] at hnorm
  have hexp : Dp * ‖ζ‖ ^ 2 * ((t : ℝ) / 8) ≤ growth * ‖ζ‖ ^ 2 * (t : ℝ) / 8 := by
    have : Dp ≤ growth := le_max_right _ _
    have h2 : 0 ≤ ‖ζ‖ ^ 2 * (t : ℝ) := by positivity
    nlinarith
  have hnorm' : (eLpNorm (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ (t / 8) :
      FieldPair d → ℂ) (ENNReal.ofReal 2) (reducedLaw Q)).toReal ≤
      K * Real.exp (growth * ‖ζ‖ ^ 2 * (t : ℝ) / 8) *
        (((t : ℝ) / 8) ^ (-(1 / 2 + (d : ℝ) / 4)) +
          ‖ζ‖ * ((t : ℝ) / 8) ^ (-(d : ℝ) / 4)) := by
    refine le_trans hnorm (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le
        (by linarith)) (by positivity))
  have hwinf : ‖ζ‖ * Real.sqrt (t : ℝ) ≤ (t : ℝ) ^ ηf :=
    le_trans hwin (Real.rpow_le_rpow_of_exponent_le (by linarith) (min_le_left _ _))
  obtain ⟨-, hsum⟩ := hbd t htf' hwinf growth K (le_max_left _ _) hK hmem hnorm' s hs1 hs 0
    Fin.elim0
  -- The given gradient and flux are those of the estimate.
  have hG : G = G' t := HasComplexHorizontalGradient.unique hW.1 (hGJ t ht0).1
  subst hG
  have hJ : J j = J' t j := Lp.ext ((hW.2 j).trans ((hGJ t ht0).2 j).symm)
  rw [hJ, Lp.norm_def, ← c3GaussianDerivativeAverage_zero hd Q s hs Fin.elim0]
  rw [show ENNReal.ofReal 2 = 2 by norm_num] at hsum
  simp only [Nat.cast_zero, zero_div, sub_zero] at hsum
  have hone : (eLpNorm (gaussianDerivativeAverage hd Q s hs 0 Fin.elim0
      (centeredComplexLp Q (J' t j)) : FieldPair d → ℂ) 2 (reducedLaw Q)).toReal ≤
      Real.sqrt (∑ i : Fin d, ((eLpNorm (gaussianDerivativeAverage hd Q s hs 0 Fin.elim0
        (centeredComplexLp Q (J' t i)) : FieldPair d → ℂ) 2 (reducedLaw Q)).toReal) ^ 2) := by
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    exact Finset.single_le_sum (f := fun i : Fin d => ((eLpNorm
      (gaussianDerivativeAverage hd Q s hs 0 Fin.elim0 (centeredComplexLp Q (J' t i)) :
        FieldPair d → ℂ) 2 (reducedLaw Q)).toReal) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  refine le_trans hone (le_trans hsum ?_)
  have hC : Cder 0 * K ≤ Cder 0 * K + growth := by linarith
  have h3 : 0 ≤ Cder 0 * K := mul_nonneg (hCder 0).le (by linarith)
  have hE : growth * ‖ζ‖ ^ 2 * (t : ℝ) / 2 ≤ (Cder 0 * K + growth) * ‖ζ‖ ^ 2 * (t : ℝ) := by
    have h2 : 0 ≤ ‖ζ‖ ^ 2 * (t : ℝ) := by positivity
    nlinarith
  have hC0 : 0 ≤ Cder 0 * K + growth := by linarith
  gcongr ?_ * Real.exp ?_ * _ * _ * _
  all_goals first | assumption | linarith

end EinsteinFull.Dec19
