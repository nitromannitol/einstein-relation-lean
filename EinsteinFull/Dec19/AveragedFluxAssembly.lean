import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.WeakFluxExistence
import EinsteinFull.Dec19.LocalApproximantAverage
import EinsteinFull.Frozen.ForcedWeakFlux
import EinsteinFull.Frozen.GaussianDerivativeAverage
import EinsteinFull.Work.W3.GaussianConvolutionSupport

/-!
# The averaged bound for the fluxes

The bound for the Gaussian averages of the centered fluxes is assembled from three estimates:
a crude bound valid at all times and scales, a bound at scales below the time, and the bound of
the forced weak flux lemma at scales comparable to the time when the force is in the window. The
elementary inequalities between powers that are needed are proved first.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace EinsteinFull.Dec19

open EinsteinRelation

/-! ## Elementary inequalities -/

/-- For `t ≥ 1` the power `t ^ (-1 - ε)` is at most `2 ^ (1 + ε)` times `(1 + t) ^ (-1 - ε)`. -/
theorem rpow_neg_le_two_rpow_mul (t ε : ℝ) (ht : 1 ≤ t) (hε : 0 ≤ ε) :
    t ^ (-1 - ε) ≤ 2 ^ (1 + ε) * (1 + t) ^ (-1 - ε) := by
  have ht0 : 0 < t := by linarith
  have h1 : (2 * t) ^ (-1 - ε) ≤ (1 + t) ^ (-1 - ε) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  rw [Real.mul_rpow (by norm_num) ht0.le] at h1
  have h2 : (2 : ℝ) ^ (1 + ε) * (2 : ℝ) ^ (-1 - ε) = 1 := by
    rw [← Real.rpow_add (by norm_num), show 1 + ε + (-1 - ε) = 0 by ring, Real.rpow_zero]
  calc t ^ (-1 - ε) = 2 ^ (1 + ε) * (2 ^ (-1 - ε) * t ^ (-1 - ε)) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ 2 ^ (1 + ε) * (1 + t) ^ (-1 - ε) := by gcongr

/-- The square root of a sum of squares of nonnegative numbers is at most their sum. -/
theorem sqrt_sum_sq_le_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    Real.sqrt (∑ i ∈ s, x i ^ 2) ≤ ∑ i ∈ s, x i := by
  have hsum : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i _ => hx i
  have h : ∑ i ∈ s, x i ^ 2 ≤ (∑ i ∈ s, x i) ^ 2 := by
    rw [pow_two (∑ i ∈ s, x i), Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hx j) hi) (hx i)
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hsum)

/-- The `L^q` norm of the square function of finitely many functions is at most the sum of
their `L^q` norms, for `q ≥ 1`. -/
theorem eLpNorm_sqrt_sum_sq_le {α : Type*} [MeasurableSpace α] {m : Measure α} {d : ℕ}
    (f : Fin d → Lp ℂ 2 m) (q : ℝ≥0∞) (hq : 1 ≤ q) :
    eLpNorm (fun ω => Real.sqrt (∑ j : Fin d, ‖f j ω‖ ^ 2)) q m ≤
      ∑ j : Fin d, eLpNorm (f j : α → ℂ) q m := by
  have hmeas : AEStronglyMeasurable (fun ω => Real.sqrt (∑ j : Fin d, ‖f j ω‖ ^ 2)) m :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.univ.aestronglyMeasurable_fun_sum fun j _ =>
        (Lp.aestronglyMeasurable (f j)).norm.pow 2)
  calc eLpNorm (fun ω => Real.sqrt (∑ j : Fin d, ‖f j ω‖ ^ 2)) q m
      ≤ eLpNorm (∑ j : Fin d, fun ω => ‖f j ω‖) q m := by
        refine eLpNorm_mono_real hmeas fun ω => ?_
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Finset.sum_apply]
        exact sqrt_sum_sq_le_sum _ _ fun j => norm_nonneg _
    _ ≤ ∑ j : Fin d, eLpNorm (fun ω => ‖f j ω‖) q m := eLpNorm_sum_le hq
    _ = ∑ j : Fin d, eLpNorm (f j : α → ℂ) q m :=
        Finset.sum_congr rfl fun j _ => eLpNorm_norm _ (Lp.aestronglyMeasurable _)

/-- The crude bound at times `t ≤ t₀` is dominated by the averaged bound. -/
theorem crude_le_of_le {Cc t₀ C₀ ε z S F : ℝ} {M : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ) ≤ t₀) (hε : 0 ≤ ε) (hCc : 0 ≤ Cc) (hS : 0 ≤ S) (hF : 1 ≤ F)
    (hC₀ : Cc * (2 + t₀) ^ M * (1 + t₀) ^ (1 + ε) ≤ C₀) (hC₀' : Cc ≤ C₀) :
    Cc * (2 + (t : ℝ)) ^ M * Real.exp (Cc * z ^ 2 * t) * S ≤
      C₀ * Real.exp (C₀ * z ^ 2 * t) * (1 + (t : ℝ)) ^ (-1 - ε) * S * F := by
  have htn := t.coe_nonneg
  have ht₀ : 0 < 1 + t₀ := by linarith
  have ht₀n : 0 ≤ t₀ := htn.trans ht
  have hC₀n : 0 ≤ C₀ := hCc.trans hC₀'
  have h1 : (2 + (t : ℝ)) ^ M ≤ (2 + t₀) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
  have h2 : (1 + t₀) ^ (-1 - ε) ≤ (1 + (t : ℝ)) ^ (-1 - ε) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have h3 : (1 + t₀) ^ (1 + ε) * (1 + t₀) ^ (-1 - ε) = 1 := by
    rw [← Real.rpow_add ht₀, show 1 + ε + (-1 - ε) = 0 by ring, Real.rpow_zero]
  have h4 : Real.exp (Cc * z ^ 2 * t) ≤ Real.exp (C₀ * z ^ 2 * t) := by gcongr
  have h5 : 0 ≤ (1 + t₀) ^ (-1 - ε) := (Real.rpow_pos_of_pos ht₀ _).le
  have hF0 : 0 ≤ F := by linarith
  calc Cc * (2 + (t : ℝ)) ^ M * Real.exp (Cc * z ^ 2 * t) * S
      ≤ Cc * (2 + t₀) ^ M * Real.exp (C₀ * z ^ 2 * t) * S := by gcongr
    _ = Cc * (2 + t₀) ^ M * (1 + t₀) ^ (1 + ε) * (1 + t₀) ^ (-1 - ε) *
          Real.exp (C₀ * z ^ 2 * t) * S * 1 := by
        linear_combination (-(Cc * (2 + t₀) ^ M * Real.exp (C₀ * z ^ 2 * t) * S)) * h3
    _ ≤ C₀ * (1 + (t : ℝ)) ^ (-1 - ε) * Real.exp (C₀ * z ^ 2 * t) * S * F := by gcongr
    _ = _ := by ring

/-- When a power of `1 + t` is absorbed by `exp (z ^ 2 t)`, the crude bound is dominated by the
averaged bound. -/
theorem crude_le_of_power_le {Cc Cw C₀ ε z S F : ℝ} {M : ℕ} {t : ℝ≥0}
    (hCc : 0 ≤ Cc) (hCw : 0 ≤ Cw) (hS : 0 ≤ S) (hF : 1 ≤ F)
    (hpow : (1 + (t : ℝ)) ^ ((M : ℝ) + 1 + ε) ≤ Cw * Real.exp (z ^ 2 * t))
    (hC₀ : Cc * 2 ^ M * Cw ≤ C₀) (hC₀' : Cc + 1 ≤ C₀) :
    Cc * (2 + (t : ℝ)) ^ M * Real.exp (Cc * z ^ 2 * t) * S ≤
      C₀ * Real.exp (C₀ * z ^ 2 * t) * (1 + (t : ℝ)) ^ (-1 - ε) * S * F := by
  have htn := t.coe_nonneg
  have hF0 : 0 ≤ F := by linarith
  have hC₀n : 0 ≤ C₀ := by linarith
  have h1 : (2 + (t : ℝ)) ^ M ≤ 2 ^ M * (1 + (t : ℝ)) ^ M := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) M
  have h2 : (1 + (t : ℝ)) ^ M =
      (1 + (t : ℝ)) ^ ((M : ℝ) + 1 + ε) * (1 + (t : ℝ)) ^ (-1 - ε) := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast]; congr 1; ring
  have h3 : Real.exp (z ^ 2 * t) * Real.exp (Cc * z ^ 2 * t) ≤ Real.exp (C₀ * z ^ 2 * t) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have : 0 ≤ z ^ 2 * (t : ℝ) := by positivity
    nlinarith
  calc _ ≤ Cc * (2 ^ M * (1 + (t : ℝ)) ^ M) * Real.exp (Cc * z ^ 2 * t) * S := by gcongr
    _ = Cc * 2 ^ M * (1 + (t : ℝ)) ^ ((M : ℝ) + 1 + ε) * (1 + (t : ℝ)) ^ (-1 - ε) *
          Real.exp (Cc * z ^ 2 * t) * S * 1 := by rw [h2]; ring
    _ ≤ Cc * 2 ^ M * (Cw * Real.exp (z ^ 2 * t)) * (1 + (t : ℝ)) ^ (-1 - ε) *
          Real.exp (Cc * z ^ 2 * t) * S * F := by gcongr
    _ = (Cc * 2 ^ M * Cw) * (Real.exp (z ^ 2 * t) * Real.exp (Cc * z ^ 2 * t)) *
          (1 + (t : ℝ)) ^ (-1 - ε) * S * F := by ring
    _ ≤ _ := by gcongr

/-- At scales `s ≤ t ^ (1 - ε₂)` the bound at small scales is dominated by the averaged bound. -/
theorem small_le {Cs C₀ ε ε₂ H z : ℝ} {d : ℕ} {t s : ℝ≥0}
    (ht : 1 ≤ (t : ℝ)) (hs : 0 < (s : ℝ)) (hst : (s : ℝ) ≤ (t : ℝ) ^ (1 - ε₂))
    (hε : 0 ≤ ε) (hεH : ε ≤ ε₂ * H) (hH : H = 1 / 2 + (d : ℝ) / 4)
    (hCs : 0 ≤ Cs) (hC₀ : Cs * 2 ^ (1 + ε) ≤ C₀) (hC₀' : Cs ≤ C₀) :
    Cs * Real.exp (Cs * z ^ 2 * t) * (t : ℝ) ^ (-(1 / 2 : ℝ)) * ((t : ℝ) / s) ^ ((d : ℝ) / 4) ≤
      C₀ * Real.exp (C₀ * z ^ 2 * t) * (1 + (t : ℝ)) ^ (-1 - ε) * (s : ℝ) ^ (-((d : ℝ) / 4)) *
        (1 + (1 + (t : ℝ)) / s) ^ H * (t : ℝ) ^ H := by
  have ht0 : 0 < (t : ℝ) := by linarith
  have e1 : ((t : ℝ) / s) ^ ((d : ℝ) / 4) =
      (t : ℝ) ^ ((d : ℝ) / 4) * (s : ℝ) ^ (-((d : ℝ) / 4)) := by
    rw [Real.div_rpow ht0.le hs.le, Real.rpow_neg hs.le, div_eq_mul_inv]
  have e2 : (t : ℝ) ^ (-(1 / 2 : ℝ)) * (t : ℝ) ^ ((d : ℝ) / 4) =
      (t : ℝ) ^ (-1 - ε) * (t : ℝ) ^ ε * (t : ℝ) ^ H := by
    rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0, hH]; congr 1; ring
  have k1 := rpow_neg_le_two_rpow_mul (t : ℝ) ε ht hε
  have k3 : (t : ℝ) ^ ε₂ ≤ 1 + (1 + (t : ℝ)) / s := by
    have h1 : (t : ℝ) ^ ε₂ * (t : ℝ) ^ (1 - ε₂) = t := by
      rw [← Real.rpow_add ht0, show ε₂ + (1 - ε₂) = 1 by ring, Real.rpow_one]
    have h2 : (t : ℝ) ^ ε₂ ≤ (t : ℝ) / s := by
      rw [le_div_iff₀ hs]
      calc (t : ℝ) ^ ε₂ * s ≤ (t : ℝ) ^ ε₂ * (t : ℝ) ^ (1 - ε₂) := by gcongr
        _ = t := h1
    have h3 : (t : ℝ) / s ≤ (1 + (t : ℝ)) / s := by gcongr; linarith
    have h4 : 0 ≤ (1 + (t : ℝ)) / s := by positivity
    linarith
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  have k2 : (t : ℝ) ^ ε ≤ (1 + (1 + (t : ℝ)) / s) ^ H := by
    calc (t : ℝ) ^ ε ≤ (t : ℝ) ^ (ε₂ * H) := Real.rpow_le_rpow_of_exponent_le ht hεH
      _ = ((t : ℝ) ^ ε₂) ^ H := Real.rpow_mul ht0.le _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) k3 hH0
  have hexp : Real.exp (Cs * z ^ 2 * t) ≤ Real.exp (C₀ * z ^ 2 * t) := by gcongr
  calc _ = Cs * Real.exp (Cs * z ^ 2 * t) *
          ((t : ℝ) ^ (-(1 / 2 : ℝ)) * (t : ℝ) ^ ((d : ℝ) / 4)) * (s : ℝ) ^ (-((d : ℝ) / 4)) := by
        rw [e1]; ring
    _ = Cs * Real.exp (Cs * z ^ 2 * t) * (t : ℝ) ^ (-1 - ε) * (t : ℝ) ^ ε *
          (s : ℝ) ^ (-((d : ℝ) / 4)) * (t : ℝ) ^ H := by rw [e2]; ring
    _ ≤ Cs * Real.exp (C₀ * z ^ 2 * t) * (2 ^ (1 + ε) * (1 + (t : ℝ)) ^ (-1 - ε)) *
          (1 + (1 + (t : ℝ)) / s) ^ H * (s : ℝ) ^ (-((d : ℝ) / 4)) * (t : ℝ) ^ H := by gcongr
    _ = (Cs * 2 ^ (1 + ε)) * Real.exp (C₀ * z ^ 2 * t) * (1 + (t : ℝ)) ^ (-1 - ε) *
          (s : ℝ) ^ (-((d : ℝ) / 4)) * (1 + (1 + (t : ℝ)) / s) ^ H * (t : ℝ) ^ H := by ring
    _ ≤ _ := by gcongr

/-- At scales `s ≥ t ^ (1 - ε₂)` the bound of the forced weak flux lemma is dominated by the
averaged bound. -/
theorem window_le {Cd g₀ C₀ ε εw ε₂ H z u : ℝ} {L₀ d : ℕ} {t s : ℝ≥0}
    (ht : 1 ≤ (t : ℝ)) (hst : (t : ℝ) ^ (1 - ε₂) ≤ s) (hε₂ : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hε₂L : ε₂ * L₀ ≤ εw / 2) (hε : 0 ≤ ε) (hεw : ε ≤ εw / 2) (hH : 0 ≤ H) (hu : 0 ≤ u)
    (hCd : 0 ≤ Cd) (hC₀ : Cd * 2 ^ L₀ * 2 ^ (1 + ε) ≤ C₀) (hg : g₀ / 2 ≤ C₀) :
    Cd * max 1 (((t : ℝ) / 8) ^ H * u) * Real.exp (g₀ * z ^ 2 * t / 2) * (t : ℝ) ^ (-1 - εw) *
        (s : ℝ) ^ (-((d : ℝ) / 4)) * (1 + (t : ℝ) / s) ^ L₀ ≤
      C₀ * Real.exp (C₀ * z ^ 2 * t) * (1 + (t : ℝ)) ^ (-1 - ε) * (s : ℝ) ^ (-((d : ℝ) / 4)) *
        (1 + (1 + (t : ℝ)) / s) ^ H * (1 + (t : ℝ) ^ H * u) := by
  have ht0 : 0 < (t : ℝ) := by linarith
  have hs1 : 1 ≤ (s : ℝ) := (Real.one_le_rpow ht (by linarith)).trans hst
  have hs0 : 0 < (s : ℝ) := by linarith
  have hC₀n : 0 ≤ C₀ := le_trans (by positivity) hC₀
  have k1 : max 1 (((t : ℝ) / 8) ^ H * u) ≤ 1 + (t : ℝ) ^ H * u := by
    have h8 : ((t : ℝ) / 8) ^ H ≤ (t : ℝ) ^ H :=
      Real.rpow_le_rpow (by positivity) (by linarith) hH
    refine max_le (le_add_of_nonneg_right (by positivity)) ?_
    exact (mul_le_mul_of_nonneg_right h8 hu).trans (le_add_of_nonneg_left zero_le_one)
  have k2 : Real.exp (g₀ * z ^ 2 * t / 2) ≤ Real.exp (C₀ * z ^ 2 * t) := by
    apply Real.exp_le_exp.2
    have : 0 ≤ z ^ 2 * (t : ℝ) := by positivity
    nlinarith
  have k3 : (t : ℝ) ^ (-1 - εw) * (1 + (t : ℝ) / s) ^ L₀ ≤
      2 ^ L₀ * 2 ^ (1 + ε) * (1 + (t : ℝ)) ^ (-1 - ε) := by
    have h1 : (t : ℝ) ^ ε₂ * (t : ℝ) ^ (1 - ε₂) = t := by
      rw [← Real.rpow_add ht0, show ε₂ + (1 - ε₂) = 1 by ring, Real.rpow_one]
    have hts : (t : ℝ) / s ≤ (t : ℝ) ^ ε₂ := by
      rw [div_le_iff₀ hs0]
      calc (t : ℝ) = (t : ℝ) ^ ε₂ * (t : ℝ) ^ (1 - ε₂) := h1.symm
        _ ≤ (t : ℝ) ^ ε₂ * s := by gcongr
    have h1t : 1 ≤ (t : ℝ) ^ ε₂ := Real.one_le_rpow ht hε₂
    have hA : (1 + (t : ℝ) / s) ^ L₀ ≤ (2 * (t : ℝ) ^ ε₂) ^ L₀ :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hB : (2 * (t : ℝ) ^ ε₂) ^ L₀ = 2 ^ L₀ * (t : ℝ) ^ (ε₂ * L₀) := by
      rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ ε₂) L₀, ← Real.rpow_mul ht0.le]
    have hC : (t : ℝ) ^ (ε₂ * L₀) ≤ (t : ℝ) ^ (εw / 2) :=
      Real.rpow_le_rpow_of_exponent_le ht hε₂L
    have hD : (t : ℝ) ^ (-1 - εw) * (t : ℝ) ^ (εw / 2) = (t : ℝ) ^ (-1 - εw / 2) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hE : (t : ℝ) ^ (-1 - εw / 2) ≤ (t : ℝ) ^ (-1 - ε) :=
      Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    have hEF := hE.trans (rpow_neg_le_two_rpow_mul (t : ℝ) ε ht hε)
    calc (t : ℝ) ^ (-1 - εw) * (1 + (t : ℝ) / s) ^ L₀
        ≤ (t : ℝ) ^ (-1 - εw) * (2 ^ L₀ * (t : ℝ) ^ (ε₂ * L₀)) := by rw [← hB]; gcongr
      _ ≤ (t : ℝ) ^ (-1 - εw) * (2 ^ L₀ * (t : ℝ) ^ (εw / 2)) := by gcongr
      _ = 2 ^ L₀ * ((t : ℝ) ^ (-1 - εw) * (t : ℝ) ^ (εw / 2)) := by ring
      _ = 2 ^ L₀ * (t : ℝ) ^ (-1 - εw / 2) := by rw [hD]
      _ ≤ 2 ^ L₀ * (2 ^ (1 + ε) * (1 + (t : ℝ)) ^ (-1 - ε)) := by gcongr
      _ = _ := by ring
  have k4 : 1 ≤ (1 + (1 + (t : ℝ)) / s) ^ H := by
    have : 0 ≤ (1 + (t : ℝ)) / s := by positivity
    exact Real.one_le_rpow (by linarith) hH
  calc _ = Cd * max 1 (((t : ℝ) / 8) ^ H * u) * Real.exp (g₀ * z ^ 2 * t / 2) *
          ((t : ℝ) ^ (-1 - εw) * (1 + (t : ℝ) / s) ^ L₀) * (s : ℝ) ^ (-((d : ℝ) / 4)) := by ring
    _ ≤ Cd * (1 + (t : ℝ) ^ H * u) * Real.exp (C₀ * z ^ 2 * t) *
          (2 ^ L₀ * 2 ^ (1 + ε) * (1 + (t : ℝ)) ^ (-1 - ε)) * (s : ℝ) ^ (-((d : ℝ) / 4)) := by
        gcongr
    _ = (Cd * 2 ^ L₀ * 2 ^ (1 + ε)) * Real.exp (C₀ * z ^ 2 * t) * (1 + (t : ℝ)) ^ (-1 - ε) *
          (s : ℝ) ^ (-((d : ℝ) / 4)) * 1 * (1 + (t : ℝ) ^ H * u) := by ring
    _ ≤ _ := by gcongr

/-! ## The averaged bound -/

/-- The averaged bound for the fluxes follows from a crude bound at all times and scales and
from a bound at scales below the time. -/
theorem averagedFlux_of_bounds
    (hcrude : ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) (p : ℝ), 2 ≤ p →
      ∃ C : ℝ, ∃ M : ℕ, 0 < C ∧
      ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
        (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
        (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
      ∀ (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)),
        IsEvolutionPair hd Q P Pdag →
      ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 2 → ∀ t : ℝ≥0,
      ∀ G J : Fin d → Lp ℂ 2 (reducedLaw Q),
        IsEndpointWeakFlux hd Q ν ζ a (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) G J →
      ∀ (s : ℝ) (hs : 0 < s) (j : Fin d),
        MemLp (gaussianAverage hd Q s hs (centeredComplexLp Q (J j)) : FieldPair d → ℂ)
          (ENNReal.ofReal p) (reducedLaw Q) ∧
        (eLpNorm (gaussianAverage hd Q s hs (centeredComplexLp Q (J j)) : FieldPair d → ℂ)
          (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤
          C * (2 + (t : ℝ)) ^ M * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) *
            min 1 (s ^ (-((d : ℝ) / 4))))
    (hsmall : ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) (p : ℝ), 2 ≤ p →
      ∃ C : ℝ, 0 < C ∧
      ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
        (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
        (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
      ∀ (P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)),
        IsEvolutionPair hd Q P Pdag →
      ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 2 → ∀ t : ℝ≥0, 1 ≤ (t : ℝ) →
      ∀ G J : Fin d → Lp ℂ 2 (reducedLaw Q),
        IsEndpointWeakFlux hd Q ν ζ a (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) G J →
      ∀ (s : ℝ) (hs : 0 < s), s ≤ t → ∀ j : Fin d,
        eLpNorm (gaussianAverage hd Q s hs (centeredComplexLp Q (J j)) : FieldPair d → ℂ)
            (ENNReal.ofReal p) (reducedLaw Q) ≤
          ENNReal.ofReal (C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * (t : ℝ) ^ (-(1 / 2 : ℝ)) *
              ((t : ℝ) / s) ^ ((d : ℝ) / 4)) *
            eLpNorm (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ (t / 8) : FieldPair d → ℂ)
              (ENNReal.ofReal p) (reducedLaw Q)) :
    AveragedFluxStatement := by
  intro d hd D
  obtain ⟨εw, η₀, L, hεw, hη₀, hfw⟩ := Frozen.forced_weak_flux d hd D
  set H : ℝ := (1 / 2 : ℝ) + (d : ℝ) / 4 with hH_def
  have hH : 0 < H := by positivity
  set ε₂ : ℝ := min (1 / 2) (εw / (2 * ((L 0 : ℝ) + 1))) with hε₂_def
  have hε₂ : 0 < ε₂ := lt_min (by norm_num) (by positivity)
  have hε₂1 : ε₂ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hε₂L : ε₂ * (L 0 : ℝ) ≤ εw / 2 := by
    have h1 : ε₂ ≤ εw / (2 * ((L 0 : ℝ) + 1)) := min_le_right _ _
    have h2 : 0 ≤ (L 0 : ℝ) := Nat.cast_nonneg _
    have h3 : 0 < 2 * ((L 0 : ℝ) + 1) := by positivity
    calc ε₂ * (L 0 : ℝ) ≤ εw / (2 * ((L 0 : ℝ) + 1)) * ((L 0 : ℝ) + 1) :=
          mul_le_mul h1 (by linarith) h2 (by positivity)
      _ = εw / 2 := by field_simp
  set ε : ℝ := min (εw / 2) (ε₂ * H) with hε_def
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεw : ε ≤ εw / 2 := min_le_left _ _
  have hεH : ε ≤ ε₂ * H := min_le_right _ _
  refine ⟨ε, hε, fun p hp => ?_⟩
  -- The constants: those of the forced weak flux lemma, of the two hypotheses and of the
  -- absorption of powers outside the window.
  obtain ⟨growth₀, t₀, Cder, hg₀, ht₀, hCder, hflux, -⟩ := hfw p hp
  obtain ⟨Cc, M, hCc, hcr⟩ := hcrude d hd D p hp
  obtain ⟨Cs, hCs, hsm⟩ := hsmall d hd D p hp
  obtain ⟨Cw, hCw, hpow⟩ :=
    EinsteinFull.power_le_exp_outside_window η₀ ((M : ℝ) + 1 + ε) hη₀ (by positivity)
  have hCd := hCder 0
  have ht₀0 : 0 < 1 + t₀ := by linarith
  have n1 : 0 ≤ Cc * (2 + t₀) ^ M * (1 + t₀) ^ (1 + ε) := by positivity
  have n2 : 0 ≤ Cc * 2 ^ M * Cw := by positivity
  have n3 : 0 ≤ Cs * (2 : ℝ) ^ (1 + ε) := by positivity
  have n4 : 0 ≤ Cder 0 * 2 ^ L 0 * (2 : ℝ) ^ (1 + ε) := by positivity
  set C₀ : ℝ := Cc * (2 + t₀) ^ M * (1 + t₀) ^ (1 + ε) + Cc * 2 ^ M * Cw +
    Cs * (2 : ℝ) ^ (1 + ε) + Cder 0 * 2 ^ L 0 * (2 : ℝ) ^ (1 + ε) + Cc + Cs + growth₀ + 1
    with hC₀_def
  have b1 : Cc * (2 + t₀) ^ M * (1 + t₀) ^ (1 + ε) ≤ C₀ := by linarith
  have b2 : Cc * 2 ^ M * Cw ≤ C₀ := by linarith
  have b3 : Cs * (2 : ℝ) ^ (1 + ε) ≤ C₀ := by linarith
  have b4 : Cder 0 * 2 ^ L 0 * (2 : ℝ) ^ (1 + ε) ≤ C₀ := by linarith
  have b5 : Cc ≤ C₀ := by linarith
  have b5' : Cc + 1 ≤ C₀ := by linarith
  have b6 : Cs ≤ C₀ := by linarith
  have b7 : growth₀ / 2 ≤ C₀ := by linarith
  have hC₀ : 0 < C₀ := by linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  refine ⟨(d : ℝ) * C₀, mul_pos hd0 hC₀, ?_⟩
  intro Q hQ β a μ hobs P Pdag hP ν ζ hζ t
  refine ⟨exists_endpoint_weakFlux hd D Q hQ β a μ hobs P Pdag hP ν ζ t, ?_⟩
  intro G J hGJ s hs
  set U : ℝ≥0∞ := eLpNorm (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ (t / 8) :
    FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) with hU_def
  set Rr : ℝ := C₀ * Real.exp (C₀ * ‖ζ‖ ^ 2 * (t : ℝ)) * (1 + (t : ℝ)) ^ (-1 - ε) *
    (s : ℝ) ^ (-((d : ℝ) / 4)) * (1 + (1 + (t : ℝ)) / (s : ℝ)) ^ H with hRr
  have hRr0 : 0 ≤ Rr := by rw [hRr]; positivity
  have hF1 : 1 ≤ (1 + (1 + (t : ℝ)) / (s : ℝ)) ^ H := by
    have : 0 ≤ (1 + (t : ℝ)) / (s : ℝ) := by positivity
    exact Real.one_le_rpow (by linarith) hH.le
  -- The bound for each component.
  have hcomp : ∀ j : Fin d, eLpNorm (gaussianSemigroup hd Q s (centeredComplexLp Q (J j)) :
      FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
      ENNReal.ofReal Rr * (1 + ENNReal.ofReal ((t : ℝ) ^ H) * U) := by
    intro j
    rw [show gaussianSemigroup hd Q s (centeredComplexLp Q (J j)) =
      gaussianAverage hd Q s hs (centeredComplexLp Q (J j)) by
        rw [gaussianSemigroup]; split_ifs; rfl]
    have hV1 : (1 : ℝ≥0∞) ≤ 1 + ENNReal.ofReal ((t : ℝ) ^ H) * U := le_self_add
    have hcrude_j : ∀ A : ℝ, Cc * (2 + (t : ℝ)) ^ M * Real.exp (Cc * ‖ζ‖ ^ 2 * (t : ℝ)) *
        (s : ℝ) ^ (-((d : ℝ) / 4)) ≤ A →
        eLpNorm (gaussianAverage hd Q s hs (centeredComplexLp Q (J j)) : FieldPair d → ℂ)
          (ENNReal.ofReal p) (reducedLaw Q) ≤ ENNReal.ofReal A := by
      intro A hA
      obtain ⟨hmem, hle⟩ := hcr Q hQ β a μ hobs P Pdag hP ν ζ hζ t G J hGJ s hs j
      rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
      refine ENNReal.ofReal_le_ofReal (hle.trans (le_trans ?_ hA))
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    -- Times up to `t₀`: the crude bound.
    by_cases hta : (t : ℝ) ≤ t₀
    · exact (hcrude_j Rr (by
        rw [hRr]; exact crude_le_of_le hta hε.le hCc.le (by positivity) hF1 b1 b5)).trans
        (le_mul_of_one_le_right (zero_le) hV1)
    have ht1 : 1 ≤ (t : ℝ) := by linarith
    have htpos : 0 < (t : ℝ) := by linarith
    -- Scales below `t ^ (1 - ε₂)`: the bound at small scales.
    by_cases hsl : (s : ℝ) < (t : ℝ) ^ (1 - ε₂)
    · have hst : (s : ℝ) ≤ t := by
        refine hsl.le.trans ?_
        calc (t : ℝ) ^ (1 - ε₂) ≤ (t : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
          _ = t := Real.rpow_one _
      have h := hsm Q hQ β a μ hobs P Pdag hP ν ζ hζ t ht1 G J hGJ s hs hst j
      have hr := small_le (z := ‖ζ‖) ht1 hs hsl.le hε.le hεH hH_def hCs.le b3 b6
      calc _ ≤ _ := h
        _ ≤ ENNReal.ofReal (Rr * (t : ℝ) ^ H) * U :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by rw [hRr]; exact hr))
              (zero_le)
        _ = ENNReal.ofReal Rr * (ENNReal.ofReal ((t : ℝ) ^ H) * U) := by
            rw [ENNReal.ofReal_mul hRr0, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left le_add_self (zero_le)
    have hst' : (t : ℝ) ^ (1 - ε₂) ≤ s := not_lt.1 hsl
    have hs1 : 1 ≤ (s : ℝ) := (Real.one_le_rpow ht1 (by linarith)).trans hst'
    -- Outside the window: the crude bound and the absorption of powers.
    by_cases hwin : ‖ζ‖ * Real.sqrt (t : ℝ) ≤ (t : ℝ) ^ η₀
    swap
    · have hp' := hpow t ‖ζ‖ ht1 (norm_nonneg _) (not_le.1 hwin).le
      exact (hcrude_j Rr (by
        rw [hRr]; exact crude_le_of_power_le hCc.le hCw.le (by positivity) hF1 hp' b2 b5')).trans
        (le_mul_of_one_le_right (zero_le) hV1)
    -- In the window, at scales comparable to the time: the forced weak flux lemma.
    by_cases hUtop : U = ⊤
    · have hRpos : 0 < Rr := by rw [hRr]; positivity
      rw [hUtop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', add_top,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hRpos).ne']
      exact le_top
    have hmemU : MemLp (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ (t / 8) :
        FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) :=
      lt_top_iff_ne_top.2 hUtop
    set u : ℝ := U.toReal with hu_def
    have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
    set K : ℝ := max 1 (((t : ℝ) / 8) ^ H * u) with hK_def
    have hK1 : 1 ≤ K := le_max_left _ _
    have hprem : u ≤ K * Real.exp (growth₀ * ‖ζ‖ ^ 2 * (t : ℝ) / 8) *
        (((t : ℝ) / 8) ^ (-H) + ‖ζ‖ * ((t : ℝ) / 8) ^ (-(d : ℝ) / 4)) := by
      have h8 : 0 < (t : ℝ) / 8 := by positivity
      have hinv : ((t : ℝ) / 8) ^ H * ((t : ℝ) / 8) ^ (-H) = 1 := by
        rw [← Real.rpow_add h8, add_neg_cancel, Real.rpow_zero]
      have hKu : ((t : ℝ) / 8) ^ H * u ≤ K := le_max_right _ _
      have hexp1 : 1 ≤ Real.exp (growth₀ * ‖ζ‖ ^ 2 * (t : ℝ) / 8) :=
        Real.one_le_exp (by positivity)
      have hz : 0 ≤ ‖ζ‖ * ((t : ℝ) / 8) ^ (-(d : ℝ) / 4) := by positivity
      calc u = ((t : ℝ) / 8) ^ H * u * ((t : ℝ) / 8) ^ (-H) := by
            rw [mul_comm (((t : ℝ) / 8) ^ H) u, mul_assoc, hinv, mul_one]
        _ ≤ K * (((t : ℝ) / 8) ^ (-H) + ‖ζ‖ * ((t : ℝ) / 8) ^ (-(d : ℝ) / 4)) :=
            mul_le_mul hKu (le_add_of_nonneg_right hz) (by positivity) (by positivity)
        _ = K * 1 * (((t : ℝ) / 8) ^ (-H) + ‖ζ‖ * ((t : ℝ) / 8) ^ (-(d : ℝ) / 4)) := by ring
        _ ≤ _ := by gcongr
    obtain ⟨G', J', hGJ', hbd⟩ := hflux Q hQ β a μ hobs.drift hobs.coefficient hobs.clock ζ
      (P ζ) (Pdag ζ) (hP.forward ζ) (hP.transpose ζ) ν
    have hGJt := hGJ' t htpos
    -- The gradient and the flux are unique.
    have hG : ∀ k, G k = G' t k := fun k => (hGJ.1 k).unique (hGJt.1 k)
    have hJ : ∀ i, J i = J' t i := by
      intro i
      apply Lp.ext
      filter_upwards [hGJ.2 i, hGJt.2 i] with ω h1 h2
      rw [h1, h2]
      simp only [hG]
    have hb := hbd t (by linarith) hwin growth₀ K le_rfl hK1 hmemU hprem s hs1 hs 0 Fin.elim0
    have he : ∀ g, gaussianDerivativeAverage hd Q s hs 0 Fin.elim0 g =
        gaussianAverage hd Q s hs g := by
      intro g
      simp only [gaussianDerivativeAverage, iteratedFDeriv_zero_apply, gaussianAverage,
        ← homogenizedGaussianKernel_neg_force, neg_zero]
    rw [show (-(d : ℝ) / 4 - ((0 : ℕ) : ℝ) / 2) = -((d : ℝ) / 4) by push_cast; ring] at hb
    simp only [he, ← hJ] at hb
    obtain ⟨hmemj, hb2⟩ := hb
    have hcj : (eLpNorm (gaussianAverage hd Q s hs (centeredComplexLp Q (J j)) :
        FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal ≤
        Rr * (1 + (t : ℝ) ^ H * u) := by
      refine le_trans ?_ (hb2.trans ((window_le (z := ‖ζ‖) (d := d) ht1 hst' hε₂.le hε₂1 hε₂L
        hε.le hεw hH.le hu0 hCd.le b4 b7).trans_eq (by rw [hRr])))
      have hx := fun i => ENNReal.toReal_nonneg (a := eLpNorm (gaussianAverage hd Q s hs
        (centeredComplexLp Q (J i)) : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q))
      calc _ = Real.sqrt (_ ^ 2) := (Real.sqrt_sq (hx j)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => (eLpNorm
            (gaussianAverage hd Q s hs (centeredComplexLp Q (J i)) : FieldPair d → ℂ)
            (ENNReal.ofReal p) (reducedLaw Q)).toReal ^ 2) (fun i _ => sq_nonneg _)
            (Finset.mem_univ j))
    rw [← ENNReal.ofReal_toReal (hmemj j).eLpNorm_ne_top]
    refine (ENNReal.ofReal_le_ofReal hcj).trans_eq ?_
    rw [ENNReal.ofReal_mul hRr0, ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one, ENNReal.ofReal_mul (p := (t : ℝ) ^ H) (by positivity), hu_def,
      ENNReal.ofReal_toReal hUtop]
  -- Summation over the components.
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hreal : (d : ℝ) * Rr ≤
      (d : ℝ) * C₀ * Real.exp ((d : ℝ) * C₀ * ‖ζ‖ ^ 2 * (t : ℝ)) * (1 + (t : ℝ)) ^ (-1 - ε) *
        (s : ℝ) ^ (-((d : ℝ) / 4)) * (1 + (1 + (t : ℝ)) / (s : ℝ)) ^ H := by
    have hx : 0 ≤ C₀ * ‖ζ‖ ^ 2 * (t : ℝ) := by positivity
    have hexp : Real.exp (C₀ * ‖ζ‖ ^ 2 * (t : ℝ)) ≤
        Real.exp ((d : ℝ) * C₀ * ‖ζ‖ ^ 2 * (t : ℝ)) := by
      apply Real.exp_le_exp.2
      calc C₀ * ‖ζ‖ ^ 2 * (t : ℝ) ≤ (d : ℝ) * (C₀ * ‖ζ‖ ^ 2 * (t : ℝ)) :=
            le_mul_of_one_le_left hx (by linarith)
        _ = (d : ℝ) * C₀ * ‖ζ‖ ^ 2 * (t : ℝ) := by ring
    calc (d : ℝ) * Rr = (d : ℝ) * C₀ * Real.exp (C₀ * ‖ζ‖ ^ 2 * (t : ℝ)) *
        (1 + (t : ℝ)) ^ (-1 - ε) * (s : ℝ) ^ (-((d : ℝ) / 4)) *
        (1 + (1 + (t : ℝ)) / (s : ℝ)) ^ H := by rw [hRr]; ring
      _ ≤ _ := by gcongr
  calc _ ≤ ∑ j : Fin d, eLpNorm (gaussianSemigroup hd Q s (centeredComplexLp Q (J j)) :
        FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) :=
        eLpNorm_sqrt_sum_sq_le (fun j => gaussianSemigroup hd Q s (centeredComplexLp Q (J j)))
          _ hp1
    _ ≤ ∑ _j : Fin d, ENNReal.ofReal Rr * (1 + ENNReal.ofReal ((t : ℝ) ^ H) * U) :=
        Finset.sum_le_sum fun j _ => hcomp j
    _ = (d : ℝ≥0∞) * ENNReal.ofReal Rr * (1 + ENNReal.ofReal ((t : ℝ) ^ H) * U) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := by
        gcongr ?_ * _
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hreal

end EinsteinFull.Dec19
