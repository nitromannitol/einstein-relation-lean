import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Comparison of a Duhamel integral with its frozen version

For a family of bounded operators `S` and two vector-valued functions `j` and `j0`, we compare
`∫_0^{t/2} S(t/2 - r) j(r) dr` with `S(t/2) ∫_0^∞ j0(r) dr`. The range of integration is split
at `t/4`. On `(0, t/4]` the difference is controlled by the difference `j - j0` and by the
difference `S(t/2 - r) - S(t/2)`; on `(t/4, t/2]` and on `(t/4, ∞)` both integrals are small
separately. Each of the four pieces is bounded by integrating the given pointwise bounds.
-/

open MeasureTheory Set

namespace EinsteinFull

universe u v

/-- For an exponent `c > -1`, the function `r ↦ (1 + r) ^ c` is integrable on `(0, a]`, and its
integral there is at most the value `(1 + a) ^ (c + 1) / (c + 1)` of its primitive at `a`. -/
lemma integral_Ioc_one_add_rpow_le {c a : ℝ} (hc : -1 < c) (ha : 0 ≤ a) :
    IntegrableOn (fun r : ℝ => (1 + r) ^ c) (Ioc 0 a) ∧
      ∫ r in Ioc 0 a, (1 + r) ^ c ≤ (1 + a) ^ (c + 1) / (c + 1) := by
  -- The integrand is continuous on `[0, a]`, where `1 + r` is positive.
  have hcont : ContinuousOn (fun r : ℝ => (1 + r) ^ c) (Icc 0 a) := by
    apply ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
    intro x hx
    left
    have : 0 ≤ x := hx.1
    show (1 : ℝ) + x ≠ 0
    exact ne_of_gt (by linarith)
  refine ⟨hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  -- After the substitution `u = 1 + r` the integral is `((1 + a) ^ (c + 1) - 1) / (c + 1)`.
  rw [← intervalIntegral.integral_of_le ha]
  have h := intervalIntegral.integral_comp_add_left (fun u : ℝ => u ^ c) (a := 0) (b := a) 1
  rw [add_zero] at h
  rw [h, integral_rpow (Or.inl hc), Real.one_rpow]
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by linarith)

/-- The singular factor `r ↦ (t/2 - r) ^ (-3/4)` is integrable on `(t/4, t/2)`, and its integral
there equals `4 (t/4) ^ (1/4)`. -/
lemma integral_Ioo_half_sub_rpow {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r : ℝ => (t / 2 - r) ^ (-(3 / 4 : ℝ))) (Ioo (t / 4) (t / 2)) ∧
      ∫ r in Ioo (t / 4) (t / 2), (t / 2 - r) ^ (-(3 / 4 : ℝ)) = 4 * (t / 4) ^ (1 / 4 : ℝ) := by
  have hle : t / 4 ≤ t / 2 := by linarith
  -- The factor is a reflected copy of the integrable power `u ^ (-3/4)` on `[0, t/4]`.
  have hII : IntervalIntegrable (fun r : ℝ => (t / 2 - r) ^ (-(3 / 4 : ℝ))) volume
      (t / 4) (t / 2) := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := t / 4) (b := 0)
      (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ))).comp_sub_left (t / 2)
    have e1 : t / 2 - t / 4 = t / 4 := by ring
    rwa [e1, sub_zero] at h0
  have hIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hII
  refine ⟨hIoc.mono_set Ioo_subset_Ioc_self, ?_⟩
  -- The endpoint `t/2` has measure zero, and the substitution `u = t/2 - r` gives the value.
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hle]
  have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(3 / 4 : ℝ)))
    (a := t / 4) (b := t / 2) (t / 2)
  rw [h, sub_self, show t / 2 - t / 4 = t / 4 by ring,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ))),
    Real.zero_rpow (by norm_num : (-(3 / 4 : ℝ) + 1) ≠ 0), sub_zero,
    show (-(3 / 4 : ℝ)) + 1 = 1 / 4 by norm_num]
  ring

/-- Comparison of `∫_0^{t/2} S(t/2 - r) j(r) dr` with `S(t/2) ∫_0^∞ j0(r) dr`: four pointwise
bounds, on the difference `j - j0` near the origin, on the variation of `S` near the origin, and
on the two integrands away from the origin, give the bound
`C A (1 + z √t) t ^ (-1/2 - d/4 - δ/d)` with a constant `C` depending only on `d` and `δ`. -/
theorem norm_comparison_splitting_le (d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ)
    (hδ' : δ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      (t A z : ℝ), 4 ≤ t → 0 ≤ A → 0 ≤ z →
      ∀ (S : ℝ → F →L[ℂ] E) (j j0 : ℝ → F),
      IntegrableOn (fun r => S (t / 2 - r) (j r)) (Ioc 0 (t / 2)) →
      IntegrableOn (fun r => S (t / 2 - r) (j0 r)) (Ioc 0 (t / 4)) →
      IntegrableOn j0 (Ioi 0) →
      (∀ r ∈ Ioc 0 (t / 4), ‖S (t / 2 - r) (j r - j0 r)‖ ≤
        A * z * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) * (1 + r) ^ (-(1 / 2 : ℝ) - δ)) →
      (∀ r ∈ Ioc 0 (t / 4), ‖S (t / 2 - r) (j0 r) - S (t / 2) (j0 r)‖ ≤
        A * r * t ^ (-(3 / 2 : ℝ) - (d : ℝ) / 4) * (1 + r) ^ (-1 - δ)) →
      (∀ r ∈ Ioo (t / 4) (t / 2), ‖S (t / 2 - r) (j r)‖ ≤
        A * (t / 2 - r) ^ (-(3 / 4 : ℝ)) * r ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ))) →
      (∀ r ∈ Ioi (t / 4), ‖S (t / 2) (j0 r)‖ ≤
        A * t ^ (-(3 / 4 : ℝ)) * r ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ))) →
      ‖(∫ r in Ioc 0 (t / 2), S (t / 2 - r) (j r)) - S (t / 2) (∫ r in Ioi 0, j0 r)‖ ≤
        C * A * (1 + z * Real.sqrt t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hδd0 : 0 ≤ δ / (d : ℝ) := div_nonneg hδ.le hdpos.le
  have hδd : δ / (d : ℝ) ≤ δ := div_le_self hδ.le (by linarith)
  have hmpos : 0 < (d : ℝ) / 4 + δ / (d : ℝ) - 1 / 4 := by linarith
  -- The four constants, one for each piece of the splitting.
  obtain ⟨K1, hK1, hK1e⟩ : ∃ K : ℝ, 0 < K ∧ K = 1 / (1 / 2 - δ) :=
    ⟨1 / (1 / 2 - δ), div_pos one_pos (by linarith), rfl⟩
  obtain ⟨K2, hK2, hK2e⟩ : ∃ K : ℝ, 0 < K ∧ K = 1 / (1 - δ) :=
    ⟨1 / (1 - δ), div_pos one_pos (by linarith), rfl⟩
  obtain ⟨K3, hK3, hK3e⟩ : ∃ K : ℝ, 0 < K ∧
      K = 4 * (4 : ℝ) ^ (1 / 2 + (d : ℝ) / 4 + δ / (d : ℝ)) :=
    ⟨4 * (4 : ℝ) ^ (1 / 2 + (d : ℝ) / 4 + δ / (d : ℝ)), by positivity, rfl⟩
  obtain ⟨K4, hK4, hK4e⟩ : ∃ K : ℝ, 0 < K ∧
      K = (4 : ℝ) ^ ((d : ℝ) / 4 + δ / (d : ℝ) - 1 / 4) / ((d : ℝ) / 4 + δ / (d : ℝ) - 1 / 4) :=
    ⟨(4 : ℝ) ^ ((d : ℝ) / 4 + δ / (d : ℝ) - 1 / 4) / ((d : ℝ) / 4 + δ / (d : ℝ) - 1 / 4),
      div_pos (by positivity) hmpos, rfl⟩
  refine ⟨K1 + K2 + K3 + K4, by linarith, ?_⟩
  intro E F _ _ _ _ _ _ t A z ht hA hz S j j0 hf hh hj0 h1 h2 h3 h4
  have htpos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have ha4 : 0 < t / 4 := by linarith
  have hT : t / 4 ≤ t / 2 := by linarith
  have hp : 0 ≤ t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := Real.rpow_nonneg htpos.le _
  -- Integrability of the pieces.
  have hfa : IntegrableOn (fun r => S (t / 2 - r) (j r)) (Ioc 0 (t / 4)) :=
    hf.mono_set (Ioc_subset_Ioc_right hT)
  have hfb : IntegrableOn (fun r => S (t / 2 - r) (j r)) (Ioc (t / 4) (t / 2)) :=
    hf.mono_set (Ioc_subset_Ioc_left ha4.le)
  have hg : IntegrableOn (fun r => S (t / 2) (j0 r)) (Ioi 0) := (S (t / 2)).integrable_comp hj0
  have hga : IntegrableOn (fun r => S (t / 2) (j0 r)) (Ioc 0 (t / 4)) :=
    hg.mono_set Ioc_subset_Ioi_self
  have hgb : IntegrableOn (fun r => S (t / 2) (j0 r)) (Ioi (t / 4)) :=
    hg.mono_set (Ioi_subset_Ioi ha4.le)
  -- Splitting both integrals at `t/4`.
  have hsplit1 : ∫ r in Ioc 0 (t / 2), S (t / 2 - r) (j r) =
      (∫ r in Ioc 0 (t / 4), S (t / 2 - r) (j r)) +
        ∫ r in Ioc (t / 4) (t / 2), S (t / 2 - r) (j r) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hfa hfb,
      Ioc_union_Ioc_eq_Ioc ha4.le hT]
  have hsplit2 : S (t / 2) (∫ r in Ioi 0, j0 r) =
      (∫ r in Ioc 0 (t / 4), S (t / 2) (j0 r)) + ∫ r in Ioi (t / 4), S (t / 2) (j0 r) := by
    rw [← (S (t / 2)).integral_comp_comm hj0,
      ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hga hgb,
      Ioc_union_Ioi_eq_Ioi ha4.le]
  -- On `(0, t/4]` the difference is split into the contribution of `j - j0` and the
  -- contribution of the variation of `S`.
  have hdiff : (∫ r in Ioc 0 (t / 4), S (t / 2 - r) (j r)) -
        ∫ r in Ioc 0 (t / 4), S (t / 2) (j0 r) =
      (∫ r in Ioc 0 (t / 4), S (t / 2 - r) (j r - j0 r)) +
        ∫ r in Ioc 0 (t / 4), (S (t / 2 - r) (j0 r) - S (t / 2) (j0 r)) := by
    simp_rw [map_sub]
    rw [integral_sub hfa hh, integral_sub hh hga]
    abel
  -- First piece: the difference `j - j0`.
  have hX : ‖∫ r in Ioc 0 (t / 4), S (t / 2 - r) (j r - j0 r)‖ ≤
      K1 * A * z * Real.sqrt t * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
    obtain ⟨hint, hle⟩ := integral_Ioc_one_add_rpow_le (c := -(1 / 2 : ℝ) - δ) (a := t / 4)
      (by linarith) ha4.le
    rw [show -(1 / 2 : ℝ) - δ + 1 = 1 / 2 - δ by ring] at hle
    have hc : 0 ≤ A * z * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) :=
      mul_nonneg (mul_nonneg hA hz) (Real.rpow_nonneg htpos.le _)
    have hβ : 0 < 1 / 2 - δ := by linarith
    have hbase : (1 + t / 4) ^ (1 / 2 - δ) ≤ t ^ (1 / 2 - δ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hβ.le
    have hpow : t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) * t ^ (1 / 2 - δ) ≤
        Real.sqrt t * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add htpos, ← Real.rpow_add htpos]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    calc ‖∫ r in Ioc 0 (t / 4), S (t / 2 - r) (j r - j0 r)‖
        ≤ ∫ r in Ioc 0 (t / 4),
            A * z * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) * (1 + r) ^ (-(1 / 2 : ℝ) - δ) :=
          norm_integral_le_of_norm_le (hint.const_mul _)
            (ae_restrict_of_forall_mem measurableSet_Ioc h1)
      _ = A * z * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) *
            ∫ r in Ioc 0 (t / 4), (1 + r) ^ (-(1 / 2 : ℝ) - δ) := integral_const_mul _ _
      _ ≤ A * z * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) * ((1 + t / 4) ^ (1 / 2 - δ) / (1 / 2 - δ)) :=
          mul_le_mul_of_nonneg_left hle hc
      _ ≤ A * z * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) * (t ^ (1 / 2 - δ) / (1 / 2 - δ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbase hβ.le) hc
      _ = A * z / (1 / 2 - δ) * (t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) * t ^ (1 / 2 - δ)) := by ring
      _ ≤ A * z / (1 / 2 - δ) *
            (Real.sqrt t * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow (div_nonneg (mul_nonneg hA hz) hβ.le)
      _ = K1 * A * z * Real.sqrt t * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
          rw [hK1e]; ring
  -- Second piece: the variation of `S` near the origin.
  have hY : ‖∫ r in Ioc 0 (t / 4), (S (t / 2 - r) (j0 r) - S (t / 2) (j0 r))‖ ≤
      K2 * A * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
    obtain ⟨hint, hle⟩ := integral_Ioc_one_add_rpow_le (c := -δ) (a := t / 4)
      (by linarith) ha4.le
    rw [show -δ + 1 = 1 - δ by ring] at hle
    have hc : 0 ≤ A * t ^ (-(3 / 2 : ℝ) - (d : ℝ) / 4) :=
      mul_nonneg hA (Real.rpow_nonneg htpos.le _)
    have hβ : 0 < 1 - δ := by linarith
    have hbase : (1 + t / 4) ^ (1 - δ) ≤ t ^ (1 - δ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hβ.le
    have hpow : t ^ (-(3 / 2 : ℝ) - (d : ℝ) / 4) * t ^ (1 - δ) ≤
        t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
      rw [← Real.rpow_add htpos]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    -- Since `r / (1 + r) ≤ 1`, the factor `r (1 + r) ^ (-1 - δ)` is at most `(1 + r) ^ (-δ)`.
    have hpt : ∀ r ∈ Ioc 0 (t / 4), ‖S (t / 2 - r) (j0 r) - S (t / 2) (j0 r)‖ ≤
        A * t ^ (-(3 / 2 : ℝ) - (d : ℝ) / 4) * (1 + r) ^ (-δ) := by
      intro r hr
      refine (h2 r hr).trans ?_
      have h1r : 0 < 1 + r := by linarith [hr.1]
      have hsp : (1 + r) ^ (-1 - δ) = (1 + r) ^ (-δ) * (1 + r)⁻¹ := by
        rw [show (-1 - δ) = -δ + (-1) by ring, Real.rpow_add h1r, Real.rpow_neg_one]
      have hrr : r * (1 + r)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one h1r]; linarith
      have hq : 0 ≤ (1 + r) ^ (-δ) := (Real.rpow_pos_of_pos h1r _).le
      calc A * r * t ^ (-(3 / 2 : ℝ) - (d : ℝ) / 4) * (1 + r) ^ (-1 - δ)
          = A * t ^ (-(3 / 2 : ℝ) - (d : ℝ) / 4) * (1 + r) ^ (-δ) * (r * (1 + r)⁻¹) := by
            rw [hsp]; ring
        _ ≤ A * t ^ (-(3 / 2 : ℝ) - (d : ℝ) / 4) * (1 + r) ^ (-δ) * 1 :=
            mul_le_mul_of_nonneg_left hrr (mul_nonneg hc hq)
        _ = A * t ^ (-(3 / 2 : ℝ) - (d : ℝ) / 4) * (1 + r) ^ (-δ) := mul_one _
    calc ‖∫ r in Ioc 0 (t / 4), (S (t / 2 - r) (j0 r) - S (t / 2) (j0 r))‖
        ≤ ∫ r in Ioc 0 (t / 4), A * t ^ (-(3 / 2 : ℝ) - (d : ℝ) / 4) * (1 + r) ^ (-δ) :=
          norm_integral_le_of_norm_le (hint.const_mul _)
            (ae_restrict_of_forall_mem measurableSet_Ioc hpt)
      _ = A * t ^ (-(3 / 2 : ℝ) - (d : ℝ) / 4) * ∫ r in Ioc 0 (t / 4), (1 + r) ^ (-δ) :=
          integral_const_mul _ _
      _ ≤ A * t ^ (-(3 / 2 : ℝ) - (d : ℝ) / 4) * ((1 + t / 4) ^ (1 - δ) / (1 - δ)) :=
          mul_le_mul_of_nonneg_left hle hc
      _ ≤ A * t ^ (-(3 / 2 : ℝ) - (d : ℝ) / 4) * (t ^ (1 - δ) / (1 - δ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbase hβ.le) hc
      _ = A / (1 - δ) * (t ^ (-(3 / 2 : ℝ) - (d : ℝ) / 4) * t ^ (1 - δ)) := by ring
      _ ≤ A / (1 - δ) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (div_nonneg hA hβ.le)
      _ = K2 * A * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by rw [hK2e]; ring
  -- Third piece: the integral over `(t/4, t/2]`, with an integrable singularity at `t/2`.
  have hZ : ‖∫ r in Ioc (t / 4) (t / 2), S (t / 2 - r) (j r)‖ ≤
      K3 * A * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
    obtain ⟨hint, heq⟩ := integral_Ioo_half_sub_rpow htpos
    have hq : -(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ) ≤ 0 := by linarith
    -- Since `r ≥ t/4` and the exponent is negative, `r ^ q ≤ (t/4) ^ q`.
    have hpt : ∀ r ∈ Ioo (t / 4) (t / 2), ‖S (t / 2 - r) (j r)‖ ≤
        A * (t / 4) ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) *
          (t / 2 - r) ^ (-(3 / 4 : ℝ)) := by
      intro r hr
      refine (h3 r hr).trans ?_
      have hs : 0 ≤ (t / 2 - r) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by linarith [hr.2]) _
      have hrq := Real.rpow_le_rpow_of_nonpos ha4 hr.1.le hq
      calc A * (t / 2 - r) ^ (-(3 / 4 : ℝ)) * r ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ))
          ≤ A * (t / 2 - r) ^ (-(3 / 4 : ℝ)) *
              (t / 4) ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hrq (mul_nonneg hA hs)
        _ = A * (t / 4) ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) *
              (t / 2 - r) ^ (-(3 / 4 : ℝ)) := by ring
    have h4t : (t / 4) ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) * (t / 4) ^ (1 / 4 : ℝ) =
        (4 : ℝ) ^ (1 / 2 + (d : ℝ) / 4 + δ / (d : ℝ)) *
          t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
      rw [← Real.rpow_add ha4, Real.div_rpow htpos.le (by norm_num : (0 : ℝ) ≤ 4),
        show -(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ) + 1 / 4 =
          -(1 / 2 + (d : ℝ) / 4 + δ / (d : ℝ)) by ring,
        show -(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ) =
          -(1 / 2 + (d : ℝ) / 4 + δ / (d : ℝ)) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul]
      exact mul_comm _ _
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    calc ‖∫ r in Ioo (t / 4) (t / 2), S (t / 2 - r) (j r)‖
        ≤ ∫ r in Ioo (t / 4) (t / 2), A * (t / 4) ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) *
            (t / 2 - r) ^ (-(3 / 4 : ℝ)) :=
          norm_integral_le_of_norm_le (hint.const_mul _)
            (ae_restrict_of_forall_mem measurableSet_Ioo hpt)
      _ = A * (t / 4) ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) *
            (4 * (t / 4) ^ (1 / 4 : ℝ)) := by rw [integral_const_mul, heq]
      _ = 4 * A * ((t / 4) ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) *
            (t / 4) ^ (1 / 4 : ℝ)) := by ring
      _ = K3 * A * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
          rw [h4t, hK3e]; ring
  -- Fourth piece: the tail of the frozen integral over `(t/4, ∞)`.
  have hW : ‖∫ r in Ioi (t / 4), S (t / 2) (j0 r)‖ ≤
      K4 * A * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
    have hqlt : -(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ) < -1 := by linarith
    have hint := integrableOn_Ioi_rpow_of_lt hqlt ha4
    set m : ℝ := (d : ℝ) / 4 + δ / (d : ℝ) - 1 / 4 with hm_def
    have hq1 : -(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ) + 1 = -m := by rw [hm_def]; ring
    have hpow : t ^ (-(3 / 4 : ℝ)) * t ^ (-m) =
        t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
      rw [← Real.rpow_add htpos, hm_def]
      congr 1
      ring
    calc ‖∫ r in Ioi (t / 4), S (t / 2) (j0 r)‖
        ≤ ∫ r in Ioi (t / 4),
            A * t ^ (-(3 / 4 : ℝ)) * r ^ (-(3 / 4 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) :=
          norm_integral_le_of_norm_le (hint.const_mul _)
            (ae_restrict_of_forall_mem measurableSet_Ioi h4)
      _ = A * t ^ (-(3 / 4 : ℝ)) * (-(t / 4) ^ (-m) / (-m)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt hqlt ha4, hq1]
      _ = K4 * A * (t ^ (-(3 / 4 : ℝ)) * t ^ (-m)) := by
          rw [Real.div_rpow htpos.le (by norm_num : (0 : ℝ) ≤ 4),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), hK4e, div_inv_eq_mul, neg_div_neg_eq]
          ring
      _ = K4 * A * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by rw [hpow]
  -- Assembling the four pieces.
  have htri : ∀ x y w v : E, ‖x + y + w - v‖ ≤ ‖x‖ + ‖y‖ + ‖w‖ + ‖v‖ := by
    intro x y w v
    have n1 := norm_sub_le (x + y + w) v
    have n2 := norm_add_le (x + y) w
    have n3 := norm_add_le x y
    linarith
  have hrearr : ∀ a b c e : E, (a + c) - (b + e) = (a - b) + c - e := fun a b c e => by abel
  rw [hsplit1, hsplit2, hrearr, hdiff]
  refine (htri _ _ _ _).trans ?_
  set P := t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) with hP
  have hzs : 0 ≤ z * Real.sqrt t := mul_nonneg hz (Real.sqrt_nonneg t)
  have hAp : 0 ≤ A * P := mul_nonneg hA hp
  have hK : 0 ≤ K2 + K3 + K4 := by linarith
  have key : (K1 + K2 + K3 + K4) * A * (1 + z * Real.sqrt t) * P -
      (K1 * A * z * Real.sqrt t * P + K2 * A * P + K3 * A * P + K4 * A * P) =
      (K2 + K3 + K4) * (A * P) * (z * Real.sqrt t) + K1 * (A * P) := by ring
  have k1 := mul_nonneg (mul_nonneg hK hAp) hzs
  have k2 := mul_nonneg hK1.le hAp
  linarith

end EinsteinFull
