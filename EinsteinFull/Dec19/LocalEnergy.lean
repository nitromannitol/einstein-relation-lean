import EinsteinFull.Dec19.Statements
import EinsteinFull.Closures.RootClosuresS3

/-!
# The local energy of the evolved field

The version of the paper in the folder `paper` has this bound with an additional power of
`1 + ‖ζ‖√t`. The exponential factor absorbs that power.
-/

open MeasureTheory
open scoped NNReal ENNReal Topology

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull.Blueprint

/-- A power of `1 + x` is bounded by a Gaussian in `x`. -/
theorem one_add_rpow_le_exp_sq {x C : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C) :
    (1 + x) ^ C ≤ Real.exp (C / 2) * Real.exp (C / 2 * x ^ 2) := by
  calc (1 + x) ^ C ≤ (Real.exp x) ^ C :=
        Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp x]) hC
    _ = Real.exp (x * C) := (Real.exp_mul x C).symm
    _ ≤ Real.exp (C / 2 + C / 2 * x ^ 2) := by
        apply Real.exp_le_exp.2
        nlinarith [mul_nonneg hC (sq_nonneg (x - 1))]
    _ = _ := Real.exp_add _ _

/-- The `L^p` norm of the local energy of the evolved field, for every complex force. -/
theorem localEnergy_proved : LocalEnergyStatement := by
  intro d hd D p hp
  obtain ⟨C, Cp, hC, hCp, h⟩ := cls3_cl_node_e_u3A_local_u2D_time d hd D p hp
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  set K : ℝ := C * Real.exp (C / 2) + C / 2 + Cp with hK
  have hK1 : C * Real.exp (C / 2) ≤ K := by
    rw [hK]
    linarith
  have hK2 : C / 2 + Cp ≤ K := by
    rw [hK]
    linarith [mul_pos hC0 (Real.exp_pos (C / 2))]
  have hK0 : 0 < K := lt_of_lt_of_le (mul_pos hC0 (Real.exp_pos _)) hK1
  refine ⟨K, hK0, ?_⟩
  intro Q hQ β a μ hobs P Pdag hPair ν ζ t ht
  have hP : IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ (P ζ) := hPair.forward ζ
  obtain ⟨G, V, hderiv, hbound⟩ := h Q hQ β a μ hobs.drift hobs.coefficient hobs.clock ζ
    (P ζ) (Pdag ζ) hP (hPair.transpose ζ) ν
  refine ⟨G t, V t, (hderiv t ht).1, (hderiv t ht).2.2, ?_⟩
  intro ρ x hρ
  obtain ⟨hmem8, henergy⟩ := hbound t ht
  obtain ⟨hmem, hle⟩ := henergy ρ x hρ
  have hfactor : C * (1 + ‖ζ‖ * Real.sqrt (t : ℝ)) ^ C * (t : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (Cp * ‖ζ‖ ^ 2 * (t : ℝ)) ≤
      K * (t : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (K * ‖ζ‖ ^ 2 * (t : ℝ)) := by
    have hx : 0 ≤ ‖ζ‖ * Real.sqrt (t : ℝ) := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    have hpow := one_add_rpow_le_exp_sq hx hC0.le
    rw [mul_pow, Real.sq_sqrt t.coe_nonneg] at hpow
    have htpow : 0 ≤ (t : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg t.coe_nonneg _
    have hexp : Real.exp (C / 2 * (‖ζ‖ ^ 2 * (t : ℝ))) * Real.exp (Cp * ‖ζ‖ ^ 2 * (t : ℝ)) ≤
        Real.exp (K * ‖ζ‖ ^ 2 * (t : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_right hK2 (mul_nonneg (sq_nonneg ‖ζ‖) t.coe_nonneg)
      linarith
    calc C * (1 + ‖ζ‖ * Real.sqrt (t : ℝ)) ^ C * (t : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (Cp * ‖ζ‖ ^ 2 * (t : ℝ))
        ≤ C * (Real.exp (C / 2) * Real.exp (C / 2 * (‖ζ‖ ^ 2 * (t : ℝ)))) *
            (t : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (Cp * ‖ζ‖ ^ 2 * (t : ℝ)) := by
          gcongr
      _ = (C * Real.exp (C / 2)) * (t : ℝ) ^ (-(1 / 2 : ℝ)) *
            (Real.exp (C / 2 * (‖ζ‖ ^ 2 * (t : ℝ))) *
              Real.exp (Cp * ‖ζ‖ ^ 2 * (t : ℝ))) := by ring
      _ ≤ K * (t : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (K * ‖ζ‖ ^ 2 * (t : ℝ)) := by
          gcongr
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
  conv_rhs => rw [← ENNReal.ofReal_toReal hmem8.eLpNorm_ne_top]
  rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hK0.le (Real.rpow_nonneg t.coe_nonneg _))
    (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal
    (hle.trans (mul_le_mul_of_nonneg_right hfactor ENNReal.toReal_nonneg))

end EinsteinFull.Dec19
