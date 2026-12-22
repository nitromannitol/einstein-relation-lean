import EinsteinFull.Calculus.C2EndpointTransposeLocalObservation

/-!
# Local maximum principle for complex solutions in a unit cylinder

A complex weak solution of the normalized forward equation, or of its
transpose, in the unit ball over the time interval `(-1, 0]` is bounded on a
smaller ball, at every later time, by a constant times its space-time `L²`
norm. The proof adds two variables to remove the complex force and uses the
real local maximum principle.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace EinsteinFull

open EinsteinRelation EinsteinFull.Blueprint

variable {d : ℕ}

/-- The change of time variable between the physical normalization and the
normalization of the lifted energy estimate. -/
private theorem map_time_rescaled_cylinder (Λ : ℝ) (hΛ : 0 < Λ) (U : Set (Vec d)) :
    Measure.map (fun p : ℝ × Vec d => (p.2, p.1 * (4 * Λ)⁻¹))
        (volume.restrict (Icc (0 - 4 * Λ * 1 ^ 2) 0 ×ˢ U)) =
      ENNReal.ofReal (4 * Λ) •
        (volume.restrict (U ×ˢ Ioc (-1 : ℝ) 0) : Measure (Vec d × ℝ)) := by
  have h4 : (0 : ℝ) < 4 * Λ := by positivity
  have hf : Measurable (fun s : ℝ => s * (4 * Λ)⁻¹) := measurable_id.mul_const _
  have htime : Measure.map (fun s : ℝ => s * (4 * Λ)⁻¹)
      (volume.restrict (Icc (0 - 4 * Λ * 1 ^ 2) 0)) =
      ENNReal.ofReal (4 * Λ) • volume.restrict (Ioc (-1 : ℝ) 0) := by
    have hpre : (fun s : ℝ => s * (4 * Λ)⁻¹) ⁻¹' Icc (-1 : ℝ) 0 =
        Icc (0 - 4 * Λ * 1 ^ 2) 0 := by
      ext s
      simp only [mem_preimage, mem_Icc, ← div_eq_mul_inv, le_div_iff₀ h4, div_le_iff₀ h4,
        zero_mul, one_pow, mul_one, zero_sub, neg_mul, one_mul]
    rw [← hpre, ← Measure.restrict_map hf measurableSet_Icc,
      Real.map_volume_mul_right (inv_ne_zero h4.ne'), inv_inv, abs_of_pos h4,
      Measure.restrict_smul, restrict_Ioc_eq_restrict_Icc]
  have hsplit : (volume.restrict (Icc (0 - 4 * Λ * 1 ^ 2) 0 ×ˢ U) : Measure (ℝ × Vec d)) =
      (volume.restrict (Icc (0 - 4 * Λ * 1 ^ 2) 0)).prod (volume.restrict U) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hsplit' : (volume.restrict (U ×ˢ Ioc (-1 : ℝ) 0) : Measure (Vec d × ℝ)) =
      (volume.restrict U).prod (volume.restrict (Ioc (-1 : ℝ) 0)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hcomp : (fun p : ℝ × Vec d => (p.2, p.1 * (4 * Λ)⁻¹)) =
      Prod.map id (fun s : ℝ => s * (4 * Λ)⁻¹) ∘ Prod.swap := rfl
  rw [hsplit, hsplit', hcomp, ← Measure.map_map (measurable_id.prodMap hf) measurable_swap,
    Measure.prod_swap, ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id, htime,
    Measure.prod_smul_right]

/-- From the local maximum estimate for the lifted real function to a bound for
the complex function on every later time slice. -/
private theorem slice_bound_of_lift_essSup (d : ℕ) (Λ C : ℝ) (hΛ : 1 ≤ Λ) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧
    ∀ u : Vec d × ℝ → ℂ, Measurable u →
    MemLp u 2 (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) →
    (∀ t ∈ Ioc (-1 : ℝ) 0,
      MemLp (fun x => u (x, t)) 2 (volume.restrict (PDE.euclideanBall (0 : Vec d) 1))) →
    (∀ t ∈ Ioc (-1 : ℝ) 0,
      Tendsto (fun s => ∫ x in PDE.euclideanBall (0 : Vec d) 1, ‖u (x, s) - u (x, t)‖ ^ 2)
        (𝓝[Ioc (-1 : ℝ) 0] t) (𝓝 0)) →
    ∀ w : Vec (d + 2) × ℝ → ℝ,
    (∀ z, w z = (Complex.exp
      ⟨z.1 (Fin.natAdd d (0 : Fin 2)), z.1 (Fin.natAdd d (1 : Fin 2))⟩ *
        u ((PDE.vecAppendEquiv d 2 z.1).1, z.2)).re) →
    essSup (fun z => ENNReal.ofReal |w z|)
        (volume.restrict (EinsteinFull.SignedLocalMax.moserCylZ (d + 2) (3 / 8) (-11 / 16))) ≤
      ENNReal.ofReal C * (∫⁻ z in EinsteinFull.SignedLocalMax.moserCylZ (d + 2) (1 / 2) (-3 / 4),
        ENNReal.ofReal |w z| ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ →
    ∀ τ ∈ Icc (-(1 / 2) : ℝ) 0,
      ∀ᵐ x ∂volume.restrict (PDE.euclideanBall (0 : Vec d) (3 / 16)),
        ‖u (x, τ)‖ ≤ C' * Real.sqrt
          (∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, ‖u z‖ ^ 2) := by
  obtain ⟨C₁, hC₁, henergy⟩ := short_time_normalized_lift_energy d
  have hΛ0 : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  set K : ℝ := (1 + 4 * Real.pi / (1 * (3 / 8))) * (C * Real.sqrt (C₁ * (4 * Λ))) with hK
  have hKpos : 0 < K := by
    have : 0 < Real.sqrt (C₁ * (4 * Λ)) := Real.sqrt_pos.mpr (by positivity)
    have := Real.pi_pos
    positivity
  refine ⟨K, hKpos, ?_⟩
  intro u hum hu hslice hcont w hw hmax τ hτ
  set U := PDE.euclideanBall (0 : Vec d) 1 with hU
  set E : ℝ := ∫ z in U ×ˢ Ioc (-1 : ℝ) 0, ‖u z‖ ^ 2 with hE
  have hE0 : 0 ≤ E := integral_nonneg fun _ => by positivity
  -- the energy of the lift
  set Φ : ℝ × Vec d → Vec d × ℝ := fun p => (p.2, p.1 * (4 * Λ)⁻¹) with hΦ
  have hΦm : Measurable Φ := measurable_snd.prodMk (measurable_fst.mul_const _)
  have hmap := map_time_rescaled_cylinder Λ hΛ0 U
  have hX : MemLp (fun p => u (Φ p)) 2
      (volume.restrict (Icc (0 - 4 * Λ * 1 ^ 2) 0 ×ˢ U)) := by
    have h : MemLp u 2 (Measure.map Φ
        (volume.restrict (Icc (0 - 4 * Λ * 1 ^ 2) 0 ×ˢ U))) := by
      rw [hΦ, hmap]
      exact hu.smul_measure ENNReal.ofReal_ne_top
    exact h.comp_of_map hΦm.aemeasurable
  have hlint : (∫⁻ z in Icc (0 - 4 * Λ * 1 ^ 2) 0 ×ˢ U,
      ENNReal.ofReal ‖u (Φ z)‖ ^ (2 : ℝ)) = ENNReal.ofReal (4 * Λ * E) := by
    have hg : Measurable (fun y : Vec d × ℝ => ENNReal.ofReal ‖u y‖ ^ (2 : ℝ)) :=
      hum.norm.ennreal_ofReal.pow_const _
    rw [← lintegral_map hg hΦm, hΦ, hmap, lintegral_smul_measure, smul_eq_mul,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * Λ), hE,
      ofReal_integral_eq_lintegral_ofReal (hu.integrable_norm_pow two_ne_zero)
        (Eventually.of_forall fun _ => by positivity)]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  have hen := henergy Λ 1 0 hΛ one_pos le_rfl 1 (by simp) (fun p => u (Φ p)) hX
  simp only [one_pow, div_one, mul_one] at hen
  simp only [one_pow, mul_one] at hlint
  have hv : (∫⁻ z in EinsteinFull.SignedLocalMax.moserCylZ (d + 2) (1 / 2) (-3 / 4),
      ENNReal.ofReal |w z| ^ (2 : ℝ)) ≤ ENNReal.ofReal (C₁ * (4 * Λ) * E) := by
    have h4 : (4 : ℝ) * Λ ≠ 0 := by positivity
    have heq : ∀ z : Vec (d + 2) × ℝ, w z = (Complex.exp
        ⟨1 * z.1 (Fin.natAdd d (0 : Fin 2)), 1 * z.1 (Fin.natAdd d (1 : Fin 2))⟩ * 1 *
          u (Φ (0 + 4 * Λ * z.2, (1 : ℝ) • (PDE.vecAppendEquiv d 2 z.1).1))).re := by
      intro z
      have h2 : (0 + 4 * Λ * z.2) * (4 * Λ)⁻¹ = z.2 := by
        rw [zero_add, mul_comm (4 * Λ), mul_assoc, mul_inv_cancel₀ h4, mul_one]
      rw [hw z]
      simp only [hΦ, one_mul, mul_one, one_smul, h2]
    calc
      _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (4 * Λ * E) := by
        refine le_trans (le_of_eq (lintegral_congr fun z => ?_))
          (le_trans hen (le_of_eq ?_))
        · rw [heq z]
          simp only [mul_one]
        · rw [zero_sub] at hlint ⊢
          rw [hlint]
      _ = ENNReal.ofReal (C₁ * (4 * Λ) * E) := by
        rw [← ENNReal.ofReal_mul hC₁.le]
        congr 1
        ring
  set L : ℝ := C * Real.sqrt (C₁ * (4 * Λ) * E) with hL
  have hL0 : 0 ≤ L := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hsup : essSup (fun z => ENNReal.ofReal |w z|)
      (volume.restrict (EinsteinFull.SignedLocalMax.moserCylZ (d + 2) (3 / 8) (-11 / 16))) ≤
      ENNReal.ofReal L := by
    refine hmax.trans ?_
    have hroot : (ENNReal.ofReal (C₁ * (4 * Λ) * E)) ^ (2 : ℝ)⁻¹ =
        ENNReal.ofReal (Real.sqrt (C₁ * (4 * Λ) * E)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        Real.sqrt_eq_rpow, one_div]
    rw [hL, ENNReal.ofReal_mul hC.le, ← hroot]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow hv (by positivity)) _
  have hphase : essSup (fun z : Vec (d + 2) × ℝ =>
      ENNReal.ofReal |(Complex.exp ⟨1 * z.1 (Fin.natAdd d (0 : Fin 2)),
        1 * z.1 (Fin.natAdd d (1 : Fin 2))⟩ *
        u ((PDE.vecAppendEquiv d 2 z.1).1, z.2)).re|)
      (volume.restrict (PDE.euclideanBall (0 : Vec (d + 2)) (3 / 8) ×ˢ
        Ioo (-11 / 16 : ℝ) 0)) ≤ ENNReal.ofReal L := by
    simp only [one_mul]
    simp only [hw] at hsup
    exact hsup
  have hae := short_time_transpose_complex_bound_of_lift_essSup_quantitative hum
    (R := 3 / 8) (q := 1) (L := L) (by norm_num) hL0 one_pos
    (by have := Real.pi_gt_three; linarith) hphase
  have hbound : (1 + 4 * Real.pi / (1 * (3 / 8))) * L = K * Real.sqrt E := by
    rw [hL, hK, Real.sqrt_mul (by positivity : 0 ≤ C₁ * (4 * Λ))]
    ring
  rw [hbound, show (3 / 8 : ℝ) / 2 = 3 / 16 by norm_num] at hae
  set B := PDE.euclideanBall (0 : Vec d) (3 / 16) with hB
  have hBU : B ⊆ U := by
    intro x hx
    change PDE.euclideanSqDist x 0 < (1 : ℝ) ^ 2
    exact lt_trans (show PDE.euclideanSqDist x 0 < (3 / 16 : ℝ) ^ 2 from hx) (by norm_num)
  have hsl : ∀ᵐ t ∂volume.restrict (Ioo (-11 / 16 : ℝ) 0),
      ∀ᵐ x ∂volume.restrict B, ‖u (x, t)‖ ≤ K * Real.sqrt E := by
    have hsplit : (volume.restrict (B ×ˢ Ioo (-11 / 16 : ℝ) 0) : Measure (Vec d × ℝ)) =
        (volume.restrict B).prod (volume.restrict (Ioo (-11 / 16 : ℝ) 0)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hsplit] at hae
    exact (Measure.ae_ae_comm (p := fun x t => ‖u (x, t)‖ ≤ K * Real.sqrt E)
      (measurableSet_le hum.norm measurable_const)).mp (Measure.ae_ae_of_ae_prod hae)
  -- pass from almost every time to the given time
  have hsel : ∀ n : ℕ, ∃ s : ℝ, s ∈ Ioo (τ - 1 / ((n : ℝ) + 9)) τ ∧
      ∀ᵐ x ∂volume.restrict B, ‖u (x, s)‖ ≤ K * Real.sqrt E := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 9) := by positivity
    have hn9 : 1 / ((n : ℝ) + 9) ≤ 1 / 9 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hsub : Ioo (τ - 1 / ((n : ℝ) + 9)) τ ⊆ Ioo (-11 / 16 : ℝ) 0 := by
      intro s hs
      exact ⟨by linarith [hs.1, hτ.1], lt_of_lt_of_le hs.2 hτ.2⟩
    have : NeBot (ae (volume.restrict (Ioo (τ - 1 / ((n : ℝ) + 9)) τ))) := by
      refine ae_restrict_neBot.mpr ?_
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    exact ((ae_restrict_mem measurableSet_Ioo).and
      (ae_restrict_of_ae_restrict_of_subset hsub hsl)).exists
  choose s hs hsb using hsel
  have hτI : τ ∈ Ioc (-1 : ℝ) 0 := ⟨by linarith [hτ.1], hτ.2⟩
  have hsI : ∀ n, s n ∈ Ioc (-1 : ℝ) 0 := by
    intro n
    have hn9 : 1 / ((n : ℝ) + 9) ≤ 1 / 9 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith [(hs n).1, hτ.1], le_trans (hs n).2.le hτ.2⟩
  have hst : Tendsto s atTop (𝓝[Ioc (-1 : ℝ) 0] τ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hsI⟩
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 9)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlow : Tendsto (fun n : ℕ => τ - 1 / ((n : ℝ) + 9)) atTop (𝓝 τ) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => (hs n).1.le) (fun n => (hs n).2.le)
  have hlim := (hcont τ hτI).comp hst
  set g : Vec d → ℝ := fun x => max (‖u (x, τ)‖ - K * Real.sqrt E) 0 with hg
  have hgm : Measurable g :=
    (((hum.comp (measurable_id.prodMk measurable_const)).norm.sub measurable_const).max
      measurable_const)
  have hKE : 0 ≤ K * Real.sqrt E := mul_nonneg hKpos.le (Real.sqrt_nonneg _)
  have hgle : ∀ x, g x ^ 2 ≤ ‖u (x, τ)‖ ^ 2 := by
    intro x
    refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (norm_nonneg _)) 2
    linarith
  have hslB : ∀ t ∈ Ioc (-1 : ℝ) 0, MemLp (fun x => u (x, t)) 2 (volume.restrict B) :=
    fun t ht => (hslice t ht).mono_measure (Measure.restrict_mono hBU le_rfl)
  have hgint : Integrable (fun x => g x ^ 2) (volume.restrict B) := by
    refine Integrable.mono' ((hslB τ hτI).integrable_norm_pow two_ne_zero)
      (hgm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hgle x
  have hgzero : (∫ x in B, g x ^ 2) ≤ 0 := by
    refine ge_of_tendsto' hlim fun n => ?_
    have hdiff : IntegrableOn (fun x => ‖u (x, s n) - u (x, τ)‖ ^ 2) U volume :=
      ((hslice (s n) (hsI n)).sub (hslice τ hτI)).integrable_norm_pow two_ne_zero
    calc
      (∫ x in B, g x ^ 2) ≤ ∫ x in B, ‖u (x, s n) - u (x, τ)‖ ^ 2 := by
        refine integral_mono_ae hgint (hdiff.mono_set hBU) ?_
        filter_upwards [hsb n] with x hx
        refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (norm_nonneg _)) 2
        have := norm_sub_norm_le (u (x, τ)) (u (x, s n))
        rw [norm_sub_rev] at this
        linarith
      _ ≤ ∫ x in U, ‖u (x, s n) - u (x, τ)‖ ^ 2 :=
        setIntegral_mono_set hdiff (Eventually.of_forall fun _ => by positivity)
          (Eventually.of_forall hBU)
  have hg0 : (fun x => g x ^ 2) =ᵐ[volume.restrict B] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (g x)) hgint).mp
      (le_antisymm hgzero (integral_nonneg fun x => sq_nonneg (g x)))
  filter_upwards [hg0] with x hx
  have h0 : g x = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hx
  have := le_max_left (‖u (x, τ)‖ - K * Real.sqrt E) 0
  change ‖u (x, τ)‖ - K * Real.sqrt E ≤ g x at this
  linarith

private theorem ball_two_coordinate_le (y : Vec 2)
    (hy : y ∈ PDE.euclideanBall (0 : Vec 2) 1) : y 0 ≤ 1 := by
  have h := (PDE.euclideanBall_subset_euclideanClosedBall (0 : Vec 2) 1 hy)
  change PDE.euclideanSqDist y 0 ≤ (1 : ℝ) ^ 2 at h
  simp only [PDE.euclideanSqDist, PDE.vecNormSq, PDE.vecDot, Fin.sum_univ_two, Pi.sub_apply,
    Pi.zero_apply, sub_zero] at h
  nlinarith [sq_nonneg (y 1), sq_nonneg (y 0 - 1)]

/-- A continuous coefficient entry times a square integrable function is
integrable on a bounded cylinder. -/
private theorem integrableOn_entry_mul (a : CoefficientField d) (j k : Fin d)
    (f : Vec d × ℝ → ℂ)
    (hf : IntegrableOn f (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) :
    IntegrableOn (fun z => (a z.1 j k : ℂ) * f z)
      (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
  have hc : Continuous (fun x => (a x j k : ℂ)) :=
    Complex.continuous_ofReal.comp (a.continuous.matrix_elem j k)
  obtain ⟨M, hM⟩ := (PDE.isCompact_euclideanClosedBall (0 : Vec d) zero_le_one
    ).exists_bound_of_continuousOn hc.continuousOn
  refine Integrable.bdd_mul (c := M) hf (hc.comp continuous_fst).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (((PDE.isOpen_euclideanBall (0 : Vec d) 1).measurableSet).prod
    measurableSet_Ioc)] with z hz
  exact hM _ (PDE.euclideanBall_subset_euclideanClosedBall _ _ hz.1)

private theorem cylinder_volume_ne_top :
    volume (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) ≠ ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (PDE.volume_euclideanBall_ne_top _ zero_le_one)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

/-- **Local maximum principle for the forward equation** in the unit cylinder. -/
theorem local_max_unit_cylinder (d : ℕ) (Λ B : ℝ) (hΛ : 1 ≤ Λ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
    ∀ a : CoefficientField d, (∀ x ∈ PDE.euclideanBall (0 : Vec d) 1, S5Elliptic (a x) Λ) →
    ∀ (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ B →
    ∀ (u : Vec d × ℝ → ℂ) (D : Fin d → Vec d × ℝ → ℂ), Measurable u →
    MemLp u 2 (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) →
    (∀ j, MemLp (D j) 2
      (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))) →
    (∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 0),
      PDE.HasWeakGradientOn (PDE.euclideanBall (0 : Vec d) 1) (fun x => (u (x, t)).re)
        (fun x j => (D j (x, t)).re) ∧
      PDE.HasWeakGradientOn (PDE.euclideanBall (0 : Vec d) 1) (fun x => (u (x, t)).im)
        (fun x j => (D j (x, t)).im)) →
    (∀ t ∈ Ioc (-1 : ℝ) 0,
      MemLp (fun x => u (x, t)) 2 (volume.restrict (PDE.euclideanBall (0 : Vec d) 1))) →
    (∀ t ∈ Ioc (-1 : ℝ) 0,
      Tendsto (fun s => ∫ x in PDE.euclideanBall (0 : Vec d) 1, ‖u (x, s) - u (x, t)‖ ^ 2)
        (𝓝[Ioc (-1 : ℝ) 0] t) (𝓝 0)) →
    (∀ ψ : PDE.ParTestFunction (PDE.euclideanBall (0 : Vec d) 1) (interior (Ioc (-1 : ℝ) 0)),
      ∀ e : ℂ,
      (∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        -((e * u z).re * PDE.parTimeDeriv ψ.toFun z) +
          (∑ j, (e * ((4 * Λ : ℝ) * ((1 / 2 : ℂ) * ∑ k, (a z.1 j k : ℂ) * D k z))).re *
            PDE.parSpaceGrad ψ.toFun z j) -
          (e * ((4 * Λ : ℝ) * (ζ * ∑ k, (a z.1 k i : ℂ) * D k z))).re * ψ.toFun z) = 0) →
    ∀ τ ∈ Icc (-(1 / 2) : ℝ) 0,
      ∀ᵐ x ∂volume.restrict (PDE.euclideanBall (0 : Vec d) (3 / 16)),
        ‖u (x, τ)‖ ≤ C * Real.sqrt
          (∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, ‖u z‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hmax⟩ := short_time_continuous_lift_local_max (d := d) Λ B hΛ hB
  obtain ⟨C, hC, hslicebound⟩ := slice_bound_of_lift_essSup d Λ C₀ hΛ hC₀
  refine ⟨C, hC, ?_⟩
  intro a ha i ζ hζ u D hum hu hD hgrad hslice hcont hweak
  set U := PDE.euclideanBall (0 : Vec d) 1 with hU
  set V := PDE.euclideanBall (0 : Vec 2) 1 with hV
  have hUo : IsOpen U := PDE.isOpen_euclideanBall _ _
  have hVo : IsOpen V := PDE.isOpen_euclideanBall _ _
  have hVfin : volume V < ⊤ :=
    (PDE.volume_euclideanBall_ne_top (0 : Vec 2) zero_le_one).lt_top
  have : IsFiniteMeasure
      (volume.restrict (U ×ˢ Ioc (-1 : ℝ) 0) : Measure (Vec d × ℝ)) :=
    isFiniteMeasure_restrict.mpr cylinder_volume_ne_top
  obtain ⟨w, hw, hwD, hw0, hw1⟩ := short_time_complex_lift_ParH1 (I := Ioc (-1 : ℝ) 0)
    hUo hVo measurableSet_Ioc hVfin 1 ball_two_coordinate_le u D hu hD hgrad
    (fun t ht K _ hKU => (hslice t ht).mono_measure (Measure.restrict_mono hKU le_rfl))
    (fun t ht K _ hKU => by
      refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)
        ?_ (hcont t ht)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact setIntegral_mono_set
        (((hslice s hs).sub (hslice t ht)).integrable_norm_pow two_ne_zero)
        (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hKU))
  have hDi : ∀ k, IntegrableOn (D k) (U ×ˢ Ioc (-1 : ℝ) 0) :=
    fun k => (hD k).integrable one_le_two
  set M₀ : ℝ := 4 * Λ ^ 3 * (B ^ 2 + 1) with hM₀
  set A : Vec d → PDE.Mat d := fun x => (4 * Λ) • a x with hA
  have hAe : ∀ x j k, (A x j k : ℂ) = (4 * Λ : ℝ) * (a x j k : ℂ) := by
    intro x j k
    simp only [hA, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have hsum : ∀ (j : Fin d) (z : Vec d × ℝ), (∑ k, (A z.1 j k : ℂ) * D k z) =
      (4 * Λ : ℝ) * ∑ k, (a z.1 j k : ℂ) * D k z := by
    intro j z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hAe, mul_assoc]
  have hsum' : ∀ z : Vec d × ℝ, (∑ k, (A z.1 k i : ℂ) * D k z) =
      (4 * Λ : ℝ) * ∑ k, (a z.1 k i : ℂ) * D k z := by
    intro z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hAe, mul_assoc]
  have hflux : ∀ j k, IntegrableOn (fun z => (A z.1 j k : ℂ) * D k z)
      (U ×ˢ Ioc (-1 : ℝ) 0) := by
    intro j k
    simp only [hAe, mul_assoc]
    exact (integrableOn_entry_mul a j k (D k) (hDi k)).const_mul _
  have hflux' : ∀ k, IntegrableOn (fun z => (A z.1 k i : ℂ) * D k z)
      (U ×ˢ Ioc (-1 : ℝ) 0) := by
    intro k
    simp only [hAe, mul_assoc]
    exact (integrableOn_entry_mul a k i (D k) (hDi k)).const_mul _
  have hsol := short_time_complex_lift_isParabolicWeakSolution (I := Ioc (-1 : ℝ) 0)
    hUo.measurableSet hVo.measurableSet measurableSet_Ioc hVfin 1 ball_two_coordinate_le
    A i u D ζ ((4 * Λ) * M₀) (hu.integrable one_le_two)
    (fun j => (integrable_finsetSum _ fun k _ => hflux j k).const_mul _)
    (integrable_finsetSum _ fun k _ => hflux' k)
    (fun ψ e => by
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) (hweak ψ e)
      have h1 : ∀ j, (1 / 2 : ℂ) * ∑ k, (A z.1 j k : ℂ) * D k z =
          (4 * Λ : ℝ) * ((1 / 2 : ℂ) * ∑ k, (a z.1 j k : ℂ) * D k z) := by
        intro j
        rw [hsum j z, mul_left_comm]
      have h2 : ζ * ∑ k, (A z.1 k i : ℂ) * D k z =
          (4 * Λ : ℝ) * (ζ * ∑ k, (a z.1 k i : ℂ) * D k z) := by
        rw [hsum' z, mul_left_comm]
      simp only [h1, h2])
    w hw hwD hw0 hw1
  have hmat : (fun z : Vec (d + 2) × ℝ =>
      shortTimeComplexLiftMatrix (A (PDE.vecAppendEquiv d 2 z.1).1) i ζ ((4 * Λ) * M₀)) =
      (fun z => (4 * Λ) • shortTimeComplexLiftMatrix (a (PDE.vecAppendEquiv d 2 z.1).1)
        i ζ M₀) := by
    funext z
    ext j k
    rw [Matrix.smul_apply, smul_eq_mul]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      simp only [shortTimeComplexLiftMatrix, Fin.addCases_left, Fin.addCases_right, hA,
        Matrix.smul_apply, smul_eq_mul] <;>
      (try split_ifs) <;> ring
  rw [hmat] at hsol
  have hsub : PDE.euclideanBall (0 : Vec (d + 2)) 1 ⊆ PDE.vecAppendEquiv d 2 ⁻¹' (U ×ˢ V) :=
    PDE.euclideanBall_subset_preimage_vecAppendEquiv_prod d 2 one_pos
  have hsol' := PDE.Parabolic.NashLower.isParabolicWeakSolution_restrict hsub
    (subset_refl (Ioc (-1 : ℝ) 0)) hsol
  have hsup := hmax a (fun z hz => ha _ (hsub hz.1).1) i ζ hζ _ hsol'
  rw [PDE.Parabolic.NashLower.restrictParH1_toFun] at hsup
  exact hslicebound u hum hu hslice hcont w.toFun hw hsup

/-- **Local maximum principle for the transposed equation** in the unit
cylinder. -/
theorem transpose_local_max_unit_cylinder (d : ℕ) (Λ B : ℝ) (hΛ : 1 ≤ Λ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
    ∀ a : CoefficientField d, (∀ x ∈ PDE.euclideanBall (0 : Vec d) 1, S5Elliptic (a x) Λ) →
    ∀ (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ B →
    ∀ (u : Vec d × ℝ → ℂ) (D : Fin d → Vec d × ℝ → ℂ), Measurable u →
    MemLp u 2 (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) →
    (∀ j, MemLp (D j) 2
      (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))) →
    (∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 0),
      PDE.HasWeakGradientOn (PDE.euclideanBall (0 : Vec d) 1) (fun x => (u (x, t)).re)
        (fun x j => (D j (x, t)).re) ∧
      PDE.HasWeakGradientOn (PDE.euclideanBall (0 : Vec d) 1) (fun x => (u (x, t)).im)
        (fun x j => (D j (x, t)).im)) →
    (∀ t ∈ Ioc (-1 : ℝ) 0,
      MemLp (fun x => u (x, t)) 2 (volume.restrict (PDE.euclideanBall (0 : Vec d) 1))) →
    (∀ t ∈ Ioc (-1 : ℝ) 0,
      Tendsto (fun s => ∫ x in PDE.euclideanBall (0 : Vec d) 1, ‖u (x, s) - u (x, t)‖ ^ 2)
        (𝓝[Ioc (-1 : ℝ) 0] t) (𝓝 0)) →
    (∀ ψ : PDE.ParTestFunction (PDE.euclideanBall (0 : Vec d) 1) (interior (Ioc (-1 : ℝ) 0)),
      ∀ e : ℂ,
      (∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        -((e * u z).re * PDE.parTimeDeriv ψ.toFun z) +
          ∑ j, (e * ((4 * Λ : ℝ) * ((1 / 2 : ℂ) * ∑ k, (a z.1 k j : ℂ) * D k z -
            ζ * (a z.1 j i : ℂ) * u z))).re * PDE.parSpaceGrad ψ.toFun z j) = 0) →
    ∀ τ ∈ Icc (-(1 / 2) : ℝ) 0,
      ∀ᵐ x ∂volume.restrict (PDE.euclideanBall (0 : Vec d) (3 / 16)),
        ‖u (x, τ)‖ ≤ C * Real.sqrt
          (∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, ‖u z‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hmax⟩ := short_time_continuous_transpose_lift_local_max (d := d) Λ B hΛ hB
  obtain ⟨C, hC, hslicebound⟩ := slice_bound_of_lift_essSup d Λ C₀ hΛ hC₀
  refine ⟨C, hC, ?_⟩
  intro a ha i ζ hζ u D hum hu hD hgrad hslice hcont hweak
  set U := PDE.euclideanBall (0 : Vec d) 1 with hU
  set V := PDE.euclideanBall (0 : Vec 2) 1 with hV
  have hUo : IsOpen U := PDE.isOpen_euclideanBall _ _
  have hVo : IsOpen V := PDE.isOpen_euclideanBall _ _
  have hVfin : volume V < ⊤ :=
    (PDE.volume_euclideanBall_ne_top (0 : Vec 2) zero_le_one).lt_top
  have : IsFiniteMeasure
      (volume.restrict (U ×ˢ Ioc (-1 : ℝ) 0) : Measure (Vec d × ℝ)) :=
    isFiniteMeasure_restrict.mpr cylinder_volume_ne_top
  obtain ⟨w, hw, hwD, hw0, hw1⟩ := short_time_complex_lift_ParH1 (I := Ioc (-1 : ℝ) 0)
    hUo hVo measurableSet_Ioc hVfin 1 ball_two_coordinate_le u D hu hD hgrad
    (fun t ht K _ hKU => (hslice t ht).mono_measure (Measure.restrict_mono hKU le_rfl))
    (fun t ht K _ hKU => by
      refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)
        ?_ (hcont t ht)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact setIntegral_mono_set
        (((hslice s hs).sub (hslice t ht)).integrable_norm_pow two_ne_zero)
        (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hKU))
  have hui : IntegrableOn u (U ×ˢ Ioc (-1 : ℝ) 0) := hu.integrable one_le_two
  have hDi : ∀ k, IntegrableOn (D k) (U ×ˢ Ioc (-1 : ℝ) 0) :=
    fun k => (hD k).integrable one_le_two
  set M₀ : ℝ := 4 * Λ ^ 3 * (B ^ 2 + 1) with hM₀
  set A : Vec d → PDE.Mat d := fun x => (4 * Λ) • a x with hA
  have hAe : ∀ x j k, (A x j k : ℂ) = (4 * Λ : ℝ) * (a x j k : ℂ) := by
    intro x j k
    simp only [hA, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have hP : ∀ (j : Fin d) (z : Vec d × ℝ),
      (1 / 2 : ℂ) * ∑ k, (A z.1 k j : ℂ) * D k z - ζ * (A z.1 j i : ℂ) * u z =
      (4 * Λ : ℝ) * ((1 / 2 : ℂ) * ∑ k, (a z.1 k j : ℂ) * D k z -
        ζ * (a z.1 j i : ℂ) * u z) := by
    intro j z
    have h : (∑ k, (A z.1 k j : ℂ) * D k z) =
        (4 * Λ : ℝ) * ∑ k, (a z.1 k j : ℂ) * D k z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hAe, mul_assoc]
    rw [h, hAe]
    ring
  have hPi : ∀ j, IntegrableOn (fun z => (1 / 2 : ℂ) * ∑ k, (A z.1 k j : ℂ) * D k z -
      ζ * (A z.1 j i : ℂ) * u z) (U ×ˢ Ioc (-1 : ℝ) 0) := by
    intro j
    have hflux : ∀ k, IntegrableOn (fun z => (A z.1 k j : ℂ) * D k z)
        (U ×ˢ Ioc (-1 : ℝ) 0) := by
      intro k
      simp only [hAe, mul_assoc]
      exact (integrableOn_entry_mul a k j (D k) (hDi k)).const_mul _
    have hu' : IntegrableOn (fun z => ζ * (A z.1 j i : ℂ) * u z) (U ×ˢ Ioc (-1 : ℝ) 0) := by
      simp only [hAe, mul_assoc]
      exact ((integrableOn_entry_mul a j i u hui).const_mul _).const_mul _
    exact ((integrable_finsetSum _ fun k _ => hflux k).const_mul _).sub hu'
  have hsol := short_time_transpose_lift_isParabolicWeakSolution (I := Ioc (-1 : ℝ) 0)
    hUo.measurableSet hVo.measurableSet measurableSet_Ioc hVfin 1 ball_two_coordinate_le
    A i u D ζ ((4 * Λ) * M₀) hui hPi
    (fun ψ e => by
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) (hweak ψ e)
      simp only [hP _ z])
    w hw hwD hw0 hw1
  have hmat : (fun z : Vec (d + 2) × ℝ =>
      shortTimeTransposeLiftMatrix (A (PDE.vecAppendEquiv d 2 z.1).1) i ζ ((4 * Λ) * M₀)) =
      (fun z => (4 * Λ) • shortTimeTransposeLiftMatrix (a (PDE.vecAppendEquiv d 2 z.1).1)
        i ζ M₀) := by
    funext z
    ext j k
    rw [Matrix.smul_apply, smul_eq_mul]
    simp only [shortTimeTransposeLiftMatrix, Matrix.transpose_apply]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [shortTimeComplexLiftMatrix, Fin.addCases_left, Fin.addCases_right, hA,
        Matrix.smul_apply, smul_eq_mul] <;>
      (try split_ifs) <;> ring
  rw [hmat] at hsol
  have hsub : PDE.euclideanBall (0 : Vec (d + 2)) 1 ⊆ PDE.vecAppendEquiv d 2 ⁻¹' (U ×ˢ V) :=
    PDE.euclideanBall_subset_preimage_vecAppendEquiv_prod d 2 one_pos
  have hsol' := PDE.Parabolic.NashLower.isParabolicWeakSolution_restrict hsub
    (subset_refl (Ioc (-1 : ℝ) 0)) hsol
  have hsup := hmax a (fun z hz => ha _ (hsub hz.1).1) i ζ hζ _ hsol'
  rw [PDE.Parabolic.NashLower.restrictParH1_toFun] at hsup
  exact hslicebound u hum hu hslice hcont w.toFun hw hsup

end EinsteinFull

