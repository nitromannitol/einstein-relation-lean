import EinsteinFull.Dec19.CovarianceScalingDecay
import EinsteinFull.Dec19.LocalCovarianceZero
import EinsteinFull.Dec19.CovarianceContinuity
import EinsteinFull.Dec19.GaussianTailMoment
import EinsteinFull.Frozen.ForcedLocalEstimates
import EinsteinFull.Calculus.C19FirstUnitGradientProjection

/-!
# Locality of the truncated commutator fields and the moment of their covariance

The gradient of the finite time corrector is close to a local field, with a Gaussian error in the
radius over the square root of the truncation time. Hence the truncated fields are close to local
fields, their covariance has a Gaussian tail at large separation, and its first moment grows at
most polynomially in the truncation time.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace EinsteinFull

open EinsteinRelation EinsteinFull.Dec19

/-- The gradient of the finite time corrector is close to its projection on local fields. -/
theorem exists_local_approx_correctorGradient (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ A c C₀ : ℝ, ∃ N : ℕ, 0 ≤ A ∧ 0 < c ∧ 1 ≤ C₀ ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)), IsReducedDriftObservation Q hQ β →
    ∀ (P : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
      (hP : IsComplexEnvironmentSemigroup Q (firstDir hd) 0 P)
      (τ : ℝ≥0), 1 ≤ (τ : ℝ) → ∀ (i : Fin d) (H : Fin d → Lp ℂ 2 (reducedLaw Q)),
      HasComplexHorizontalGradient (reducedLaw Q) (reducedLaw_stationary Q)
        (finiteTimeCorrector Q P hP.2.2.1 β τ i) H →
    ∀ ρ : ℝ, C₀ * Real.sqrt (τ : ℝ) ≤ ρ → ∀ k : Fin d,
      ‖H k - C9ShortTimeLocality.localProjection Q ρ (H k)‖ ≤
        A * (τ : ℝ) ^ (N + 1) * Real.exp (-(c * ρ ^ 2 / (τ : ℝ))) := by
  obtain ⟨_, Cdet, c₂, N, _, hCdet, hc₂, hF⟩ := Frozen.forced_local_estimates d hd D
  obtain ⟨_, _, _, _, hF⟩ := hF 2 le_rfl
  obtain ⟨C₁, c₁, hC₁, hc₁, hU⟩ := Blueprint.c19_first_unit_integrated_gradient_projection_error
    Blueprint.cls3_cl_node_l_u3A_forced_u2D_local d hd D
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
  have hCdet0 : 0 ≤ Cdet := zero_le_one.trans hCdet
  set c : ℝ := min c₂ (c₁ / (4 * C₁ ^ 2)) with hcdef
  have hc : 0 < c := lt_min hc₂ (div_pos hc₁ (by positivity))
  refine ⟨2 * C₁ + 2 * Cdet * 3 ^ N, c, max Cdet C₁, N, ?_, hc, le_max_of_le_left hCdet, ?_⟩
  · have : 0 ≤ 2 * Cdet * 3 ^ N := mul_nonneg (by linarith) (by positivity)
    linarith
  intro Q hQ β hβ P hP τ hτ i H hH ρ hρ k
  have := reducedLaw_probability Q
  have hτ0 : 0 < (τ : ℝ) := lt_of_lt_of_le one_pos hτ
  have hsqrt : 1 ≤ Real.sqrt (τ : ℝ) := Real.one_le_sqrt.2 hτ
  have hmax0 : 0 ≤ max Cdet C₁ := le_max_of_le_left hCdet0
  have hC₁ρ : C₁ ≤ ρ := by
    refine le_trans (le_trans (le_max_right Cdet C₁) ?_) hρ
    exact le_mul_of_one_le_right hmax0 hsqrt
  have hρ0 : 0 < ρ := lt_of_lt_of_le hC₁0 hC₁ρ
  obtain ⟨_, a, μ, _, _, ha, hμ, _⟩ := exists_reducedObservations D Q hQ
  obtain ⟨Pdag, hPd⟩ := exists_complexTransposeSemigroup Q P
  obtain ⟨G, F, hflux, _⟩ := Blueprint.cls3_cl_node_e_u3A_time_u2D_flux d hd D Q hQ β a μ hβ ha hμ
    0 P Pdag hP hPd
  have hflux' := hflux
  obtain ⟨hGc, _, hgrad, _⟩ := hflux'
  set g : ℝ → Lp ℂ 2 (reducedLaw Q) := fun r => G r.toNNReal (.inl i) k with hgdef
  have hgc : Continuous g := (hGc (.inl i) k).comp continuous_real_toNNReal
  -- the gradient of the corrector is the time integral of the gradients
  obtain ⟨G', hG', hpot⟩ :=
    Blueprint.cls3_cl_node_l_u3A_finite_u2D_xi_u23_potential_u2D_identification d hd D Q hQ β hβ
      P hP
  obtain ⟨_, _, hpotgrad, _⟩ := hpot i
  have hGG : ∀ r : ℝ≥0, G' r i = G r (.inl i) := by
    intro r
    have h1 := (hG' r i).centered
    have h2 := hgrad r (.inl i)
    have he : indexedEndpoint hd Q (.inl i) 0 P Pdag β a μ r = centeredComplexLp Q (P r (β i)) := by
      simp [indexedEndpoint, velocityEndpoint]
    rw [← he] at h1
    exact HasComplexHorizontalGradient.unique h1 h2
  have hHk : H k = ∫ r in Icc (0 : ℝ) (τ : ℝ), g r := by
    rw [congrFun (HasComplexHorizontalGradient.unique hH (hpotgrad τ)) k]
    refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
    exact congrFun (hGG r.toNNReal) k
  have hsplit : (∫ r in Icc (0 : ℝ) (τ : ℝ), g r) =
      (∫ r in Icc (0 : ℝ) 1, g r) + ∫ r in Ioc (1 : ℝ) (τ : ℝ), g r := by
    rw [← Icc_union_Ioc_eq_Icc zero_le_one hτ]
    exact setIntegral_union (disjoint_left.2 fun x hx hx' => not_lt.2 hx.2 hx'.1)
      measurableSet_Ioc hgc.integrableOn_Icc hgc.integrableOn_Ioc
  set Pr := C9ShortTimeLocality.localProjection Q ρ with hPr
  set I₁ := ∫ r in Icc (0 : ℝ) 1, g r with hI₁
  set I₂ := ∫ r in Ioc (1 : ℝ) (τ : ℝ), g r with hI₂
  set E := Real.exp (-(c * ρ ^ 2 / (τ : ℝ))) with hE
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  have hpow1 : 1 ≤ (τ : ℝ) ^ (N + 1) := one_le_pow₀ hτ
  -- the first unit of time
  have h1 : ‖I₁ - Pr I₁‖ ≤ 2 * C₁ * E := by
    set n : ℕ := ⌊ρ / C₁⌋₊ with hn
    have hq : 1 ≤ ρ / C₁ := (one_le_div hC₁0).2 hC₁ρ
    have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hq)
    have hnle : (n : ℝ) ≤ ρ / C₁ := Nat.floor_le (zero_le_one.trans hq)
    have hnge : ρ / C₁ ≤ 2 * (n : ℝ) := by
      have h := Nat.lt_floor_add_one (ρ / C₁)
      rw [← hn] at h
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have hCn : C₁ * (n : ℝ) ≤ ρ := by
      have := (le_div_iff₀ hC₁0).1 hnle
      linarith
    have h := hU Q hQ β a μ hβ ha hμ 0 P Pdag hP hPd G F hflux (by simp) (.inl i) n hn1
    have hk : ‖I₁ - C9ShortTimeLocality.localProjection Q (C₁ * (n : ℝ)) I₁‖ ≤
        C₁ * Real.exp (-c₁ * (n : ℝ) ^ 2) := by
      refine le_trans ?_ h
      refine Real.le_sqrt_of_sq_le ?_
      exact Finset.single_le_sum
        (f := fun j => ‖(∫ s in Icc (0 : ℝ) 1, G s.toNNReal (.inl i) j) -
          C9ShortTimeLocality.localProjection Q (C₁ * (n : ℝ))
            (∫ s in Icc (0 : ℝ) 1, G s.toNNReal (.inl i) j)‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ k)
    have hloc : IsComplexLocalObservation Q ρ
        (C9ShortTimeLocality.localProjection Q (C₁ * (n : ℝ)) I₁) := by
      obtain ⟨f, hf, he⟩ := C9ShortTimeLocality.localProjection_isLocal Q (C₁ * (n : ℝ)) I₁
      exact ⟨f, hf.mono (Probability.localSigma_mono fun x hx => lt_of_lt_of_le hx hCn) le_rfl,
        he⟩
    have hexp : Real.exp (-c₁ * (n : ℝ) ^ 2) ≤ E := by
      refine Real.exp_le_exp.2 ?_
      have hsq : (ρ / C₁) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (zero_le_one.trans hq) hnge 2
      have h3 : c * ρ ^ 2 / (τ : ℝ) ≤ c₁ * (n : ℝ) ^ 2 := by
        calc c * ρ ^ 2 / (τ : ℝ) ≤ c * ρ ^ 2 :=
              div_le_self (mul_nonneg hc.le (sq_nonneg _)) hτ
          _ ≤ c₁ / (4 * C₁ ^ 2) * ρ ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
          _ = c₁ / 4 * (ρ / C₁) ^ 2 := by field_simp
          _ ≤ c₁ / 4 * (2 * (n : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = c₁ * (n : ℝ) ^ 2 := by ring
      linarith
    refine (C9ShortTimeLocality.norm_sub_localProjection_le Q ρ hloc).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_left hexp hC₁0.le))
      zero_le_two
  -- later times
  obtain ⟨Gf, _, hder, _, hlocal, _⟩ := hF Q hQ β a μ hβ ha hμ 0 P Pdag hP hPd (.inl i)
  set B : ℝ := Cdet * (2 + (τ : ℝ)) ^ N * E with hB
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg hCdet0 (by positivity)) hE0
  have h2pt : ∀ r ∈ Ioc (1 : ℝ) (τ : ℝ), ‖g r - Pr (g r)‖ ≤ 2 * B := by
    intro r hr
    have hr0 : 0 ≤ r := zero_le_one.trans hr.1.le
    set t : ℝ≥0 := r.toNNReal with ht
    have htr : (t : ℝ) = r := Real.coe_toNNReal r hr0
    have ht1 : 1 ≤ (t : ℝ) := by rw [htr]; exact hr.1.le
    have htτ : (t : ℝ) ≤ τ := by rw [htr]; exact hr.2
    have ht0 : 0 < (t : ℝ) := lt_of_lt_of_le one_pos ht1
    have hGf : Gf t = G t (.inl i) :=
      HasComplexHorizontalGradient.unique (hder t ht0).1 (hgrad t (.inl i))
    have hρt : Cdet * Real.sqrt (t : ℝ) ≤ ρ :=
      le_trans (mul_le_mul (le_max_left _ _) (Real.sqrt_le_sqrt htτ) (Real.sqrt_nonneg _) hmax0) hρ
    obtain ⟨_, Gloc, _, hGloc, hae, _⟩ := hlocal t ht1 ρ hρt
    have hdiff : ‖Gf t k - Gloc k‖ ≤ B := by
      have h : ∀ᵐ ω ∂reducedLaw Q, ‖(Gf t k - Gloc k : Lp ℂ 2 (reducedLaw Q)) ω‖ ≤ B := by
        filter_upwards [hae, Lp.coeFn_sub (Gf t k) (Gloc k)] with ω h1 h2
        rw [h2, Pi.sub_apply]
        have h3 : ‖(Gf t k) ω - (Gloc k) ω‖ ≤
            Real.sqrt (∑ j : Fin d, ‖(Gf t j) ω - (Gloc j) ω‖ ^ 2) := by
          refine Real.le_sqrt_of_sq_le ?_
          exact Finset.single_le_sum (f := fun j => ‖(Gf t j) ω - (Gloc j) ω‖ ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ k)
        refine h3.trans (le_trans (le_add_of_nonneg_left (norm_nonneg _)) (h1.trans ?_))
        have h4 : (2 + (t : ℝ)) ^ N ≤ (2 + (τ : ℝ)) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith) N
        refine mul_le_mul (mul_le_mul_of_nonneg_left h4 hCdet0) (Real.exp_le_exp.2 ?_)
          (Real.exp_nonneg _) (mul_nonneg hCdet0 (by positivity))
        have h5 : c * ρ ^ 2 / (τ : ℝ) ≤ c₂ * ρ ^ 2 / (t : ℝ) :=
          div_le_div₀ (mul_nonneg hc₂.le (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) ht0 htτ
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_mul, zero_sub]
        linarith
      simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hB0 h
    have hgr : g r = Gf t k := by
      rw [hgdef]
      exact (congrFun hGf k).symm
    rw [hgr]
    exact (C9ShortTimeLocality.norm_sub_localProjection_le Q ρ (hGloc k)).trans
      (mul_le_mul_of_nonneg_left hdiff zero_le_two)
  have h2 : ‖I₂ - Pr I₂‖ ≤ 2 * B * (τ : ℝ) := by
    have hint : IntegrableOn g (Ioc (1 : ℝ) (τ : ℝ)) := hgc.integrableOn_Ioc
    have he : I₂ - Pr I₂ = ∫ r in Ioc (1 : ℝ) (τ : ℝ), (g r - Pr (g r)) := by
      rw [integral_sub hint (Pr.integrable_comp hint), Pr.integral_comp_comm hint]
    rw [he]
    refine (norm_setIntegral_le_of_norm_le_const (by simp) h2pt).trans ?_
    rw [Real.volume_real_Ioc_of_le hτ]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg zero_le_two hB0)
  -- conclusion
  have hfinal : H k - Pr (H k) = (I₁ - Pr I₁) + (I₂ - Pr I₂) := by
    rw [hHk, hsplit, map_add]
    abel
  rw [hfinal]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have h3 : (2 + (τ : ℝ)) ^ N ≤ 3 ^ N * (τ : ℝ) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) N
  have h4 : 2 * B * (τ : ℝ) ≤ 2 * Cdet * 3 ^ N * (τ : ℝ) ^ (N + 1) * E := by
    have h5 : B ≤ Cdet * (3 ^ N * (τ : ℝ) ^ N) * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCdet0) hE0
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 zero_le_two) hτ0.le
    refine h6.trans (le_of_eq ?_)
    ring
  have h7 : 2 * C₁ * E ≤ 2 * C₁ * (τ : ℝ) ^ (N + 1) * E :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hpow1) hE0
  refine (add_le_add h7 h4).trans (le_of_eq ?_)
  ring

/-! ## Local approximation of the truncated fields -/

/-- The mean of an `L²` class on the reduced law is bounded by its norm. -/
theorem norm_integral_le_norm_reducedLaw {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (f : Lp ℂ 2 (reducedLaw Q)) : ‖∫ ω, f ω ∂reducedLaw Q‖ ≤ ‖f‖ := by
  have := reducedLaw_probability Q
  have h1 : ‖Lp.const 2 (reducedLaw Q) (1 : ℂ)‖ ≤ 1 := by
    have h : ∀ᵐ ω ∂reducedLaw Q, ‖(Lp.const 2 (reducedLaw Q) (1 : ℂ)) ω‖ ≤ 1 := by
      filter_upwards [Lp.coeFn_const 2 (reducedLaw Q) (1 : ℂ)] with ω hω
      rw [hω]
      simp
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound zero_le_one h
  have h2 : (∫ ω, f ω * (Lp.const 2 (reducedLaw Q) (1 : ℂ)) ω ∂reducedLaw Q) =
      ∫ ω, f ω ∂reducedLaw Q := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 (reducedLaw Q) (1 : ℂ)] with ω hω
    rw [hω, Function.const_apply, mul_one]
  rw [← h2]
  exact (norm_integral_mul_le_of_L2 (reducedLaw Q) f _).trans
    (mul_le_of_le_one_right (norm_nonneg _) h1)

/-- Centering at most doubles distances. -/
theorem norm_centeredComplexLp_sub_le {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (f g : Lp ℂ 2 (reducedLaw Q)) :
    ‖centeredComplexLp Q f - centeredComplexLp Q g‖ ≤ 2 * ‖f - g‖ := by
  have := reducedLaw_probability Q
  set m : ℂ := ∫ ω, (f - g : Lp ℂ 2 (reducedLaw Q)) ω ∂reducedLaw Q with hm
  have hmfg : m = (∫ ω, f ω ∂reducedLaw Q) - ∫ ω, g ω ∂reducedLaw Q := by
    rw [hm, integral_congr_ae (Lp.coeFn_sub f g)]
    simp only [Pi.sub_apply]
    exact integral_sub ((Lp.memLp f).integrable one_le_two) ((Lp.memLp g).integrable one_le_two)
  have he : centeredComplexLp Q f - centeredComplexLp Q g =
      (f - g) - Lp.const 2 (reducedLaw Q) m := by
    unfold centeredComplexLp
    rw [hmfg, map_sub]
    abel
  have hc : ‖Lp.const 2 (reducedLaw Q) m‖ ≤ ‖m‖ := by
    have h : ∀ᵐ ω ∂reducedLaw Q, ‖(Lp.const 2 (reducedLaw Q) m) ω‖ ≤ ‖m‖ := by
      filter_upwards [Lp.coeFn_const 2 (reducedLaw Q) m] with ω hω
      rw [hω, Function.const_apply]
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (norm_nonneg m) h
  have hmn : ‖m‖ ≤ ‖f - g‖ := norm_integral_le_norm_reducedLaw Q (f - g)
  rw [he, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (hc.trans hmn))

/-- The truncated fields are close to centered local fields. -/
theorem exists_local_approx_truncatedObservation (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ A c C₀ : ℝ, ∃ N : ℕ, 0 ≤ A ∧ 0 < c ∧ 1 ≤ C₀ ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)), IsReducedDriftObservation Q hQ β →
    ∀ (P : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
      (hP : IsComplexEnvironmentSemigroup Q (firstDir hd) 0 P)
      (Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q)), IsJointObservation Q Z →
    ∀ τ : ℝ≥0, 1 ≤ (τ : ℝ) → ∀ Y : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q),
      IsTruncatedObservation hd Q P hP β τ Z Y →
    ∀ a, ∀ ρ : ℝ, C₀ * Real.sqrt (τ : ℝ) ≤ ρ →
      ∃ W : Lp ℂ 2 (reducedLaw Q), IsComplexLocalObservation Q ρ W ∧
        (∫ ω, W ω ∂reducedLaw Q) = 0 ∧
        ‖Y a - W‖ ≤ A * (τ : ℝ) ^ (N + 1) * Real.exp (-(c * ρ ^ 2 / (τ : ℝ))) := by
  obtain ⟨A, c, C₀, N, hA, hc, hC₀, happ⟩ := exists_local_approx_correctorGradient d hd D
  obtain ⟨_, Ca, _, hCa, hhom⟩ := exists_homogenizedCoefficient_bounds D
  set L := sourceReducedBound D.ellipticity with hLdef
  have hL : 0 ≤ L := by
    rw [hLdef]
    unfold sourceReducedBound
    have h1 : 0 ≤ D.ellipticity := zero_le_one.trans D.one_le_ellipticity
    positivity
  set K : ℝ := L + Ca with hKdef
  have hK : 0 ≤ K := add_nonneg hL hCa.le
  refine ⟨2 * ((d : ℝ) * (K * A)), c, C₀, N, by positivity, hc, hC₀, ?_⟩
  intro Q hQ β hβ P hP Z hZ τ hτ Y hY a ρ hρ
  have := reducedLaw_probability Q
  have hρ1 : 1 ≤ ρ := by
    refine le_trans ?_ hρ
    exact one_le_mul_of_one_le_of_one_le hC₀ (Real.one_le_sqrt.2 hτ)
  have h0mem : (0 : Vec d) ∈ {x : Vec d | euclideanNorm x < ρ} := by
    have : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
    rw [Set.mem_ofPred_eq, this]
    exact lt_of_lt_of_le one_pos hρ1
  set E := Real.exp (-(c * ρ ^ 2 / (τ : ℝ))) with hE
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  have hτ0 : 0 ≤ (τ : ℝ) := τ.coe_nonneg
  rcases a with ⟨j, i⟩ | ⟨⟩
  swap
  · refine ⟨Z (.inr ()), ?_, ?_, ?_⟩
    · exact ⟨fun ω => ((ω.2 0 - ∫ ω', ω'.2 0 ∂reducedLaw Q : ℝ) : ℂ),
        Complex.measurable_ofReal.comp ((measurable_localSigma_clock h0mem).sub_const _),
        hZ.2.symm⟩
    · have hμi : Integrable (fun ω : FieldPair d => ω.2 0) (reducedLaw Q) := by
        refine Integrable.of_bound
          (((continuous_eval_const (0 : Vec d)).comp
            continuous_snd).measurable.aestronglyMeasurable) (Real.exp (2 * D.ellipticity)) ?_
        filter_upwards [ae_abs_clock_le Q] with ω hω
        rwa [Real.norm_eq_abs]
      rw [integral_congr_ae hZ.2, integral_complex_ofReal, integral_sub hμi (integrable_const _),
        integral_const]
      simp
    · rw [hY.2, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hτ0 _)) hE0
  obtain ⟨H, X, hX, hYX⟩ := hY.1 i
  set Pr := C9ShortTimeLocality.localProjection Q ρ with hPr
  have hloc : ∀ k, IsComplexLocalObservation Q ρ (Pr (H k)) := fun k =>
    C9ShortTimeLocality.localProjection_isLocal Q ρ (H k)
  choose h hm he using hloc
  set f : Fin d → FieldPair d → ℂ :=
    fun k ω => ((ω.1 0 j k - homogenizedCoefficient Q j k : ℝ) : ℂ) with hfdef
  set u : Fin d → ℂ := fun k => ((unitVector i k : ℝ) : ℂ) with hudef
  have hfm : ∀ k, Measurable[localSigma {x : Vec d | euclideanNorm x < ρ}] (f k) := fun k =>
    Complex.measurable_ofReal.comp
      ((measurable_localSigma_coefficient h0mem j k).sub_const _)
  have hfm' : ∀ k, AEStronglyMeasurable (f k) (reducedLaw Q) := fun k =>
    ((hfm k).mono (Probability.localSigma_le_borel _) le_rfl).aestronglyMeasurable
  have hfb : ∀ᵐ ω ∂reducedLaw Q, ∀ k, ‖f k ω‖ ≤ K := by
    filter_upwards [Calculus.C2TestReplacement.ae_abs_reducedCoefficient_entry_le Q] with ω hω k
    rw [hfdef]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hω j k) ((hhom Q).1 j k))
  have hgH : ∀ k, MemLp (fun ω => u k + (H k) ω) 2 (reducedLaw Q) := fun k =>
    (memLp_const (u k)).add (Lp.memLp (H k))
  have hgh : ∀ k, MemLp (fun ω => u k + h k ω) 2 (reducedLaw Q) := fun k =>
    (memLp_const (u k)).add ((Lp.memLp (Pr (H k))).ae_eq (he k).symm)
  have hmul : ∀ (g : FieldPair d → ℂ) (k : Fin d), MemLp g 2 (reducedLaw Q) →
      MemLp (fun ω => f k ω * g ω) 2 (reducedLaw Q) := by
    intro g k hg
    refine MemLp.of_le_mul (c := K) hg ((hfm' k).mul hg.aestronglyMeasurable) ?_
    filter_upwards [hfb] with ω hω
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hω k) (norm_nonneg _)
  set U : Fin d → Lp ℂ 2 (reducedLaw Q) := fun k => (hmul _ k (hgH k)).toLp _ with hUdef
  set V : Fin d → Lp ℂ 2 (reducedLaw Q) := fun k => (hmul _ k (hgh k)).toLp _ with hVdef
  have hXU : X j = ∑ k, U k := by
    apply Lp.ext
    have h1 : ∀ᵐ ω ∂reducedLaw Q, ∀ k, (U k) ω = f k ω * (u k + (H k) ω) :=
      ae_all_iff.2 fun k => (hmul _ k (hgH k)).coeFn_toLp
    have h2 : ∀ᵐ ω ∂reducedLaw Q, (∑ k, U k : Lp ℂ 2 (reducedLaw Q)) ω = ∑ k, (U k) ω := by
      filter_upwards [Lp.coeFn_finsetSum Finset.univ U] with ω hω
      rw [hω, Finset.sum_apply]
    filter_upwards [hX.2 j, h1, h2] with ω h3 h4 h5
    rw [h3, h5]
    exact Finset.sum_congr rfl fun k _ => (h4 k).symm
  have hVsum : ∀ᵐ ω ∂reducedLaw Q,
      (∑ k, V k : Lp ℂ 2 (reducedLaw Q)) ω = ∑ k, f k ω * (u k + h k ω) := by
    have h1 : ∀ᵐ ω ∂reducedLaw Q, ∀ k, (V k) ω = f k ω * (u k + h k ω) :=
      ae_all_iff.2 fun k => (hmul _ k (hgh k)).coeFn_toLp
    filter_upwards [Lp.coeFn_finsetSum Finset.univ V, h1] with ω h2 h3
    rw [h2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => h3 k
  have hdiff : ∀ k, ‖U k - V k‖ ≤ K * (A * (τ : ℝ) ^ (N + 1) * E) := by
    intro k
    have h1 : ‖U k - V k‖ ≤ K * ‖H k - Pr (H k)‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [hfb, Lp.coeFn_sub (U k) (V k), Lp.coeFn_sub (H k) (Pr (H k)),
        (hmul _ k (hgH k)).coeFn_toLp, (hmul _ k (hgh k)).coeFn_toLp, he k]
        with ω h1 h2 h3 h4 h5 h6
      rw [h2, h3, Pi.sub_apply, Pi.sub_apply, h4, h5, h6, ← mul_sub, add_sub_add_left_eq_sub,
        norm_mul]
      exact mul_le_mul_of_nonneg_right (h1 k) (norm_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (happ Q hQ β hβ P hP τ hτ i H hX.1 ρ hρ k) hK)
  set W₀ : Lp ℂ 2 (reducedLaw Q) := ∑ k, V k with hW₀
  refine ⟨centeredComplexLp Q W₀, ?_, integral_centeredComplexLp Q W₀, ?_⟩
  · set m : ℂ := ∫ ω, W₀ ω ∂reducedLaw Q with hmdef
    refine ⟨fun ω => (∑ k, f k ω * (u k + h k ω)) - m, ?_, ?_⟩
    · refine Measurable.sub_const ?_ m
      exact Finset.measurable_sum _ fun k _ => (hfm k).mul ((hm k).const_add (u k))
    · unfold centeredComplexLp
      filter_upwards [hVsum, Lp.coeFn_sub W₀ (Lp.const 2 (reducedLaw Q) m),
        Lp.coeFn_const 2 (reducedLaw Q) m] with ω h1 h2 h3
      rw [← hmdef, h2, Pi.sub_apply, h3, Function.const_apply, h1]
  · rw [hYX j]
    refine (norm_centeredComplexLp_sub_le Q (X j) W₀).trans ?_
    have hsum : ‖X j - W₀‖ ≤ (d : ℝ) * (K * (A * (τ : ℝ) ^ (N + 1) * E)) := by
      rw [hXU, hW₀, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hdiff k).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left hsum zero_le_two).trans (le_of_eq ?_)
    ring

/-! ## The moment of the covariance -/

/-- The covariance of the truncated fields has a first moment that grows at most polynomially in
the truncation time. -/
theorem exists_truncatedObservation_kernel (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) (M : ℝ)
    (hM : 0 ≤ M) :
    ∃ m C : ℝ, 0 ≤ m ∧ 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)), IsReducedDriftObservation Q hQ β →
    ∀ (P : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q))
      (hP : IsComplexEnvironmentSemigroup Q (firstDir hd) 0 P)
      (Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q)), IsJointObservation Q Z →
    ∀ τ : ℝ≥0, 1 ≤ (τ : ℝ) → ∀ Y : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q),
      IsTruncatedObservation hd Q P hP β τ Z Y → (∀ a, ‖Y a‖ ≤ M) →
    ∀ a b,
      let c : Vec d → ℂ := fun z => ∫ w, Y a w *
        (complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) z (Y b) :
          Lp ℂ 2 (reducedLaw Q)) w ∂reducedLaw Q
      Integrable c ∧ Integrable (fun z => ‖z‖ * ‖c z‖) ∧
        (∫ z, ‖z‖ * ‖c z‖) ≤ C * (τ : ℝ) ^ m := by
  obtain ⟨A, c₁, C₀, N, hA, hc₁, hC₀, happ⟩ := exists_local_approx_truncatedObservation d hd D
  set K₀ : ℝ := 4 * C₀ + 2 * (|D.dependenceRange| + 1) with hK₀def
  have hK₀ : 0 < K₀ := by
    have := abs_nonneg D.dependenceRange
    linarith
  have hc16 : 0 < c₁ / 16 := by positivity
  obtain ⟨T0, _, h0⟩ := exists_integral_norm_pow_mul_le_of_gaussian_tail d 0 hK₀ hc16
  obtain ⟨T1, hT1, h1⟩ := exists_integral_norm_pow_mul_le_of_gaussian_tail d 1 hK₀ hc16
  set S : ℝ := M ^ 2 + A * (2 * M + A) + 1 with hSdef
  have hAA : 0 ≤ A * (2 * M + A) := mul_nonneg hA (by linarith)
  have hS : 0 < S := by
    have := sq_nonneg M
    linarith
  refine ⟨((2 * N + 2 + (d + 1) : ℕ) : ℝ), T1 * S, Nat.cast_nonneg _, mul_pos hT1 hS, ?_⟩
  intro Q hQ β hβ P hP Z hZ τ hτ Y hY hYM a b c
  have := reducedLaw_probability Q
  have hτ0 : 0 < (τ : ℝ) := lt_of_lt_of_le one_pos hτ
  obtain ⟨hcont, hbound⟩ := continuous_integral_mul_translation Q (Y a) (Y b)
  set Mk : ℝ := S * (τ : ℝ) ^ (2 * N + 2) with hMk
  have hpow1 : 1 ≤ (τ : ℝ) ^ (2 * N + 2) := one_le_pow₀ hτ
  have hMk0 : 0 ≤ Mk := mul_nonneg hS.le (pow_nonneg hτ0.le _)
  have huni : ∀ z, ‖c z‖ ≤ Mk := by
    intro z
    refine (hbound z).trans ?_
    have h2 : ‖Y a‖ * ‖Y b‖ ≤ M ^ 2 := by
      rw [sq]
      exact mul_le_mul (hYM a) (hYM b) (norm_nonneg _) hM
    refine h2.trans (le_trans ?_ (le_mul_of_one_le_right hS.le hpow1))
    linarith
  have htail : ∀ z : Vec d, K₀ * (τ : ℝ) ≤ euclideanNorm z →
      ‖c z‖ ≤ Mk * Real.exp (-(c₁ / 16 * euclideanSq z / (τ : ℝ))) := by
    intro z hz
    set ρ : ℝ := euclideanNorm z / 4 with hρdef
    have hr := abs_nonneg D.dependenceRange
    have hKz : K₀ ≤ euclideanNorm z := le_trans (le_mul_of_one_le_right hK₀.le hτ) hz
    have hρ : C₀ * Real.sqrt (τ : ℝ) ≤ ρ := by
      have hsq : Real.sqrt (τ : ℝ) ≤ τ := by
        rw [Real.sqrt_le_left hτ0.le]
        nlinarith
      have h2 : C₀ * Real.sqrt (τ : ℝ) ≤ C₀ * τ :=
        mul_le_mul_of_nonneg_left hsq (zero_le_one.trans hC₀)
      have h3 : 4 * C₀ * (τ : ℝ) ≤ K₀ * τ :=
        mul_le_mul_of_nonneg_right (by linarith) hτ0.le
      rw [hρdef]
      linarith
    have hRc : 2 * ρ + (|D.dependenceRange| + 1) ≤ euclideanNorm z := by
      rw [hρdef]
      linarith
    obtain ⟨Wa, hWa, _, hda⟩ := happ Q hQ β hβ P hP Z hZ τ hτ Y hY a ρ hρ
    obtain ⟨Wb, hWb, hmb, hdb⟩ := happ Q hQ β hβ P hP Z hZ τ hτ Y hY b ρ hρ
    set E := Real.exp (-(c₁ * ρ ^ 2 / (τ : ℝ))) with hE
    have hE0 : 0 ≤ E := Real.exp_nonneg _
    have hE1 : E ≤ 1 := by
      rw [hE, Real.exp_le_one_iff, neg_nonpos]
      positivity
    set e : ℝ := A * (τ : ℝ) ^ (N + 1) with he
    have he0 : 0 ≤ e := mul_nonneg hA (pow_nonneg hτ0.le _)
    set T := complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) z with hT
    have hzero : (∫ ω, Wa ω * (T Wb : Lp ℂ 2 (reducedLaw Q)) ω ∂reducedLaw Q) = 0 :=
      integral_mul_translation_eq_zero_of_local Q hRc Wa Wb hmb hWa hWb z le_rfl
    have hint : ∀ f g : Lp ℂ 2 (reducedLaw Q),
        Integrable (fun ω => f ω * g ω) (reducedLaw Q) := fun f g =>
      (Lp.memLp f).integrable_mul (Lp.memLp g)
    have hsubl : ∀ f g k : Lp ℂ 2 (reducedLaw Q),
        (∫ ω, (f - g : Lp ℂ 2 (reducedLaw Q)) ω * k ω ∂reducedLaw Q) =
          (∫ ω, f ω * k ω ∂reducedLaw Q) - ∫ ω, g ω * k ω ∂reducedLaw Q := by
      intro f g k
      rw [← integral_sub (hint f k) (hint g k)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f g] with ω hω
      rw [hω, Pi.sub_apply, sub_mul]
    have hsubr : ∀ f g k : Lp ℂ 2 (reducedLaw Q),
        (∫ ω, k ω * (f - g : Lp ℂ 2 (reducedLaw Q)) ω ∂reducedLaw Q) =
          (∫ ω, k ω * f ω ∂reducedLaw Q) - ∫ ω, k ω * g ω ∂reducedLaw Q := by
      intro f g k
      simp only [mul_comm (k _)]
      exact hsubl f g k
    have hdec : c z = (∫ ω, (Y a - Wa : Lp ℂ 2 (reducedLaw Q)) ω *
          (T (Y b) : Lp ℂ 2 (reducedLaw Q)) ω ∂reducedLaw Q) +
        ∫ ω, Wa ω * (T (Y b - Wb) : Lp ℂ 2 (reducedLaw Q)) ω ∂reducedLaw Q := by
      rw [map_sub, hsubl, hsubr, hzero]
      simp only [c, ← hT]
      ring
    have hWan : ‖Wa‖ ≤ M + e := by
      have h2 := norm_le_norm_add_norm_sub (Y a) Wa
      exact h2.trans (add_le_add (hYM a) (hda.trans (mul_le_of_le_one_right he0 hE1)))
    have hcz : ‖c z‖ ≤ e * E * M + (M + e) * (e * E) := by
      rw [hdec]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_integral_mul_le_of_L2 (reducedLaw Q) _ _).trans ?_
        rw [T.norm_map]
        exact mul_le_mul hda (hYM b) (norm_nonneg _) (mul_nonneg he0 hE0)
      · refine (norm_integral_mul_le_of_L2 (reducedLaw Q) _ _).trans ?_
        rw [T.norm_map]
        exact mul_le_mul hWan hdb (norm_nonneg _) (add_nonneg hM he0)
    have hexp : E = Real.exp (-(c₁ / 16 * euclideanSq z / (τ : ℝ))) := by
      have hsq : euclideanSq z = euclideanNorm z ^ 2 := by
        unfold euclideanNorm
        rw [Real.sq_sqrt]
        unfold euclideanSq dot
        exact Finset.sum_nonneg fun k _ => mul_self_nonneg (z k)
      rw [hE, hsq, hρdef]
      congr 1
      ring
    rw [← hexp]
    refine hcz.trans ?_
    have hP1 : 1 ≤ (τ : ℝ) ^ (N + 1) := one_le_pow₀ hτ
    have h2 : e * E * M + (M + e) * (e * E) = (e * (2 * M + e)) * E := by ring
    rw [h2]
    refine mul_le_mul_of_nonneg_right ?_ hE0
    have h3 : 2 * M + e ≤ (2 * M + A) * (τ : ℝ) ^ (N + 1) := by
      have h4 : 2 * M ≤ 2 * M * (τ : ℝ) ^ (N + 1) := le_mul_of_one_le_right (by linarith) hP1
      rw [he, add_mul]
      linarith
    have h5 : e * (2 * M + e) ≤ e * ((2 * M + A) * (τ : ℝ) ^ (N + 1)) :=
      mul_le_mul_of_nonneg_left h3 he0
    have h6 : e * ((2 * M + A) * (τ : ℝ) ^ (N + 1)) =
        A * (2 * M + A) * (τ : ℝ) ^ (2 * N + 2) := by
      rw [he, show 2 * N + 2 = (N + 1) + (N + 1) by omega, pow_add]
      ring
    refine h5.trans (h6.le.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hτ0.le _)
    have := sq_nonneg M
    linarith
  have hmeas : AEStronglyMeasurable c volume := hcont.aestronglyMeasurable
  obtain ⟨hi0, _⟩ := h0 (τ : ℝ) Mk c hτ hMk0 hmeas (Eventually.of_forall huni)
    (Eventually.of_forall htail)
  obtain ⟨hi1, hv1⟩ := h1 (τ : ℝ) Mk c hτ hMk0 hmeas (Eventually.of_forall huni)
    (Eventually.of_forall htail)
  have hnorm : ∀ z : Vec d, ‖z‖ ≤ euclideanNorm z := by
    intro z
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_
    unfold euclideanSq dot
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs (z k)]
    apply Real.sqrt_le_sqrt
    rw [sq]
    exact Finset.single_le_sum (f := fun l => z l * z l) (fun l _ => mul_self_nonneg (z l))
      (Finset.mem_univ k)
  have hle : ∀ z : Vec d, ‖z‖ * ‖c z‖ ≤ euclideanNorm z ^ 1 * ‖c z‖ := fun z => by
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (hnorm z) (norm_nonneg _)
  have hi : Integrable (fun z => ‖z‖ * ‖c z‖) := by
    refine hi1.mono' (continuous_norm.mul hcont.norm).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact hle z
  refine ⟨?_, hi, ?_⟩
  · refine (integrable_norm_iff hmeas).1 ?_
    simpa using hi0
  · refine (integral_mono hi hi1 hle).trans (hv1.trans (le_of_eq ?_))
    rw [Real.rpow_natCast, hMk, pow_add]
    ring

end EinsteinFull
