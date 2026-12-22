import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.FluxCrudeBound
import EinsteinFull.Dec19.FluxFirstBound
import EinsteinFull.Dec19.FluxWindowBound
import EinsteinFull.Dec19.WeakFluxExistence

/-!
# Decay of the Gaussian averages of the centered flux of the evolved fields

Three bounds for the averaged centered flux are combined. The norm of the flux itself decays
like `(1 + t) ^ (-1 - d / 4)`, which gives the first term of the minimum, and the second one
when the averaging time is below a power of `1 + t`. For larger averaging times, at late
times and small forces the averaged flux decays like `t ^ (-1 - ε) s ^ (-d / 4)` up to a
power of `1 + t / s`; otherwise the factor `exp (C ‖ζ‖² t)` pays for every power of `1 + t`.
-/

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull

variable {d : ℕ}

/-- The two bounds for the norm of the flux and for its averages in the window give the
decay of the averaged centered flux. -/
theorem smoothedFluxDecay_of_flux_bounds
    (hfirst : ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
      ∃ C : ℝ, 0 < C ∧
      ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
        (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
        (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
      ∀ P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
        IsEvolutionPair hd Q P Pdag →
      ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 2 → ∀ t : ℝ≥0,
      ∀ G J : Fin d → Lp ℂ 2 (reducedLaw Q),
        IsEndpointWeakFlux hd Q ν ζ a
          (indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) G J →
      ∀ j : Fin d, ‖J j‖ ≤
        C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * (1 + (t : ℝ)) ^ (-1 - (d : ℝ) / 4))
    (hwindow : ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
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
            s ^ (-(d : ℝ) / 4) * (1 + (t : ℝ) / s) ^ L) :
    SmoothedFluxDecayStatement := by
  intro d hd D
  obtain ⟨C₁, hC₁, h1⟩ := hfirst d hd D
  obtain ⟨ε, η, t₀, C₂, L, hε, hη, ht₀, hC₂, h2⟩ := hwindow d hd D
  obtain ⟨C₃, M, hC₃, h3⟩ := exists_crude_smoothedFlux_bound d hd D
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set δ : ℝ := min (ε / (4 * L / d + 1)) (min (1 / 4) (d / 8)) with hδ
  have hden : (0 : ℝ) < 4 * L / d + 1 := by positivity
  have hδ0 : 0 < δ := lt_min (div_pos hε hden) (lt_min (by norm_num) (by positivity))
  have hδ4 : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ ≤ d / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hδε : δ * (4 * L / d + 1) ≤ ε := (le_div_iff₀ hden).mp (min_le_left _ _)
  -- the exponent of the averaging time below which the first bound suffices
  set θ : ℝ := 1 - 4 * δ / d with hθ
  have hθ0 : 0 ≤ θ := by
    have : 4 * δ / d ≤ 1 := (div_le_one hd0).mpr (by linarith)
    linarith
  set η' : ℝ := min η (1 / 2) with hη'
  have hη'0 : 0 < η' := lt_min hη (by norm_num)
  obtain ⟨C₄, hC₄, h4⟩ := power_le_exp_outside_window η' (M + 2) hη'0 (by positivity)
  set q : ℝ := (2 : ℝ) ^ ((d : ℝ) / 4) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow (by norm_num) (by positivity)
  -- the constants of the three cases for the second term of the minimum
  set KA : ℝ := 2 * C₁ * q with hKA
  set KW : ℝ := C₂ * (2 : ℝ) ^ (1 + ε) * q * (2 : ℝ) ^ L with hKW
  set KO : ℝ := C₃ * q * max C₄ ((1 + t₀) ^ ((M : ℝ) + 2)) with hKO
  set K : ℝ := max (2 * C₁) (max KA (max KW KO)) with hK
  set E₀ : ℝ := max (max C₁ C₂) (C₃ + 1) with hE₀
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set C : ℝ := max (d * K) E₀ with hC
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨δ, C, hδ0, by linarith, hCpos, ?_⟩
  intro Q hQ β a μ ho P Pdag hP ν ζ hζ t
  refine ⟨exists_endpoint_weakFlux hd D Q hQ β a μ ho P Pdag hP ν ζ t, ?_⟩
  intro G J hflux s
  have := reducedLaw_probability Q
  set T : ℝ := 1 + (t : ℝ) with hT
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  have hs0' : (0 : ℝ) ≤ s := s.coe_nonneg
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hS0 : (0 : ℝ) < 1 + (s : ℝ) := by linarith
  set E : ℝ := Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) with hE
  have hEmono : ∀ c : ℝ, c ≤ E₀ → Real.exp (c * ‖ζ‖ ^ 2 * (t : ℝ)) ≤ E := by
    intro c hc
    apply Real.exp_le_exp.mpr
    gcongr
    exact hc.trans (le_max_right _ _)
  set A : ℝ := T ^ (-((d : ℝ) / 4)) with hA
  set B : ℝ := T ^ (-δ) * (1 + (s : ℝ)) ^ (-((d : ℝ) / 4)) with hB
  have hA0 : 0 ≤ A := Real.rpow_nonneg hT0.le _
  have hB0 : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hT0.le _) (Real.rpow_nonneg hS0.le _)
  have hTi : 0 ≤ T ^ (-1 : ℝ) := Real.rpow_nonneg hT0.le _
  -- it suffices to bound every component by both terms
  suffices h : ∀ j : Fin d,
      ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J j))‖ ≤ K * E * T ^ (-1 : ℝ) * min A B by
    have hb : 0 ≤ K * E * T ^ (-1 : ℝ) * min A B :=
      mul_nonneg (mul_nonneg (mul_nonneg hKpos.le (Real.exp_pos _).le) hTi) (le_min hA0 hB0)
    have hsum : Real.sqrt (∑ j : Fin d,
        ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J j))‖ ^ 2) ≤
          d * (K * E * T ^ (-1 : ℝ) * min A B) := by
      rw [Real.sqrt_le_iff]
      refine ⟨mul_nonneg hd0.le hb, ?_⟩
      refine (Finset.sum_le_sum (g := fun _ => (K * E * T ^ (-1 : ℝ) * min A B) ^ 2)
        fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow (d : ℝ)]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith : (1 : ℝ) ≤ d) two_ne_zero) (sq_nonneg _)
    refine hsum.trans ?_
    have hdK : d * K ≤ C := le_max_left _ _
    calc d * (K * E * T ^ (-1 : ℝ) * min A B)
        = (d * K) * E * T ^ (-1 : ℝ) * min A B := by ring
      _ ≤ C * E * T ^ (-1 : ℝ) * min A B := by
          have hm : 0 ≤ min A B := le_min hA0 hB0
          have hE0 : 0 ≤ E := (Real.exp_pos _).le
          gcongr
  intro j
  -- the first bound
  have hsplit : T ^ (-1 - (d : ℝ) / 4) = T ^ (-1 : ℝ) * A := by
    rw [hA, ← Real.rpow_add hT0, ← sub_eq_add_neg]
  have hfirstj : ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J j))‖ ≤
      2 * C₁ * E * T ^ (-1 : ℝ) * A := by
    have hJ := h1 Q hQ β a μ ho P Pdag hP ν ζ hζ t G J hflux j
    refine ((gaussianSemigroup_add_and_continuous hd Q _).2.2 s).trans ?_
    refine (norm_centeredComplexLp_le_two Q _).trans ?_
    calc 2 * ‖J j‖
        ≤ 2 * (C₁ * Real.exp (C₁ * ‖ζ‖ ^ 2 * (t : ℝ)) * T ^ (-1 - (d : ℝ) / 4)) := by
          gcongr
      _ ≤ 2 * (C₁ * E * (T ^ (-1 : ℝ) * A)) := by
          rw [hsplit]
          have := hEmono C₁ ((le_max_left _ _).trans (le_max_left _ _))
          gcongr
      _ = 2 * C₁ * E * T ^ (-1 : ℝ) * A := by ring
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hK1 : 2 * C₁ ≤ K := le_max_left _ _
  have hKA' : KA ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKW' : KW ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hKO' : KO ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hfinal : ∀ K' : ℝ, K' ≤ K →
      ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J j))‖ ≤ K' * E * T ^ (-1 : ℝ) * B →
      ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J j))‖ ≤ K * E * T ^ (-1 : ℝ) * B := by
    intro K' hK' h
    exact h.trans (by gcongr)
  have hsecond : ‖gaussianSemigroup hd Q s (centeredComplexLp Q (J j))‖ ≤
      K * E * T ^ (-1 : ℝ) * B := by
    have hq4 : ∀ x y : ℝ, 0 < x → 0 < y → y ≤ 2 * x →
        x ^ (-((d : ℝ) / 4)) ≤ q * y ^ (-((d : ℝ) / 4)) := by
      intro x y hx hy hxy
      have h5 : (2 * x) ^ (-((d : ℝ) / 4)) ≤ y ^ (-((d : ℝ) / 4)) :=
        Real.rpow_le_rpow_of_nonpos hy hxy (by
          have : (0 : ℝ) ≤ d / 4 := by positivity
          linarith)
      rw [Real.mul_rpow (by norm_num) hx.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← hq, inv_mul_le_iff₀ (lt_of_lt_of_le one_pos hq1)] at h5
      exact h5
    by_cases hcase : 1 + (s : ℝ) ≤ 2 * T ^ θ
    · -- short averaging times
      refine hfinal KA hKA' (hfirstj.trans ?_)
      have hAB : A ≤ q * B := by
        have hx : 0 < T ^ θ := Real.rpow_pos_of_pos hT0 _
        have h5 := hq4 (T ^ θ) (1 + (s : ℝ)) hx hS0 hcase
        rw [← Real.rpow_mul hT0.le] at h5
        have hexp : -((d : ℝ) / 4) = -δ + θ * -((d : ℝ) / 4) := by
          rw [hθ]
          field_simp
          ring
        calc A = T ^ (-δ) * T ^ (θ * -((d : ℝ) / 4)) := by
              rw [hA, ← Real.rpow_add hT0, ← hexp]
          _ ≤ T ^ (-δ) * (q * (1 + (s : ℝ)) ^ (-((d : ℝ) / 4))) :=
              mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hT0.le _)
          _ = q * B := by rw [hB]; ring
      calc 2 * C₁ * E * T ^ (-1 : ℝ) * A ≤ 2 * C₁ * E * T ^ (-1 : ℝ) * (q * B) := by
            gcongr
        _ = KA * E * T ^ (-1 : ℝ) * B := by rw [hKA]; ring
    · -- long averaging times
      rw [not_le] at hcase
      have hTθ : 1 ≤ T ^ θ := Real.one_le_rpow hT1 hθ0
      have hs1 : 1 ≤ (s : ℝ) := by linarith
      have hs0 : (0 : ℝ) < s := by linarith
      have hsemi : gaussianSemigroup hd Q s (centeredComplexLp Q (J j)) =
          gaussianAverage hd Q s hs0 (centeredComplexLp Q (J j)) := dif_pos hs0
      have hsS : (s : ℝ) ^ (-(d : ℝ) / 4) ≤ q * (1 + (s : ℝ)) ^ (-((d : ℝ) / 4)) := by
        rw [neg_div]
        exact hq4 s (1 + s) hs0 hS0 (by linarith)
      by_cases hwin : t₀ ≤ (t : ℝ) ∧ ‖ζ‖ ≤ 1 ∧ ‖ζ‖ * Real.sqrt (t : ℝ) ≤ (t : ℝ) ^ η'
      · obtain ⟨htt, hz1, hzt⟩ := hwin
        have ht1 : (1 : ℝ) ≤ t := ht₀.trans htt
        have hzt' : ‖ζ‖ * Real.sqrt (t : ℝ) ≤ (t : ℝ) ^ η :=
          hzt.trans (Real.rpow_le_rpow_of_exponent_le ht1 (min_le_left _ _))
        refine hfinal KW hKW' ?_
        rw [hsemi]
        refine (h2 Q hQ β a μ ho P Pdag hP ν ζ hz1 t htt hzt' G J hflux s hs1 hs0 j).trans ?_
        have htpow : (t : ℝ) ^ (-1 - ε) ≤ (2 : ℝ) ^ (1 + ε) * T ^ (-1 - ε) := by
          have h5 : (2 * (t : ℝ)) ^ (-1 - ε) ≤ T ^ (-1 - ε) :=
            Real.rpow_le_rpow_of_nonpos hT0 (by linarith) (by linarith)
          rw [Real.mul_rpow (by norm_num) ht0, show (-1 - ε) = -(1 + ε) by ring,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            inv_mul_le_iff₀ (by positivity)] at h5
          rwa [show (-1 - ε) = -(1 + ε) by ring]
        have hratio : 1 + (t : ℝ) / s ≤ 2 * T ^ (4 * δ / d) := by
          have h5 : (t : ℝ) / s ≤ T ^ (4 * δ / d) := by
            rw [div_le_iff₀ hs0]
            have h6 : T ^ θ ≤ s := by linarith
            have h7 : T ^ (4 * δ / d) * T ^ θ = T := by
              rw [← Real.rpow_add hT0, show 4 * δ / d + θ = 1 by rw [hθ]; ring,
                Real.rpow_one]
            calc (t : ℝ) ≤ T := by linarith
              _ = T ^ (4 * δ / d) * T ^ θ := h7.symm
              _ ≤ T ^ (4 * δ / d) * s :=
                  mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hT0.le _)
          have h8 : 1 ≤ T ^ (4 * δ / d) := Real.one_le_rpow hT1 (by positivity)
          linarith
        have hratioL : (1 + (t : ℝ) / s) ^ L ≤ (2 : ℝ) ^ L * T ^ (4 * δ / d * L) := by
          refine (pow_le_pow_left₀ (by positivity) hratio L).trans_eq ?_
          rw [mul_pow, ← Real.rpow_mul_natCast hT0.le]
        have hpow : T ^ (-1 - ε) * T ^ (4 * δ / d * L) ≤ T ^ (-1 : ℝ) * T ^ (-δ) := by
          rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
          apply Real.rpow_le_rpow_of_exponent_le hT1
          have : δ * (4 * L / d + 1) = 4 * δ / d * L + δ := by ring
          linarith
        have hEw := hEmono C₂ ((le_max_right _ _).trans (le_max_left _ _))
        calc C₂ * Real.exp (C₂ * ‖ζ‖ ^ 2 * (t : ℝ)) * (t : ℝ) ^ (-1 - ε) *
              (s : ℝ) ^ (-(d : ℝ) / 4) * (1 + (t : ℝ) / s) ^ L
            ≤ C₂ * E * ((2 : ℝ) ^ (1 + ε) * T ^ (-1 - ε)) *
                (q * (1 + (s : ℝ)) ^ (-((d : ℝ) / 4))) *
                ((2 : ℝ) ^ L * T ^ (4 * δ / d * L)) := by
              gcongr
          _ = KW * E * (T ^ (-1 - ε) * T ^ (4 * δ / d * L)) *
                (1 + (s : ℝ)) ^ (-((d : ℝ) / 4)) := by rw [hKW]; ring
          _ ≤ KW * E * (T ^ (-1 : ℝ) * T ^ (-δ)) * (1 + (s : ℝ)) ^ (-((d : ℝ) / 4)) := by
              have : 0 ≤ KW := by positivity
              gcongr
          _ = KW * E * T ^ (-1 : ℝ) * B := by rw [hB]; ring
      · -- outside the window every power of the time is paid by the exponential
        refine hfinal KO hKO' ?_
        rw [hsemi]
        refine (h3 Q hQ β a μ ho P Pdag hP ν ζ hζ t G J hflux s hs1 hs0 j).trans ?_
        set N : ℝ := (M : ℝ) + 2 with hN
        set F : ℝ := max C₄ ((1 + t₀) ^ N) with hF
        have hF0 : 0 ≤ F := hC₄.le.trans (le_max_left _ _)
        have hpay : T ^ N ≤ F * Real.exp (‖ζ‖ ^ 2 * (t : ℝ)) := by
          have hexp1 : 1 ≤ Real.exp (‖ζ‖ ^ 2 * (t : ℝ)) := Real.one_le_exp (by positivity)
          rcases lt_or_ge (t : ℝ) t₀ with hlt | hge
          · have h5 : T ^ N ≤ (1 + t₀) ^ N :=
              Real.rpow_le_rpow hT0.le (by linarith) (by positivity)
            calc T ^ N ≤ F * 1 := by rw [mul_one]; exact h5.trans (le_max_right _ _)
              _ ≤ F * Real.exp (‖ζ‖ ^ 2 * (t : ℝ)) := mul_le_mul_of_nonneg_left hexp1 hF0
          · have ht1 : (1 : ℝ) ≤ t := ht₀.trans hge
            have hbig : (t : ℝ) ^ η' ≤ ‖ζ‖ * Real.sqrt (t : ℝ) := by
              rcases le_or_gt ‖ζ‖ 1 with hz | hz
              · exact (not_le.mp fun h => hwin ⟨hge, hz, h⟩).le
              · refine (Real.rpow_le_rpow_of_exponent_le ht1 (min_le_right _ _)).trans ?_
                rw [← Real.sqrt_eq_rpow]
                exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hz.le
            exact (h4 t ‖ζ‖ ht1 (norm_nonneg _) hbig).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
        have hTM : T ^ M ≤ T ^ (-1 : ℝ) * T ^ (-δ) * T ^ N := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
          exact Real.rpow_le_rpow_of_exponent_le hT1 (by rw [hN]; linarith)
        have hEo : Real.exp (C₃ * ‖ζ‖ ^ 2 * (t : ℝ)) * Real.exp (‖ζ‖ ^ 2 * (t : ℝ)) ≤ E := by
          rw [← Real.exp_add]
          have h5 := hEmono (C₃ + 1) (le_max_right _ _)
          refine le_trans (le_of_eq ?_) h5
          congr 1
          ring
        calc C₃ * T ^ M * Real.exp (C₃ * ‖ζ‖ ^ 2 * (t : ℝ)) * (s : ℝ) ^ (-(d : ℝ) / 4)
            ≤ C₃ * (T ^ (-1 : ℝ) * T ^ (-δ) * (F * Real.exp (‖ζ‖ ^ 2 * (t : ℝ)))) *
                Real.exp (C₃ * ‖ζ‖ ^ 2 * (t : ℝ)) *
                (q * (1 + (s : ℝ)) ^ (-((d : ℝ) / 4))) := by
              have h5 : T ^ M ≤ T ^ (-1 : ℝ) * T ^ (-δ) * (F * Real.exp (‖ζ‖ ^ 2 * (t : ℝ))) :=
                hTM.trans (mul_le_mul_of_nonneg_left hpay
                  (mul_nonneg hTi (Real.rpow_nonneg hT0.le _)))
              have h6 : 0 ≤ T ^ (-1 : ℝ) * T ^ (-δ) * (F * Real.exp (‖ζ‖ ^ 2 * (t : ℝ))) :=
                (pow_nonneg hT0.le _).trans h5
              gcongr
          _ = (C₃ * q * F) *
                (Real.exp (C₃ * ‖ζ‖ ^ 2 * (t : ℝ)) * Real.exp (‖ζ‖ ^ 2 * (t : ℝ))) *
                T ^ (-1 : ℝ) * B := by rw [hB]; ring
          _ ≤ KO * E * T ^ (-1 : ℝ) * B := by
              have : 0 ≤ C₃ * q * F :=
                mul_nonneg (mul_nonneg hC₃.le (zero_le_one.trans hq1)) hF0
              rw [hKO]
              gcongr
  rcases le_total A B with hab | hab
  · rw [min_eq_left hab]
    refine hfirstj.trans ?_
    gcongr
  · rw [min_eq_right hab]
    exact hsecond

/-- The decay of the averaged centered flux follows from the bound for the averages at late
times and small forces. -/
theorem smoothedFluxDecay_of_window_bound
    (hwindow : ∀ (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d),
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
            s ^ (-(d : ℝ) / 4) * (1 + (t : ℝ) / s) ^ L) :
    SmoothedFluxDecayStatement :=
  smoothedFluxDecay_of_flux_bounds smoothedFlux_first_bound hwindow

/-- Decay of the averaged centered flux of the evolved fields: it is bounded by
`(1 + t)⁻¹` times the smaller of `(1 + t) ^ (-d / 4)` and
`(1 + t) ^ (-δ) * (1 + s) ^ (-d / 4)`, with `δ` depending on the structural data only. -/
theorem smoothedFluxDecay_proved : SmoothedFluxDecayStatement :=
  smoothedFluxDecay_of_window_bound smoothedFlux_window_bound

end EinsteinFull.Dec19
