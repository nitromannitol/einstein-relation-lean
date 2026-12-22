import EinsteinFull.Dec19.Definitions
import EinsteinFull.Dec19.LocalApproximantAverage
import EinsteinFull.Closures.RootClosuresS3
import EinsteinFull.Calculus.C7EndpointUniformProjection
import EinsteinFull.Calculus.C25EndpointLocalObservation
import EinsteinFull.Work.W7.ClockFiniteRangeSupport

/-!
# Locality of the evolved fields, and decay of the averages of their products

For `‖ζ‖ ≤ 2` and every time `t` the evolved field is bounded, with a polynomial factor
in `1 + t` and the factor `exp (C ‖ζ‖² t)`, and it is approximated in `L²` by fields local in
the ball of radius `R₀ + n`, with error `exp (-b n² / (1 + t))`, as soon as `n ≥ C₀ √t`.

Consequently the Gaussian average at time `s` of the centered product of the evolved field
with any bounded field local at unit distance decays like `s ^ (-d / 4)`.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull EinsteinFull.Blueprint

variable {d : ℕ}

/-- A local observation in a ball is one in every larger ball. -/
lemma isComplexLocalObservation_mono {Λ₀ r₀ : ℝ} {Q : EnvironmentLaw d Λ₀ r₀} {R R' : ℝ}
    (hR : R ≤ R') {F : Lp ℂ 2 (reducedLaw Q)} (hF : IsComplexLocalObservation Q R F) :
    IsComplexLocalObservation Q R' F := by
  obtain ⟨f, hf, he⟩ := hF
  refine ⟨f, hf.mono ?_ le_rfl, he⟩
  refine iSup_le fun x => ?_
  exact le_iSup_of_le ⟨x.1, lt_of_lt_of_le x.2 hR⟩ le_rfl

/-- An almost sure bound bounds the `L²` norm under the reduced law. -/
lemma norm_le_of_ae_norm_le_reducedLaw {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (F : Lp ℂ 2 (reducedLaw Q)) {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ ω ∂reducedLaw Q, ‖F ω‖ ≤ c) :
    ‖F‖ ≤ c := by
  have := reducedLaw_probability Q
  have h' := Lp.norm_le_of_ae_bound hc h
  simpa [measureUnivNNReal, measure_univ] using h'

/-- An entry of the reduced coefficient is local at unit distance. -/
lemma isComplexLocalObservation_coefficient {Λ₀ r₀ : ℝ} {Q : EnvironmentLaw d Λ₀ r₀}
    {a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q)} (ha : IsReducedCoefficientObservation Q a)
    (j k : Fin d) : IsComplexLocalObservation Q 1 (a j k) := by
  refine ⟨fun ω => (ω.1 0 j k : ℂ), ?_, ?_⟩
  · let : MeasurableSpace (FieldPair d) := localSigma {x : Vec d | euclideanNorm x < 1}
    have h0 : (0 : Vec d) ∈ {x : Vec d | euclideanNorm x < 1} := by
      simp [euclideanNorm, euclideanSq, dot]
    have hm : Measurable (fun ω : FieldPair d => (ω.1 0, ω.2 0)) := by
      rw [measurable_iff_comap_le]
      exact le_iSup_of_le ⟨0, h0⟩ le_rfl
    exact Complex.measurable_ofReal.comp
      (((show Continuous (fun A : Mat d => A j k) from
        (continuous_apply k).comp (continuous_apply j)).measurable).comp hm.fst)
  · filter_upwards [ha j k] with ω hω using hω.symm

/-- The evolved fields are bounded and, up to a Gaussian error, local. -/
theorem exists_evolved_field_locality (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ (R₀ C₀ b C : ℝ) (M : ℕ), 1 ≤ R₀ ∧ 0 ≤ C₀ ∧ 0 < b ∧ 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
    ∀ P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsEvolutionPair hd Q P Pdag →
    ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 2 → ∀ t : ℝ≥0,
      (∀ᵐ ω ∂reducedLaw Q,
        ‖uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t ω‖ ≤
          C * (1 + (t : ℝ)) ^ M * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ))) ∧
      ∀ n : ℕ, C₀ * √(t : ℝ) ≤ n → ∃ W : Lp ℂ 2 (reducedLaw Q),
        IsComplexLocalObservation Q (R₀ + n) W ∧
        ‖uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t - W‖ ≤
          C * (1 + (t : ℝ)) ^ M * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) *
            Real.exp (-(b * (n : ℝ) ^ 2 / (1 + (t : ℝ)))) := by
  obtain ⟨Cd, c, N, hCd, hc, hloc⟩ := cls3_cl_node_e_u3A_forced_u2D_locality d hd D
  obtain ⟨K₁, c₁, hK₁, hc₁, hfwd⟩ :=
    short_time_forward_clock_actual_local_observation d hd D 2 (by norm_num)
  obtain ⟨R₂, K₂, c₂, hR₂, hK₂, hc₂, htr⟩ :=
    short_time_transpose_local_observation_of_graph_deps d hd D 2 (by norm_num)
  obtain ⟨K₃, hK₃, hobs⟩ := EndpointFiniteP.observation_bounds d D
  have hCd0 : 0 < Cd := lt_of_lt_of_le one_pos hCd
  set C : ℝ := Cd * 2 ^ N + K₁ + K₂ + 3 * K₃ + 1 with hC
  set b : ℝ := min c (min c₁ c₂) with hb
  have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  have hCdN : Cd * 2 ^ N ≤ C := by rw [hC]; linarith
  have hCdC : Cd ≤ C := le_trans (le_mul_of_one_le_right hCd0.le h2N) hCdN
  have hCpos : 0 < C := lt_of_lt_of_le hCd0 hCdC
  have hCdN0 : 0 ≤ Cd * 2 ^ N := by positivity
  have hK₁C : K₁ ≤ C := by rw [hC]; linarith
  have hK₂C : K₂ ≤ C := by rw [hC]; linarith
  have hK₃C : 3 * K₃ ≤ C := by rw [hC]; linarith
  have hb0 : 0 < b := lt_min hc (lt_min hc₁ hc₂)
  have hbc : b ≤ c := min_le_left _ _
  have hbc₁ : b ≤ c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hbc₂ : b ≤ c₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨max R₂ 4, Cd, b, C, N, le_trans hR₂ (le_max_left _ _), hCd0.le, hb0, hCpos, ?_⟩
  intro Q hQ β a μ ho P Pdag hP ν ζ hζ t
  have := reducedLaw_probability Q
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
  set E : ℝ := Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hpow1 : (1 : ℝ) ≤ (1 + (t : ℝ)) ^ N := one_le_pow₀ (by linarith)
  -- a constant below `C` is below the bound
  have hconst : ∀ K : ℝ, K ≤ C → K ≤ C * (1 + (t : ℝ)) ^ N * E := by
    intro K hK
    calc K ≤ C * 1 * 1 := by simpa using hK
      _ ≤ C * (1 + (t : ℝ)) ^ N * E := by gcongr
  -- the bound of the locality node is below the bound
  have hnode : Cd * (2 + (t : ℝ)) ^ N * Real.exp (Cd * ‖ζ‖ ^ 2 * (t : ℝ)) ≤
      C * (1 + (t : ℝ)) ^ N * E := by
    have h1 : (2 + (t : ℝ)) ^ N ≤ 2 ^ N * (1 + (t : ℝ)) ^ N := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) N
    have h2 : Real.exp (Cd * ‖ζ‖ ^ 2 * (t : ℝ)) ≤ E := by
      apply Real.exp_le_exp.mpr
      gcongr
    calc Cd * (2 + (t : ℝ)) ^ N * Real.exp (Cd * ‖ζ‖ ^ 2 * (t : ℝ))
        ≤ Cd * (2 ^ N * (1 + (t : ℝ)) ^ N) * E := by
          gcongr
      _ = (Cd * 2 ^ N) * (1 + (t : ℝ)) ^ N * E := by ring
      _ ≤ C * (1 + (t : ℝ)) ^ N * E := by gcongr
  obtain ⟨hβ, ha, hμ⟩ := hobs Q hQ β a μ ho.drift ho.coefficient ho.clock
  obtain ⟨G, _, hlong, hsize⟩ := hloc Q hQ β a μ ho.drift ho.coefficient ho.clock ζ
    (P ζ) (Pdag ζ) (hP.forward ζ) (hP.transpose ζ) ν
  constructor
  · rcases eq_or_lt_of_le ht0 with h0 | hpos
    · have ht : t = 0 := by exact_mod_cast h0.symm
      have h3 : ∀ᵐ ω ∂reducedLaw Q,
          ‖uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t ω‖ ≤ 3 * K₃ := by
        subst ht
        rcases ν with i | s
        · simp only [uncenteredEndpoint, (hP.forward ζ).1, ContinuousLinearMap.id_apply]
          filter_upwards [Lp.coeFn_add (β i) (ζ • a ⟨0, by omega⟩ i),
            Lp.coeFn_smul ζ (a ⟨0, by omega⟩ i), hβ i, ha ⟨0, by omega⟩ i]
            with ω h1 h2 h3 h4
          rw [h1, Pi.add_apply, h2, Pi.smul_apply]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul]
          nlinarith [norm_nonneg ζ, norm_nonneg ((a ⟨0, by omega⟩ i : FieldPair d → ℂ) ω)]
        · cases s
          · simp only [uncenteredEndpoint, (hP.forward ζ).1, ContinuousLinearMap.id_apply]
            filter_upwards [Lp.coeFn_smul ζ μ, hμ] with ω h1 h2
            rw [h1, Pi.smul_apply, norm_smul]
            nlinarith [norm_nonneg ζ, norm_nonneg ((μ : FieldPair d → ℂ) ω)]
          · simp only [uncenteredEndpoint, transposeEndpoint,
              (hP.transpose ζ).zero (hP.forward ζ), ContinuousLinearMap.id_apply]
            filter_upwards [hβ ⟨0, by omega⟩] with ω h
            linarith
      filter_upwards [h3] with ω h using h.trans (hconst _ hK₃C)
    · filter_upwards [hsize t hpos (by linarith)] with ω h
      exact ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h).trans hnode
  · intro n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    set ρ : ℝ := max R₂ 4 + n with hρ
    have hρn : (n : ℝ) ≤ ρ := by
      have : (0 : ℝ) ≤ max R₂ 4 := le_trans (by norm_num) (le_max_right _ _)
      linarith
    have hρ4 : 4 ≤ ρ := le_trans (le_max_right R₂ 4) (le_add_of_nonneg_right hn0)
    have hρR : R₂ ≤ ρ := le_trans (le_max_left R₂ 4) (le_add_of_nonneg_right hn0)
    have h1t : (0 : ℝ) < 1 + (t : ℝ) := by linarith
    -- it suffices to approximate almost surely
    suffices h : ∃ W : Lp ℂ 2 (reducedLaw Q), IsComplexLocalObservation Q ρ W ∧
        ∀ᵐ ω ∂reducedLaw Q,
          ‖uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t ω - W ω‖ ≤
            C * (1 + (t : ℝ)) ^ N * E * Real.exp (-(b * (n : ℝ) ^ 2 / (1 + (t : ℝ)))) by
      obtain ⟨W, hW, he⟩ := h
      refine ⟨W, hW, norm_le_of_ae_norm_le_reducedLaw Q _ (by positivity) ?_⟩
      filter_upwards [he, Lp.coeFn_sub
        (uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t) W] with ω h1 h2
      rwa [h2, Pi.sub_apply]
    rcases le_total (t : ℝ) 1 with ht1 | ht1
    · -- short times
      have hshort : ∀ K c' : ℝ, K ≤ C → 0 ≤ K → b ≤ c' →
          K * Real.exp (-c' * ρ ^ 2) ≤
            C * (1 + (t : ℝ)) ^ N * E * Real.exp (-(b * (n : ℝ) ^ 2 / (1 + (t : ℝ)))) := by
        intro K c' hK hK0 hc'
        have hexp : Real.exp (-c' * ρ ^ 2) ≤
            Real.exp (-(b * (n : ℝ) ^ 2 / (1 + (t : ℝ)))) := by
          apply Real.exp_le_exp.mpr
          have h1 : b * (n : ℝ) ^ 2 / (1 + (t : ℝ)) ≤ b * (n : ℝ) ^ 2 :=
            div_le_self (by positivity) (by linarith)
          have h2 : b * (n : ℝ) ^ 2 ≤ c' * ρ ^ 2 :=
            mul_le_mul hc' (pow_le_pow_left₀ hn0 hρn 2) (by positivity) (hb0.le.trans hc')
          linarith
        exact mul_le_mul (hconst K hK) hexp (Real.exp_pos _).le (by positivity)
      rcases ν with i | s
      · obtain ⟨V, hV, he⟩ := hfwd Q hQ β a μ ho.drift ho.coefficient ho.clock ζ hζ (P ζ)
          (hP.forward ζ) (.inl i) t ht1 ρ hρ4
        refine ⟨V, hV, ?_⟩
        filter_upwards [he] with ω h
        exact h.trans (hshort K₁ c₁ hK₁C hK₁.le hbc₁)
      · cases s
        · obtain ⟨V, hV, he⟩ := hfwd Q hQ β a μ ho.drift ho.coefficient ho.clock ζ hζ (P ζ)
            (hP.forward ζ) (.inr ()) t ht1 ρ hρ4
          refine ⟨V, hV, ?_⟩
          filter_upwards [he] with ω h
          have h' : ‖uncenteredEndpoint hd Q (.inr false) ζ (P ζ) (Pdag ζ) β a μ t ω - V ω‖ ≤
              K₁ * Real.exp (-c₁ * ρ ^ 2) := by
            simpa only [uncenteredEndpoint, Sum.elim_inr, map_smul] using h
          exact h'.trans (hshort K₁ c₁ hK₁C hK₁.le hbc₁)
        · obtain ⟨V, hV, he⟩ := htr Q hQ β ho.drift ζ hζ (P ζ) (Pdag ζ)
            (hP.forward ζ) (hP.transpose ζ) t ht1 ρ hρR
          refine ⟨V, hV, ?_⟩
          filter_upwards [he] with ω h
          exact h.trans (hshort K₂ c₂ hK₂C hK₂.le hbc₂)
    · -- long times
      have hs1 : √(t : ℝ) ≤ (t : ℝ) := by
        rw [Real.sqrt_le_left ht0]
        nlinarith
      have hρs : Cd * √(t : ℝ) ≤ ρ := le_trans hn hρn
      obtain ⟨U, _, hU, _, he, _⟩ := hlong t ht1 ρ hρs
      refine ⟨U, hU, ?_⟩
      filter_upwards [he] with ω h
      refine ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h).trans ?_
      have htpos : (0 : ℝ) < (t : ℝ) := by linarith
      have hsplit : Real.exp (Cd * ‖ζ‖ ^ 2 * (t : ℝ) - c * ρ ^ 2 / (t : ℝ)) ≤
          Real.exp (Cd * ‖ζ‖ ^ 2 * (t : ℝ)) *
            Real.exp (-(b * (n : ℝ) ^ 2 / (1 + (t : ℝ)))) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : b * (n : ℝ) ^ 2 / (1 + (t : ℝ)) ≤ c * ρ ^ 2 / (t : ℝ) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hbc (pow_le_pow_left₀ hn0 hρn 2) (by positivity) hc.le)
            htpos (by linarith)
        linarith
      calc Cd * (2 + (t : ℝ)) ^ N * Real.exp (Cd * ‖ζ‖ ^ 2 * (t : ℝ) - c * ρ ^ 2 / (t : ℝ))
          ≤ Cd * (2 + (t : ℝ)) ^ N * (Real.exp (Cd * ‖ζ‖ ^ 2 * (t : ℝ)) *
              Real.exp (-(b * (n : ℝ) ^ 2 / (1 + (t : ℝ))))) := by gcongr
        _ = (Cd * (2 + (t : ℝ)) ^ N * Real.exp (Cd * ‖ζ‖ ^ 2 * (t : ℝ))) *
              Real.exp (-(b * (n : ℝ) ^ 2 / (1 + (t : ℝ)))) := by ring
        _ ≤ _ := by gcongr

/-- The Gaussian average of the centered product of the evolved field with a bounded field,
local at unit distance, decays like `s ^ (-d / 4)`. -/
theorem exists_evolved_product_average_decay (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ (C : ℝ) (M : ℕ), 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
    ∀ P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsEvolutionPair hd Q P Pdag →
    ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 2 → ∀ t : ℝ≥0,
    ∀ f : Lp ℂ 2 (reducedLaw Q), IsComplexLocalObservation Q 1 f →
      (∀ᵐ ω ∂reducedLaw Q, ‖f ω‖ ≤ K) →
    ∀ H : Lp ℂ 2 (reducedLaw Q),
      (H : FieldPair d → ℂ) =ᵐ[reducedLaw Q]
        (fun ω => f ω * uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t ω) →
    ∀ s : ℝ, ∀ hs : 0 < s,
      ‖gaussianAverage hd Q s hs (centeredComplexLp Q H)‖ ≤
        C * (1 + (t : ℝ)) ^ M * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * s ^ (-(d : ℝ) / 4) := by
  obtain ⟨R₀, C₀, b, C, M, hR₀, hC₀, hb, hC, hloc⟩ := exists_evolved_field_locality d hd D
  have : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨A, hA, havg⟩ := gaussian_average_centered_of_local_approximants d D.ellipticity
    D.dependenceRange R₀ 1 b 2 C₀ (by linarith) zero_le_one hb le_rfl
  set C' : ℝ := A * (2 * K * C) + C + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  refine ⟨C', M + (d + 1), hC'pos, ?_⟩
  intro Q hQ β a μ ho P Pdag hP ν ζ hζ t f hf hfK H hH s hs
  have := reducedLaw_probability Q
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
  obtain ⟨hsup, happ⟩ := hloc Q hQ β a μ ho P Pdag hP ν ζ hζ t
  set V := uncenteredEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ t with hV
  set B : ℝ := C * (1 + (t : ℝ)) ^ M * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hHB : ∀ᵐ ω ∂reducedLaw Q, ‖H ω‖ ≤ K * B := by
    filter_upwards [hH, hfK, hsup] with ω h1 h2 h3
    rw [h1, norm_mul]
    exact mul_le_mul h2 h3 (norm_nonneg _) hK
  have hHapp : ∀ n : ℕ, C₀ * √(t : ℝ) ≤ n → ∃ U : Lp ℂ 2 (reducedLaw Q),
      IsComplexLocalObservation Q (R₀ + 1 * n) U ∧
      ‖H - U‖ ≤ K * B * Real.exp (-(b * (n : ℝ) ^ 2 / (1 + (t : ℝ)))) := by
    intro n hn
    obtain ⟨W, hW, hVW⟩ := happ n hn
    have hfm : MemLp (fun ω => f ω * W ω) 2 (reducedLaw Q) := by
      refine MemLp.of_le_mul (c := K) (Lp.memLp W)
        ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable W)) ?_
      filter_upwards [hfK] with ω h
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    refine ⟨hfm.toLp _, ?_, ?_⟩
    · rw [one_mul]
      have hfR : IsComplexLocalObservation Q (R₀ + n) f :=
        isComplexLocalObservation_mono
          (le_trans hR₀ (le_add_of_nonneg_right (Nat.cast_nonneg n))) hf
      obtain ⟨g, hg, hge⟩ := hfR
      obtain ⟨w, hw, hwe⟩ := hW
      refine ⟨fun ω => g ω * w ω, hg.mul hw, ?_⟩
      filter_upwards [hfm.coeFn_toLp, hge, hwe] with ω h1 h2 h3
      rw [h1, h2, h3]
    · have h1 : ‖H - hfm.toLp _‖ ≤ K * ‖V - W‖ := by
        apply Lp.norm_le_mul_norm_of_ae_le_mul
        filter_upwards [Lp.coeFn_sub H (hfm.toLp _), Lp.coeFn_sub V W, hH, hfm.coeFn_toLp, hfK]
          with ω e1 e2 e3 e4 h5
        rw [e1, e2, Pi.sub_apply, Pi.sub_apply, e3, e4, ← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
      calc ‖H - hfm.toLp _‖ ≤ K * ‖V - W‖ := h1
        _ ≤ K * (B * Real.exp (-(b * (n : ℝ) ^ 2 / (1 + (t : ℝ))))) :=
          mul_le_mul_of_nonneg_left hVW hK
        _ = _ := by ring
  have hfin : HasFiniteRange D.dependenceRange (reducedLaw Q) := reducedLaw_hasFiniteRange Q
  obtain ⟨_, hbound⟩ := havg hd Q hfin t (K * B) (K * B) ht0 (by positivity) (by positivity)
    H hHB hHapp s hs
  have hnorm : ‖gaussianAverage hd Q s hs (centeredComplexLp Q H)‖ ≤
      A * (1 + (t : ℝ)) ^ (((d : ℝ) + 1) / 2) * (K * B + K * B) * s ^ (-(d : ℝ) / 4) := by
    rw [Lp.norm_def]
    simpa only [ENNReal.ofReal_ofNat] using hbound
  refine hnorm.trans ?_
  have hpow : (1 + (t : ℝ)) ^ (((d : ℝ) + 1) / 2) ≤ (1 + (t : ℝ)) ^ (d + 1) := by
    rw [← Real.rpow_natCast (1 + (t : ℝ)) (d + 1)]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    push_cast
    linarith
  have hexp : Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) ≤ Real.exp (C' * ‖ζ‖ ^ 2 * (t : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have : C ≤ C' := by
      have : 0 ≤ A * (2 * K * C) := by positivity
      rw [hC']
      linarith
    gcongr
  have hs' : 0 ≤ s ^ (-(d : ℝ) / 4) := Real.rpow_nonneg hs.le _
  calc A * (1 + (t : ℝ)) ^ (((d : ℝ) + 1) / 2) * (K * B + K * B) * s ^ (-(d : ℝ) / 4)
      ≤ A * (1 + (t : ℝ)) ^ (d + 1) * (K * B + K * B) * s ^ (-(d : ℝ) / 4) := by
        gcongr
    _ = (A * (2 * K * C)) * ((1 + (t : ℝ)) ^ M * (1 + (t : ℝ)) ^ (d + 1)) *
          Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * s ^ (-(d : ℝ) / 4) := by
        rw [hB]; ring
    _ ≤ C' * (1 + (t : ℝ)) ^ (M + (d + 1)) * Real.exp (C' * ‖ζ‖ ^ 2 * (t : ℝ)) *
          s ^ (-(d : ℝ) / 4) := by
        rw [← pow_add]
        have : A * (2 * K * C) ≤ C' := by rw [hC']; linarith
        gcongr

end EinsteinFull.Dec19
