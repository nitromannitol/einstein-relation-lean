import EinsteinFull.Calculus.CLMarkovRestart
import MarkovProcess.Path.MeasureIdentification
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Uniqueness of martingale-problem laws from one-dimensional marginals

The martingale problem with a general initial law, in set-integral form, for compactly
supported smooth tests. Conditioning a solution on a past event at time `r` and restarting it
at `r` gives a solution from the conditioned position law. Consequently, if any two solutions
with the same initial law have the same one-dimensional marginals, then any two solutions with
the same initial law are equal (Ethier–Kurtz, *Markov Processes*, Theorem 4.4.2; Stroock–Varadhan,
*Multidimensional Diffusion Processes*, Theorem 6.2.3). The induction conditions on the first
time of a cylinder event, so no regular conditional distribution is needed.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The martingale problem with initial law `μ`, in set-integral form, for compactly supported
smooth tests. -/
def SolvesMPLaw (L : (Vec d → ℝ) → Vec d → ℝ) (μ : Measure (Vec d)) (P : Measure (Path d)) :
    Prop :=
  IsProbabilityMeasure P ∧ P.map (pathPosition 0) = μ ∧
    ∀ f : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ s t : ℝ≥0, s ≤ t → ∀ B : Set (Path d), MeasurableSet[pathFiltration d s] B →
        ∫ γ in B, (compensatedTest L f t γ - compensatedTest L f s γ) ∂P = 0

/-- The operator is bounded and measurable on every compactly supported smooth test. -/
def BoundedOnTests (L : (Vec d → ℝ) → Vec d → ℝ) : Prop :=
  ∀ f : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    Measurable (L f) ∧ ∃ C : ℝ, ∀ y, |L f y| ≤ C

theorem boundedOnTests_of_bddCoef {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}
    (h : BddCoef A b M) : BoundedOnTests (External.Draft.svGenerator A b) := fun f hf hc =>
  ⟨h.measurable_gen f, bounded_svGenerator A b h.Ab h.bb (contDiff_two_of_top hf) hc⟩

/-- A solution from a point solves the martingale problem with the Dirac initial law. -/
theorem solvesMPLaw_dirac_of_solves {L : (Vec d → ℝ) → Vec d → ℝ} {x : Vec d}
    {P : Measure (Path d)} (hP : SolvesMartingaleProblem L x P) :
    SolvesMPLaw L (Measure.dirac x) P := by
  obtain ⟨hprob, hstart, hf⟩ := hP
  refine ⟨hprob, ?_, fun f hf' hc s t hst B hB => ?_⟩
  · change Measure.map (fun γ : Path d => γ 0) P = _
    rw [Measure.map_congr (g := fun _ => x) hstart, Measure.map_const, measure_univ, one_smul]
  · obtain ⟨_, hint, hmart⟩ := hf f hf' hc
    rw [integral_sub (hint _).integrableOn (hint _).integrableOn, hmart.setIntegral_eq hst hB,
      sub_self]

/-- Under bounded measurable coefficients, the Dirac-law form is the frozen martingale
problem. -/
theorem solves_of_solvesMPLaw_dirac {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}
    (h : BddCoef A b M) {x : Vec d} {P : Measure (Path d)}
    (hP : SolvesMPLaw (External.Draft.svGenerator A b) (Measure.dirac x) P) :
    SolvesMartingaleProblem (External.Draft.svGenerator A b) x P := by
  obtain ⟨hprob, hstart, hf⟩ := hP
  apply solves_of_countableCond h
  refine ⟨hprob, ?_, fun u hu S T hST B hB => ?_⟩
  · rw [ae_iff]
    have h1 := congrArg (fun ν : Measure (Vec d) => ν {x}ᶜ) hstart
    simp only [Measure.map_apply (measurable_pathPosition 0)
      (measurableSet_singleton x).compl] at h1
    change P (pathPosition 0 ⁻¹' {x}ᶜ) = 0
    rw [h1, Measure.dirac_apply' x (measurableSet_singleton x).compl]
    simp
  · have hBS : MeasurableSet[pathFiltration d (MarkovProcess.DenseTime.castOrderEmbedding S)] B := by
      rw [pathFiltration_eq_canonical, ← cylSys_gen d S]
      exact MeasurableSpace.measurableSet_generateFrom hB
    exact hf u (tfam_test d u hu).1 (tfam_test d u hu).2 _ _
      (MarkovProcess.DenseTime.castOrderEmbedding.monotone hST) B hBS

/-- The law of a solution conditioned on an event `A` and restarted at time `r`. -/
noncomputable def tiltRestart (P : Measure (Path d)) (A : Set (Path d)) (r : ℝ≥0) :
    Measure (Path d) :=
  (P A)⁻¹ • (P.restrict A).map (restartPath r)

/-- Conditioning on a past event at time `r` and restarting at `r` preserves the martingale
problem, with the conditioned law of the position at time `r` as initial law. -/
theorem solvesMPLaw_tiltRestart {L : (Vec d → ℝ) → Vec d → ℝ} (hL : BoundedOnTests L)
    {μ : Measure (Vec d)} {P : Measure (Path d)} (hP : SolvesMPLaw L μ P) {r : ℝ≥0}
    {A : Set (Path d)} (hA : MeasurableSet[pathFiltration d r] A) (hpos : P A ≠ 0) :
    SolvesMPLaw L ((P A)⁻¹ • (P.restrict A).map (pathPosition r)) (tiltRestart P A r) := by
  have := hP.1
  have hAm : MeasurableSet A := (pathFiltration d).le r _ hA
  have htop : P A ≠ ∞ := measure_ne_top P A
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [tiltRestart, Measure.smul_apply, Measure.map_apply (measurable_restartPath r)
      MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hpos htop]
  · rw [tiltRestart, Measure.map_smul,
      Measure.map_map (measurable_pathPosition 0) (measurable_restartPath r)]
    have hcomp : pathPosition 0 ∘ restartPath r = pathPosition (d := d) r := by
      funext γ
      change γ (r + 0) = γ r
      rw [add_zero]
    rw [hcomp]
    exact (measurable_pathPosition 0).aemeasurable
  · intro f hf hc s t hst B hB
    obtain ⟨hLm, C, hC⟩ := hL f hf hc
    have hadapt := stronglyAdapted_compensatedTest_of_measurable L f hf.continuous hLm
    have hmeas (u : ℝ≥0) : Measurable (compensatedTest L f u) :=
      ((hadapt u).mono ((pathFiltration d).le u)).measurable
    have hBm : MeasurableSet B := (pathFiltration d).le s _ hB
    rw [tiltRestart, Measure.restrict_smul, integral_smul_measure,
      setIntegral_map (f := fun γ => compensatedTest L f t γ - compensatedTest L f s γ) hBm
        ((hmeas t).sub (hmeas s)).aestronglyMeasurable
        (measurable_restartPath r).aemeasurable,
      Measure.restrict_restrict ((measurable_restartPath r) hBm)]
    simp_rw [compensatedTest_restartPath_sub hLm hC r s t]
    have hE : MeasurableSet[pathFiltration d (r + s)] (restartPath r ⁻¹' B ∩ A) :=
      (measurableSet_restartPath_preimage r s hB).inter ((pathFiltration d).mono le_self_add _ hA)
    rw [hP.2.2 f hf hc (r + s) (r + t) (add_le_add le_rfl hst) _ hE, smul_zero]

/-- Cylinder events at increasing times have the same probability under any two solutions with
the same initial law, provided one-dimensional marginals are determined by the initial law. -/
theorem measure_cylinder_eq {L : (Vec d → ℝ) → Vec d → ℝ} (hL : BoundedOnTests L)
    (H : ∀ (μ : Measure (Vec d)) (P Q : Measure (Path d)), SolvesMPLaw L μ P →
      SolvesMPLaw L μ Q → ∀ t, P.map (pathPosition t) = Q.map (pathPosition t)) :
    ∀ (n : ℕ) (s : Fin n → ℝ≥0), Monotone s → ∀ B : Fin n → Set (Vec d),
      (∀ k, MeasurableSet (B k)) → ∀ (μ : Measure (Vec d)) (P Q : Measure (Path d)),
        SolvesMPLaw L μ P → SolvesMPLaw L μ Q →
          P {γ | ∀ k, γ (s k) ∈ B k} = Q {γ | ∀ k, γ (s k) ∈ B k} := by
  intro n
  induction n with
  | zero =>
    intro s _ B _ μ P Q hP hQ
    have := hP.1
    have := hQ.1
    have hu : {γ : Path d | ∀ k : Fin 0, γ (s k) ∈ B k} = Set.univ := by
      ext γ
      simp
    rw [hu, measure_univ, measure_univ]
  | succ n ih =>
    intro s hs B hB μ P Q hP hQ
    have := hP.1
    have := hQ.1
    set r := s 0 with hr
    set A : Set (Path d) := pathPosition r ⁻¹' B 0 with hAdef
    have hA : MeasurableSet[pathFiltration d r] A := by
      rw [pathFiltration_eq_canonical]
      exact MarkovProcess.ContinuousPath.measurable_coordinateProcess_canonicalFiltration
        (alpha := Vec d) r (hB 0)
    have hAm : MeasurableSet A := (pathFiltration d).le r _ hA
    have hAP : P A = Q A := by
      have h1 := congrArg (fun ν : Measure (Vec d) => ν (B 0)) (H μ P Q hP hQ r)
      simp only [Measure.map_apply (measurable_pathPosition r) (hB 0)] at h1
      exact h1
    set E' : Set (Path d) := {η | ∀ k : Fin n, η (s k.succ - r) ∈ B k.succ} with hE'def
    have hE'm : MeasurableSet E' := by
      have : E' = ⋂ k : Fin n, pathPosition (s k.succ - r) ⁻¹' B k.succ := by
        ext η
        simp [E', pathPosition]
      rw [this]
      exact MeasurableSet.iInter fun k => measurable_pathPosition _ (hB k.succ)
    have hE : {γ : Path d | ∀ k, γ (s k) ∈ B k} = A ∩ restartPath r ⁻¹' E' := by
      have hadd (k : Fin n) : r + (s k.succ - r) = s k.succ :=
        add_tsub_cancel_of_le (hs (Fin.zero_le _))
      ext γ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, restartPath_apply,
        Fin.forall_fin_succ, A, E', pathPosition, hadd]
      exact Iff.rfl
    rw [hE]
    by_cases h0 : P A = 0
    · have hQ0 : Q A = 0 := hAP ▸ h0
      rw [measure_mono_null Set.inter_subset_left h0,
        measure_mono_null Set.inter_subset_left hQ0]
    · have hQ0 : Q A ≠ 0 := hAP ▸ h0
      have hmuP := solvesMPLaw_tiltRestart hL hP hA h0
      have hmuQ := solvesMPLaw_tiltRestart hL hQ hA hQ0
      have hinit : (P A)⁻¹ • (P.restrict A).map (pathPosition r) =
          (Q A)⁻¹ • (Q.restrict A).map (pathPosition r) := by
        rw [hAP, ← Measure.restrict_map (measurable_pathPosition r) (hB 0),
          ← Measure.restrict_map (measurable_pathPosition r) (hB 0), H μ P Q hP hQ r]
      rw [hinit] at hmuP
      have hs' : Monotone fun k : Fin n => s k.succ - r := fun i j hij =>
        tsub_le_tsub_right (hs (Fin.succ_le_succ_iff.mpr hij)) r
      have key := ih (fun k => s k.succ - r) hs' (fun k => B k.succ) (fun k => hB k.succ)
        _ _ _ hmuP hmuQ
      change tiltRestart P A r E' = tiltRestart Q A r E' at key
      simp only [tiltRestart, Measure.smul_apply, Measure.map_apply (measurable_restartPath r)
        hE'm, Measure.restrict_apply ((measurable_restartPath r) hE'm), smul_eq_mul, hAP] at key
      rw [ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr (measure_ne_top Q A))
        (ENNReal.inv_ne_top.mpr hQ0)] at key
      rw [Set.inter_comm, key]

/-- If any two solutions with the same initial law have the same one-dimensional marginals,
then any two solutions with the same initial law are equal. -/
theorem eq_of_forall_marginal_eq {L : (Vec d → ℝ) → Vec d → ℝ} (hL : BoundedOnTests L)
    (H : ∀ (μ : Measure (Vec d)) (P Q : Measure (Path d)), SolvesMPLaw L μ P →
      SolvesMPLaw L μ Q → ∀ t, P.map (pathPosition t) = Q.map (pathPosition t))
    {μ : Measure (Vec d)} {P Q : Measure (Path d)} (hP : SolvesMPLaw L μ P)
    (hQ : SolvesMPLaw L μ Q) : P = Q := by
  classical
  have := hP.1
  have := hQ.1
  let : StandardBorelSpace (MarkovProcess.ContinuousPath (Vec d)) :=
    MarkovProcess.ContinuousPath.standardBorelSpace_borel
  apply MarkovProcess.Measure.map_denseRestriction_injective (alpha := Vec d)
  let D := MarkovProcess.ContinuousPath.denseRestriction (alpha := Vec d)
  have hD : Measurable D := MarkovProcess.ContinuousPath.measurable_denseRestriction
  have hfd (J : Finset MarkovProcess.DenseTime) :
      P.map (fun γ => J.restrict (D γ)) = Q.map (fun γ => J.restrict (D γ)) := by
    have hm : Measurable (fun γ : Path d => J.restrict (D γ)) :=
      (Finset.measurable_restrict J).comp hD
    refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
    · rintro _ ⟨B, hB, rfl⟩
      rw [Measure.map_apply hm (MeasurableSet.univ_pi fun i => hB i (Set.mem_univ i)),
        Measure.map_apply hm (MeasurableSet.univ_pi fun i => hB i (Set.mem_univ i))]
      let e := J.orderIsoOfFin rfl
      have hpre : (fun γ : Path d => J.restrict (D γ)) ⁻¹' Set.univ.pi B =
          {γ : Path d | ∀ k : Fin J.card,
            γ (MarkovProcess.DenseTime.castOrderEmbedding (e k)) ∈ B (e k)} := by
        ext γ
        simp only [Set.mem_preimage, Set.mem_univ_pi, Finset.restrict, Set.mem_ofPred_eq]
        constructor
        · intro h k
          exact h (e k)
        · intro h q
          obtain ⟨k, rfl⟩ := e.surjective q
          exact h k
      rw [hpre]
      exact measure_cylinder_eq hL H J.card
        (fun k => MarkovProcess.DenseTime.castOrderEmbedding (e k))
        (fun i j hij => MarkovProcess.DenseTime.castOrderEmbedding.monotone (e.monotone hij))
        (fun k => B (e k)) (fun k => hB (e k) (Set.mem_univ _)) μ P Q hP hQ
    · rw [Measure.map_apply hm MeasurableSet.univ, Measure.map_apply hm MeasurableSet.univ,
        Set.preimage_univ, measure_univ, measure_univ]
  have hp := ProbabilityTheory.isProjectiveLimit_map (P := P) hD.aemeasurable
  have hq := ProbabilityTheory.isProjectiveLimit_map (P := Q) hD.aemeasurable
  change IsProjectiveLimit (P.map D) (fun J => P.map (fun γ => J.restrict (D γ))) at hp
  change IsProjectiveLimit (Q.map D) (fun J => Q.map (fun γ => J.restrict (D γ))) at hq
  simp_rw [hfd] at hp
  exact hp.unique hq

end EinsteinFull.StroockVaradhan
