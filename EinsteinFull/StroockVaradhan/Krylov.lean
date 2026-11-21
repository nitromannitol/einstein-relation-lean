import EinsteinFull.StroockVaradhan.Occupation

/-!
# An occupation bound for diffusion matrices close to the identity

Let `R` be the resolvent of `½ Δ` at `λ > 0` on compactly supported smooth functions, with the
`Lᵖ` bounds `|R g| ≤ C∞ ‖g‖_p`, `‖∂ R g‖_p ≤ C₁ ‖g‖_p`, `‖∂² R g‖_p ≤ C₂ ‖g‖_p`, commuting with
mollification. If the diffusion matrix `a` is within `ε` of the identity and uniformly continuous,
the drift is bounded by `Λ₂`, and `½ d² (ε + ω) C₂ + d Λ₂ C₁ ≤ ¾`, then every solution of the
martingale problem satisfies `|∫₀^∞ e^{-λ t} E F(X_t ⋆ φ) dt| ≤ 4 C∞ ‖F‖_p` for the mollifier `φ`
of a scale on which the oscillation of `a` is at most `ω`.

The argument (Stroock–Varadhan, *Multidimensional Diffusion Processes*, Section 7.1, Krylov's
estimate) is a self-improvement: the a priori bound `|occ(F ⋆ φ)| ≤ ‖φ‖_q ‖F‖_p / λ` is
improved by the resolvent identity applied to `R (g ⋆ φ)`, the commutator of `a` with
mollification being controlled by its oscillation on the scale of the mollifier.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- Properties of the resolvent of `½ Δ` at `λ` on compactly supported smooth functions. -/
structure ResolventFacts (d : ℕ) (lam : ℝ) (p : ℝ≥0∞) (R : (Vec d → ℝ) → Vec d → ℝ)
    (Cinf C1 C2 : ℝ) : Prop where
  boundedC2 : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
    ∃ m, BoundedC2 m (R g)
  eq : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ x,
    lam * R g x - (1 / 2 : ℝ) * ∑ i, D2 (R g) i i x = g x
  sup_le : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ x,
    |R g x| ≤ Cinf * (eLpNorm g p volume).toReal
  memLp_D1 : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ j,
    MemLp (D1 (R g) j) p volume
  D1_le : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ j,
    (eLpNorm (D1 (R g) j) p volume).toReal ≤ C1 * (eLpNorm g p volume).toReal
  memLp_D2 : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ i j,
    MemLp (D2 (R g) i j) p volume
  D2_le : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ i j,
    (eLpNorm (D2 (R g) i j) p volume).toReal ≤ C2 * (eLpNorm g p volume).toReal
  mollify_R : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ n,
    R (mollify n g) = mollify n (R g)
  mollify_D1 : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ n j,
    D1 (R (mollify n g)) j = mollify n (D1 (R g) j)
  mollify_D2 : ∀ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∀ n i j,
    D2 (R (mollify n g)) i j = mollify n (D2 (R g) i j)

section Helpers

theorem BoundedC2.continuous_D1 {u : Vec d → ℝ} {m : ℝ} (hu : BoundedC2 m u) (j : Fin d) :
    Continuous (D1 u j) := by
  have h1 : Continuous (fderiv ℝ u) := hu.1.continuous_fderiv (by simp)
  exact h1.clm_apply continuous_const

theorem BoundedC2.continuous_D2 {u : Vec d → ℝ} {m : ℝ} (hu : BoundedC2 m u) (i j : Fin d) :
    Continuous (D2 u i j) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ u z (unitVector j)) :=
    (hu.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  exact (h1.continuous_fderiv (by simp)).clm_apply continuous_const

/-- A pointwise bound by a multiple of an `Lᵖ` function gives the corresponding norm bound. -/
theorem memLp_toReal_eLpNorm_le {F G : Vec d → ℝ} {p : ℝ≥0∞} (hG : MemLp G p volume)
    (hF : AEStronglyMeasurable F volume) {c : ℝ} (hc : 0 ≤ c) (hFG : ∀ x, |F x| ≤ c * |G x|) :
    MemLp F p volume ∧ (eLpNorm F p volume).toReal ≤ c * (eLpNorm G p volume).toReal := by
  have hle : ∀ᵐ x ∂volume, ‖F x‖ ≤ c * ‖G x‖ :=
    Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hFG x
  refine ⟨hG.of_le_mul hF hle, ?_⟩
  have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hF hle p
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top)
    h1).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

/-- Mollifications of `Lᵖ` functions are continuous and bounded by Hölder's inequality. -/
theorem mollify_memLp_facts {p q : ℝ≥0∞} [q.HolderConjugate p] (hp1 : 1 ≤ p)
    {F : Vec d → ℝ} (hF : MemLp F p volume) (n : ℕ) :
    Continuous (mollify n F) ∧ ∀ x, |mollify n F x| ≤
      (eLpNorm (moll d n) q volume).toReal * (eLpNorm F p volume).toReal := by
  refine ⟨(hasCompactSupport_moll n).continuous_convolution_left _ (continuous_moll n)
    (hF.locallyIntegrable hp1), fun x => ?_⟩
  have hmoll : MemLp (moll d n) q volume :=
    (continuous_moll n).memLp_of_hasCompactSupport (hasCompactSupport_moll n)
  have h := enorm_mollify_le (p := p) (q := q) hF.aestronglyMeasurable n x
  rw [← Real.norm_eq_abs, ← toReal_enorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hmoll.eLpNorm_ne_top hF.eLpNorm_ne_top) h

theorem mollify_sub {p q : ℝ≥0∞} [q.HolderConjugate p] {F G : Vec d → ℝ}
    (hF : MemLp F p volume) (hG : MemLp G p volume) (n : ℕ) :
    mollify n F = mollify n G + mollify n (F - G) := by
  have hmoll : MemLp (moll d n) q volume :=
    (continuous_moll n).memLp_of_hasCompactSupport (hasCompactSupport_moll n)
  have h1 : ConvolutionExists (moll d n) G (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    ConvolutionExists.of_memLp_memLp _ hmoll hG
  have h2 : ConvolutionExists (moll d n) (F - G) (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    ConvolutionExists.of_memLp_memLp _ hmoll (hF.sub hG)
  have h := h1.distrib_add h2
  simp only [add_sub_cancel] at h
  exact h

theorem toReal_eLpNorm_le_add_sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) {F g : Vec d → ℝ}
    (hF : MemLp F p volume) (hg : MemLp g p volume) :
    (eLpNorm g p volume).toReal ≤ (eLpNorm F p volume).toReal +
      (eLpNorm (F - g) p volume).toReal := by
  have h : eLpNorm g p volume ≤ eLpNorm F p volume + eLpNorm (F - g) p volume := by
    have := eLpNorm_sub_le (μ := volume) (f := F) (g := F - g) hp1
    simpa only [sub_sub_cancel] using this
  rw [← ENNReal.toReal_add hF.eLpNorm_ne_top (hF.sub hg).eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hF.eLpNorm_ne_top,
    (hF.sub hg).eLpNorm_ne_top⟩) h

end Helpers

/-- The improvement step for a compactly supported smooth function. -/
theorem abs_occ_mollify_smooth_le {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}
    (h : BddCoef A b M) {μ : Measure (Vec d)} {P : Measure (Path d)}
    (hP : SolvesMPLaw (External.Draft.svGenerator A b) μ P) {lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} {R : (Vec d → ℝ) → Vec d → ℝ} {Cinf C1 C2 : ℝ}
    (hR : ResolventFacts d lam p R Cinf C1 C2)
    {ε Λ₂ ω : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ y i j, |A y i j - (1 : Mat d) i j| ≤ ε)
    (hΛ₂ : 0 ≤ Λ₂) (hb : ∀ y i, |b y i| ≤ Λ₂) (hω0 : 0 ≤ ω) {n : ℕ}
    (hω : ∀ y z, ‖y - z‖ < mollScale n → ∀ i j, |A y i j - A z i j| ≤ ω)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ F : Vec d → ℝ, MemLp F p volume →
      |occ P lam (mollify n F)| ≤ B * (eLpNorm F p volume).toReal)
    {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) :
    |occ P lam (mollify n g)| ≤ (Cinf + B * ((1 / 2 : ℝ) * (d * (d * ((ε + ω) * C2))) +
      d * (Λ₂ * C1))) * (eLpNorm g p volume).toReal := by
  have := hP.1
  have hμ : IsProbabilityMeasure μ := by
    rw [← hP.2.1]
    constructor
    rw [Measure.map_apply (measurable_pathPosition 0) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  set L := External.Draft.svGenerator A b with hL
  set N : ℝ := (eLpNorm g p volume).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hhs : ContDiff ℝ (⊤ : ℕ∞) (mollify n g) := contDiff_mollify hg.continuous n
  have hhc : HasCompactSupport (mollify n g) := hasCompactSupport_mollify hgc n
  set u := R (mollify n g) with hu_def
  obtain ⟨m, hu⟩ := hR.boundedC2 _ hhs hhc
  obtain ⟨m', hg'⟩ := hR.boundedC2 g hg hgc
  have hm' : 0 ≤ m' := hg'.nonneg
  have hm : 0 ≤ m := hu.nonneg
  -- the pieces
  let G : Fin d → Fin d → Vec d → ℝ := fun i j => D2 (R g) i j
  let H : Fin d → Vec d → ℝ := fun i => D1 (R g) i
  have hGc (i j : Fin d) : Continuous (G i j) := hg'.continuous_D2 i j
  have hHc (i : Fin d) : Continuous (H i) := hg'.continuous_D1 i
  have hGb (i j : Fin d) (y : Vec d) : |G i j y| ≤ m' := hg'.abs_D2_le i j y
  have hHb (i : Fin d) (y : Vec d) : |H i y| ≤ m' := hg'.abs_D1_le i y
  have hGLp (i j : Fin d) : MemLp (G i j) p volume := hR.memLp_D2 g hg hgc i j
  have hHLp (i : Fin d) : MemLp (H i) p volume := hR.memLp_D1 g hg hgc i
  have hD2u (i j : Fin d) : D2 u i j = mollify n (G i j) := hR.mollify_D2 g hg hgc n i j
  have hD1u (i : Fin d) : D1 u i = mollify n (H i) := hR.mollify_D1 g hg hgc n i
  have hAm (i j : Fin d) : Measurable fun y => A y i j - (1 : Mat d) i j :=
    (h.Am i j).sub measurable_const
  have hAb (i j : Fin d) (y : Vec d) : |A y i j - (1 : Mat d) i j| ≤ ε := hε y i j
  have hbm (i : Fin d) : Measurable fun y => b y i := h.bm i
  -- the error term of the generator
  let T2 : Fin d → Fin d → Vec d → ℝ := fun i j y =>
    (A y i j - (1 : Mat d) i j) * D2 u i j y
  let T1 : Fin d → Vec d → ℝ := fun i y => b y i * D1 u i y
  have hT2m (i j : Fin d) : Measurable (T2 i j) :=
    (hAm i j).mul (hu.continuous_D2 i j).measurable
  have hT1m (i : Fin d) : Measurable (T1 i) := (hbm i).mul (hu.continuous_D1 i).measurable
  have hT2b (i j : Fin d) (y : Vec d) : |T2 i j y| ≤ ε * m := by
    simp only [T2, abs_mul]
    exact mul_le_mul (hAb i j y) (hu.abs_D2_le i j y) (abs_nonneg _) hε0
  have hT1b (i : Fin d) (y : Vec d) : |T1 i y| ≤ Λ₂ * m := by
    simp only [T1, abs_mul]
    exact mul_le_mul (hb y i) (hu.abs_D1_le i y) (abs_nonneg _) hΛ₂
  let E : Vec d → ℝ := fun y => (1 / 2 : ℝ) * ∑ i, ∑ j, T2 i j y + ∑ i, T1 i y
  have hdecomp (y : Vec d) : lam * u y - L u y = mollify n g y - E y := by
    have heq := hR.eq _ hhs hhc y
    have hLu : L u y = (1 / 2 : ℝ) * ∑ i, ∑ j, A y i j * D2 u i j y + ∑ i, b y i * D1 u i y :=
      rfl
    have hδ : ∑ i, ∑ j, (A y i j - (1 : Mat d) i j) * D2 u i j y =
        ∑ i, ∑ j, A y i j * D2 u i j y - ∑ i, D2 u i i y := by
      simp only [sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [E, T2, T1]
    rw [hLu, hδ]
    rw [← hu_def] at heq
    linarith
  -- bounded measurability bookkeeping
  have hsm : Measurable (mollify n g) := hhs.continuous.measurable
  obtain ⟨Cs, hCs⟩ := hhs.continuous.bounded_above_of_compact_support hhc
  have hsb : ∀ y, |mollify n g y| ≤ Cs := fun y => by simpa only [Real.norm_eq_abs] using hCs y
  have hEm : Measurable E := by
    refine (measurable_const.mul ?_).add ?_
    · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hT2m i j
    · exact Finset.measurable_sum _ fun i _ => hT1m i
  set CE : ℝ := (1 / 2 : ℝ) * (d * (d * (ε * m))) + d * (Λ₂ * m) with hCE
  have hEb : ∀ y, |E y| ≤ CE := by
    intro y
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |∑ j, T2 i j y| ≤ ∑ _i : Fin d, (d * (ε * m)) := by
            refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ j, |T2 i j y| ≤ ∑ _j : Fin d, (ε * m) :=
                  Finset.sum_le_sum fun j _ => hT2b i j y
              _ = d * (ε * m) := by simp
        _ = d * (d * (ε * m)) := by simp
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |T1 i y| ≤ ∑ _i : Fin d, (Λ₂ * m) := Finset.sum_le_sum fun i _ => hT1b i y
        _ = d * (Λ₂ * m) := by simp
  -- the resolvent identity
  have hres := occ_resolvent h hP hu hlam
  have hsplit : occ P lam (mollify n g) = ∫ y, u y ∂μ + occ P lam E := by
    have h1 : occ P lam (fun y => lam * u y - L u y) =
        occ P lam (fun y => mollify n g y - E y) := by
      congr 1
      funext y
      exact hdecomp y
    have hCmax : ∀ y, |mollify n g y| ≤ max Cs CE := fun y => (hsb y).trans (le_max_left _ _)
    have hEmax : ∀ y, |E y| ≤ max Cs CE := fun y => (hEb y).trans (le_max_right _ _)
    rw [h1, occ_sub hsm hEm hCmax hEmax hlam] at hres
    linarith
  -- the initial term
  have hRg : ∀ x, |R g x| ≤ Cinf * N := hR.sup_le g hg hgc
  have hub : ∀ x, |u x| ≤ Cinf * N := by
    intro x
    rw [hu_def, hR.mollify_R g hg hgc n]
    exact abs_mollify_le hRg n x
  have hinit : |∫ y, u y ∂μ| ≤ Cinf * N := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := Cinf * N)
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hub y)).trans ?_
    simp
  -- bounds of the double and single sums
  have hS2b (y : Vec d) : |∑ i, ∑ j, T2 i j y| ≤ d * (d * (ε * m)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j, T2 i j y| ≤ ∑ _i : Fin d, (d * (ε * m)) := by
          refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j, |T2 i j y| ≤ ∑ _j : Fin d, (ε * m) :=
                Finset.sum_le_sum fun j _ => hT2b i j y
            _ = d * (ε * m) := by simp
      _ = d * (d * (ε * m)) := by simp
  have hS1b (y : Vec d) : |∑ i, T1 i y| ≤ d * (Λ₂ * m) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |T1 i y| ≤ ∑ _i : Fin d, (Λ₂ * m) := Finset.sum_le_sum fun i _ => hT1b i y
      _ = d * (Λ₂ * m) := by simp
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hK1 : 0 ≤ d * (d * (ε * m)) := by positivity
  have hK2 : 0 ≤ d * (Λ₂ * m) := by positivity
  have hS2m : Measurable fun y => ∑ i, ∑ j, T2 i j y :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hT2m i j
  have hS1m : Measurable fun y => ∑ i, T1 i y := Finset.measurable_sum _ fun i _ => hT1m i
  have hoccE : occ P lam E = (1 / 2 : ℝ) * ∑ i, ∑ j, occ P lam (T2 i j) +
      ∑ i, occ P lam (T1 i) := by
    have hhalf : ∀ y, |(1 / 2 : ℝ) * ∑ i, ∑ j, T2 i j y| ≤
        d * (d * (ε * m)) + d * (Λ₂ * m) := fun y => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith [hS2b y, abs_nonneg (∑ i, ∑ j, T2 i j y)]
    have hone : ∀ y, |∑ i, T1 i y| ≤ d * (d * (ε * m)) + d * (Λ₂ * m) := fun y => by
      linarith [hS1b y]
    have h1 := occ_add (P := P) (F := fun y => (1 / 2 : ℝ) * ∑ i, ∑ j, T2 i j y)
      (G := fun y => ∑ i, T1 i y) (measurable_const.mul hS2m) hS1m hhalf hone hlam
    have h2 : occ P lam (fun y => ∑ i, ∑ j, T2 i j y) = ∑ i, ∑ j, occ P lam (T2 i j) := by
      rw [occ_finset_sum (P := P) Finset.univ (F := fun i y => ∑ j, T2 i j y)
        (fun i => Finset.measurable_sum _ fun j _ => hT2m i j) (C := d * (ε * m))
        (fun i y => (Finset.abs_sum_le_sum_abs _ _).trans (by
          calc ∑ j, |T2 i j y| ≤ ∑ _j : Fin d, (ε * m) :=
                Finset.sum_le_sum fun j _ => hT2b i j y
            _ = d * (ε * m) := by simp)) hlam]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact occ_finset_sum Finset.univ (fun j => hT2m i j) (fun j y => hT2b i j y) hlam
    have h3 : occ P lam (fun y => ∑ i, T1 i y) = ∑ i, occ P lam (T1 i) :=
      occ_finset_sum Finset.univ hT1m hT1b hlam
    change occ P lam (fun y => (1 / 2 : ℝ) * ∑ i, ∑ j, T2 i j y + ∑ i, T1 i y) = _
    rw [h1, occ_const_mul, h2, h3]
  -- the second-order terms
  have hT2occ (i j : Fin d) : |occ P lam (T2 i j)| ≤ B * ((ε + ω) * C2) * N := by
    set Aδ : Vec d → ℝ := fun y => A y i j - (1 : Mat d) i j with hAδ
    have hAGm : Measurable fun z => Aδ z * G i j z := (hAm i j).mul (hGc i j).measurable
    have hAGb : ∀ z, |Aδ z * G i j z| ≤ ε * m' := fun z => by
      rw [abs_mul]
      exact mul_le_mul (hAb i j z) (hGb i j z) (abs_nonneg _) hε0
    set c : Vec d → ℝ := fun y => Aδ y * mollify n (G i j) y -
      mollify n (fun z => Aδ z * G i j z) y with hc
    have hcm : Measurable c :=
      ((hAm i j).mul (continuous_mollify (hGc i j).measurable (hGb i j) n).measurable).sub
        (continuous_mollify hAGm hAGb n).measurable
    have hcb : ∀ y, |c y| ≤ ε * m' + ε * m' := fun y => by
      refine (abs_sub _ _).trans (add_le_add ?_ (abs_mollify_le hAGb n y))
      rw [abs_mul]
      exact mul_le_mul (hAb i j y) (abs_mollify_le (hGb i j) n y) (abs_nonneg _) hε0
    have hmAG : ∀ y, |mollify n (fun z => Aδ z * G i j z) y| ≤ ε * m' + ε * m' :=
      fun y => (abs_mollify_le hAGb n y).trans (by linarith [mul_nonneg hε0 hm'])
    have hT2eq : T2 i j = fun y => mollify n (fun z => Aδ z * G i j z) y + c y := by
      funext y
      simp only [T2, hc, hD2u i j]
      ring
    have hsum : occ P lam (T2 i j) = occ P lam (mollify n (fun z => Aδ z * G i j z)) +
        occ P lam c := by
      rw [hT2eq]
      exact occ_add (continuous_mollify hAGm hAGb n).measurable hcm hmAG hcb hlam
    -- the mollified product
    obtain ⟨hAGLp, hAGnorm⟩ := memLp_toReal_eLpNorm_le (hGLp i j) hAGm.aestronglyMeasurable hε0
      (fun z => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hAb i j z) (abs_nonneg _))
    have hG2 := hR.D2_le g hg hgc i j
    have hfirst : |occ P lam (mollify n (fun z => Aδ z * G i j z))| ≤ B * (ε * C2) * N := by
      refine (hB _ hAGLp).trans ?_
      calc B * (eLpNorm (fun z => Aδ z * G i j z) p volume).toReal
          ≤ B * (ε * (C2 * N)) := by
            gcongr
            exact hAGnorm.trans (mul_le_mul_of_nonneg_left hG2 hε0)
        _ = B * (ε * C2) * N := by ring
    -- the commutator
    have hGa : Measurable fun z => |G i j z| := continuous_abs.measurable.comp (hGc i j).measurable
    have hGab : ∀ z, |(fun z => |G i j z|) z| ≤ m' := fun z => by simpa using hGb i j z
    obtain ⟨hGaLp, hGanorm⟩ := memLp_toReal_eLpNorm_le (F := fun z => |G i j z|) (hGLp i j)
      hGa.aestronglyMeasurable zero_le_one (fun z => by simp)
    have hcomm : ∀ y, |c y| ≤ ω * mollify n (fun z => |G i j z|) y := fun y =>
      abs_mul_mollify_sub_le (hAm i j) (hGc i j).measurable (hAb i j) (hGb i j)
        (fun y z hyz => by
          have := hω y z hyz i j
          simpa [hAδ, sub_sub_sub_cancel_right] using this) y
    have hmGa : ∀ y, |ω * mollify n (fun z => |G i j z|) y| ≤ ω * m' := fun y => by
      rw [abs_mul, abs_of_nonneg hω0]
      exact mul_le_mul_of_nonneg_left (abs_mollify_le hGab n y) hω0
    have habsc : ∀ y, |(fun y => |c y|) y| ≤ ε * m' + ε * m' := fun y => by simpa using hcb y
    have hmax1 : ∀ y, |(fun y => |c y|) y| ≤ max (ε * m' + ε * m') (ω * m') :=
      fun y => (habsc y).trans (le_max_left _ _)
    have hmax2 : ∀ y, |ω * mollify n (fun z => |G i j z|) y| ≤ max (ε * m' + ε * m') (ω * m') :=
      fun y => (hmGa y).trans (le_max_right _ _)
    have hsecond : |occ P lam c| ≤ B * (ω * C2) * N := by
      refine (abs_occ_le_occ_abs hcm hcb hlam).trans ?_
      refine (occ_mono (F := fun y => |c y|)
        (G := fun y => ω * mollify n (fun z => |G i j z|) y) (continuous_abs.measurable.comp hcm)
        (measurable_const.mul (continuous_mollify hGa hGab n).measurable) hmax1 hmax2
        hcomm hlam).trans ?_
      rw [occ_const_mul]
      calc ω * occ P lam (mollify n fun z => |G i j z|)
          ≤ ω * |occ P lam (mollify n fun z => |G i j z|)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hω0
        _ ≤ ω * (B * (eLpNorm (fun z => |G i j z|) p volume).toReal) :=
            mul_le_mul_of_nonneg_left (hB _ hGaLp) hω0
        _ ≤ ω * (B * (1 * (C2 * N))) := by
            gcongr
            exact hGanorm.trans (mul_le_mul_of_nonneg_left hG2 zero_le_one)
        _ = B * (ω * C2) * N := by ring
    rw [hsum]
    calc |occ P lam (mollify n (fun z => Aδ z * G i j z)) + occ P lam c|
        ≤ |occ P lam (mollify n (fun z => Aδ z * G i j z))| + |occ P lam c| := abs_add_le _ _
      _ ≤ B * (ε * C2) * N + B * (ω * C2) * N := add_le_add hfirst hsecond
      _ = B * ((ε + ω) * C2) * N := by ring
  -- the drift terms
  have hT1occ (i : Fin d) : |occ P lam (T1 i)| ≤ Λ₂ * (B * (C1 * N)) := by
    have hHa : Measurable fun z => |H i z| := continuous_abs.measurable.comp (hHc i).measurable
    have hHab : ∀ z, |(fun z => |H i z|) z| ≤ m' := fun z => by simpa using hHb i z
    obtain ⟨hHaLp, hHanorm⟩ := memLp_toReal_eLpNorm_le (F := fun z => |H i z|) (hHLp i)
      hHa.aestronglyMeasurable zero_le_one (fun z => by simp)
    have hH1 := hR.D1_le g hg hgc i
    have hle : ∀ y, |T1 i y| ≤ Λ₂ * mollify n (fun z => |H i z|) y := fun y => by
      simp only [T1, hD1u i, abs_mul]
      exact mul_le_mul (hb y i) (abs_mollify_le_mollify_abs (hHc i).measurable (hHb i) n y)
        (abs_nonneg _) hΛ₂
    have hT1a : ∀ y, |(fun y => |T1 i y|) y| ≤ max (Λ₂ * m) (Λ₂ * m') := fun y => by
      simpa using (hT1b i y).trans (le_max_left _ _)
    have hT1c : ∀ y, |Λ₂ * mollify n (fun z => |H i z|) y| ≤ max (Λ₂ * m) (Λ₂ * m') :=
      fun y => by
        rw [abs_mul, abs_of_nonneg hΛ₂]
        exact (mul_le_mul_of_nonneg_left (abs_mollify_le hHab n y) hΛ₂).trans (le_max_right _ _)
    refine (abs_occ_le_occ_abs (hT1m i) (hT1b i) hlam).trans ?_
    refine (occ_mono (F := fun y => |T1 i y|)
      (G := fun y => Λ₂ * mollify n (fun z => |H i z|) y) (continuous_abs.measurable.comp (hT1m i))
      (measurable_const.mul (continuous_mollify hHa hHab n).measurable) hT1a hT1c hle hlam).trans ?_
    rw [occ_const_mul]
    calc Λ₂ * occ P lam (mollify n fun z => |H i z|)
        ≤ Λ₂ * |occ P lam (mollify n fun z => |H i z|)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hΛ₂
      _ ≤ Λ₂ * (B * (eLpNorm (fun z => |H i z|) p volume).toReal) :=
          mul_le_mul_of_nonneg_left (hB _ hHaLp) hΛ₂
      _ ≤ Λ₂ * (B * (C1 * N)) := by
          gcongr
          exact hHanorm.trans (by linarith)
  -- assembly
  have hEbound : |occ P lam E| ≤ B * ((1 / 2 : ℝ) * (d * (d * ((ε + ω) * C2))) +
      d * (Λ₂ * C1)) * N := by
    rw [hoccE]
    have hA2 : |∑ i, ∑ j, occ P lam (T2 i j)| ≤ d * (d * (B * ((ε + ω) * C2) * N)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |∑ j, occ P lam (T2 i j)| ≤ ∑ _i : Fin d, (d * (B * ((ε + ω) * C2) * N)) := by
            refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ j, |occ P lam (T2 i j)| ≤ ∑ _j : Fin d, (B * ((ε + ω) * C2) * N) :=
                  Finset.sum_le_sum fun j _ => hT2occ i j
              _ = d * (B * ((ε + ω) * C2) * N) := by simp
        _ = d * (d * (B * ((ε + ω) * C2) * N)) := by simp
    have hA1 : |∑ i, occ P lam (T1 i)| ≤ d * (Λ₂ * (B * (C1 * N))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |occ P lam (T1 i)| ≤ ∑ _i : Fin d, (Λ₂ * (B * (C1 * N))) :=
            Finset.sum_le_sum fun i _ => hT1occ i
        _ = d * (Λ₂ * (B * (C1 * N))) := by simp
    calc |(1 / 2 : ℝ) * ∑ i, ∑ j, occ P lam (T2 i j) + ∑ i, occ P lam (T1 i)|
        ≤ (1 / 2 : ℝ) * |∑ i, ∑ j, occ P lam (T2 i j)| + |∑ i, occ P lam (T1 i)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * (d * (d * (B * ((ε + ω) * C2) * N))) + d * (Λ₂ * (B * (C1 * N))) := by
          gcongr
      _ = B * ((1 / 2 : ℝ) * (d * (d * ((ε + ω) * C2))) + d * (Λ₂ * C1)) * N := by ring
  rw [hsplit]
  calc |∫ y, u y ∂μ + occ P lam E| ≤ |∫ y, u y ∂μ| + |occ P lam E| := abs_add_le _ _
    _ ≤ Cinf * N + B * ((1 / 2 : ℝ) * (d * (d * ((ε + ω) * C2))) + d * (Λ₂ * C1)) * N :=
        add_le_add hinit hEbound
    _ = _ := by ring

/-- The improvement step for all `Lᵖ` functions. -/
theorem abs_occ_mollify_le_improve {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}
    (h : BddCoef A b M) {μ : Measure (Vec d)} {P : Measure (Path d)}
    (hP : SolvesMPLaw (External.Draft.svGenerator A b) μ P) {lam : ℝ} (hlam : 0 < lam)
    {p q : ℝ≥0∞} [q.HolderConjugate p] (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {R : (Vec d → ℝ) → Vec d → ℝ} {Cinf C1 C2 : ℝ}
    (hR : ResolventFacts d lam p R Cinf C1 C2) (hCinf : 0 ≤ Cinf) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    {ε Λ₂ ω : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ y i j, |A y i j - (1 : Mat d) i j| ≤ ε)
    (hΛ₂ : 0 ≤ Λ₂) (hb : ∀ y i, |b y i| ≤ Λ₂) (hω0 : 0 ≤ ω) {n : ℕ}
    (hω : ∀ y z, ‖y - z‖ < mollScale n → ∀ i j, |A y i j - A z i j| ≤ ω)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ F : Vec d → ℝ, MemLp F p volume →
      |occ P lam (mollify n F)| ≤ B * (eLpNorm F p volume).toReal)
    {F : Vec d → ℝ} (hF : MemLp F p volume) :
    |occ P lam (mollify n F)| ≤ (Cinf + B * ((1 / 2 : ℝ) * (d * (d * ((ε + ω) * C2))) +
      d * (Λ₂ * C1))) * (eLpNorm F p volume).toReal := by
  have := hP.1
  set K : ℝ := Cinf + B * ((1 / 2 : ℝ) * (d * (d * ((ε + ω) * C2))) + d * (Λ₂ * C1)) with hK
  have hK0 : 0 ≤ K := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    positivity
  set Bq : ℝ := (eLpNorm (moll d n) q volume).toReal with hBq
  have hBq0 : 0 ≤ Bq := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun η hη => ?_
  set η' : ℝ := η / (K + Bq / lam + 1) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨g, hg, hgc, hFg⟩ := exists_contDiff_eLpNorm_sub_le hptop hp1 hF
    (ENNReal.ofReal_pos.mpr hη'0).ne'
  have hgLp : MemLp g p volume := hg.continuous.memLp_of_hasCompactSupport hgc
  have hFgLp : MemLp (F - g) p volume := hF.sub hgLp
  have hFgr : (eLpNorm (F - g) p volume).toReal ≤ η' := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFg
    rwa [ENNReal.toReal_ofReal hη'0.le] at this
  obtain ⟨hc1, hb1⟩ := mollify_memLp_facts (q := q) hp1 hgLp n
  obtain ⟨hc2, hb2⟩ := mollify_memLp_facts (q := q) hp1 hFgLp n
  have hsplit := mollify_sub (q := q) hF hgLp n
  set C' : ℝ := Bq * (eLpNorm g p volume).toReal + Bq * (eLpNorm (F - g) p volume).toReal
  have hb1' : ∀ x, |mollify n g x| ≤ C' := fun x => by
    have := hb1 x
    have : 0 ≤ Bq * (eLpNorm (F - g) p volume).toReal := mul_nonneg hBq0 ENNReal.toReal_nonneg
    linarith
  have hb2' : ∀ x, |mollify n (F - g) x| ≤ C' := fun x => by
    have := hb2 x
    have : 0 ≤ Bq * (eLpNorm g p volume).toReal := mul_nonneg hBq0 ENNReal.toReal_nonneg
    linarith
  have hocc : occ P lam (mollify n F) = occ P lam (mollify n g) + occ P lam (mollify n (F - g)) := by
    have h1 := occ_add (P := P) hc1.measurable hc2.measurable hb1' hb2' hlam
    rw [← h1, hsplit]
    rfl
  have hsmooth := abs_occ_mollify_smooth_le h hP hlam hR hε0 hε hΛ₂ hb hω0 hω hB0 hB hg hgc
  have hrest : |occ P lam (mollify n (F - g))| ≤ Bq * η' / lam := by
    refine (abs_occ_le (C := Bq * η') (fun x => (hb2 x).trans ?_) hlam)
    exact mul_le_mul_of_nonneg_left hFgr hBq0
  have hgF := toReal_eLpNorm_le_add_sub hp1 hF hgLp
  rw [hocc]
  calc |occ P lam (mollify n g) + occ P lam (mollify n (F - g))|
      ≤ |occ P lam (mollify n g)| + |occ P lam (mollify n (F - g))| := abs_add_le _ _
    _ ≤ K * (eLpNorm g p volume).toReal + Bq * η' / lam := add_le_add hsmooth hrest
    _ ≤ K * ((eLpNorm F p volume).toReal + η') + Bq * η' / lam := by
        gcongr
        linarith
    _ = K * (eLpNorm F p volume).toReal + η' * (K + Bq / lam) := by ring
    _ ≤ K * (eLpNorm F p volume).toReal + η := by
        gcongr
        rw [hη', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [hη]

/-- The occupation bound for mollified `Lᵖ` functions. -/
theorem abs_occ_mollify_le {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}
    (h : BddCoef A b M) {μ : Measure (Vec d)} {P : Measure (Path d)}
    (hP : SolvesMPLaw (External.Draft.svGenerator A b) μ P) {lam : ℝ} (hlam : 0 < lam)
    {p q : ℝ≥0∞} [q.HolderConjugate p] (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {R : (Vec d → ℝ) → Vec d → ℝ} {Cinf C1 C2 : ℝ}
    (hR : ResolventFacts d lam p R Cinf C1 C2) (hCinf : 0 ≤ Cinf) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    {ε Λ₂ ω : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ y i j, |A y i j - (1 : Mat d) i j| ≤ ε)
    (hΛ₂ : 0 ≤ Λ₂) (hb : ∀ y i, |b y i| ≤ Λ₂) (hω0 : 0 ≤ ω) {n : ℕ}
    (hω : ∀ y z, ‖y - z‖ < mollScale n → ∀ i j, |A y i j - A z i j| ≤ ω)
    (hκ : (1 / 2 : ℝ) * (d * (d * ((ε + ω) * C2))) + d * (Λ₂ * C1) ≤ 3 / 4)
    {F : Vec d → ℝ} (hF : MemLp F p volume) :
    |occ P lam (mollify n F)| ≤ 4 * Cinf * (eLpNorm F p volume).toReal := by
  have := hP.1
  set Bq : ℝ := (eLpNorm (moll d n) q volume).toReal with hBq
  have hBq0 : 0 ≤ Bq := ENNReal.toReal_nonneg
  have hiter : ∀ k : ℕ, ∀ F : Vec d → ℝ, MemLp F p volume →
      |occ P lam (mollify n F)| ≤ (4 * Cinf + (3 / 4 : ℝ) ^ k * (Bq / lam)) *
        (eLpNorm F p volume).toReal := by
    intro k
    induction k with
    | zero =>
      intro F hF
      obtain ⟨hc, hbd⟩ := mollify_memLp_facts (q := q) hp1 hF n
      refine (abs_occ_le hbd hlam).trans ?_
      rw [pow_zero, one_mul]
      have hN : 0 ≤ (eLpNorm F p volume).toReal := ENNReal.toReal_nonneg
      calc Bq * (eLpNorm F p volume).toReal / lam = Bq / lam * (eLpNorm F p volume).toReal := by
            ring
        _ ≤ (4 * Cinf + Bq / lam) * (eLpNorm F p volume).toReal := by
            gcongr
            linarith
    | succ k ih =>
      intro F hF
      have hBk0 : 0 ≤ 4 * Cinf + (3 / 4 : ℝ) ^ k * (Bq / lam) := by positivity
      refine (abs_occ_mollify_le_improve (q := q) h hP hlam hp1 hptop hR hCinf hC1 hC2 hε0 hε hΛ₂ hb hω0
        hω hBk0 ih hF).trans ?_
      have hN : 0 ≤ (eLpNorm F p volume).toReal := ENNReal.toReal_nonneg
      refine mul_le_mul_of_nonneg_right ?_ hN
      calc Cinf + (4 * Cinf + (3 / 4 : ℝ) ^ k * (Bq / lam)) *
            ((1 / 2 : ℝ) * (d * (d * ((ε + ω) * C2))) + d * (Λ₂ * C1))
          ≤ Cinf + (4 * Cinf + (3 / 4 : ℝ) ^ k * (Bq / lam)) * (3 / 4) := by gcongr
        _ = 4 * Cinf + (3 / 4 : ℝ) ^ (k + 1) * (Bq / lam) := by ring
  have hlim : Tendsto (fun k : ℕ => (4 * Cinf + (3 / 4 : ℝ) ^ k * (Bq / lam)) *
      (eLpNorm F p volume).toReal) atTop (𝓝 ((4 * Cinf + 0 * (Bq / lam)) *
        (eLpNorm F p volume).toReal)) := by
    refine Tendsto.mul_const _ (tendsto_const_nhds.add (Tendsto.mul_const _ ?_))
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have := ge_of_tendsto' hlim fun k => hiter k F hF
  simpa using this

/-- Krylov's occupation bound for continuous compactly supported functions. -/
theorem abs_occ_le_of_resolventFacts {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}
    (h : BddCoef A b M) {μ : Measure (Vec d)} {P : Measure (Path d)}
    (hP : SolvesMPLaw (External.Draft.svGenerator A b) μ P) {lam : ℝ} (hlam : 0 < lam)
    {p q : ℝ≥0∞} [q.HolderConjugate p] (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {R : (Vec d → ℝ) → Vec d → ℝ} {Cinf C1 C2 : ℝ}
    (hR : ResolventFacts d lam p R Cinf C1 C2) (hCinf : 0 ≤ Cinf) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    {ε Λ₂ ω : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ y i j, |A y i j - (1 : Mat d) i j| ≤ ε)
    (hΛ₂ : 0 ≤ Λ₂) (hb : ∀ y i, |b y i| ≤ Λ₂) (hω0 : 0 ≤ ω)
    (hω : ∀ᶠ n in atTop, ∀ y z, ‖y - z‖ < mollScale n → ∀ i j, |A y i j - A z i j| ≤ ω)
    (hκ : (1 / 2 : ℝ) * (d * (d * ((ε + ω) * C2))) + d * (Λ₂ * C1) ≤ 3 / 4)
    {F : Vec d → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F) :
    |occ P lam F| ≤ 4 * Cinf * (eLpNorm F p volume).toReal := by
  have := hP.1
  have hFLp : MemLp F p volume := hF.memLp_of_hasCompactSupport hFc
  obtain ⟨C, hC⟩ := hF.bounded_above_of_compact_support hFc
  have hC' : ∀ y, |F y| ≤ C := fun y => by simpa only [Real.norm_eq_abs] using hC y
  have huc : UniformContinuous F := hFc.uniformContinuous_of_continuous hF
  have hconv : Tendsto (fun n => occ P lam (mollify n F)) atTop (𝓝 (occ P lam F)) := by
    refine tendsto_occ (fun n => (continuous_mollify hF.measurable hC' n).measurable)
      (fun n y => abs_mollify_le hC' n y) (fun y => ?_) hlam
    refine Metric.tendsto_atTop.mpr fun η hη => ?_
    obtain ⟨N, hN⟩ := (eventually_abs_mollify_sub_le huc (half_pos hη)).exists_forall_of_atTop
    exact ⟨N, fun n hn => by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hN n hn y) (half_lt_self hη)⟩
  refine le_of_tendsto hconv.abs ?_
  filter_upwards [hω] with n hn
  exact abs_occ_mollify_le (q := q) h hP hlam hp1 hptop hR hCinf hC1 hC2 hε0 hε hΛ₂ hb hω0 hn hκ hFLp

end EinsteinFull.StroockVaradhan
