import EinsteinFull.StroockVaradhan.OccupationBound
import EinsteinFull.StroockVaradhan.LaplaceMarginal

/-!
# Uniqueness for diffusion matrices close to the identity

Let the diffusion matrix be uniformly continuous and within `ε` of the identity, the drift
bounded and measurable, and suppose the resolvent estimates hold at every `λ + n`. Two solutions
of the martingale problem with the same initial law have the same discounted occupation
functionals (Stroock–Varadhan, *Multidimensional Diffusion Processes*, Theorem 7.1.6): their
difference `D` satisfies `D g = D(B g)` with `B g = (L - ½Δ) R g`, `‖B g‖_p ≤ κ ‖g‖_p`, `κ < 1`,
and `|D F| ≤ 8 C∞ ‖F‖_p` by the occupation bound, so `D = 0`. Laplace inversion and the
marginal criterion give uniqueness of the law.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem toReal_eLpNorm_sum_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) {ι : Type*} (s : Finset ι)
    {f : ι → Vec d → ℝ} (hf : ∀ i, MemLp (f i) p volume) :
    MemLp (fun y => ∑ i ∈ s, f i y) p volume ∧
      (eLpNorm (fun y => ∑ i ∈ s, f i y) p volume).toReal ≤
        ∑ i ∈ s, (eLpNorm (f i) p volume).toReal := by
  refine ⟨memLp_finsetSum s fun i _ => hf i, ?_⟩
  have h1 : eLpNorm (fun y => ∑ i ∈ s, f i y) p volume ≤ ∑ i ∈ s, eLpNorm (f i) p volume := by
    have : (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by
      funext y
      simp
    rw [this]
    exact eLpNorm_sum_le hp1
  rw [← ENNReal.toReal_sum fun i _ => (hf i).eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => (hf i).eLpNorm_ne_top) h1

/-- The occupation bound for every bounded measurable `Lᵖ` function, from the resolvent
estimates. -/
theorem abs_occ_le_of_resolventFacts' {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}
    (h : BddCoef A b M) {μ : Measure (Vec d)} {P : Measure (Path d)}
    (hP : SolvesMPLaw (External.Draft.svGenerator A b) μ P) {lam : ℝ} (hlam : 0 < lam)
    {p q : ℝ≥0∞} [q.HolderConjugate p] (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {R : (Vec d → ℝ) → Vec d → ℝ} {Cinf C1 C2 : ℝ}
    (hR : ResolventFacts d lam p R Cinf C1 C2) (hCinf : 0 ≤ Cinf) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    {ε Λ₂ ω : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ y i j, |A y i j - (1 : Mat d) i j| ≤ ε)
    (hΛ₂ : 0 ≤ Λ₂) (hb : ∀ y i, |b y i| ≤ Λ₂) (hω0 : 0 ≤ ω)
    (hω : ∀ᶠ n in atTop, ∀ y z, ‖y - z‖ < mollScale n → ∀ i j, |A y i j - A z i j| ≤ ω)
    (hκ : (1 / 2 : ℝ) * (d * (d * ((ε + ω) * C2))) + d * (Λ₂ * C1) ≤ 3 / 4)
    {F : Vec d → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ y, |F y| ≤ C)
    (hFp : MemLp F p volume) :
    |occ P lam F| ≤ 4 * Cinf * (eLpNorm F p volume).toReal := by
  have := hP.1
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hK0 : 0 ≤ 4 * Cinf := by positivity
  have hK : ∀ G : Vec d → ℝ, Continuous G → HasCompactSupport G →
      |occ P lam G| ≤ 4 * Cinf * (eLpNorm G p volume).toReal := fun G hG hGc =>
    abs_occ_le_of_resolventFacts (q := q) h hP hlam hp1 hptop hR hCinf hC1 hC2 hε0 hε hΛ₂ hb hω0
      hω hκ hG hGc
  have hnull := fun N (hN : MeasurableSet N) (hN0 : volume N = 0) =>
    occ_indicator_null (P := P) hlam hp0 hptop hK hK0 hN hN0
  have hmoll : ∀ᶠ n in atTop, ∀ G : Vec d → ℝ, MemLp G p volume →
      |occ P lam (mollify n G)| ≤ 4 * Cinf * (eLpNorm G p volume).toReal := by
    filter_upwards [hω] with n hn
    exact fun G hG => abs_occ_mollify_le (q := q) h hP hlam hp1 hptop hR hCinf hC1 hC2 hε0 hε hΛ₂
      hb hω0 hn hκ hG
  exact abs_occ_le_of_memLp hlam hp1 hnull hmoll hF hC hFp

/-- The resolvent identity splits the occupation of a smooth function into the initial term and
the occupation of the perturbation `(L - ½Δ) R g`, whose `Lᵖ` norm is controlled. -/
theorem exists_resolvent_decomposition {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}
    (h : BddCoef A b M) {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {R : (Vec d → ℝ) → Vec d → ℝ} {Cinf C1 C2 : ℝ}
    (hR : ResolventFacts d lam p R Cinf C1 C2)
    {ε Λ₂ : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ y i j, |A y i j - (1 : Mat d) i j| ≤ ε)
    (hΛ₂ : 0 ≤ Λ₂) (hb : ∀ y i, |b y i| ≤ Λ₂)
    {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) :
    ∃ E : Vec d → ℝ, Measurable E ∧ (∃ C, ∀ y, |E y| ≤ C) ∧ MemLp E p volume ∧
      (eLpNorm E p volume).toReal ≤ ((1 / 2 : ℝ) * (d * (d * (ε * C2))) + d * (Λ₂ * C1)) *
        (eLpNorm g p volume).toReal ∧
      ∀ (μ : Measure (Vec d)) (P : Measure (Path d)),
        SolvesMPLaw (External.Draft.svGenerator A b) μ P →
          occ P lam g = ∫ y, R g y ∂μ + occ P lam E := by
  set N : ℝ := (eLpNorm g p volume).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  obtain ⟨m, hu⟩ := hR.boundedC2 g hg hgc
  have hm : 0 ≤ m := hu.nonneg
  set u := R g with hu_def
  let T2 : Fin d → Fin d → Vec d → ℝ := fun i j y =>
    (A y i j - (1 : Mat d) i j) * D2 u i j y
  let T1 : Fin d → Vec d → ℝ := fun i y => b y i * D1 u i y
  have hAm (i j : Fin d) : Measurable fun y => A y i j - (1 : Mat d) i j :=
    (h.Am i j).sub measurable_const
  have hT2m (i j : Fin d) : Measurable (T2 i j) :=
    (hAm i j).mul (hu.continuous_D2 i j).measurable
  have hT1m (i : Fin d) : Measurable (T1 i) := (h.bm i).mul (hu.continuous_D1 i).measurable
  have hT2b (i j : Fin d) (y : Vec d) : |T2 i j y| ≤ ε * m := by
    simp only [T2, abs_mul]
    exact mul_le_mul (hε y i j) (hu.abs_D2_le i j y) (abs_nonneg _) hε0
  have hT1b (i : Fin d) (y : Vec d) : |T1 i y| ≤ Λ₂ * m := by
    simp only [T1, abs_mul]
    exact mul_le_mul (hb y i) (hu.abs_D1_le i y) (abs_nonneg _) hΛ₂
  let E : Vec d → ℝ := fun y => (1 / 2 : ℝ) * ∑ i, ∑ j, T2 i j y + ∑ i, T1 i y
  have hEm : Measurable E := by
    refine (measurable_const.mul ?_).add ?_
    · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hT2m i j
    · exact Finset.measurable_sum _ fun i _ => hT1m i
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hEb : ∀ y, |E y| ≤ (1 / 2 : ℝ) * (d * (d * (ε * m))) + d * (Λ₂ * m) := by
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
  -- Lᵖ bounds
  have hT2Lp (i j : Fin d) : MemLp (T2 i j) p volume ∧
      (eLpNorm (T2 i j) p volume).toReal ≤ ε * (C2 * N) := by
    obtain ⟨h1, h2⟩ := memLp_toReal_eLpNorm_le (hR.memLp_D2 g hg hgc i j)
      (hT2m i j).aestronglyMeasurable hε0 (fun y => by
        simp only [T2, abs_mul]
        exact mul_le_mul_of_nonneg_right (hε y i j) (abs_nonneg _))
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (hR.D2_le g hg hgc i j) hε0)⟩
  have hT1Lp (i : Fin d) : MemLp (T1 i) p volume ∧
      (eLpNorm (T1 i) p volume).toReal ≤ Λ₂ * (C1 * N) := by
    obtain ⟨h1, h2⟩ := memLp_toReal_eLpNorm_le (hR.memLp_D1 g hg hgc i)
      (hT1m i).aestronglyMeasurable hΛ₂ (fun y => by
        simp only [T1, abs_mul]
        exact mul_le_mul_of_nonneg_right (hb y i) (abs_nonneg _))
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (hR.D1_le g hg hgc i) hΛ₂)⟩
  have hrow (i : Fin d) : MemLp (fun y => ∑ j, T2 i j y) p volume ∧
      (eLpNorm (fun y => ∑ j, T2 i j y) p volume).toReal ≤ d * (ε * (C2 * N)) := by
    obtain ⟨h1, h2⟩ := toReal_eLpNorm_sum_le hp1 Finset.univ (fun j => (hT2Lp i j).1)
    refine ⟨h1, h2.trans ?_⟩
    calc ∑ j, (eLpNorm (T2 i j) p volume).toReal ≤ ∑ _j : Fin d, ε * (C2 * N) :=
          Finset.sum_le_sum fun j _ => (hT2Lp i j).2
      _ = d * (ε * (C2 * N)) := by simp
  obtain ⟨hS2Lp, hS2n⟩ := toReal_eLpNorm_sum_le hp1 Finset.univ
    (f := fun i y => ∑ j, T2 i j y) (fun i => (hrow i).1)
  obtain ⟨hS1Lp, hS1n⟩ := toReal_eLpNorm_sum_le hp1 Finset.univ (fun i => (hT1Lp i).1)
  have hS2n' : (eLpNorm (fun y => ∑ i, ∑ j, T2 i j y) p volume).toReal ≤
      d * (d * (ε * (C2 * N))) := by
    refine hS2n.trans ?_
    calc ∑ i, (eLpNorm (fun y => ∑ j, T2 i j y) p volume).toReal
        ≤ ∑ _i : Fin d, d * (ε * (C2 * N)) := Finset.sum_le_sum fun i _ => (hrow i).2
      _ = d * (d * (ε * (C2 * N))) := by simp
  have hS1n' : (eLpNorm (fun y => ∑ i, T1 i y) p volume).toReal ≤ d * (Λ₂ * (C1 * N)) := by
    refine hS1n.trans ?_
    calc ∑ i, (eLpNorm (T1 i) p volume).toReal ≤ ∑ _i : Fin d, Λ₂ * (C1 * N) :=
          Finset.sum_le_sum fun i _ => (hT1Lp i).2
      _ = d * (Λ₂ * (C1 * N)) := by simp
  obtain ⟨hhalfLp, hhalfn⟩ := memLp_toReal_eLpNorm_le (F := fun y => (1 / 2 : ℝ) *
    ∑ i, ∑ j, T2 i j y) hS2Lp (by
      exact (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun j _ => hT2m i j)).aestronglyMeasurable)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (fun y => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
  have hELp : MemLp E p volume := hhalfLp.add hS1Lp
  have hEn : (eLpNorm E p volume).toReal ≤
      ((1 / 2 : ℝ) * (d * (d * (ε * C2))) + d * (Λ₂ * C1)) * N := by
    have hadd : eLpNorm E p volume ≤ eLpNorm (fun y => (1 / 2 : ℝ) * ∑ i, ∑ j, T2 i j y) p volume +
        eLpNorm (fun y => ∑ i, T1 i y) p volume := eLpNorm_add_le hp1
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hhalfLp.eLpNorm_ne_top,
      hS1Lp.eLpNorm_ne_top⟩) hadd
    rw [ENNReal.toReal_add hhalfLp.eLpNorm_ne_top hS1Lp.eLpNorm_ne_top] at h1
    calc (eLpNorm E p volume).toReal ≤ (1 / 2 : ℝ) * (d * (d * (ε * (C2 * N)))) +
          d * (Λ₂ * (C1 * N)) := by
          have := mul_le_mul_of_nonneg_left hS2n' (by norm_num : (0 : ℝ) ≤ 1 / 2)
          linarith
      _ = ((1 / 2 : ℝ) * (d * (d * (ε * C2))) + d * (Λ₂ * C1)) * N := by ring
  refine ⟨E, hEm, ⟨_, hEb⟩, hELp, hEn, fun μ P hP => ?_⟩
  have := hP.1
  have hdecomp (y : Vec d) : lam * u y - External.Draft.svGenerator A b u y = g y - E y := by
    have heq := hR.eq g hg hgc y
    have hLu : External.Draft.svGenerator A b u y =
        (1 / 2 : ℝ) * ∑ i, ∑ j, A y i j * D2 u i j y + ∑ i, b y i * D1 u i y := rfl
    have hδ : ∑ i, ∑ j, (A y i j - (1 : Mat d) i j) * D2 u i j y =
        ∑ i, ∑ j, A y i j * D2 u i j y - ∑ i, D2 u i i y := by
      simp only [sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [E, T2, T1]
    rw [hLu, hδ]
    rw [← hu_def] at heq
    linarith
  have hres := occ_resolvent h hP hu hlam
  obtain ⟨Cg, hCg⟩ := hg.continuous.bounded_above_of_compact_support hgc
  have hgb : ∀ y, |g y| ≤ max Cg ((1 / 2 : ℝ) * (d * (d * (ε * m))) + d * (Λ₂ * m)) :=
    fun y => ((by simpa only [Real.norm_eq_abs] using hCg y) : |g y| ≤ Cg).trans (le_max_left _ _)
  have hEb' : ∀ y, |E y| ≤ max Cg ((1 / 2 : ℝ) * (d * (d * (ε * m))) + d * (Λ₂ * m)) :=
    fun y => (hEb y).trans (le_max_right _ _)
  have h1 : occ P lam (fun y => lam * u y - External.Draft.svGenerator A b u y) =
      occ P lam (fun y => g y - E y) := by
    congr 1
    funext y
    exact hdecomp y
  rw [h1, occ_sub hg.continuous.measurable hEm hgb hEb' hlam] at hres
  linarith

end EinsteinFull.StroockVaradhan
