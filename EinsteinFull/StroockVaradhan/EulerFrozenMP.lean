import EinsteinFull.StroockVaradhan.EulerMP
import Mathlib.MeasureTheory.Function.Floor

/-!
# The frozen martingale problem of the Euler scheme

Along the `k`-th Euler path the generator at time `u` is frozen at the last grid position
`ξ_{i(u)}`, `i(u) = min k ⌊u / h⌋`. For every `s ≤ t` and every past event `B` at time `s`,
`∫_B (f(X_t) - f(X_s) - ∫ₛᵗ L_{ξ_{i(u)}} f(X_u) du) dW = 0`: on windows inside one step this is the
frozen identity of `EulerMP`, the frozen generator along the path agrees with the one of the
window except at the right end point, and the identity is additive over consecutive windows.
Since the Euler path is adapted, the same identity holds for its law along its own path
filtration, with the generator frozen at `η(τ_{i(u)})` (`setIntegral_euler_law`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ} {h : ℝ≥0} {σ : Vec d → Mat d} {β : Vec d → Vec d}

/-- The index of the last grid time before `u`, capped at `k`. -/
noncomputable def eulerIndex (h : ℝ≥0) (k : ℕ) (u : ℝ) : ℕ := min k ⌊u / h⌋₊

theorem measurable_eulerIndex (h : ℝ≥0) (k : ℕ) : Measurable (eulerIndex h k) :=
  (measurable_of_countable fun n : ℕ => min k n).comp
    (Nat.measurable_floor.comp (measurable_id.div_const _))

theorem eulerIndex_of_mem (hh : 0 < h) {j k : ℕ} (hjk : j < k) {u : ℝ}
    (h1 : (((j : ℝ≥0) * h : ℝ≥0) : ℝ) ≤ u) (h2 : u < ((((j + 1 : ℕ) : ℝ≥0) * h : ℝ≥0) : ℝ)) :
    eulerIndex h k u = j := by
  have hh' : (0 : ℝ) < h := hh
  have hfl : ⌊u / h⌋₊ = j := by
    push_cast at h1 h2
    rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) h1) hh'.le)]
    constructor
    · rw [le_div_iff₀ hh']
      exact h1
    · rw [div_lt_iff₀ hh']
      exact h2
  rw [eulerIndex, hfl, min_eq_right hjk.le]

theorem eulerIndex_of_ge (hh : 0 < h) {k : ℕ} {u : ℝ} (h1 : (((k : ℝ≥0) * h : ℝ≥0) : ℝ) ≤ u) :
    eulerIndex h k u = k := by
  have hh' : (0 : ℝ) < h := hh
  push_cast at h1
  have hk : k ≤ ⌊u / h⌋₊ := by
    rw [Nat.le_floor_iff (div_nonneg (le_trans (by positivity) h1) hh'.le), le_div_iff₀ hh']
    exact h1
  rw [eulerIndex, min_eq_left hk]

theorem eulerIndex_le_floor (h : ℝ≥0) (k : ℕ) (u : ℝ) : eulerIndex h k u ≤ ⌊u / h⌋₊ :=
  min_le_right _ _

/-- The frozen generator along the Euler path. -/
noncomputable def eulerGenAlong (h : ℝ≥0) (σ : Vec d → Mat d) (β : Vec d → Vec d) (k : ℕ)
    (x : Vec d) (f : Vec d → ℝ) (γ : Path d) (u : ℝ) : ℝ :=
  frozenGen σ β (eulerNode h σ β (eulerIndex h k u) x γ) f (eulerPath h σ β k x γ u.toNNReal)

theorem measurable_eulerGenAlong (hσ : Measurable σ) (hβ : Measurable β) (k : ℕ) (x : Vec d)
    {f : Vec d → ℝ} {m : ℝ} (hf : BoundedC2 m f) :
    Measurable fun p : Path d × ℝ => eulerGenAlong h σ β k x f p.1 p.2 := by
  have hN : Measurable fun q : Path d × ℕ => eulerNode h σ β q.2 x q.1 :=
    measurable_from_prod_countable_left fun j =>
      (measurable_eulerNode hσ hβ j x).mono ((pathFiltration d).le _) le_rfl
  have hXm : Measurable (eulerPath h σ β k x) := measurable_eulerPath hσ hβ k x
  have e : (fun p : Path d × ℝ => eulerGenAlong h σ β k x f p.1 p.2) =
      (fun q : Vec d × Vec d => frozenGen σ β q.1 f q.2) ∘ (fun p : Path d × ℝ =>
        ((fun q : Path d × ℕ => eulerNode h σ β q.2 x q.1) (p.1, eulerIndex h k p.2),
          eulerPath h σ β k x p.1 p.2.toNNReal)) := rfl
  rw [e]
  exact (measurable_frozenGen hσ hβ hf).comp ((hN.comp (measurable_fst.prodMk
    ((measurable_eulerIndex h k).comp measurable_snd))).prodMk
    (continuous_eval.measurable.comp ((hXm.comp measurable_fst).prodMk
      (measurable_real_toNNReal.comp measurable_snd))))

/-- On a window inside one step the frozen generator along the path is the one of the window. -/
theorem setIntegral_euler_along_window {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ} (hσb : ∀ y i j, |σ y i j| ≤ Mσ)
    (hβb : ∀ y i, |β y i| ≤ Mβ) (hh : 0 < h) {j k : ℕ} (hjk : j ≤ k) (x : Vec d)
    {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) {s t : ℝ≥0}
    (hjs : (j : ℝ≥0) * h ≤ s) (hst : s ≤ t) (ht : j < k → t ≤ ((j + 1 : ℕ) : ℝ≥0) * h)
    {B : Set (Path d)} (hB : MeasurableSet[pathFiltration d s] B) :
    ∫ γ in B, (f (eulerPath h σ β k x γ t) - f (eulerPath h σ β k x γ s) -
      ∫ u in Ioc (s : ℝ) t, eulerGenAlong h σ β k x f γ u) ∂W = 0 := by
  have hBm : MeasurableSet B := (pathFiltration d).le s _ hB
  have hjs' : ((((j : ℝ≥0) * h : ℝ≥0)) : ℝ) ≤ s := NNReal.coe_le_coe.mpr hjs
  have hcongr : ∀ γ : Path d, ∫ u in Ioc (s : ℝ) t, eulerGenAlong h σ β k x f γ u =
      ∫ u in Ioc (s : ℝ) t, frozenGen σ β (eulerNode h σ β j x γ) f
        (eulerPath h σ β k x γ u.toNNReal) := by
    intro γ
    have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ ((((j + 1 : ℕ) : ℝ≥0) * h : ℝ≥0) : ℝ) := by
      rw [ae_iff]
      simp
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hne] with u hu hmem
    have hidx : eulerIndex h k u = j := by
      rcases hjk.lt_or_eq with hlt | heq
      · refine eulerIndex_of_mem hh hlt (hjs'.trans hmem.1.le) ?_
        exact lt_of_le_of_ne (hmem.2.trans (NNReal.coe_le_coe.mpr (ht hlt))) hu
      · subst heq
        exact eulerIndex_of_ge hh (hjs'.trans hmem.1.le)
    simp only [eulerGenAlong, hidx]
  have e : ∫ γ in B, (f (eulerPath h σ β k x γ t) - f (eulerPath h σ β k x γ s) -
      ∫ u in Ioc (s : ℝ) t, eulerGenAlong h σ β k x f γ u) ∂W =
      ∫ γ in B, (f (eulerPath h σ β k x γ t) - f (eulerPath h σ β k x γ s) -
        ∫ u in Ioc (s : ℝ) t, frozenGen σ β (eulerNode h σ β j x γ) f
          (eulerPath h σ β k x γ u.toNNReal)) ∂W :=
    setIntegral_congr_fun hBm fun γ _ => by rw [hcongr γ]
  rw [e]
  exact setIntegral_euler_window hW hσ hβ hσb hβb hjk x hf hc hjs hst ht hB

/-- The frozen martingale identity of the Euler scheme on every interval. -/
theorem setIntegral_euler_along {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ} (hσb : ∀ y i j, |σ y i j| ≤ Mσ)
    (hβb : ∀ y i, |β y i| ≤ Mβ) (hh : 0 < h) (k : ℕ) (x : Vec d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) {s t : ℝ≥0} (hst : s ≤ t)
    {B : Set (Path d)} (hB : MeasurableSet[pathFiltration d s] B) :
    ∫ γ in B, (f (eulerPath h σ β k x γ t) - f (eulerPath h σ β k x γ s) -
      ∫ u in Ioc (s : ℝ) t, eulerGenAlong h σ β k x f γ u) ∂W = 0 := by
  have := hW.1
  obtain ⟨m, hm⟩ := (allDerivBounded_of_hasCompactSupport hf hc).boundedC2
  set K : ℝ := ((1 / 2) * (d * (d * (d * (Mσ * Mσ)))) + d * Mβ) * m with hK
  have hAb : ∀ γ u, |eulerGenAlong h σ β k x f γ u| ≤ K := fun γ u =>
    abs_frozenGen_le hσb hβb hm _ _
  have hAm := measurable_eulerGenAlong (h := h) hσ hβ k x hm
  have hXm : Measurable (eulerPath h σ β k x) := measurable_eulerPath hσ hβ k x
  have hfb : ∀ y, |f y| ≤ m := hm.abs_le
  have hAm' : Measurable (Function.uncurry (eulerGenAlong h σ β k x f)) := hAm
  have hAsec : ∀ γ : Path d, Measurable fun u : ℝ => eulerGenAlong h σ β k x f γ u := fun γ =>
    hAm'.of_uncurry_left
  have hAon : ∀ (γ : Path d) (a b : ℝ),
      IntegrableOn (fun u : ℝ => eulerGenAlong h σ β k x f γ u) (Ioc a b) := fun γ a b =>
    (integrable_const K).mono' (hAsec γ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hAb γ u)
  have hTI : ∀ (E : Set (Path d)) (a b : ℝ), a ≤ b →
      IntegrableOn (fun γ : Path d => ∫ u in Ioc a b, eulerGenAlong h σ β k x f γ u) E W := by
    intro E a b hab
    have hsm : StronglyMeasurable fun γ : Path d =>
        ∫ u in Ioc a b, eulerGenAlong h σ β k x f γ u :=
      hAm.stronglyMeasurable.integral_prod_right'
    refine ((integrable_const (K * (b - a))).mono' hsm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun γ => ?_)).integrableOn
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc a b)
      (f := fun u => eulerGenAlong h σ β k x f γ u) (C := K) measure_Ioc_lt_top
      (fun u _ => by rw [Real.norm_eq_abs]; exact hAb γ u)
    rwa [Real.volume_real_Ioc_of_le hab] at h1
  have hFI : ∀ (E : Set (Path d)) (r : ℝ≥0),
      IntegrableOn (fun γ : Path d => f (eulerPath h σ β k x γ r)) E W := fun E r => by
    have hmr : Measurable fun γ : Path d => f (eulerPath h σ β k x γ r) :=
      hf.continuous.measurable.comp ((continuous_eval_const r).measurable.comp hXm)
    exact ((integrable_const m).mono' hmr.aestronglyMeasurable
      (Filter.Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact hfb _)).integrableOn
  -- additivity over consecutive intervals
  have hadd : ∀ {a r b : ℝ≥0} {E : Set (Path d)}, a ≤ r → r ≤ b →
      ∫ γ in E, (f (eulerPath h σ β k x γ r) - f (eulerPath h σ β k x γ a) -
        ∫ u in Ioc (a : ℝ) r, eulerGenAlong h σ β k x f γ u) ∂W = 0 →
      ∫ γ in E, (f (eulerPath h σ β k x γ b) - f (eulerPath h σ β k x γ r) -
        ∫ u in Ioc (r : ℝ) b, eulerGenAlong h σ β k x f γ u) ∂W = 0 →
      ∫ γ in E, (f (eulerPath h σ β k x γ b) - f (eulerPath h σ β k x γ a) -
        ∫ u in Ioc (a : ℝ) b, eulerGenAlong h σ β k x f γ u) ∂W = 0 := by
    intro a r b E har hrb h1 h2
    have har' : (a : ℝ) ≤ r := by exact_mod_cast har
    have hrb' : (r : ℝ) ≤ b := by exact_mod_cast hrb
    have hsplit : ∀ γ : Path d, ∫ u in Ioc (a : ℝ) b, eulerGenAlong h σ β k x f γ u =
        (∫ u in Ioc (a : ℝ) r, eulerGenAlong h σ β k x f γ u) +
          ∫ u in Ioc (r : ℝ) b, eulerGenAlong h σ β k x f γ u := fun γ => by
      rw [← Set.Ioc_union_Ioc_eq_Ioc har' hrb',
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hAon γ _ _) (hAon γ _ _)]
    have hfun : (fun γ : Path d => f (eulerPath h σ β k x γ b) - f (eulerPath h σ β k x γ a) -
        ∫ u in Ioc (a : ℝ) b, eulerGenAlong h σ β k x f γ u) =
        fun γ => (f (eulerPath h σ β k x γ r) - f (eulerPath h σ β k x γ a) -
          ∫ u in Ioc (a : ℝ) r, eulerGenAlong h σ β k x f γ u) +
          (f (eulerPath h σ β k x γ b) - f (eulerPath h σ β k x γ r) -
            ∫ u in Ioc (r : ℝ) b, eulerGenAlong h σ β k x f γ u) := by
      funext γ
      rw [hsplit γ]
      ring
    have i1 : IntegrableOn (fun γ : Path d => f (eulerPath h σ β k x γ r) -
        f (eulerPath h σ β k x γ a) - ∫ u in Ioc (a : ℝ) r, eulerGenAlong h σ β k x f γ u) E W :=
      ((hFI E r).sub (hFI E a)).sub (hTI E _ _ har')
    have i2 : IntegrableOn (fun γ : Path d => f (eulerPath h σ β k x γ b) -
        f (eulerPath h σ β k x γ r) - ∫ u in Ioc (r : ℝ) b, eulerGenAlong h σ β k x f γ u) E W :=
      ((hFI E b).sub (hFI E r)).sub (hTI E _ _ hrb')
    rw [hfun, integral_add i1 i2, h1, h2, add_zero]
  -- induction over the number of steps
  have hmain : ∀ n : ℕ, ∀ j : ℕ, j ≤ k → ∀ s t : ℝ≥0, (j : ℝ≥0) * h ≤ s → s ≤ t →
      (t ≤ ((j + n + 1 : ℕ) : ℝ≥0) * h ∨ k ≤ j + n) →
      ∀ B : Set (Path d), MeasurableSet[pathFiltration d s] B →
      ∫ γ in B, (f (eulerPath h σ β k x γ t) - f (eulerPath h σ β k x γ s) -
        ∫ u in Ioc (s : ℝ) t, eulerGenAlong h σ β k x f γ u) ∂W = 0 := by
    intro n
    induction n with
    | zero =>
      intro j hjk s t hjs hst hcase B hB
      refine setIntegral_euler_along_window hW hσ hβ hσb hβb hh hjk x hf hc hjs hst
        (fun hlt => ?_) hB
      rcases hcase with hle | hle
      · simpa using hle
      · omega
    | succ n ih =>
      intro j hjk s t hjs hst hcase B hB
      by_cases hone : t ≤ ((j + 1 : ℕ) : ℝ≥0) * h ∨ k ≤ j
      · refine setIntegral_euler_along_window hW hσ hβ hσb hβb hh hjk x hf hc hjs hst
          (fun hlt => ?_) hB
        rcases hone with hle | hle
        · exact hle
        · omega
      · push Not at hone
        obtain ⟨htgt, hjlt⟩ := hone
        have hcase' : t ≤ ((j + 1 + n + 1 : ℕ) : ℝ≥0) * h ∨ k ≤ j + 1 + n := by
          rcases hcase with hle | hle
          · left
            simpa [Nat.add_assoc, Nat.add_comm 1 n] using hle
          · right
            omega
        by_cases hs : ((j + 1 : ℕ) : ℝ≥0) * h ≤ s
        · exact ih (j + 1) (by omega) s t (by simpa using hs) hst hcase' B hB
        · rw [not_le] at hs
          set r : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) * h with hr
          have hB' : MeasurableSet[pathFiltration d r] B := (pathFiltration d).mono hs.le _ hB
          refine hadd hs.le htgt.le ?_ ?_
          · exact setIntegral_euler_along_window hW hσ hβ hσb hβb hh hjk x hf hc hjs hs.le
              (fun _ => le_rfl) hB
          · exact ih (j + 1) (by omega) r t (by simp [hr]) htgt.le hcase' B hB'
  refine hmain k (eulerIndex h k s) (min_le_left _ _) s t ?_ hst (Or.inr (by omega)) B hB
  have hh' : (0 : ℝ) < h := hh
  have h1 : (eulerIndex h k s : ℝ) ≤ s / h :=
    (Nat.cast_le.mpr (eulerIndex_le_floor h k s)).trans (Nat.floor_le (div_nonneg s.2 hh'.le))
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]
  rwa [le_div_iff₀ hh'] at h1

/-- The frozen generator along a path: coefficients frozen at the last grid position. -/
noncomputable def frozenGenPath (h : ℝ≥0) (σ : Vec d → Mat d) (β : Vec d → Vec d) (k : ℕ)
    (f : Vec d → ℝ) (η : Path d) (u : ℝ) : ℝ :=
  frozenGen σ β (η ((eulerIndex h k u : ℝ≥0) * h)) f (η u.toNNReal)

theorem eulerGenAlong_eq (k : ℕ) (x : Vec d) (f : Vec d → ℝ) (γ : Path d) (u : ℝ) :
    eulerGenAlong h σ β k x f γ u = frozenGenPath h σ β k f (eulerPath h σ β k x γ) u := by
  have hnode : eulerNode h σ β (eulerIndex h k u) x γ =
      eulerPath h σ β k x γ ((eulerIndex h k u : ℝ≥0) * h) := by
    have hle : eulerIndex h k u ≤ k := min_le_left _ _
    have ht : ((eulerIndex h k u : ℕ) : ℝ≥0) * h ≤ ((eulerIndex h k u + 1 : ℕ) : ℝ≥0) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ 1)) h.2
    rw [eulerNode, eulerPath_apply_of_le hle ht]
  rw [eulerGenAlong, frozenGenPath, hnode]

theorem measurable_frozenGenPath (hσ : Measurable σ) (hβ : Measurable β) (k : ℕ)
    {f : Vec d → ℝ} {m : ℝ} (hf : BoundedC2 m f) :
    Measurable fun p : Path d × ℝ => frozenGenPath h σ β k f p.1 p.2 := by
  have hN : Measurable fun q : Path d × ℕ => q.1 ((q.2 : ℝ≥0) * h) :=
    measurable_from_prod_countable_left fun j =>
      (continuous_eval_const (((j : ℕ) : ℝ≥0) * h)).measurable
  have e : (fun p : Path d × ℝ => frozenGenPath h σ β k f p.1 p.2) =
      (fun q : Vec d × Vec d => frozenGen σ β q.1 f q.2) ∘ (fun p : Path d × ℝ =>
        ((fun q : Path d × ℕ => q.1 ((q.2 : ℝ≥0) * h)) (p.1, eulerIndex h k p.2),
          p.1 p.2.toNNReal)) := rfl
  rw [e]
  exact (measurable_frozenGen hσ hβ hf).comp ((hN.comp (measurable_fst.prodMk
    ((measurable_eulerIndex h k).comp measurable_snd))).prodMk
    (continuous_eval.measurable.comp (measurable_fst.prodMk
      (measurable_real_toNNReal.comp measurable_snd))))

theorem measurableSet_eulerPath_preimage (hσ : Measurable σ) (hβ : Measurable β) (k : ℕ)
    (x : Vec d) (s : ℝ≥0) {B : Set (Path d)} (hB : MeasurableSet[pathFiltration d s] B) :
    MeasurableSet[pathFiltration d s] (eulerPath h σ β k x ⁻¹' B) := by
  have hle : MeasurableSpace.comap (eulerPath h σ β k x) (pathFiltration d s) ≤
      pathFiltration d s := by
    change MeasurableSpace.comap _ (⨆ j ≤ s, MeasurableSpace.comap (pathPosition j) _) ≤ _
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup₂_le fun j hj => ?_
    exact ((measurable_eulerPath_apply hσ hβ x k j).mono ((pathFiltration d).mono hj)
      le_rfl).comap_le
  exact hle _ ⟨B, hB, rfl⟩

/-- The law of the Euler path satisfies the frozen martingale identity along its own path
filtration. -/
theorem setIntegral_euler_law {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    (hσ : Measurable σ) (hβ : Measurable β) {Mσ Mβ : ℝ} (hσb : ∀ y i j, |σ y i j| ≤ Mσ)
    (hβb : ∀ y i, |β y i| ≤ Mβ) (hh : 0 < h) (k : ℕ) (x : Vec d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) {s t : ℝ≥0} (hst : s ≤ t)
    {B : Set (Path d)} (hB : MeasurableSet[pathFiltration d s] B) :
    ∫ η in B, (f (η t) - f (η s) - ∫ u in Ioc (s : ℝ) t, frozenGenPath h σ β k f η u)
      ∂(W.map (eulerPath h σ β k x)) = 0 := by
  have := hW.1
  obtain ⟨m, hm⟩ := (allDerivBounded_of_hasCompactSupport hf hc).boundedC2
  have hXm : Measurable (eulerPath h σ β k x) := measurable_eulerPath hσ hβ k x
  have hBm : MeasurableSet B := (pathFiltration d).le s _ hB
  have hFm := measurable_frozenGenPath (h := h) hσ hβ k hm
  have hTm : Measurable fun η : Path d => ∫ u in Ioc (s : ℝ) t, frozenGenPath h σ β k f η u :=
    (hFm.stronglyMeasurable.integral_prod_right').measurable
  have hfm : ∀ r : ℝ≥0, Measurable fun η : Path d => f (η r) := fun r =>
    hf.continuous.measurable.comp (continuous_eval_const r).measurable
  have hΦm : Measurable fun η : Path d => f (η t) - f (η s) -
      ∫ u in Ioc (s : ℝ) t, frozenGenPath h σ β k f η u := ((hfm t).sub (hfm s)).sub hTm
  rw [setIntegral_map hBm hΦm.aestronglyMeasurable hXm.aemeasurable]
  simp_rw [← eulerGenAlong_eq]
  exact setIntegral_euler_along hW hσ hβ hσb hβb hh k x hf hc hst
    (measurableSet_eulerPath_preimage hσ hβ k x s hB)

end EinsteinFull.StroockVaradhan
