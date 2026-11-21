import EinsteinFull.StroockVaradhan.ConstantDriftExistence
import EinsteinRelation.Diffusion.PathLawUniquenessSupport

/-!
# The Euler scheme driven by a path

For a step `h`, a dispersion `σ` and a drift `β`, the Euler path from `x` driven by `γ` follows
`ξₖ + σ(ξₖ)(γ_t - γ_{τₖ}) + (t - τₖ) β(ξₖ)` after the grid time `τₖ = k h`, where `ξₖ` is its
position at `τₖ`. It is built by gluing: `seg τ Z γ S c` follows `Z` up to `τ` and continues with
the frozen coefficients `(S, c)` driven by the increments of `γ`. The `k`-th Euler path agrees with
the `j`-th one up to `τ_{j+1}`, and its position at time `r` is a measurable function of the
driving path up to time `r`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- Follow `Z` up to `τ`, then continue with frozen coefficients driven by `γ`. -/
noncomputable def seg (τ : ℝ≥0) (Z γ : Path d) (S : Mat d) (c : Vec d) : Path d :=
  ⟨fun t => Z (min t τ) + S.mulVec (γ (max t τ) - γ τ) + (((max t τ : ℝ≥0) : ℝ) - τ) • c,
    ((Z.continuous.comp (continuous_id.min continuous_const)).add
      ((matCLM S).continuous.comp ((γ.continuous.comp (continuous_id.max continuous_const)).sub
        continuous_const))).add
      (((NNReal.continuous_coe.comp (continuous_id.max continuous_const)).sub
        continuous_const).smul continuous_const)⟩

theorem seg_apply (τ : ℝ≥0) (Z γ : Path d) (S : Mat d) (c : Vec d) (t : ℝ≥0) :
    seg τ Z γ S c t =
      Z (min t τ) + S.mulVec (γ (max t τ) - γ τ) + (((max t τ : ℝ≥0) : ℝ) - τ) • c := rfl

theorem seg_apply_of_le {τ t : ℝ≥0} (h : t ≤ τ) (Z γ : Path d) (S : Mat d) (c : Vec d) :
    seg τ Z γ S c t = Z t := by
  rw [seg_apply, min_eq_left h, max_eq_right h, sub_self, sub_self, Matrix.mulVec_zero, zero_smul,
    add_zero, add_zero]

theorem seg_apply_of_ge {τ t : ℝ≥0} (h : τ ≤ t) (Z γ : Path d) (S : Mat d) (c : Vec d) :
    seg τ Z γ S c t = Z τ + S.mulVec (γ t - γ τ) + ((t : ℝ) - τ) • c := by
  rw [seg_apply, min_eq_right h, max_eq_left h]

/-- One Euler step at time `τ`: freeze the coefficients at the position at `τ`. -/
noncomputable def eulerStep (σ : Vec d → Mat d) (β : Vec d → Vec d) (τ : ℝ≥0) (Z γ : Path d) :
    Path d :=
  seg τ Z γ (σ (Z τ)) (β (Z τ))

/-- The `k`-th Euler path with step `h`, frozen after `τₖ = k h`. -/
noncomputable def eulerPath (h : ℝ≥0) (σ : Vec d → Mat d) (β : Vec d → Vec d) :
    ℕ → Vec d → Path d → Path d
  | 0, x, γ => eulerStep σ β 0 (ContinuousMap.const ℝ≥0 x) γ
  | k + 1, x, γ => eulerStep σ β ((k + 1 : ℕ) * h) (eulerPath h σ β k x γ) γ

variable {h : ℝ≥0} {σ : Vec d → Mat d} {β : Vec d → Vec d}

theorem eulerPath_zero_apply (x : Vec d) (γ : Path d) (t : ℝ≥0) :
    eulerPath h σ β 0 x γ t = x + (σ x).mulVec (γ t - γ 0) + (t : ℝ) • β x := by
  show eulerStep σ β 0 (ContinuousMap.const ℝ≥0 x) γ t = _
  rw [eulerStep, seg_apply_of_ge (zero_le : (0 : ℝ≥0) ≤ t)]
  simp

theorem eulerPath_succ_apply_of_le {k : ℕ} {t : ℝ≥0} (ht : t ≤ ((k + 1 : ℕ) : ℝ≥0) * h)
    (x : Vec d) (γ : Path d) : eulerPath h σ β (k + 1) x γ t = eulerPath h σ β k x γ t := by
  show eulerStep σ β ((k + 1 : ℕ) * h) (eulerPath h σ β k x γ) γ t = _
  rw [eulerStep, seg_apply_of_le ht]

/-- The `k`-th Euler path agrees with the `j`-th one up to `τ_{j+1}`. -/
theorem eulerPath_apply_of_le {j k : ℕ} (hjk : j ≤ k) {t : ℝ≥0}
    (ht : t ≤ ((j + 1 : ℕ) : ℝ≥0) * h) (x : Vec d) (γ : Path d) :
    eulerPath h σ β k x γ t = eulerPath h σ β j x γ t := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    have hmono : ((j + 1 : ℕ) : ℝ≥0) * h ≤ ((k + 1 : ℕ) : ℝ≥0) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j + 1 ≤ k + 1)) h.2
    rw [eulerPath_succ_apply_of_le (ht.trans hmono), ih]

/-- The position at the grid time `τₖ`. -/
noncomputable def eulerNode (h : ℝ≥0) (σ : Vec d → Mat d) (β : Vec d → Vec d) (k : ℕ)
    (x : Vec d) (γ : Path d) : Vec d :=
  eulerPath h σ β k x γ ((k : ℝ≥0) * h)

/-- After `τₖ` the `k`-th Euler path moves with the coefficients frozen at `ξₖ`. -/
theorem eulerPath_apply_of_ge {k : ℕ} {t : ℝ≥0} (ht : (k : ℝ≥0) * h ≤ t) (x : Vec d)
    (γ : Path d) :
    eulerPath h σ β k x γ t = eulerNode h σ β k x γ +
      (σ (eulerNode h σ β k x γ)).mulVec (γ t - γ ((k : ℝ≥0) * h)) +
        ((t : ℝ) - ((k : ℝ≥0) * h : ℝ≥0)) • β (eulerNode h σ β k x γ) := by
  cases k with
  | zero =>
    rw [eulerNode, eulerPath_zero_apply, eulerPath_zero_apply]
    simp
  | succ k =>
    have hnode : eulerNode h σ β (k + 1) x γ =
        eulerPath h σ β k x γ (((k + 1 : ℕ) : ℝ≥0) * h) := by
      rw [eulerNode, eulerPath_succ_apply_of_le le_rfl]
    rw [hnode]
    show eulerStep σ β ((k + 1 : ℕ) * h) (eulerPath h σ β k x γ) γ t = _
    rw [eulerStep, seg_apply_of_ge ht]

/-- On a window inside one step the Euler path moves with the coefficients frozen at `ξⱼ`. -/
theorem eulerPath_window {j k : ℕ} (hjk : j ≤ k) {s u : ℝ≥0} (hjs : (j : ℝ≥0) * h ≤ s)
    (hsu : s ≤ u) (hu : j < k → u ≤ ((j + 1 : ℕ) : ℝ≥0) * h) (x : Vec d) (γ : Path d) :
    eulerPath h σ β k x γ u = eulerPath h σ β k x γ s +
      (σ (eulerNode h σ β j x γ)).mulVec (γ u - γ s) +
        ((u : ℝ) - s) • β (eulerNode h σ β j x γ) := by
  have hju : ∀ r, s ≤ r → r ≤ u → eulerPath h σ β k x γ r = eulerPath h σ β j x γ r := by
    intro r _ hr
    rcases hjk.lt_or_eq with hlt | heq
    · exact eulerPath_apply_of_le hjk (hr.trans (hu hlt)) x γ
    · subst heq
      rfl
  rw [hju u hsu le_rfl, hju s le_rfl hsu, eulerPath_apply_of_ge (hjs.trans hsu),
    eulerPath_apply_of_ge hjs]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub, Pi.sub_apply]
  ring

/-- A map into paths is measurable when all its evaluations are. -/
theorem measurable_path_of_eval {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Path d}
    (hF : ∀ t, Measurable fun ω => F ω t) : Measurable F := by
  change @Measurable _ _ _ (borel (Path d)) F
  rw [borel_eq_generateFrom_measurablePathCylinders d]
  refine measurable_generateFrom ?_
  rintro _ ⟨c, hc, rfl⟩
  induction c with
  | nil => simp [pathEvalCylinder]
  | cons p rest ih =>
    obtain ⟨t, A⟩ := p
    have hA : MeasurableSet A := hc (t, A) List.mem_cons_self
    have hrest : ∀ q ∈ rest, MeasurableSet q.2 := fun q hq => hc q (List.mem_cons_of_mem _ hq)
    rw [pathEvalCylinder, Set.preimage_inter]
    exact ((hF t) hA).inter (ih hrest)

/-- The position of the Euler path at time `r` depends measurably on the driving path up to
time `r`. -/
theorem measurable_eulerPath_apply (hσ : Measurable σ) (hβ : Measurable β) (x : Vec d) :
    ∀ (k : ℕ) (r : ℝ≥0),
      Measurable[pathFiltration d r] fun γ : Path d => eulerPath h σ β k x γ r := by
  have hmv : Measurable fun p : Mat d × Vec d => p.1.mulVec p.2 :=
    (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable
  intro k
  induction k with
  | zero =>
    intro r
    have e : (fun γ : Path d => eulerPath h σ β 0 x γ r) =
        fun γ => x + (σ x).mulVec (γ r - γ 0) + (r : ℝ) • β x :=
      funext fun γ => eulerPath_zero_apply x γ r
    rw [e]
    let : MeasurableSpace (Path d) := pathFiltration d r
    have h1 : Measurable fun γ : Path d => γ r := measurable_pathPosition_pathFiltration le_rfl
    have h0 : Measurable fun γ : Path d => γ 0 :=
      measurable_pathPosition_pathFiltration (zero_le : (0 : ℝ≥0) ≤ r)
    exact (measurable_const.add (hmv.comp (measurable_const.prodMk (h1.sub h0)))).add
      measurable_const
  | succ k ih =>
    intro r
    by_cases hr : r ≤ ((k + 1 : ℕ) : ℝ≥0) * h
    · have e : (fun γ : Path d => eulerPath h σ β (k + 1) x γ r) =
          fun γ => eulerPath h σ β k x γ r := funext fun γ => eulerPath_succ_apply_of_le hr x γ
      rw [e]
      exact ih r
    · rw [not_le] at hr
      set τ : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) * h with hτ
      have e : (fun γ : Path d => eulerPath h σ β (k + 1) x γ r) = fun γ =>
          eulerPath h σ β k x γ τ + (σ (eulerPath h σ β k x γ τ)).mulVec (γ r - γ τ) +
            ((r : ℝ) - τ) • β (eulerPath h σ β k x γ τ) := funext fun γ => by
        show eulerStep σ β τ (eulerPath h σ β k x γ) γ r = _
        rw [eulerStep, seg_apply_of_ge hr.le]
      rw [e]
      have hZ : Measurable[pathFiltration d r] fun γ : Path d => eulerPath h σ β k x γ τ :=
        (ih τ).mono ((pathFiltration d).mono hr.le) le_rfl
      let : MeasurableSpace (Path d) := pathFiltration d r
      have h1 : Measurable fun γ : Path d => γ r := measurable_pathPosition_pathFiltration le_rfl
      have h2 : Measurable fun γ : Path d => γ τ := measurable_pathPosition_pathFiltration hr.le
      exact (hZ.add (hmv.comp ((hσ.comp hZ).prodMk (h1.sub h2)))).add
        (Measurable.smul (f := fun _ => ((r : ℝ) - τ)) measurable_const (hβ.comp hZ))

theorem measurable_eulerNode (hσ : Measurable σ) (hβ : Measurable β) (k : ℕ) (x : Vec d) :
    Measurable[pathFiltration d ((k : ℝ≥0) * h)] fun γ : Path d => eulerNode h σ β k x γ :=
  measurable_eulerPath_apply hσ hβ x k _

theorem measurable_eulerPath (hσ : Measurable σ) (hβ : Measurable β) (k : ℕ) (x : Vec d) :
    Measurable (eulerPath h σ β k x) :=
  measurable_path_of_eval fun t =>
    (measurable_eulerPath_apply hσ hβ x k t).mono ((pathFiltration d).le t) le_rfl

end EinsteinFull.StroockVaradhan
