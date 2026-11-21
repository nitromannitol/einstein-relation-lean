import EinsteinFull.StroockVaradhan.ConstantDriftExistence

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

end EinsteinFull.StroockVaradhan
