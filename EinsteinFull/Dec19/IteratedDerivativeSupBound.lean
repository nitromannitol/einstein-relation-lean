import EinsteinFull.Dec19.Definitions

/-!
# Derivatives in `L¹` control the supremum

A Schwartz function on `ℝ^d` is bounded by the `L¹` norm of its mixed derivative `∂₁ ⋯ ∂_d`.
As a consequence, the sum of the `L¹` norms of all derivatives of order at most `N` bounds every
derivative of order at most `N - d` uniformly.
-/

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal LineDeriv SchwartzMap

namespace EinsteinFull

open EinsteinRelation

section Slices

variable {d : ℕ}

/-- The last coordinate vector of `ℝ^(d+1)`. -/
private def lastDirection (d : ℕ) : Fin (d + 1) → ℝ := Pi.single (Fin.last d) 1

/-- The linear embedding of `ℝ^d` into `ℝ^(d+1)` as the hyperplane with last coordinate zero. -/
private noncomputable def initEmbedding (d : ℕ) : (Fin d → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    Fin.lastCases (motive := fun _ => (Fin d → ℝ) →L[ℝ] ℝ) 0
      (fun i => ContinuousLinearMap.proj i) j

private lemma initEmbedding_apply (y : Fin d → ℝ) :
    initEmbedding d y = Fin.snoc y 0 := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Fin.snoc_last]
    simp only [initEmbedding, ContinuousLinearMap.pi_apply, Fin.lastCases_last,
      zero_apply]
  · rw [Fin.snoc_castSucc]
    simp only [initEmbedding, ContinuousLinearMap.pi_apply, Fin.lastCases_castSucc,
      ContinuousLinearMap.proj_apply]

private lemma snoc_eq_initEmbedding_add (y : Fin d → ℝ) (a : ℝ) :
    (Fin.snoc y a : Fin (d + 1) → ℝ) = initEmbedding d y + Fin.snoc 0 a := by
  funext j
  rw [initEmbedding_apply, Pi.add_apply]
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last, zero_add]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Pi.zero_apply, add_zero]

private lemma initEmbedding_single (i : Fin d) :
    initEmbedding d (Pi.single i 1) = Pi.single i.castSucc 1 := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [initEmbedding_apply, (Fin.castSucc_lt_last i).ne']
  · simp [initEmbedding_apply, Pi.single_apply]

private lemma snoc_left_eq (a : ℝ) :
    (fun y : Fin d → ℝ => (Fin.snoc y a : Fin (d + 1) → ℝ)) =
      fun y => initEmbedding d y + Fin.snoc 0 a :=
  funext fun y => snoc_eq_initEmbedding_add y a

private lemma hasTemperateGrowth_snoc_left (a : ℝ) :
    Function.HasTemperateGrowth fun y : Fin d → ℝ => (Fin.snoc y a : Fin (d + 1) → ℝ) := by
  rw [snoc_left_eq a]
  exact (initEmbedding d).hasTemperateGrowth.add (Function.HasTemperateGrowth.const _)

private lemma antilipschitz_snoc_left (a : ℝ) :
    AntilipschitzWith 1 fun y : Fin d → ℝ => (Fin.snoc y a : Fin (d + 1) → ℝ) := by
  refine AntilipschitzWith.of_le_mul_dist fun y z => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  simpa using dist_le_pi_dist (Fin.snoc y a : Fin (d + 1) → ℝ) (Fin.snoc z a) i.castSucc

/-- The restriction of a Schwartz function to the hyperplane with last coordinate `a`. -/
private noncomputable def sliceLeft (a : ℝ) (F : 𝓢(Fin (d + 1) → ℝ, ℂ)) : 𝓢(Fin d → ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (hasTemperateGrowth_snoc_left a)
    (antilipschitz_snoc_left a) F

private lemma sliceLeft_apply (a : ℝ) (F : 𝓢(Fin (d + 1) → ℝ, ℂ)) (y : Fin d → ℝ) :
    sliceLeft a F y = F (Fin.snoc y a) := rfl

private lemma lineDerivOp_sliceLeft (a : ℝ) (F : 𝓢(Fin (d + 1) → ℝ, ℂ)) (v : Fin d → ℝ) :
    ∂_{v} (sliceLeft a F) = sliceLeft a (∂_{initEmbedding d v} F) := by
  ext y
  have h : HasFDerivAt (fun z : Fin d → ℝ => F (Fin.snoc z a))
      ((fderiv ℝ F (Fin.snoc y a)).comp (initEmbedding d)) y := by
    have hι : HasFDerivAt (fun z : Fin d → ℝ => (Fin.snoc z a : Fin (d + 1) → ℝ))
        (initEmbedding d) y := by
      rw [snoc_left_eq a]
      exact (initEmbedding d).hasFDerivAt.add_const _
    exact (F.hasFDerivAt _).comp y hι
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, sliceLeft_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℂ => L v) h.fderiv

private lemma iteratedLineDerivOp_sliceLeft {n : ℕ} (a : ℝ) (F : 𝓢(Fin (d + 1) → ℝ, ℂ))
    (v : Fin n → Fin d → ℝ) :
    ∂^{v} (sliceLeft a F) = sliceLeft a (∂^{fun j => initEmbedding d (v j)} F) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left, ih,
      lineDerivOp_sliceLeft]
    rfl

private lemma hasTemperateGrowth_snoc_right (x : Fin d → ℝ) :
    Function.HasTemperateGrowth fun t : ℝ => (Fin.snoc x t : Fin (d + 1) → ℝ) := by
  have h : (fun t : ℝ => (Fin.snoc x t : Fin (d + 1) → ℝ)) = fun t =>
      (ContinuousLinearMap.toSpanSingleton ℝ (lastDirection d)) t
        + Fin.snoc x 0 := by
    funext t j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [lastDirection]
    · simp [lastDirection, (Fin.castSucc_lt_last i).ne]
  rw [h]
  exact (ContinuousLinearMap.toSpanSingleton ℝ _).hasTemperateGrowth.add
    (Function.HasTemperateGrowth.const _)

private lemma antilipschitz_snoc_right (x : Fin d → ℝ) :
    AntilipschitzWith 1 fun t : ℝ => (Fin.snoc x t : Fin (d + 1) → ℝ) := by
  refine AntilipschitzWith.of_le_mul_dist fun s t => ?_
  rw [NNReal.coe_one, one_mul]
  simpa using dist_le_pi_dist (Fin.snoc x s : Fin (d + 1) → ℝ) (Fin.snoc x t) (Fin.last d)

/-- Fundamental theorem of calculus in the last variable. -/
private lemma norm_le_integral_lineDerivOp_last (F : 𝓢(Fin (d + 1) → ℝ, ℂ))
    (x : Fin d → ℝ) (t : ℝ) :
    ‖F (Fin.snoc x t)‖ ≤
      ∫ s, ‖(∂_{lastDirection d} F : 𝓢(Fin (d + 1) → ℝ, ℂ)) (Fin.snoc x s)‖ := by
  set g : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfAntilipschitz ℂ (hasTemperateGrowth_snoc_right x)
    (antilipschitz_snoc_right x) F with hg
  have hderiv : ∀ s : ℝ, HasDerivAt g
      ((∂_{lastDirection d} F : 𝓢(Fin (d + 1) → ℝ, ℂ)) (Fin.snoc x s)) s := by
    intro s
    have hι : HasDerivAt (fun r : ℝ => (Fin.snoc x r : Fin (d + 1) → ℝ))
        (lastDirection d) s := by
      refine hasDerivAt_pi.2 fun j => ?_
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [lastDirection] using hasDerivAt_id' s
      · simpa [lastDirection, (Fin.castSucc_lt_last i).ne] using hasDerivAt_const s (x i)
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact (F.hasFDerivAt _).comp_hasDerivAt s hι
  have hderiv_eq : ∀ s : ℝ, (SchwartzMap.derivCLM ℂ ℂ g) s =
      (∂_{lastDirection d} F : 𝓢(Fin (d + 1) → ℝ, ℂ)) (Fin.snoc x s) :=
    fun s => by rw [SchwartzMap.derivCLM_apply]; exact (hderiv s).deriv
  have hint : Integrable (fun s : ℝ =>
      (∂_{lastDirection d} F : 𝓢(Fin (d + 1) → ℝ, ℂ)) (Fin.snoc x s)) :=
    (SchwartzMap.derivCLM ℂ ℂ g).integrable.congr (ae_of_all _ hderiv_eq)
  have hbot : Tendsto g atBot (𝓝 0) :=
    (zero_at_infty g).mono_left atBot_le_cocompact
  have hFTC := integral_Iic_of_hasDerivAt_of_tendsto' (a := t)
    (fun s _ => hderiv s) hint.integrableOn hbot
  rw [sub_zero] at hFTC
  have hgt : g t = F (Fin.snoc x t) := rfl
  rw [← hgt, ← hFTC]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hint.norm (ae_of_all _ fun _ => norm_nonneg _))

end Slices

/-- A Schwartz function on `ℝ^d` is bounded by the `L¹` norm of the derivative which takes each
partial derivative once. -/
private theorem norm_le_integral_norm_iteratedLineDerivOp (d : ℕ) (F : 𝓢(Fin d → ℝ, ℂ))
    (x : Fin d → ℝ) :
    ‖F x‖ ≤ ∫ y, ‖(∂^{fun j => (Pi.single j (1 : ℝ) : Fin d → ℝ)} F : 𝓢(Fin d → ℝ, ℂ)) y‖ := by
  induction d with
  | zero =>
    have h : ∀ y : Fin 0 → ℝ, y = x := fun y => Subsingleton.elim _ _
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac x := by
      rw [volume_pi]; exact Measure.pi_of_empty _ x
    rw [hvol, integral_dirac]
    simp
  | succ d ih =>
    set G : 𝓢(Fin (d + 1) → ℝ, ℂ) := ∂_{lastDirection d} F with hG
    set H : 𝓢(Fin (d + 1) → ℝ, ℂ) :=
      ∂^{fun j => (Pi.single j (1 : ℝ) : Fin (d + 1) → ℝ)} F with hH
    have hHG : H = ∂^{fun j => initEmbedding d (Pi.single j (1 : ℝ))} G := by
      have h1 : (fun j => initEmbedding d (Pi.single j (1 : ℝ)))
          = Fin.init fun j => (Pi.single j (1 : ℝ) : Fin (d + 1) → ℝ) := by
        funext j
        rw [initEmbedding_single]
        rfl
      rw [hH, hG, h1, LineDeriv.iteratedLineDerivOp_succ_right]
      rfl
    -- integrate over the other variables first
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d) with he
    have hmp : MeasurePreserving e.symm :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)).symm _
    have hsymm : ∀ p : ℝ × (Fin d → ℝ), e.symm p = Fin.snoc p.2 p.1 := fun p => by
      rw [he, MeasurableEquiv.piFinSuccAbove_symm_apply]
      exact Fin.insertNth_last' _ _
    have hprod : Integrable (fun p : ℝ × (Fin d → ℝ) => ‖H (Fin.snoc p.2 p.1)‖)
        (volume.prod volume) := by
      have := (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 H.integrable.norm
      simpa only [Function.comp_def, hsymm, ← Measure.volume_eq_prod] using this
    have hiter : ∫ y, ‖H y‖ = ∫ t : ℝ, ∫ y : Fin d → ℝ, ‖H (Fin.snoc y t)‖ := by
      rw [← hmp.integral_comp' (fun y => ‖H y‖), Measure.volume_eq_prod]
      simp only [hsymm]
      exact integral_prod _ hprod
    have hslice : ∀ t : ℝ, ‖G (Fin.snoc (Fin.init x) t)‖ ≤
        ∫ y : Fin d → ℝ, ‖H (Fin.snoc y t)‖ := by
      intro t
      have h := ih (sliceLeft t G) (Fin.init x)
      rwa [iteratedLineDerivOp_sliceLeft, ← hHG] at h
    have hline : Integrable (fun t : ℝ => ‖G (Fin.snoc (Fin.init x) t)‖) :=
      (SchwartzMap.compCLMOfAntilipschitz ℂ (hasTemperateGrowth_snoc_right (Fin.init x))
        (antilipschitz_snoc_right (Fin.init x)) G).integrable.norm
    calc ‖F x‖ = ‖F (Fin.snoc (Fin.init x) (x (Fin.last d)))‖ := by rw [Fin.snoc_init_self]
      _ ≤ ∫ t, ‖G (Fin.snoc (Fin.init x) t)‖ := norm_le_integral_lineDerivOp_last F _ _
      _ ≤ ∫ t : ℝ, ∫ y : Fin d → ℝ, ‖H (Fin.snoc y t)‖ :=
        integral_mono hline hprod.integral_prod_left hslice
      _ = ∫ y, ‖H y‖ := hiter.symm

/-- A Schwartz function on `ℝ^d` is bounded by the `L¹` norm of `∂₁ ⋯ ∂_d` of it. -/
theorem norm_le_integral_mixed_derivative (d : ℕ) (F : SchwartzMap (Fin d → ℝ) ℂ)
    (x : Fin d → ℝ) :
    ‖F x‖ ≤ ∫ y, ‖iteratedFDeriv ℝ d F y (fun j => Pi.single j 1)‖ := by
  simp_rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  exact norm_le_integral_norm_iteratedLineDerivOp d F x

private lemma iteratedLineDerivOp_append {d k l : ℕ} (F : 𝓢(Fin d → ℝ, ℂ))
    (v : Fin k → Fin d → ℝ) (w : Fin l → Fin d → ℝ) :
    ∂^{Fin.append v w} F = ∂^{v} (∂^{w} F) := by
  induction k with
  | zero =>
    have h : Fin.append v w = w ∘ Fin.cast (Nat.zero_add l) := by
      rw [Subsingleton.elim v Fin.elim0, Fin.elim0_append]
    rw [h, LineDeriv.iteratedLineDerivOp_fin_zero]
    have key : ∀ (n : ℕ) (hn : n = l),
        ∂^{w ∘ Fin.cast hn} F = ∂^{w} F := by
      rintro n rfl
      rfl
    exact key _ _
  | succ k ih =>
    have key : ∀ (n : ℕ) (hn : n = k + l + 1),
        ∂^{Fin.append v w ∘ Fin.cast (show k + l + 1 = k + 1 + l by omega) ∘ Fin.cast hn} F
          = ∂^{Fin.append v w} F := by
      intro n hn
      obtain rfl : n = k + 1 + l := by omega
      rfl
    have h := key (k + l + 1) rfl
    rw [← h, LineDeriv.iteratedLineDerivOp_succ_left,
      LineDeriv.iteratedLineDerivOp_succ_left (m := v), ← ih]
    have h0 : (Fin.append v w ∘ Fin.cast (show k + l + 1 = k + 1 + l by omega) ∘ Fin.cast rfl) 0
        = v 0 := by
      have h0' : Fin.cast (show k + l + 1 = k + 1 + l by omega) (0 : Fin (k + l + 1))
          = Fin.castAdd l (0 : Fin (k + 1)) := by
        ext; simp
      simp [h0']
    have htail : Fin.tail (Fin.append v w ∘ Fin.cast (show k + l + 1 = k + 1 + l by omega) ∘
        Fin.cast rfl) = Fin.append (Fin.tail v) w := by
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · have : Fin.cast (show k + l + 1 = k + 1 + l by omega) (Fin.castAdd l i).succ
            = Fin.castAdd l i.succ := by
          ext; simp
        simp [Fin.tail, this]
      · have : Fin.cast (show k + l + 1 = k + 1 + l by omega) (Fin.natAdd k i).succ
            = Fin.natAdd (k + 1) i := by
          ext; simp; omega
        simp [Fin.tail, this]
    rw [h0, htail]

/-- Every derivative of order `k` of a Schwartz function on `ℝ^d` is bounded by the sum of the
`L¹` norms of all derivatives of order at most `N`, provided that `k + d ≤ N`. -/
theorem norm_iteratedFDeriv_unitVector_le_derivativeL1Norm {d k N : ℕ} (hN : k + d ≤ N)
    (F : SchwartzMap (Fin d → ℝ) ℂ) (dirs : Fin k → Fin d) (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ k F x (fun j => unitVector (dirs j))‖ ≤
      Dec19.derivativeL1Norm N (F : (Fin d → ℝ) → ℂ) := by
  set all : Fin (d + k) → Fin d := Fin.append id dirs with hall
  have hdirs : Fin.append (fun j => (Pi.single j (1 : ℝ) : Fin d → ℝ))
      (fun j => unitVector (dirs j)) = fun j => unitVector (all j) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [hall, unitVector]
  have h := norm_le_integral_norm_iteratedLineDerivOp d (∂^{fun j => unitVector (dirs j)} F) x
  rw [← iteratedLineDerivOp_append, hdirs, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv] at h
  refine h.trans ?_
  simp_rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun n => ∑ dirs : Fin n → Fin d,
      ∫ y : Fin d → ℝ, ‖iteratedFDeriv ℝ n F y (fun j => unitVector (dirs j))‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
    (Finset.mem_range.2 (show d + k < N + 1 by omega)))
  exact Finset.single_le_sum
    (f := fun D : Fin (d + k) → Fin d =>
      ∫ y : Fin d → ℝ, ‖iteratedFDeriv ℝ (d + k) F y (fun j => unitVector (D j))‖)
    (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ all)

end EinsteinFull
