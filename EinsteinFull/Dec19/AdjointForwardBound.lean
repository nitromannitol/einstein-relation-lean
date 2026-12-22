import EinsteinFull.Dec19.AdjointForwardSup
import EinsteinRelation.Correctors.WeakPartialAddition
import EinsteinRelation.Correctors.PairedParabolicEquation

/-! Local sup estimate for the physical forward evolution of one fixed
continuous elliptic field. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace EinsteinFull
open EinsteinRelation Blueprint Correctors

variable {d : ℕ}

/-- A weak divergence on the whole space restricts to a set, after a change of
the data off null sets of that set. -/
theorem adj_weakDiv_of_eqOn {F F' : Vec d → Vec d} {h h' : Vec d → ℝ} (K : Set (Vec d))
    (hd : HasWeakDivergence univ F h)
    (hF : ∀ᵐ x ∂volume.restrict K, F' x = F x)
    (hh : ∀ᵐ x ∂volume.restrict K, h' x = h x)
    (hFl : ∀ j, LocallyIntegrableOn (fun x => F' x j) K)
    (hhl : LocallyIntegrableOn h' K) : HasWeakDivergence K F' h' := by
  refine ⟨hFl, hhl, fun φ hφ => ?_⟩
  obtain ⟨hφs, hφc, hφK⟩ := hφ
  have hd0 (x : Vec d) (hx : x ∉ K) : gradient φ x = 0 := by
    funext j
    unfold gradient coordinateDerivative
    rw [fderiv_of_notMem_tsupport ℝ (fun hm => hx (hφK hm))]
    rfl
  have h0 (x : Vec d) (hx : x ∉ K) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hx (hφK hm))
  have he := hd.2.2 φ ⟨hφs, hφc, subset_univ _⟩
  rw [Measure.restrict_univ] at he
  have h1 : (∫ x in K, dot (F' x) (gradient φ x)) = ∫ x, dot (F x) (gradient φ x) := by
    have e : (∫ x in K, dot (F' x) (gradient φ x)) = ∫ x in K, dot (F x) (gradient φ x) :=
      integral_congr_ae (hF.mono fun x hx => congrArg (fun w => dot w (gradient φ x)) hx)
    refine e.trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_)
    rw [hd0 x hx]
    simp [dot]
  have h2 : (∫ x in K, h' x * φ x) = ∫ x, h x * φ x := by
    have e : (∫ x in K, h' x * φ x) = ∫ x in K, h x * φ x :=
      integral_congr_ae (hh.mono fun x hx => congrArg (fun w => w * φ x) hx)
    refine e.trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_)
    rw [h0 x hx, mul_zero]
  rw [h1, h2, he]

/-- The local sup estimate for the forward evolution of data in the generator
domain. -/
theorem adj_forward_sup_regular (d : ℕ) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ A : C(Vec d, Mat d), (∀ x, S5Elliptic (A x) Λ) →
    ∀ (i : Fin d) (ζ : ℂ)
      (P : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalComplexSemigroup (fun x => A x) i ζ P →
    ∀ (t : ℝ≥0) (x₀ : Vec d) (R : ℝ), 0 < R → R ^ 2 ≤ (t : ℝ) → R * ‖ζ‖ ≤ 1 →
    ∀ f g, IsPhysicalComplexGeneratorPair (fun x => A x) i ζ f g →
    ∀ N : ℝ, 0 ≤ N →
      (∀ s : ℝ≥0, |(s : ℝ) - (t : ℝ)| ≤ R ^ 2 →
        ∫ x in {x | euclideanNorm (x - x₀) < R}, ‖(P s f) x‖ ^ 2 ≤ N ^ 2) →
      ∀ᵐ x ∂volume, euclideanNorm (x - x₀) < c * R →
        ‖(P t f) x‖ ≤ C * N / √(R ^ d) := by
  obtain ⟨C, c, hC, hc, hc1, hcore⟩ := adj_core_sup d Λ hΛ
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  refine ⟨Real.exp 4 * C, c, by positivity, hc, ?_⟩
  intro A hA i ζ P hP t x₀ R hR hRt hRζ f g hfg N hN hL2
  have ha : ∀ j k, MemLp (fun x => (A x j k : ℂ)) ∞ volume := fun j k =>
    memLp_top_of_bound
      (Complex.continuous_ofReal.comp (A.continuous.matrix_elem j k)).aestronglyMeasurable Λ
      (ae_of_all _ fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (hA x).entry_abs_le j k)
  have hA_ae : ∀ᵐ x ∂volume, S5Elliptic (A x) Λ := ae_of_all _ hA
  have hp : S5Semigroup P (IsPhysicalComplexGeneratorPair (fun x => A x) i ζ) :=
    ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2⟩
  -- the orbit, its gradient and the unit scale representatives
  obtain ⟨G, hG, hGc⟩ := physical_generator_orbit_continuous_gradient (fun x => A x) i ζ ha
    hΛ0 hA_ae (fun s => P s.toNNReal f) (fun s => P s.toNNReal g)
    ((hp.cont f).comp continuous_real_toNNReal) ((hp.cont g).comp continuous_real_toNNReal)
    (fun s => hp.map_gen hfg s.toNNReal)
  choose H hHm hHae using fun j =>
    c19_joint_l2_representative (μ := volume) (hGc j).stronglyMeasurable
  obtain ⟨X, Y, J, u', hXm, hYm, hu'c, hu0, hX, hXu, hYv, hJG, hY2, hJ2, htime⟩ :=
    adj_unit_scale hp t x₀ R hR hRt f g hfg G hGc H hHm hHae
  set Φ : Vec d → Vec d := fun z => x₀ + R • z with hΦ
  have hΦc : Continuous Φ := by fun_prop
  set ζ' : ℂ := (R : ℂ) * ζ with hζ'def
  have hζ' : ‖ζ'‖ ≤ 1 := by
    rw [hζ'def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact hRζ
  set K : Set (Vec d) := Metric.closedBall 0 1 with hK
  set U : Set (Vec d) := PDE.euclideanBall (0 : PDE.Vec d) 1 with hU
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hUo : IsOpen U := adj_isOpen_ball 1
  have hUK : U ⊆ K := adj_ball_subset_closedBall one_pos
  have hXl : ∀ s ∈ Icc (-1 : ℝ) 1, MemLp (fun z => X (s, z)) 2 volume := fun s hs =>
    (Lp.memLp (u' s)).ae_eq (hX s hs).symm
  have hYl : ∀ s, MemLp (fun z => Y (s, z)) 2 volume := fun s =>
    (((Lp.memLp (P ((t : ℝ) + R ^ 2 * s).toNNReal g)).aestronglyMeasurable.comp_quasiMeasurePreserving
      (adj_qmp x₀ hR)) |> fun _ => by
        have h := (Lp.memLp (adjPull x₀ R hR (P ((t : ℝ) + R ^ 2 * s).toNNReal g))).const_mul
          ((R ^ 2 : ℝ) : ℂ)
        refine h.ae_eq ?_
        filter_upwards [adjPull_coe x₀ hR (P ((t : ℝ) + R ^ 2 * s).toNNReal g), hYv s]
          with z h1 h2
        rw [h2, h1])
  have hJl : ∀ (s : ℝ) (j : Fin d), MemLp (fun z => J s z j) 2 volume := by
    intro s j
    have h := (Lp.memLp (adjPull x₀ R hR (G ((t : ℝ) + R ^ 2 * s) j))).const_mul (R : ℂ)
    refine h.ae_eq ?_
    filter_upwards [adjPull_coe x₀ hR (G ((t : ℝ) + R ^ 2 * s) j), hJG s j] with z h1 h2
    rw [h2, h1]
  have hmul : ∀ (j k : Fin d) (w : Vec d → ℂ), MemLp w 2 volume →
      MemLp (fun z => (A (Φ z) j k : ℂ) * w z) 2 volume := fun j k w hw =>
    hw.of_le_mul (c := Λ)
      ((Complex.continuous_ofReal.comp
        ((A.continuous.comp hΦc).matrix_elem j k)).aestronglyMeasurable.mul hw.aestronglyMeasurable)
      (ae_of_all _ fun z => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hA _).entry_abs_le j k) (norm_nonneg _))
  -- the unit scale flux and its divergence
  set F : ℝ → Vec d → Fin d → ℂ :=
    fun s z j => ∑ k, (A (Φ z) j k : ℂ) * J s z k with hFdef
  set q : ℝ → Vec d → ℂ :=
    fun s z => 2 * Y (s, z) - 2 * ζ' * ∑ j, (A (Φ z) j i : ℂ) * J s z j with hqdef
  have hFl : ∀ (s : ℝ) (j : Fin d), MemLp (fun z => F s z j) 2 volume := fun s j =>
    memLp_finsetSum _ fun k _ => hmul j k _ (hJl s k)
  have hql : ∀ s : ℝ, MemLp (fun z => q s z) 2 volume := fun s =>
    ((hYl s).const_mul 2).sub
      ((memLp_finsetSum _ fun j _ => hmul j i _ (hJl s j)).const_mul (2 * ζ'))
  have hdiv : ∀ (s : ℝ) (L : ℂ →L[ℝ] ℝ),
      HasWeakDivergence univ (fun z j => L (F s z j)) (fun z => L (q s z)) := by
    intro s L
    have hug := hp.map_gen hfg ((t : ℝ) + R ^ 2 * s).toNNReal
    have hd0 := adj_forward_generator_divergence (fun x => A x) i ζ ha _ _
      (G ((t : ℝ) + R ^ 2 * s)) (hG _) hug L
    refine adj_weakDiv x₀ hR (m := R) hd0 ?_ ?_ ?_ ?_ univ
    · intro j
      filter_upwards [ae_all_iff.mpr (fun k => hJG s k)] with z hz
      have he : F s z j = R • ∑ k, (A (Φ z) j k : ℂ) * G ((t : ℝ) + R ^ 2 * s) k (Φ z) := by
        rw [Complex.real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hz k]
        ring
      change L _ = R * L _
      rw [he, map_smul, smul_eq_mul]
    · filter_upwards [hYv s, ae_all_iff.mpr (fun k => hJG s k)] with z hz hzJ
      have he : q s z = (R ^ 2 : ℝ) • (2 * ((P ((t : ℝ) + R ^ 2 * s).toNNReal g) (Φ z) -
          ζ * ∑ j, (A (Φ z) j i : ℂ) * G ((t : ℝ) + R ^ 2 * s) j (Φ z))) := by
        have hs : (∑ j, (A (Φ z) j i : ℂ) * J s z j) =
            (R : ℂ) * ∑ j, (A (Φ z) j i : ℂ) * G ((t : ℝ) + R ^ 2 * s) j (Φ z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hzJ j]
          ring
        simp only [hqdef]
        rw [hs, hz, Complex.real_smul, hζ'def]
        push_cast
        ring
      change L _ = R * R * L _
      rw [he, map_smul, smul_eq_mul]
      ring
    · intro j
      exact (L.comp_memLp' (hFl s j)).locallyIntegrable one_le_two
    · exact (L.comp_memLp' (hql s)).locallyIntegrable one_le_two
  -- the weight
  set χ : ContDiffBump (0 : Vec d) := ⟨2, 3, two_pos, by norm_num⟩ with hχ
  set ex : Vec d → ℂ := fun z => Complex.exp (2 * ζ' * (z i : ℂ)) with hexdef
  set m : Vec d → ℂ := fun z => (χ z : ℂ) * ex z with hmdef
  have hex : ContDiff ℝ (⊤ : ℕ∞) ex :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)))).cexp
  have hm : ContDiff ℝ (⊤ : ℕ∞) m :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul hex
  have hmc : Continuous m := hm.continuous
  have hexn : ∀ z : Vec d, ‖ex z‖ = Real.exp ((2 * ζ').re * z i) := fun z => by
    simp only [hexdef, Complex.norm_exp, Complex.re_mul_ofReal]
  have hre : |(2 * ζ').re| ≤ 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  have hexle : ∀ (z : Vec d) (ρ : ℝ), |z i| ≤ ρ → ‖ex z‖ ≤ Real.exp (2 * ρ) ∧
      Real.exp (-(2 * ρ)) ≤ ‖ex z‖ := by
    intro z ρ hz
    have h : |(2 * ζ').re * z i| ≤ 2 * ρ := by
      rw [abs_mul]
      exact mul_le_mul hre hz (abs_nonneg _) zero_le_two
    rw [hexn]
    exact ⟨Real.exp_le_exp.mpr (abs_le.mp h).2, Real.exp_le_exp.mpr (abs_le.mp h).1⟩
  have hmle : ∀ z, ‖m z‖ ≤ Real.exp 6 := by
    intro z
    by_cases hz : χ z = 0
    · simp only [hmdef, hz, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    have h3 : z ∈ Metric.ball (0 : Vec d) 3 := by
      have := Function.mem_support.mpr hz
      rwa [χ.support_eq] at this
    have hzi : |z i| ≤ 3 := by
      rw [mem_ball_zero_iff] at h3
      exact (norm_le_pi_norm z i).trans h3.le
    rw [hmdef]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg χ.nonneg]
    refine (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans ?_
    refine (hexle z 3 hzi).1.trans_eq ?_
    norm_num
  have hχ1 : ∀ z ∈ Metric.closedBall (0 : Vec d) 2, χ z = 1 := fun z hz =>
    χ.one_of_mem_closedBall hz
  have hKz : ∀ z ∈ K, m z = ex z ∧ |z i| ≤ 1 := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have h := hχ1 z (Metric.closedBall_subset_closedBall one_le_two hz)
      simp only [hmdef, h, Complex.ofReal_one, one_mul]
    · rw [hK, mem_closedBall_zero_iff] at hz
      exact (norm_le_pi_norm z i).trans hz
  have hdm : ∀ z ∈ K, ∀ j : Fin d,
      fderiv ℝ m z (unitVector j) = if i = j then 2 * ζ' * m z else 0 := by
    intro z hz j
    have hev : m =ᶠ[𝓝 z] ex := by
      have h : Metric.ball (0 : Vec d) 2 ∈ 𝓝 z := by
        refine Metric.isOpen_ball.mem_nhds ?_
        rw [hK, mem_closedBall_zero_iff] at hz
        rw [mem_ball_zero_iff]
        linarith
      filter_upwards [h] with y hy
      have h := hχ1 y (Metric.ball_subset_closedBall hy)
      simp only [hmdef, h, Complex.ofReal_one, one_mul]
    have hd : HasFDerivAt ex
        (ex z • ((2 * ζ') • (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)))) z :=
      ((Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)).hasFDerivAt.const_mul
          (2 * ζ')).cexp
    rw [hev.fderiv_eq, hd.fderiv, (hKz z hz).1]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, unitVector, Pi.single_apply, Complex.ofRealCLM_apply,
      smul_eq_mul]
    split_ifs with h
    · rw [Complex.ofReal_one]
      ring
    · rw [Complex.ofReal_zero, mul_zero, mul_zero]
  -- derivatives of the real and imaginary parts
  set a : Vec d → ℝ := fun z => (m z).re with hadef
  set b : Vec d → ℝ := fun z => (m z).im with hbdef
  have has : ContDiff ℝ (⊤ : ℕ∞) a := Complex.reCLM.contDiff.comp hm
  have hbs : ContDiff ℝ (⊤ : ℕ∞) b := Complex.imCLM.contDiff.comp hm
  set dm : Fin d → Vec d → ℂ := fun j z => fderiv ℝ m z (unitVector j) with hdmdef
  have hdmc : ∀ j, Continuous (dm j) := fun j =>
    (hm.continuous_fderiv (by simp)).clm_apply continuous_const
  have hda : ∀ j z, coordinateDerivative j a z = (dm j z).re := by
    intro j z
    have h := (Complex.reCLM.hasFDerivAt.comp z
      (hm.differentiable (by simp) z).hasFDerivAt).fderiv
    change fderiv ℝ (Complex.reCLM ∘ m) z (unitVector j) = _
    rw [h]
    rfl
  have hdb : ∀ j z, coordinateDerivative j b z = (dm j z).im := by
    intro j z
    have h := (Complex.imCLM.hasFDerivAt.comp z
      (hm.differentiable (by simp) z).hasFDerivAt).fderiv
    change fderiv ℝ (Complex.imCLM ∘ m) z (unitVector j) = _
    rw [h]
    rfl
  -- the twisted functions
  set X' : ℝ × Vec d → ℂ := fun p => m p.2 * X p with hX'def
  set Y' : ℝ × Vec d → ℂ := fun p => m p.2 * Y p with hY'def
  set J' : ℝ → Vec d → Fin d → ℂ :=
    fun s z j => m z * J s z j + dm j z * X (s, z) with hJ'def
  have hmX : ∀ w : Vec d → ℂ, MemLp w 2 volume → MemLp (fun z => m z * w z) 2 volume :=
    fun w hw => hw.of_le_mul (c := Real.exp 6)
      (hmc.aestronglyMeasurable.mul hw.aestronglyMeasurable)
      (ae_of_all _ fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hmle z) (norm_nonneg _))
  set w' : ℝ → Lp ℂ 2 (volume : Measure (Vec d)) :=
    fun s => (hmX _ (Lp.memLp (u' s))).toLp _ with hw'def
  have hw'c : Continuous w' := by
    refine (LipschitzWith.of_dist_le_mul (K := (Real.exp 6).toNNReal)
      (f := fun v : Lp ℂ 2 (volume : Measure (Vec d)) => (hmX _ (Lp.memLp v)).toLp _)
      fun v v' => ?_).continuous.comp hu'c
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos 6).le]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(hmX _ (Lp.memLp v)).coeFn_toLp, (hmX _ (Lp.memLp v')).coeFn_toLp,
      Lp.coeFn_sub ((hmX _ (Lp.memLp v)).toLp _) ((hmX _ (Lp.memLp v')).toLp _),
      Lp.coeFn_sub v v'] with z h1 h2 h3 h4
    rw [h3, h4, Pi.sub_apply, Pi.sub_apply, h1, h2, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hmle z) (norm_nonneg _)
  have hX' : ∀ s ∈ Icc (-1 : ℝ) 1, (fun z => X' (s, z)) =ᵐ[volume] w' s := by
    intro s hs
    filter_upwards [hX s hs, (hmX _ (Lp.memLp (u' s))).coeFn_toLp] with z h1 h2
    rw [show w' s z = m z * u' s z from h2, ← h1]
  have hXK := (adj_memLp_joint isCompact_Icc hu'c hXm hX).mono_measure
    (Measure.prod_mono le_rfl Measure.restrict_le_self :
      (volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict K) ≤
        (volume.restrict (Icc (-1 : ℝ) 1)).prod volume)
  have hmK : ∀ (w : ℝ × Vec d → ℂ) (c : Vec d → ℂ), Continuous c →
      MemLp w 2 ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict K)) →
      MemLp (fun p => c p.2 * w p) 2
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict K)) := by
    intro w c hc hw
    obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hc.continuousOn
    refine hw.of_le_mul (c := B)
      ((hc.comp continuous_snd).aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
    have hmem : ∀ᵐ p : ℝ × Vec d
        ∂((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict K)), p.2 ∈ K := by
      refine (Measure.ae_prod_iff_ae_ae (measurable_snd hKc.measurableSet)).mpr ?_
      exact ae_of_all _ fun _ => ae_restrict_mem hKc.measurableSet
    filter_upwards [hmem] with p hp
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _ hp) (norm_nonneg _)
  have hY'2 : MemLp Y' 2 ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict K)) :=
    hmK Y m hmc (hY2.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
  have hJ'2 : ∀ j, MemLp (fun p : ℝ × Vec d => J' p.1 p.2 j) 2
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict K)) := fun j =>
    (hmK _ m hmc ((hJ2 j).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self))).add (hmK X (dm j) (hdmc j) hXK)
  have htime' : ∀ᵐ x ∂volume.restrict K, ∀ L : ℂ →L[ℝ] ℝ,
      ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ (-1) = 0 → ψ 1 = 0 →
        (∫ s in (-1 : ℝ)..1,
          deriv ψ s * L (X' (s, x)) + ψ s * L (Y' (s, x))) = 0 := by
    filter_upwards [htime K hKc] with x hx L ψ hψ hψa hψb
    exact hx (L.comp (ContinuousLinearMap.mul ℝ ℂ (m x))) ψ hψ hψa hψb
  have hgrad' : ∀ s ∈ Icc (-1 : ℝ) 1,
      HasWeakGradient U (fun x => (X' (s, x)).re) (fun x j => (J' s x j).re) ∧
      HasWeakGradient U (fun x => (X' (s, x)).im) (fun x j => (J' s x j).im) := by
    intro s hs
    have hXu' : (fun z => X (s, z)) =ᵐ[volume]
        fun z => (P ((t : ℝ) + R ^ 2 * s).toNNReal f) (x₀ + R • z) := hXu s hs
    have hG' := hG ((t : ℝ) + R ^ 2 * s)
    have hwr : ∀ j, HasWeakPartialDerivative U j (fun x => (X (s, x)).re)
        (fun x => (J s x j).re) := by
      intro j
      refine adj_weakPartial x₀ hR j (m := 1) (hG'.1 j) ?_ ?_ ?_ ?_ U
      · filter_upwards [hXu'] with z hz
        rw [hz, one_mul]
      · filter_upwards [hJG s j] with z hz
        rw [hz, one_mul, Complex.re_ofReal_mul]
      · exact (hXl s hs).re.locallyIntegrable one_le_two
      · exact (hJl s j).re.locallyIntegrable one_le_two
    have hwi : ∀ j, HasWeakPartialDerivative U j (fun x => (X (s, x)).im)
        (fun x => (J s x j).im) := by
      intro j
      refine adj_weakPartial x₀ hR j (m := 1) (hG'.2 j) ?_ ?_ ?_ ?_ U
      · filter_upwards [hXu'] with z hz
        rw [hz, one_mul]
      · filter_upwards [hJG s j] with z hz
        rw [hz, one_mul, Complex.im_ofReal_mul]
      · exact (hXl s hs).im.locallyIntegrable one_le_two
      · exact (hJl s j).im.locallyIntegrable one_le_two
    constructor <;> intro j
    · have h := hasWeakPartialDerivative_sub
        (hasWeakPartialDerivative_mul_smooth hUo j (hwr j) has)
        (hasWeakPartialDerivative_mul_smooth hUo j (hwi j) hbs)
      convert h using 1
      · funext x
        simp only [hX'def, hadef, hbdef, Complex.mul_re]
      · funext x
        rw [hda, hdb]
        simp only [hJ'def, hadef, hbdef, Complex.add_re, Complex.mul_re]
        ring
    · have h := hasWeakPartialDerivative_add
        (hasWeakPartialDerivative_mul_smooth hUo j (hwi j) has)
        (hasWeakPartialDerivative_mul_smooth hUo j (hwr j) hbs)
      convert h using 1
      · funext x
        simp only [hX'def, hadef, hbdef, Complex.mul_im]
      · funext x
        rw [hda, hdb]
        simp only [hJ'def, hadef, hbdef, Complex.add_im, Complex.mul_im]
        ring
  have hspace' : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ L : ℂ →L[ℝ] ℝ,
      HasWeakDivergence K
        (fun x j => L ((∑ k, (A (Φ x) j k : ℂ) * J' s x k) -
          2 * ζ' * (A (Φ x) j i : ℂ) * X' (s, x)))
        (fun x => L (2 * Y' (s, x))) := by
    intro s hs L
    set L' : ℂ →L[ℝ] ℝ := -(L.comp (ContinuousLinearMap.mul ℝ ℂ Complex.I)) with hL'
    have h := hasWeakDivergence_sub
      (hasWeakDivergence_mul_smooth isOpen_univ (hdiv s L) has)
      (hasWeakDivergence_mul_smooth isOpen_univ (hdiv s L') hbs)
    have hsplit : ∀ w v : ℂ, L (w * v) = w.re * L v - w.im * L' v := by
      intro w v
      have e : w * v = w.re • v + w.im • (Complex.I * v) := by
        rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im]
      rw [e, map_add, map_smul, map_smul]
      simp only [hL', _root_.neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_apply', smul_eq_mul]
      ring
    have hflux : ∀ x ∈ K, ∀ j, (∑ k, (A (Φ x) j k : ℂ) * J' s x k) -
        2 * ζ' * (A (Φ x) j i : ℂ) * X' (s, x) = m x * F s x j := by
      intro x hx j
      have hJx : ∀ k, J' s x k = m x * J s x k +
          (if i = k then 2 * ζ' * m x else 0) * X (s, x) := fun k => by
        simp only [hJ'def, hdmdef, hdm x hx k]
      simp only [hJx, mul_add, Finset.sum_add_distrib, ite_mul, zero_mul, mul_ite,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, hFdef, hX'def]
      rw [Finset.mul_sum]
      have e : (∑ k, (A (Φ x) j k : ℂ) * (m x * J s x k)) =
          ∑ k, m x * ((A (Φ x) j k : ℂ) * J s x k) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [e]
      ring
    have hsum : ∀ x ∈ K, (∑ j, dm j x * F s x j) = 2 * ζ' * m x * F s x i := by
      intro x hx
      simp only [hdmdef, hdm x hx, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
    refine adj_weakDiv_of_eqOn K h ?_ ?_ ?_ ?_
    · filter_upwards [ae_restrict_mem hKc.measurableSet] with x hx
      funext j
      rw [hflux x hx j, hsplit]
      rfl
    · filter_upwards [ae_restrict_mem hKc.measurableSet] with x hx
      have e : 2 * Y' (s, x) = m x * q s x + ∑ j, dm j x * F s x j := by
        rw [hsum x hx]
        have hsym : (∑ j, (A (Φ x) j i : ℂ) * J s x j) = F s x i := by
          simp only [hFdef]
          exact Finset.sum_congr rfl fun j _ => by rw [(hA (Φ x)).symm j i]
        simp only [hqdef, hY'def, hsym]
        ring
      have e2 : L (∑ j, dm j x * F s x j) =
          (∑ j, L (F s x j) * (dm j x).re) - ∑ j, L' (F s x j) * (dm j x).im := by
        rw [map_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hsplit]; ring
      have eg : ∀ (w : Vec d) (c : Vec d → ℝ), dot w (gradient c x) =
          ∑ j, w j * coordinateDerivative j c x := fun _ _ => rfl
      rw [e, map_add, hsplit (m x) (q s x), e2]
      simp only [eg, hda, hdb]
      simp only [hadef, hbdef]
      ring
    · intro j
      have hJ'l : ∀ k, MemLp (fun x => J' s x k) 2 (volume.restrict K) := fun k => by
        refine ((hmX _ (hJl s k)).mono_measure Measure.restrict_le_self).add ?_
        obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hdmc k).continuousOn
        refine ((hXl s hs).mono_measure Measure.restrict_le_self).of_le_mul (c := B)
          ((hdmc k).aestronglyMeasurable.mul
            ((hXl s hs).mono_measure Measure.restrict_le_self).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem hKc.measurableSet] with x hx
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB _ hx) (norm_nonneg _)
      have h1 : MemLp (fun x => (∑ k, (A (Φ x) j k : ℂ) * J' s x k) -
          2 * ζ' * (A (Φ x) j i : ℂ) * X' (s, x)) 2 (volume.restrict K) := by
        have hsum : MemLp (fun x => ∑ k, (A (Φ x) j k : ℂ) * J' s x k) 2
            (volume.restrict K) := by
          refine memLp_finsetSum _ fun k _ => ?_
          refine (hJ'l k).of_le_mul (c := Λ)
            ((Complex.continuous_ofReal.comp
              ((A.continuous.comp hΦc).matrix_elem j k)).aestronglyMeasurable.mul
              (hJ'l k).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right ((hA _).entry_abs_le j k) (norm_nonneg _)
        have hXt := ((hmul j i _ (hmX _ (hXl s hs))).const_mul (2 * ζ')).mono_measure
          (Measure.restrict_le_self (s := K))
        refine hsum.sub (hXt.ae_eq (ae_of_all _ fun x => ?_))
        simp only [hX'def]
        ring
      have : IsFiniteMeasure (volume.restrict K) :=
        isFiniteMeasure_restrict.mpr hKc.measure_ne_top
      exact IntegrableOn.locallyIntegrableOn ((L.comp_memLp' h1).integrable one_le_two)
    · exact ((L.comp_memLp' ((hmX _ (hYl s)).const_mul 2)).locallyIntegrable
        one_le_two).locallyIntegrableOn _
  -- the unit scale bound
  set E : Set (Vec d) := {x | euclideanNorm (x - x₀) < R} with hE
  have hEm : MeasurableSet E := by
    have hc : Continuous fun x : Vec d => euclideanNorm (x - x₀) := by
      unfold euclideanNorm euclideanSq dot
      fun_prop
    exact measurableSet_lt hc.measurable measurable_const
  set N' : ℝ := Real.exp 2 * (N / √(R ^ d)) with hN'def
  have hN' : 0 ≤ N' := by positivity
  have hinner : ∀ s ∈ Icc (-1 : ℝ) 1,
      (∫⁻ w in U, ‖X' (s, w)‖ₑ ^ 2) ≤ ENNReal.ofReal (N' ^ 2) := by
    intro s hs
    set v : Lp ℂ 2 (volume : Measure (Vec d)) := P ((t : ℝ) + R ^ 2 * s).toNNReal f with hv
    have hUm : MeasurableSet U := hUo.measurableSet
    have hvsm : Measurable fun x => ‖v x‖ₑ ^ 2 :=
      ((Lp.stronglyMeasurable v).measurable.enorm).pow_const 2
    have h1 : (∫⁻ w in U, ‖X' (s, w)‖ₑ ^ 2) ≤
        ∫⁻ w, ENNReal.ofReal (Real.exp 2 ^ 2) *
          E.indicator (fun x => ‖v x‖ₑ ^ 2) (x₀ + R • w) := by
      rw [← lintegral_indicator hUm]
      refine lintegral_mono_ae ?_
      filter_upwards [hXu s hs] with z hz
      by_cases hzm : z ∈ U
      · have hzE : x₀ + R • z ∈ E := by
          rw [hU, adj_mem_ball one_pos] at hzm
          rw [hE, mem_setOf_eq, add_sub_cancel_left, adj_euclideanNorm_smul hR.le]
          nlinarith
        rw [Set.indicator_of_mem hzm, Set.indicator_of_mem hzE]
        have hmz : ‖m z‖ ≤ Real.exp 2 := by
          obtain ⟨e1, e2⟩ := hKz z (hUK hzm)
          rw [e1]
          refine (hexle z 1 e2).1.trans_eq ?_
          rw [mul_one]
        have hn : ‖X' (s, z)‖ ≤ Real.exp 2 * ‖v (x₀ + R • z)‖ := by
          simp only [hX'def, norm_mul]
          rw [hz]
          exact mul_le_mul_of_nonneg_right hmz (norm_nonneg _)
        rw [← ofReal_norm (X' (s, z)), ← ofReal_norm (v (x₀ + R • z)),
          ENNReal.ofReal_pow (Real.exp_pos _).le, ← mul_pow,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hn) 2
      · rw [Set.indicator_of_notMem hzm]
        exact zero_le
    have h3 : (∫⁻ x, E.indicator (fun x => ‖v x‖ₑ ^ 2) x) ≤ ENNReal.ofReal (N ^ 2) := by
      rw [lintegral_indicator hEm]
      have hint : Integrable (fun x => ‖v x‖ ^ 2) (volume.restrict E) :=
        (Lp.memLp v).norm.integrable_sq.mono_measure Measure.restrict_le_self
      have he : (∫⁻ x in E, ‖v x‖ₑ ^ 2) = ENNReal.ofReal (∫ x in E, ‖v x‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg _)]
        refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [he]
      have hτ0 : 0 ≤ (t : ℝ) + R ^ 2 * s := by nlinarith [hs.1, sq_nonneg R]
      refine ENNReal.ofReal_le_ofReal (hL2 _ ?_)
      rw [Real.coe_toNNReal _ hτ0, add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg R)]
      exact mul_le_of_le_one_right (sq_nonneg R) (abs_le.mpr ⟨hs.1, hs.2⟩)
    refine h1.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      adj_lintegral_affine x₀ hR (hvsm.indicator hEm), hN'def, mul_pow,
      ENNReal.ofReal_mul (by positivity), div_pow, Real.sq_sqrt (pow_pos hR d).le,
      div_eq_inv_mul, ENNReal.ofReal_mul (p := (R ^ d)⁻¹) (by positivity)]
    gcongr
  have h5 := hcore (A.comp ⟨Φ, hΦc⟩) (fun x => hA _) i ζ' hζ' X' Y' J' w'
    ((hmc.measurable.comp measurable_snd).mul hXm) hw'c hX' hY'2 hJ'2 htime' hgrad' hspace'
    N' hN' hinner
  have h6 : ∀ᵐ z ∂volume, euclideanNorm z < c →
      ‖(P t f) (x₀ + R • z)‖ ≤ Real.exp 4 * C * (N / √(R ^ d)) := by
    filter_upwards [h5, adjPull_coe x₀ hR (P t f),
      (hmX _ (Lp.memLp (u' 0))).coeFn_toLp] with z hz h2 h3 hzc
    have h := hz hzc
    have hzK : z ∈ K := by
      refine hUK ?_
      rw [hU, adj_mem_ball one_pos]
      exact lt_of_lt_of_le hzc hc1
    obtain ⟨e1, e2⟩ := hKz z hzK
    have hlow : Real.exp (-2) ≤ ‖m z‖ := by
      rw [e1]
      refine le_trans (le_of_eq ?_) (hexle z 1 e2).2
      rw [mul_one]
    rw [show w' 0 z = m z * u' 0 z from h3, norm_mul, hu0, h2] at h
    have h' := (mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans h
    have e : Real.exp 2 * Real.exp (-2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have e4 : Real.exp 2 * Real.exp 2 = Real.exp 4 := by
      rw [← Real.exp_add]
      norm_num
    have h'' := mul_le_mul_of_nonneg_left h' (Real.exp_pos 2).le
    rw [← mul_assoc, e, one_mul] at h''
    refine h''.trans_eq ?_
    rw [hN'def, ← e4]
    ring
  have h7 := (adj_qmp (-(R⁻¹ • x₀)) (inv_pos.mpr hR)).ae h6
  filter_upwards [h7] with x hx hxb
  have e' : -(R⁻¹ • x₀) + R⁻¹ • x = R⁻¹ • (x - x₀) := by
    rw [smul_sub]
    abel
  have e : x₀ + R • (R⁻¹ • (x - x₀)) = x := by
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
  have h := hx (by
    rw [e', adj_euclideanNorm_smul (inv_pos.mpr hR).le, inv_mul_lt_iff₀ hR, mul_comm R]
    exact hxb)
  rw [e', e] at h
  rwa [mul_div_assoc]

end EinsteinFull
