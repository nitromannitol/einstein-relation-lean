import EinsteinFull.StroockVaradhan.ResolventIdentity
import EinsteinFull.StroockVaradhan.Mollifier

/-!
# The discounted occupation functional

For a path law `P` and `λ > 0`, `occ P λ F = ∫₀^∞ e^{-λ t} E F(X_t) dt` on bounded measurable
functions. It is linear, monotone, bounded by `sup |F| / λ`, and continuous under bounded
pointwise convergence. The resolvent identity reads `occ P λ (λ u - L u) = ∫ u dμ`.
-/

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The discounted occupation functional `∫₀^∞ e^{-λ t} E F(X_t) dt`. -/
noncomputable def occ (P : Measure (Path d)) (lam : ℝ) (F : Vec d → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ∫ γ, F (γ t.toNNReal) ∂P

section Basic

variable {P : Measure (Path d)} [IsProbabilityMeasure P] {lam : ℝ}

theorem integrable_comp_eval {F : Vec d → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ y, |F y| ≤ C) (t : ℝ) : Integrable (fun γ : Path d => F (γ t.toNNReal)) P :=
  Integrable.of_bound (hF.comp (continuous_eval_const _).measurable).aestronglyMeasurable C
    (Eventually.of_forall fun γ => by simpa only [Real.norm_eq_abs] using hC _)

theorem abs_marginalMean_le {F : Vec d → ℝ} {C : ℝ} (hC : ∀ y, |F y| ≤ C) (t : ℝ) :
    |∫ γ, F (γ t.toNNReal) ∂P| ≤ C := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C)
    (Eventually.of_forall fun γ => by simpa only [Real.norm_eq_abs] using hC _)).trans ?_
  simp

theorem measurable_marginalMean {F : Vec d → ℝ} (hF : Measurable F) :
    Measurable fun t : ℝ => ∫ γ, F (γ t.toNNReal) ∂P := by
  have hs := (measurable_observable_time (d := d) hF).stronglyMeasurable
  exact (hs.integral_prod_right' :
    StronglyMeasurable fun t : ℝ => ∫ γ, F (γ t.toNNReal) ∂P).measurable

theorem integrableOn_occ {F : Vec d → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ y, |F y| ≤ C)
    (hlam : 0 < lam) :
    IntegrableOn (fun t => Real.exp (-lam * t) * ∫ γ, F (γ t.toNNReal) ∂P) (Ioi 0) :=
  integrableOn_exp_mul_of_bound (measurable_marginalMean hF).aestronglyMeasurable
    (fun t _ => abs_marginalMean_le hC t) hlam

theorem abs_occ_le {F : Vec d → ℝ} {C : ℝ} (hC : ∀ y, |F y| ≤ C) (hlam : 0 < lam) :
    |occ P lam F| ≤ C / lam := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  unfold occ
  rw [← Real.norm_eq_abs]
  calc ‖∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ∫ γ, F (γ t.toNNReal) ∂P‖
      ≤ ∫ t in Ioi (0 : ℝ), C * Real.exp (-lam * t) := by
        refine norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 hlam).const_mul C)
          (Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_marginalMean_le hC t) (Real.exp_pos _).le
    _ = C / lam := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
        field_simp
        simp

theorem occ_add {F G : Vec d → ℝ} (hF : Measurable F) (hG : Measurable G) {C : ℝ}
    (hFC : ∀ y, |F y| ≤ C) (hGC : ∀ y, |G y| ≤ C) (hlam : 0 < lam) :
    occ P lam (fun y => F y + G y) = occ P lam F + occ P lam G := by
  unfold occ
  rw [← integral_add (integrableOn_occ hF hFC hlam) (integrableOn_occ hG hGC hlam)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [integral_add (integrable_comp_eval hF hFC t) (integrable_comp_eval hG hGC t), mul_add]

omit [IsProbabilityMeasure P] in
theorem occ_const_mul {F : Vec d → ℝ} (c : ℝ) :
    occ P lam (fun y => c * F y) = c * occ P lam F := by
  unfold occ
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [integral_const_mul]
  ring

theorem occ_sub {F G : Vec d → ℝ} (hF : Measurable F) (hG : Measurable G) {C : ℝ}
    (hFC : ∀ y, |F y| ≤ C) (hGC : ∀ y, |G y| ≤ C) (hlam : 0 < lam) :
    occ P lam (fun y => F y - G y) = occ P lam F - occ P lam G := by
  have hG' : ∀ y, |(fun y => (-1) * G y) y| ≤ C := fun y => by simpa using hGC y
  have h := occ_add (P := P) (G := fun y => (-1) * G y) hF (measurable_const.mul hG) hFC hG' hlam
  rw [occ_const_mul] at h
  have heq : (fun y => F y - G y) = fun y => F y + (-1) * G y := by
    funext y
    ring
  rw [heq, h]
  ring

theorem occ_finset_sum {ι : Type*} (s : Finset ι) {F : ι → Vec d → ℝ}
    (hF : ∀ i, Measurable (F i)) {C : ℝ} (hC : ∀ i y, |F i y| ≤ C) (hlam : 0 < lam) :
    occ P lam (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, occ P lam (F i) := by
  unfold occ
  rw [← integral_finsetSum _ fun i _ => integrableOn_occ (hF i) (hC i) hlam]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [integral_finsetSum _ fun i _ => integrable_comp_eval (hF i) (hC i) t, Finset.mul_sum]

theorem occ_mono {F G : Vec d → ℝ} (hF : Measurable F) (hG : Measurable G) {C : ℝ}
    (hFC : ∀ y, |F y| ≤ C) (hGC : ∀ y, |G y| ≤ C) (hFG : ∀ y, F y ≤ G y) (hlam : 0 < lam) :
    occ P lam F ≤ occ P lam G := by
  unfold occ
  refine setIntegral_mono_on (integrableOn_occ hF hFC hlam) (integrableOn_occ hG hGC hlam)
    measurableSet_Ioi fun t _ => ?_
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_comp_eval hF hFC t)
    (integrable_comp_eval hG hGC t) fun γ => hFG _) (Real.exp_pos _).le

theorem abs_occ_le_occ_abs {F : Vec d → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ y, |F y| ≤ C) (hlam : 0 < lam) :
    |occ P lam F| ≤ occ P lam (fun y => |F y|) := by
  have hFa : Measurable fun y => |F y| := continuous_abs.measurable.comp hF
  have hCa : ∀ y, |(fun y => |F y|) y| ≤ C := fun y => by simpa using hC y
  have hneg : occ P lam (fun y => (-1) * F y) = -occ P lam F := by
    rw [occ_const_mul]
    ring
  rw [abs_le]
  constructor
  · have h := occ_mono (P := P) (F := fun y => (-1) * F y) (measurable_const.mul hF) hFa
      (fun y => by simpa using hC y) hCa (fun y => by simpa using neg_le_abs (F y)) hlam
    linarith
  · exact occ_mono hF hFa hC hCa (fun y => le_abs_self (F y)) hlam

theorem tendsto_occ {F : ℕ → Vec d → ℝ} {G : Vec d → ℝ} (hF : ∀ n, Measurable (F n)) {C : ℝ}
    (hC : ∀ n y, |F n y| ≤ C) (hlim : ∀ y, Tendsto (fun n => F n y) atTop (𝓝 (G y)))
    (hlam : 0 < lam) : Tendsto (fun n => occ P lam (F n)) atTop (𝓝 (occ P lam G)) := by
  unfold occ
  refine tendsto_integral_of_dominated_convergence (fun t => C * Real.exp (-lam * t))
    (fun n => (integrableOn_occ (hF n) (hC n) hlam).aestronglyMeasurable)
    ((exp_neg_integrableOn_Ioi 0 hlam).const_mul C) (fun n => Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun t => ?_)
  · rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_marginalMean_le (hC n) t) (Real.exp_pos _).le
  · refine Tendsto.const_mul _ ?_
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (integrable_comp_eval (hF n) (hC n) t).aestronglyMeasurable)
      (integrable_const C) (fun n => Eventually.of_forall fun γ => ?_)
      (Eventually.of_forall fun γ => hlim _)
    simpa only [Real.norm_eq_abs] using hC n _

end Basic

/-- The resolvent identity in terms of the occupation functional. -/
theorem occ_resolvent {A : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}
    (h : BddCoef A b M) {μ : Measure (Vec d)} {P : Measure (Path d)}
    (hP : SolvesMPLaw (External.Draft.svGenerator A b) μ P) {u : Vec d → ℝ} {m : ℝ}
    (hu : BoundedC2 m u) {lam : ℝ} (hlam : 0 < lam) :
    occ P lam (fun y => lam * u y - External.Draft.svGenerator A b u y) = ∫ y, u y ∂μ :=
  resolvent_identity h hP hu hlam

end EinsteinFull.StroockVaradhan
