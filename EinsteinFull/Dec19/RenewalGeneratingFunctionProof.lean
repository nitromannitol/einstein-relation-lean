import EinsteinFull.Dec19.RenewalMomentProof
import EinsteinFull.Work.W5.UniformLatticeRenewalProof
import EinsteinFull.Regeneration.LatticeSupport

/-!
# The generating function of the tail of the first regeneration time

Exponential convergence of the renewal sequence gives a representation of the inverse of the
generating function of the tail on a disc of radius larger than one. This gives a lower bound for
the generating function there.
-/

open MeasureTheory Metric
open scoped NNReal ENNReal Topology

namespace EinsteinFull.Dec19

open EinsteinRelation

private lemma convolutionPower_eq_zero {p : ℕ → ℝ} (hp0 : p 0 = 0) :
    ∀ j n : ℕ, n < j → latticeConvolutionPower p j n = 0 := by
  intro j
  induction j with
  | zero => intro n h; omega
  | succ j ih =>
    intro n h
    rw [latticeConvolutionPower]
    refine Finset.sum_eq_zero fun k hk => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [hp0, zero_mul]
    · rw [ih (n - k) (by have := Finset.mem_range.mp hk; omega), mul_zero]

private lemma renewalSequence_eq_sum {p : ℕ → ℝ} (hp0 : p 0 = 0) {n N : ℕ} (h : n < N) :
    (∑' j : ℕ, latticeConvolutionPower p j n) =
      ∑ j ∈ Finset.range N, latticeConvolutionPower p j n :=
  tsum_eq_sum fun j hj => convolutionPower_eq_zero hp0 j n (by
    have := Finset.mem_range.not.mp hj
    omega)

private lemma renewalSequence_zero {p : ℕ → ℝ} (hp0 : p 0 = 0) :
    (∑' j : ℕ, latticeConvolutionPower p j 0) = 1 := by
  rw [renewalSequence_eq_sum hp0 (N := 1) (by omega), Finset.sum_range_one]
  rfl

private lemma renewalSequence_succ {p : ℕ → ℝ} (hp0 : p 0 = 0) (n : ℕ) :
    (∑' j : ℕ, latticeConvolutionPower p j (n + 1)) =
      ∑ k ∈ Finset.range (n + 2), p k * ∑' j : ℕ, latticeConvolutionPower p j (n + 1 - k) := by
  rw [renewalSequence_eq_sum hp0 (N := n + 2) (by omega), Finset.sum_range_succ']
  have h0 : latticeConvolutionPower p 0 (n + 1) = 0 := by simp [latticeConvolutionPower]
  rw [h0, add_zero]
  simp only [latticeConvolutionPower]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [hp0]
  · rw [renewalSequence_eq_sum hp0 (n := n + 1 - k) (N := n + 1) (by omega), Finset.mul_sum]

set_option maxHeartbeats 800000 in
/-- If a distribution on the positive integers has an exponential moment and its renewal sequence
converges exponentially fast, then the generating function of its tail is analytic on a
neighbourhood of a closed disc of radius larger than one and bounded below there. The radius and
the bound depend only on the constants. -/
theorem tailSeries_analytic_and_bounded_below (a c C M : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hC : 0 < C) (hM : 0 < M) :
    ∃ ρ κ : ℝ, 0 < ρ ∧ 0 < κ ∧ ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n) → p 0 = 0 → HasSum p 1 →
      Summable (fun n : ℕ => p n * Real.exp (a * n)) →
      (∑' n : ℕ, p n * Real.exp (a * n)) ≤ M →
      (∀ n : ℕ, |(∑' j : ℕ, latticeConvolutionPower p j n) - (∑' n : ℕ, p n * (n : ℝ))⁻¹| ≤
        C * Real.exp (-c * n)) →
      AnalyticOnNhd ℂ
        (fun z : ℂ => ∑' n : ℕ, ((1 - ∑ k ∈ Finset.range (n + 1), p k : ℝ) : ℂ) * z ^ n)
        (closedBall 0 (1 + ρ)) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 + ρ →
        Summable (fun n : ℕ =>
          ‖((1 - ∑ k ∈ Finset.range (n + 1), p k : ℝ) : ℂ) * z ^ n‖) ∧
        κ ≤ ‖∑' n : ℕ, ((1 - ∑ k ∈ Finset.range (n + 1), p k : ℝ) : ℂ) * z ^ n‖ := by
  set e : ℝ := min a c with he
  have he0 : 0 < e := lt_min ha hc
  have hea : e ≤ a := min_le_left _ _
  have hec : e ≤ c := min_le_right _ _
  set ρ : ℝ := Real.exp (e / 2) - 1 with hρdef
  set R : ℝ := Real.exp (3 * e / 4) with hRdef
  have hρ : 0 < ρ := by
    have := Real.one_lt_exp_iff.mpr (show 0 < e / 2 by linarith)
    linarith
  have h1ρ : 1 + ρ = Real.exp (e / 2) := by rw [hρdef]; ring
  have hρR : 1 + ρ < R := by
    rw [h1ρ, hRdef]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h1R : (1 : ℝ) ≤ R := by linarith
  set r₁ : ℝ := Real.exp (-(e / 4)) with hr₁
  set r₂ : ℝ := Real.exp (-(e / 2)) with hr₂
  have hr₁1 : r₁ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr₂1 : r₂ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set B : ℝ := 1 + (2 + ρ) * (C * (1 - r₂)⁻¹) with hBdef
  have hB : 0 < B := by
    have : 0 ≤ (1 - r₂)⁻¹ := inv_nonneg.mpr (by linarith)
    positivity
  refine ⟨ρ, B⁻¹, hρ, inv_pos.mpr hB, ?_⟩
  intro p hp hp0 hsum hexp hexpM hrenewal
  set q : ℕ → ℝ := fun n => 1 - ∑ k ∈ Finset.range (n + 1), p k with hq
  set u : ℕ → ℝ := fun n => ∑' j : ℕ, latticeConvolutionPower p j n with hu
  set m : ℝ := ∑' n : ℕ, p n * (n : ℝ) with hm
  -- the tail of the distribution
  have hqtail : ∀ n, q n = ∑' k : ℕ, p (k + (n + 1)) := by
    intro n
    have := hsum.summable.sum_add_tsum_nat_add (n + 1)
    rw [hsum.tsum_eq] at this
    simp only [hq]
    linarith
  have hq0le : ∀ n, 0 ≤ q n := fun n => by
    rw [hqtail]
    exact tsum_nonneg fun k => hp _
  have hqle : ∀ n : ℕ, q n ≤ M * Real.exp (-(a * n)) := by
    intro n
    rw [hqtail]
    have hw := (summable_nat_add_iff (n + 1)).mpr hexp
    have hshift : (∑' k : ℕ, p (k + (n + 1)) * Real.exp (a * ((k + (n + 1) : ℕ) : ℝ))) ≤ M := by
      refine le_trans ?_ hexpM
      have := hexp.sum_add_tsum_nat_add (n + 1)
      have h0 : 0 ≤ ∑ k ∈ Finset.range (n + 1), p k * Real.exp (a * k) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (Real.exp_pos _).le
      linarith
    calc (∑' k : ℕ, p (k + (n + 1)))
        ≤ ∑' k : ℕ, Real.exp (-(a * n)) *
            (p (k + (n + 1)) * Real.exp (a * ((k + (n + 1) : ℕ) : ℝ))) := by
          refine Summable.tsum_le_tsum (fun k => ?_)
            ((summable_nat_add_iff (n + 1)).mpr hsum.summable) (hw.mul_left _)
          have h1 : (1 : ℝ) ≤ Real.exp (-(a * n)) * Real.exp (a * ((k + (n + 1) : ℕ) : ℝ)) := by
            rw [← Real.exp_add]
            refine Real.one_le_exp ?_
            push_cast
            have : 0 ≤ a * ((k : ℝ) + 1) := mul_nonneg ha.le (by positivity)
            nlinarith
          calc p (k + (n + 1)) = p (k + (n + 1)) * 1 := (mul_one _).symm
            _ ≤ p (k + (n + 1)) * (Real.exp (-(a * n)) *
                Real.exp (a * ((k + (n + 1) : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left h1 (hp _)
            _ = _ := by ring
      _ = Real.exp (-(a * n)) *
            ∑' k : ℕ, p (k + (n + 1)) * Real.exp (a * ((k + (n + 1) : ℕ) : ℝ)) := tsum_mul_left
      _ ≤ Real.exp (-(a * n)) * M := mul_le_mul_of_nonneg_left hshift (Real.exp_pos _).le
      _ = M * Real.exp (-(a * n)) := mul_comm _ _
  -- the mean is at least one
  have hmeansum : Summable (fun n : ℕ => p n * (n : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hp n) (Nat.cast_nonneg _))
      (fun n => ?_) (hexp.mul_left a⁻¹)
    have h1 : (n : ℝ) ≤ a⁻¹ * Real.exp (a * n) := by
      rw [le_inv_mul_iff₀ ha]
      have := Real.add_one_le_exp (a * n)
      linarith
    calc p n * (n : ℝ) ≤ p n * (a⁻¹ * Real.exp (a * n)) := mul_le_mul_of_nonneg_left h1 (hp n)
      _ = a⁻¹ * (p n * Real.exp (a * n)) := by ring
  have hm1 : 1 ≤ m := by
    rw [← hsum.tsum_eq, hm]
    refine Summable.tsum_le_tsum (fun n => ?_) hsum.summable hmeansum
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hp0]
    · exact le_mul_of_one_le_right (hp n) (by exact_mod_cast hn)
  have hminv : ‖((m⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hm1
  -- the two series on the larger disc
  have hqterm : ∀ (x : ℝ) (z : ℂ), x < a → ‖z‖ ≤ Real.exp x → ∀ n : ℕ,
      ‖(q n : ℂ) * z ^ n‖ ≤ M * Real.exp (x - a) ^ n := by
    intro x z _ hz n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hq0le n)]
    calc q n * ‖z‖ ^ n ≤ (M * Real.exp (-(a * n))) * Real.exp x ^ n :=
          mul_le_mul (hqle n) (pow_le_pow_left₀ (norm_nonneg _) hz n) (by positivity)
            (by positivity)
      _ = M * Real.exp (x - a) ^ n := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hEterm : ∀ (x : ℝ) (z : ℂ), ‖z‖ ≤ Real.exp x → ∀ n : ℕ,
      ‖((u n - m⁻¹ : ℝ) : ℂ) * z ^ n‖ ≤ C * Real.exp (x - c) ^ n := by
    intro x z hz n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |u n - m⁻¹| * ‖z‖ ^ n ≤ (C * Real.exp (-c * n)) * Real.exp x ^ n :=
          mul_le_mul (hrenewal n) (pow_le_pow_left₀ (norm_nonneg _) hz n) (by positivity)
            (by positivity)
      _ = C * Real.exp (x - c) ^ n := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hgeomq : Real.exp (3 * e / 4 - a) ≤ r₁ := Real.exp_le_exp.mpr (by linarith)
  have hgeomE : Real.exp (3 * e / 4 - c) ≤ r₁ := Real.exp_le_exp.mpr (by linarith)
  have hr₁0 : 0 ≤ r₁ := (Real.exp_pos _).le
  have hqR : ∀ z : ℂ, ‖z‖ ≤ R → ∀ n : ℕ, ‖(q n : ℂ) * z ^ n‖ ≤ M * r₁ ^ n := by
    intro z hz n
    exact (hqterm (3 * e / 4) z (by linarith) hz n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hgeomq n) hM.le)
  have hER : ∀ z : ℂ, ‖z‖ ≤ R → ∀ n : ℕ,
      ‖((u n - m⁻¹ : ℝ) : ℂ) * z ^ n‖ ≤ C * r₁ ^ n := by
    intro z hz n
    exact (hEterm (3 * e / 4) z hz n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hgeomE n) hC.le)
  have hgeom₁ : Summable (fun n : ℕ => r₁ ^ n) := summable_geometric_of_lt_one hr₁0 hr₁1
  set ψ : ℂ → ℂ := fun z => ∑' n : ℕ, (q n : ℂ) * z ^ n with hψ
  set E : ℂ → ℂ := fun z => ∑' n : ℕ, ((u n - m⁻¹ : ℝ) : ℂ) * z ^ n with hE
  set G : ℂ → ℂ := fun z => ((m⁻¹ : ℝ) : ℂ) + (1 - z) * E z with hG
  have hmem : ∀ z : ℂ, z ∈ ball (0 : ℂ) R → ‖z‖ ≤ R := fun z hz =>
    (mem_ball_zero_iff.mp hz).le
  have hψd : DifferentiableOn ℂ ψ (ball 0 R) :=
    Complex.differentiableOn_tsum_of_summable_norm (hgeom₁.mul_left M)
      (fun n => ((differentiable_pow n).const_mul _).differentiableOn) isOpen_ball
      (fun n z hz => hqR z (hmem z hz) n)
  have hEd : DifferentiableOn ℂ E (ball 0 R) :=
    Complex.differentiableOn_tsum_of_summable_norm (hgeom₁.mul_left C)
      (fun n => ((differentiable_pow n).const_mul _).differentiableOn) isOpen_ball
      (fun n z hz => hER z (hmem z hz) n)
  have hGd : DifferentiableOn ℂ G (ball 0 R) :=
    (differentiableOn_const _).add
      (((differentiableOn_const _).sub differentiableOn_id).mul hEd)
  -- the identity on the unit disc
  have hone : ∀ z : ℂ, ‖z‖ < 1 → ψ z * G z = 1 := by
    intro z hz
    have hzR : ‖z‖ ≤ R := hz.le.trans h1R
    have hzn : Summable (fun n : ℕ => ‖z‖ ^ n) := summable_geometric_of_lt_one (norm_nonneg _) hz
    have hp1 : ∀ n, p n ≤ 1 := fun n => le_hasSum hsum n fun k _ => hp k
    have hpn : Summable (fun n : ℕ => ‖(p n : ℂ) * z ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hzn
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hp n)]
      exact mul_le_of_le_one_left (by positivity) (hp1 n)
    have hubound : ∀ n, |u n| ≤ 1 + C := by
      intro n
      have h1 := hrenewal n
      have h2 : C * Real.exp (-c * n) ≤ C := by
        refine mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr ?_)
        have : 0 ≤ c * n := mul_nonneg hc.le (Nat.cast_nonneg _)
        linarith
      have h3 : |m⁻¹| ≤ 1 := by
        rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
        exact inv_le_one_of_one_le₀ hm1
      have h4 : |u n| ≤ |u n - m⁻¹| + |m⁻¹| := by
        have := abs_add_le (u n - m⁻¹) m⁻¹
        rwa [sub_add_cancel] at this
      linarith
    have hun : Summable (fun n : ℕ => ‖(u n : ℂ) * z ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hzn.mul_left (1 + C))
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hubound n) (by positivity)
    set f : ℂ := ∑' n : ℕ, (p n : ℂ) * z ^ n with hf
    set U : ℂ := ∑' n : ℕ, (u n : ℂ) * z ^ n with hU
    have hfs : Summable (fun n : ℕ => (p n : ℂ) * z ^ n) := hpn.of_norm
    have hUs : Summable (fun n : ℕ => (u n : ℂ) * z ^ n) := hun.of_norm
    have hqs : Summable (fun n : ℕ => (q n : ℂ) * z ^ n) :=
      Summable.of_norm_bounded (hgeom₁.mul_left M) (hqR z hzR)
    have hEs : Summable (fun n : ℕ => ((u n - m⁻¹ : ℝ) : ℂ) * z ^ n) :=
      Summable.of_norm_bounded (hgeom₁.mul_left C) (hER z hzR)
    -- renewal equation
    have hfU : f * U = U - 1 := by
      have hconv : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1),
          ((p k : ℂ) * z ^ k) * ((u (n - k) : ℂ) * z ^ (n - k))) =
          (u n : ℂ) * z ^ n - if n = 0 then 1 else 0 := by
        intro n
        have hfac : (∑ k ∈ Finset.range (n + 1),
            ((p k : ℂ) * z ^ k) * ((u (n - k) : ℂ) * z ^ (n - k))) =
            ((∑ k ∈ Finset.range (n + 1), p k * u (n - k) : ℝ) : ℂ) * z ^ n := by
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k + (n - k) = n := by
            have := Finset.mem_range.mp hk
            omega
          calc ((p k : ℂ) * z ^ k) * ((u (n - k) : ℂ) * z ^ (n - k))
              = (p k : ℂ) * (u (n - k) : ℂ) * (z ^ k * z ^ (n - k)) := by ring
            _ = (p k : ℂ) * (u (n - k) : ℂ) * z ^ n := by rw [← pow_add, hkn]
        rw [hfac]
        cases n with
        | zero =>
          have h0 : u 0 = 1 := renewalSequence_zero hp0
          simp [hp0, h0]
        | succ n =>
          rw [if_neg (Nat.succ_ne_zero n), sub_zero]
          congr 2
          exact (renewalSequence_succ hp0 n).symm
      rw [hf, hU, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hpn hun]
      simp only [hconv]
      rw [hUs.tsum_sub (hasSum_ite_eq 0 (1 : ℂ)).summable, tsum_ite_eq]
    -- tail and distribution
    have hψz : (1 - z) * ψ z = 1 - f := by
      have hsh : Summable (fun n : ℕ => (q (n + 1) : ℂ) * z ^ (n + 1)) :=
        (summable_nat_add_iff (f := fun n : ℕ => (q n : ℂ) * z ^ n) 1).mpr hqs
      have hsp : Summable (fun n : ℕ => (p (n + 1) : ℂ) * z ^ (n + 1)) :=
        (summable_nat_add_iff (f := fun n : ℕ => (p n : ℂ) * z ^ n) 1).mpr hfs
      have hq0 : q 0 = 1 := by simp [hq, hp0]
      have hψ0 : ψ z = 1 + ∑' n : ℕ, (q (n + 1) : ℂ) * z ^ (n + 1) := by
        rw [hψ]
        simp only
        rw [hqs.tsum_eq_zero_add, hq0]
        simp
      have hzψ : z * ψ z = ∑' n : ℕ, (q n : ℂ) * z ^ (n + 1) := by
        rw [hψ]
        simp only
        rw [← tsum_mul_left]
        exact tsum_congr fun n => by ring
      have hf0 : f = ∑' n : ℕ, (p (n + 1) : ℂ) * z ^ (n + 1) := by
        rw [hf, hfs.tsum_eq_zero_add, hp0]
        simp
      have hqz : Summable (fun n : ℕ => (q n : ℂ) * z ^ (n + 1)) :=
        (hqs.mul_left z).congr fun n => by ring
      have hdiff : (∑' n : ℕ, (q (n + 1) : ℂ) * z ^ (n + 1)) -
          (∑' n : ℕ, (q n : ℂ) * z ^ (n + 1)) = -f := by
        rw [← hsh.tsum_sub hqz, hf0, ← tsum_neg]
        refine tsum_congr fun n => ?_
        have hstep : q (n + 1) = q n - p (n + 1) := by
          simp only [hq]
          rw [Finset.sum_range_succ _ (n + 1)]
          ring
        rw [hstep]
        push_cast
        ring
      calc (1 - z) * ψ z = ψ z - z * ψ z := by ring
        _ = 1 + ((∑' n : ℕ, (q (n + 1) : ℂ) * z ^ (n + 1)) -
              (∑' n : ℕ, (q n : ℂ) * z ^ (n + 1))) := by rw [hzψ, hψ0]; ring
        _ = 1 - f := by rw [hdiff]; ring
    have h1z : (1 - z) ≠ 0 := by
      intro h
      have : z = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one] at hz
      exact lt_irrefl _ hz
    have hUE : U = E z + ((m⁻¹ : ℝ) : ℂ) * (1 - z)⁻¹ := by
      have hgs : Summable (fun n : ℕ => ((m⁻¹ : ℝ) : ℂ) * z ^ n) :=
        (summable_geometric_of_norm_lt_one hz).mul_left _
      rw [hE, ← tsum_geometric_of_norm_lt_one hz, ← tsum_mul_left]
      simp only
      rw [← hEs.tsum_add hgs, hU]
      refine tsum_congr fun n => ?_
      push_cast
      ring
    have hGz : G z = (1 - z) * U := by
      rw [hG, hUE]
      simp only
      rw [mul_add, mul_left_comm, mul_inv_cancel₀ h1z, mul_one, add_comm]
    calc ψ z * G z = ((1 - z) * ψ z) * U := by rw [hGz]; ring
      _ = U - f * U := by rw [hψz]; ring
      _ = 1 := by rw [hfU]; ring
  -- the identity on the larger disc
  have hall : Set.EqOn (fun z => ψ z * G z) (fun _ => (1 : ℂ)) (ball 0 R) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((hψd.mul hGd).analyticOnNhd isOpen_ball) analyticOnNhd_const
      (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self (by linarith : 0 < R)) ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    exact hone z (mem_ball_zero_iff.mp hz)
  have hsub : closedBall (0 : ℂ) (1 + ρ) ⊆ ball 0 R := closedBall_subset_ball hρR
  refine ⟨(hψd.analyticOnNhd isOpen_ball).mono hsub, fun z hz => ?_⟩
  have hzR : ‖z‖ ≤ R := hz.trans hρR.le
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hqR z hzR) (hgeom₁.mul_left M), ?_⟩
  have hprod : ψ z * G z = 1 := hall (hsub (mem_closedBall_zero_iff.mpr hz))
  have hzx : ‖z‖ ≤ Real.exp (e / 2) := h1ρ ▸ hz
  have hr₂0 : 0 ≤ r₂ := (Real.exp_pos _).le
  have hgeom₂ : Summable (fun n : ℕ => r₂ ^ n) := summable_geometric_of_lt_one hr₂0 hr₂1
  have hEz : ‖E z‖ ≤ C * (1 - r₂)⁻¹ := by
    have hb : ∀ n : ℕ, ‖((u n - m⁻¹ : ℝ) : ℂ) * z ^ n‖ ≤ C * r₂ ^ n := fun n =>
      (hEterm (e / 2) z hzx n).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) n) hC.le)
    refine tsum_of_norm_bounded ?_ hb
    exact (hasSum_geometric_of_lt_one hr₂0 hr₂1).mul_left C
  have hGB : ‖G z‖ ≤ B := by
    have h1z : ‖1 - z‖ ≤ 2 + ρ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      linarith
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hBdef]
    exact add_le_add hminv (mul_le_mul h1z hEz (norm_nonneg _) (by linarith))
  have h1 : (1 : ℝ) ≤ ‖ψ z‖ * B := by
    calc (1 : ℝ) = ‖ψ z * G z‖ := by rw [hprod, norm_one]
      _ = ‖ψ z‖ * ‖G z‖ := norm_mul _ _
      _ ≤ ‖ψ z‖ * B := mul_le_mul_of_nonneg_left hGB (norm_nonneg _)
  change B⁻¹ ≤ ‖ψ z‖
  rw [inv_le_iff_one_le_mul₀ hB]
  exact h1

/-- The probability that the first regeneration time exceeds `n` grid steps is one minus the sum
of the first `n + 1` lattice masses. -/
private lemma regenerationTail_eq {d : ℕ} (hd : 2 ≤ d) {Λ₀ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ₀ r₀) (lam r₁ : ℝ) (hlam : 0 < lam)
    (K : Regeneration.CoupledQuenchedLaws d) (hK : Regeneration.HasProbabilityLaws Q.measure K)
    (hD : Regeneration.annealedCoupledLaw Q.measure K
      (regenerationNoReturn hd (r₁ / lam)) ≠ 0)
    (hfin : ∀ᵐ ωz ∂regenerationConditionedLaw hd Q lam r₁ K hK hD,
      regenerationTime hd lam r₁ 1 ωz.2 ≠ ⊤) (n : ℕ) :
    regenerationTail hd Q lam r₁ K n =
      1 - ∑ k ∈ Finset.range (n + 1), regenerationLatticeMass hd Q lam r₁ K hK hD k := by
  set μ := regenerationConditionedLaw hd Q lam r₁ K hK hD with hμ
  haveI : IsProbabilityMeasure μ :=
    regenerationConditionedLaw_probability hd Q lam r₁ K hK hD
  have hΔ : 0 < Regeneration.Renewal.regenDelta lam :=
    Real.toNNReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos hlam))
  set A : ℕ → Set (FieldPair d × Regeneration.CoupledSample d) := fun k => {ωz |
    regenerationTime hd lam r₁ 1 ωz.2 =
      (((k : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)} with hA
  have ht : Measurable (fun ωz : FieldPair d × Regeneration.CoupledSample d =>
      regenerationTime hd lam r₁ 1 ωz.2) :=
    (Regeneration.measurable_regenerationTime (Regeneration.Renewal.regenDelta lam) lam
      (r₁ / lam) (Regeneration.Renewal.forceCoord hd) 1).comp measurable_snd
  have hAm : ∀ k, MeasurableSet (A k) := fun k => ht (measurableSet_singleton _)
  have hcast : ∀ j k : ℕ, (((j : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞) =
      (((k : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞) → j = k := by
    intro j k h
    have := mul_right_cancel₀ hΔ.ne' (ENNReal.coe_inj.mp h)
    exact_mod_cast this
  have hdis : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ) A := by
    intro j _ k _ hjk
    refine Set.disjoint_left.mpr fun ωz h1 h2 => hjk (hcast j k ?_)
    exact h1.symm.trans h2
  have hae : {ωz : FieldPair d × Regeneration.CoupledSample d |
      (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞) <
        regenerationTime hd lam r₁ 1 ωz.2} =ᵐ[μ] ((⋃ k ∈ Finset.range (n + 1), A k)ᶜ : Set _) := by
    refine Filter.eventuallyEq_set.mpr ?_
    filter_upwards [hfin] with ωz hz
    obtain ⟨k, hk⟩ := Regeneration.regenerationTime_mem_grid _ hΔ _ _ ωz.2 _ 1 hz
    have hk' : regenerationTime hd lam r₁ 1 ωz.2 =
        (((k : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞) := hk
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range, not_exists,
      hA, hk', ENNReal.coe_lt_coe]
    rw [mul_lt_mul_iff_left₀ hΔ, Nat.cast_lt]
    constructor
    · intro h j hj hjk
      have := hcast k j hjk
      omega
    · intro h
      by_contra hcon
      exact h k (by omega) rfl
  have hlaw : noReturnLaw hd Q lam r₁ K = μ := rfl
  unfold regenerationTail
  rw [hlaw, measureReal_congr hae,
    probReal_compl_eq_one_sub (Finset.measurableSet_biUnion _ fun k _ => hAm k),
    measureReal_biUnion_finset hdis fun k _ => hAm k]
  rfl

/-- The generating function of the tail of the first regeneration time is analytic near a disc of
radius larger than one and bounded below there, uniformly in the law and in the force. -/
theorem renewalGeneratingFunction_proved : RenewalGeneratingFunctionStatement := by
  intro d hd D
  obtain ⟨rs, hrs, hrange, h⟩ := renewal_facts_of_coupling d hd D
  refine ⟨rs, hrs, hrange, fun r₁ hr₁ => ⟨(h r₁ hr₁).1, fun δ₀ hδ₀ hδ₁ => ?_⟩⟩
  obtain ⟨c, C, a, M, hc, hC, ha, hM, h⟩ := (h r₁ hr₁).2 δ₀ hδ₀ hδ₁
  obtain ⟨ρ, κ, hρ, hκ, hseries⟩ := tailSeries_analytic_and_bounded_below a c C M ha hc hC hM
  refine ⟨ρ, κ, hρ, hκ, ?_⟩
  intro Q hQ lam h₀ h₁ Y K hcoupling
  obtain ⟨hK, hD, hrenewal, hcond, -⟩ := h Q hQ lam h₀ h₁ Y K hcoupling
  have hr₁0 : 0 < r₁ := hrs.trans_le hr₁
  have hmoment : (∫⁻ ωz, Work.W5.regenerationExponentialWeight hd lam r₁ a 1 ωz.2
      ∂regenerationConditionedLaw hd Q lam r₁ K hK hD) ≤ ENNReal.ofReal M :=
    (hcond 1).trans_eq (by rw [pow_one])
  have hne := (hmoment.trans_lt ENNReal.ofReal_lt_top).ne
  have hexp := Work.W5.regenerationLatticeMass_exponential_hasSum hd Q lam r₁ a h₀.ne' K hK hD hne
  have htsum : (∑' n : ℕ, regenerationLatticeMass hd Q lam r₁ K hK hD n * Real.exp (a * n)) ≤ M := by
    rw [hexp.tsum_eq]
    exact ENNReal.toReal_le_of_le_ofReal hM.le hmoment
  have hfin := Work.W5.regenerationTime_ne_top_ae_of_exponentialMoment hd lam r₁ a 1 _ hne
  have htail := regenerationTail_eq hd Q lam r₁ h₀ K hK hD hfin
  have key := hseries (regenerationLatticeMass hd Q lam r₁ K hK hD)
    (fun n => measureReal_nonneg)
    (regenerationLatticeMass_zero hd Q lam r₁ h₀ hr₁0 K hK hD)
    (Work.W5.regenerationLatticeMass_hasSum_of_exponentialMoment hd Q lam r₁ a h₀.ne' K hK hD hne)
    hexp.summable htsum hrenewal
  have hfun : tailGeneratingFunction hd Q lam r₁ K = fun z : ℂ => ∑' n : ℕ,
      ((1 - ∑ k ∈ Finset.range (n + 1),
        regenerationLatticeMass hd Q lam r₁ K hK hD k : ℝ) : ℂ) * z ^ n := by
    funext z
    unfold tailGeneratingFunction
    simp only [htail]
  simp only [hfun, htail]
  exact key

/-- Both results on the distribution of the regeneration times. -/
theorem renewal_proved : RenewalStatement :=
  ⟨renewalMoment_proved, renewalGeneratingFunction_proved⟩

#print axioms renewalGeneratingFunction_proved
#print axioms renewal_proved

end EinsteinFull.Dec19
