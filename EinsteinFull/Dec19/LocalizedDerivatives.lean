import EinsteinFull.Dec19.LocalizedEvolution

/-!
# Derivative bounds for the datum of the localized field

The datum is a sum of first derivatives of the coefficients and of the coefficients. Its
derivatives of order at most two, and the two generators applied to it, are bounded in terms of the
derivatives of the coefficients of order at most three.
-/

open MeasureTheory Filter
open scoped Topology NNReal ENNReal BigOperators

namespace EinsteinFull.Dec19

open EinsteinRelation

variable {d : ℕ}

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `f` is smooth and its derivatives of order at most `k` are bounded by `B`. -/
def DerivBound (k : ℕ) (B : ℝ) (f : Vec d → E) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ n ≤ k, ∀ y, ‖iteratedFDeriv ℝ n f y‖ ≤ B

theorem DerivBound.norm_le {k : ℕ} {B : ℝ} {f : Vec d → E} (h : DerivBound k B f) (y : Vec d) :
    ‖f y‖ ≤ B := by
  have h0 := h.2 0 (Nat.zero_le k) y
  rwa [norm_iteratedFDeriv_zero] at h0

theorem DerivBound.nonneg {k : ℕ} {B : ℝ} {f : Vec d → E} (h : DerivBound k B f) : 0 ≤ B :=
  (norm_nonneg _).trans (h.norm_le 0)

theorem DerivBound.mono {k k' : ℕ} {B B' : ℝ} {f : Vec d → E} (h : DerivBound k B f)
    (hk : k' ≤ k) (hB : B ≤ B') : DerivBound k' B' f :=
  ⟨h.1, fun n hn y => (h.2 n (hn.trans hk) y).trans hB⟩

theorem natCast_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast le_top

theorem DerivBound.add {k : ℕ} {B C : ℝ} {f g : Vec d → E} (hf : DerivBound k B f)
    (hg : DerivBound k C g) : DerivBound k (B + C) (fun y => f y + g y) := by
  refine ⟨hf.1.add hg.1, fun n hn y => ?_⟩
  have h := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := n) (x := y)
    (hf.1.of_le (natCast_le_infty n)).contDiffAt (hg.1.of_le (natCast_le_infty n)).contDiffAt
  change ‖iteratedFDeriv ℝ n (f + g) y‖ ≤ B + C
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 n hn y) (hg.2 n hn y))

theorem derivBound_const (k : ℕ) (c : E) : DerivBound k ‖c‖ (fun _ : Vec d => c) := by
  refine ⟨contDiff_const, fun n _ y => ?_⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne h.ne']
    simp

theorem derivBound_sum {ι : Type*} (s : Finset ι) (k : ℕ) (B : ι → ℝ) (f : ι → Vec d → E)
    (h : ∀ i ∈ s, DerivBound k (B i) (f i)) :
    DerivBound k (∑ i ∈ s, B i) (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using derivBound_const (d := d) k (0 : E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A partial derivative costs one order. -/
theorem DerivBound.partial {k : ℕ} {B : ℝ} {f : Vec d → E} (h : DerivBound (k + 1) B f)
    (j : Fin d) : DerivBound k B (fun y => fderiv ℝ f y (unitVector j)) := by
  have hf' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp h.1).2
  refine ⟨hf'.clm_apply contDiff_const, fun n hn y => ?_⟩
  set L : (Vec d →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (unitVector j) with hL
  have hL1 : ‖L‖ ≤ 1 := by
    have hu : ‖(unitVector j : Vec d)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      simp only [unitVector, Pi.single_apply]
      split <;> simp
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    rw [one_mul]
    exact (T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  have hc := L.norm_iteratedFDeriv_comp_left (f := fderiv ℝ f) (x := y) (n := n)
    hf'.contDiffAt (natCast_le_infty n)
  refine hc.trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact (mul_le_of_le_one_left (norm_nonneg _) hL1).trans (h.2 (n + 1) (Nat.succ_le_succ hn) y)

end Calculus

theorem DerivBound.ofReal {k : ℕ} {B : ℝ} {f : Vec d → ℝ} (h : DerivBound k B f) :
    DerivBound k B (fun y => (f y : ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp h.1, fun n hn y => ?_⟩
  have hc := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := f) (x := y) (n := (⊤ : ℕ∞))
    h.1.contDiffAt (i := n) (natCast_le_infty n)
  change ‖iteratedFDeriv ℝ n (Complex.ofRealLI ∘ f) y‖ ≤ B
  rw [hc]
  exact h.2 n hn y

theorem DerivBound.const_mul {k : ℕ} {B : ℝ} {f : Vec d → ℂ} (h : DerivBound k B f) (c : ℂ) :
    DerivBound k (‖c‖ * B) (fun y => c * f y) := by
  refine ⟨contDiff_const.mul h.1, fun n hn y => ?_⟩
  have he := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := n) (x := y) (a := c)
    (h.1.of_le (natCast_le_infty n)).contDiffAt
  change ‖iteratedFDeriv ℝ n (c • f) y‖ ≤ ‖c‖ * B
  rw [he, norm_smul]
  exact mul_le_mul_of_nonneg_left (h.2 n hn y) (norm_nonneg _)

theorem DerivBound.mul {k : ℕ} {B C : ℝ} {f g : Vec d → ℂ} (hf : DerivBound k B f)
    (hg : DerivBound k C g) : DerivBound k (2 ^ k * (B * C)) (fun y => f y * g y) := by
  refine ⟨hf.1.mul hg.1, fun n hn y => ?_⟩
  have hB := hf.nonneg
  have hC := hg.nonneg
  refine (norm_iteratedFDeriv_mul_le (n := n) hf.1 hg.1 y (natCast_le_infty n)).trans ?_
  have h1 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f y‖ *
      ‖iteratedFDeriv ℝ (n - i) g y‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (B * C) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.2 i (hin.trans hn) y)
      (hg.2 (n - i) ((Nat.sub_le n i).trans hn) y) (norm_nonneg _) hB) (Nat.cast_nonneg _)
  refine h1.trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hn) (mul_nonneg hB hC)

/-- The bound for the derivatives of the coefficients gives one for each entry and for the second
component. -/
theorem derivBound_of_smoothWithBounds (M : ℕ → ℝ) (F : ℝ) (k : ℕ) (b : FieldPair d)
    (hb : IsSmoothWithBounds M b) (ha : ∀ y i j, |b.1 y i j| ≤ F) (hμ : ∀ y, |b.2 y| ≤ F) :
    (∀ i j, DerivBound k (|F| + ∑ n ∈ Finset.range (k + 1), |M n| * Real.sqrt d ^ n)
        (fun z => b.1 z i j)) ∧
      DerivBound k (|F| + ∑ n ∈ Finset.range (k + 1), |M n| * Real.sqrt d ^ n)
        (fun z => b.2 z) := by
  set S : ℝ := ∑ n ∈ Finset.range (k + 1), |M n| * Real.sqrt d ^ n with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ => by positivity
  have hterm : ∀ n ≤ k, |M n| * Real.sqrt d ^ n ≤ |F| + S := fun n hn =>
    (Finset.single_le_sum (f := fun n => |M n| * Real.sqrt d ^ n) (fun m _ => by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))).trans (le_add_of_nonneg_left (abs_nonneg _))
  have h0 : ∀ r : ℝ, |r| ≤ F → |r| ≤ |F| + S := fun r hr =>
    hr.trans ((le_abs_self _).trans (le_add_of_nonneg_right hS0))
  refine ⟨fun i j => ⟨hb.1.1 i j, fun n hn y => ?_⟩, ⟨hb.1.2, fun n hn y => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact h0 _ (ha y i j)
    · exact ((smoothWithBounds_entry_deriv hb h y).1 i j).trans (hterm n hn)
  · rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact h0 _ (hμ y)
    · exact (smoothWithBounds_entry_deriv hb h y).2.trans (hterm n hn)

/-- The derivatives of order at most two of the datum minus its value at infinity. -/
theorem derivBound_datumExcess (hd : 2 ≤ d) (ν : EndpointIndex d) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 4)
    {H : ℝ} (b : FieldPair d) (ha : ∀ i j, DerivBound 3 H (fun z => b.1 z i j))
    (hμ : DerivBound 3 H (fun z => b.2 z)) :
    DerivBound 2 ((d + 4) * H + 4) (datumExcess hd ν ζ b) := by
  have hH : 0 ≤ H := hμ.nonneg
  have hsum (i : Fin d) : DerivBound 2 (d * H) (fun y =>
      (((1 / 2 : ℝ) * ∑ j, coordinateDerivative j (fun z => b.1 z j i) y : ℝ) : ℂ)) := by
    have h1 := derivBound_sum (d := d) Finset.univ 2 (fun _ => H)
      (fun j y => (coordinateDerivative j (fun z => b.1 z j i) y : ℂ))
      (fun j _ => ((ha j i).partial j).ofReal)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := h1.const_mul (1 / 2 : ℂ)
    have h3 : DerivBound 2 (d * H) (fun y => (1 / 2 : ℂ) *
        ∑ j, (coordinateDerivative j (fun z => b.1 z j i) y : ℂ)) := by
      refine h2.mono le_rfl ?_
      rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have : 0 ≤ (d : ℝ) * H := by positivity
      linarith
    refine (congrArg (DerivBound 2 (d * H)) (funext fun y => ?_)).mp h3
    push_cast
    ring
  have hζH {f : Vec d → ℝ} (hf : DerivBound 3 H f) :
      DerivBound 2 (4 * H) (fun y => ζ * (f y : ℂ)) :=
    ((hf.ofReal.const_mul ζ).mono (by norm_num) (mul_le_mul_of_nonneg_right hζ hH))
  have hdatum : DerivBound 2 ((d + 4) * H) (spatialInitialDatum hd b ν ζ) := by
    have hdH : 0 ≤ (d : ℝ) * H := by positivity
    rcases ν with i | c
    · exact ((hsum i).add (hζH (ha (firstDir hd) i))).mono le_rfl (le_of_eq (by ring))
    · cases c
      · exact (hζH hμ).mono le_rfl (by linarith)
      · exact (hsum (firstDir hd)).mono le_rfl (by linarith)
  have hc : ‖-initialDatumAtInfinity hd ν ζ‖ ≤ 4 := by
    rw [norm_neg]
    exact (norm_initialDatumAtInfinity_le hd ν ζ).trans hζ
  have h := hdatum.add ((derivBound_const (d := d) 2 (-initialDatumAtInfinity hd ν ζ)).mono
    le_rfl hc)
  refine (congrArg (DerivBound 2 ((d + 4) * H + 4)) (funext fun y => ?_)).mp h
  rw [datumExcess, sub_eq_add_neg]

/-- The forward generator applied to a function with bounded derivatives is bounded. -/
theorem norm_forward_expression_le (a : Vec d → Mat d) (i : Fin d) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 4)
    {H B : ℝ} (ha : ∀ j k, DerivBound 1 H (fun z => a z j k)) {g : Vec d → ℂ}
    (hg : DerivBound 2 B g) (x : Vec d) :
    ‖(1 / 2 : ℂ) * (∑ j, fderiv ℝ
          (fun y => ∑ k, (a y j k : ℂ) * fderiv ℝ g y (unitVector k)) x (unitVector j)) +
        ζ * ∑ j, (a x j i : ℂ) * fderiv ℝ g x (unitVector j)‖ ≤
      (d * d + 4 * d) * (H * B) := by
  have hH : 0 ≤ H := (ha i i).nonneg
  have hB : 0 ≤ B := hg.nonneg
  have hflux (j : Fin d) : DerivBound 1 (d * (2 * (H * B)))
      (fun y => ∑ k, (a y j k : ℂ) * fderiv ℝ g y (unitVector k)) := by
    have h := derivBound_sum (d := d) Finset.univ 1 (fun _ => 2 ^ 1 * (H * B))
      (fun k y => (a y j k : ℂ) * fderiv ℝ g y (unitVector k))
      (fun k _ => (ha j k).ofReal.mul (hg.partial k))
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_one] at h
  have h1 : ‖∑ j, fderiv ℝ (fun y => ∑ k, (a y j k : ℂ) * fderiv ℝ g y (unitVector k)) x
      (unitVector j)‖ ≤ d * (d * (2 * (H * B))) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
      ((hflux j).partial (k := 0) j).norm_le x).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ‖∑ j, (a x j i : ℂ) * fderiv ℝ g x (unitVector j)‖ ≤ d * (H * B) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul ((ha j i).norm_le x) (((hg.partial (k := 1) j)).norm_le x)
      (norm_nonneg _) hH
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have h3 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h4 := mul_le_mul hζ h2 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  linarith

/-- The adjoint generator applied to a function with bounded derivatives is bounded. -/
theorem norm_transpose_expression_le (a : Vec d → Mat d) (i : Fin d) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 4)
    {H B : ℝ} (ha : ∀ j k, DerivBound 1 H (fun z => a z j k)) {g : Vec d → ℂ}
    (hg : DerivBound 2 B g) (x : Vec d) :
    ‖(1 / 2 : ℂ) * (∑ j, fderiv ℝ
          (fun y => ∑ k, (a y k j : ℂ) * fderiv ℝ g y (unitVector k)) x (unitVector j)) -
        ζ * ∑ j, fderiv ℝ (fun y => (a y j i : ℂ) * g y) x (unitVector j)‖ ≤
      (d * d + 8 * d) * (H * B) := by
  have hH : 0 ≤ H := (ha i i).nonneg
  have hB : 0 ≤ B := hg.nonneg
  have hflux (j : Fin d) : DerivBound 1 (d * (2 * (H * B)))
      (fun y => ∑ k, (a y k j : ℂ) * fderiv ℝ g y (unitVector k)) := by
    have h := derivBound_sum (d := d) Finset.univ 1 (fun _ => 2 ^ 1 * (H * B))
      (fun k y => (a y k j : ℂ) * fderiv ℝ g y (unitVector k))
      (fun k _ => (ha k j).ofReal.mul (hg.partial k))
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_one] at h
  have h1 : ‖∑ j, fderiv ℝ (fun y => ∑ k, (a y k j : ℂ) * fderiv ℝ g y (unitVector k)) x
      (unitVector j)‖ ≤ d * (d * (2 * (H * B))) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
      ((hflux j).partial (k := 0) j).norm_le x).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ‖∑ j, fderiv ℝ (fun y => (a y j i : ℂ) * g y) x (unitVector j)‖ ≤
      d * (2 * (H * B)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    have h := (ha j i).ofReal.mul (hg.mono (by norm_num : 1 ≤ 2) le_rfl)
    rw [pow_one] at h
    exact (h.partial (k := 0) j).norm_le x
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have h3 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h4 := mul_le_mul hζ h2 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  linarith

end EinsteinFull.Dec19
