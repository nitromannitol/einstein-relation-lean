import EinsteinFull.Frozen.ClockGaussianProfile
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A common limit for two families controlled at two scales

Suppose a family `A R` and a family `Q τ` satisfy
`‖A R - Q τ‖ ≤ K (τ^(-δ) + τ^m / R)` for all `τ, R ≥ 1`. Then `Q τ` converges to some `L`
with rate `K τ^(-δ)`, and `A R` converges to the same `L` with rate `3 K R^(-δ/(m+δ))`.
-/

open Set Filter
open scoped Topology

namespace EinsteinFull

/-- Letting the second scale tend to infinity, two values of `Q` differ by at most the sum of
their rates. -/
lemma norm_sub_le_of_two_scale {E : Type*} [NormedAddCommGroup E]
    {A Q : ℝ → E} {K δ m : ℝ}
    (h : ∀ τ R : ℝ, 1 ≤ τ → 1 ≤ R → ‖A R - Q τ‖ ≤ K * (τ ^ (-δ) + τ ^ m / R))
    (τ τ' : ℝ) (hτ : 1 ≤ τ) (hτ' : 1 ≤ τ') :
    ‖Q τ - Q τ'‖ ≤ K * τ ^ (-δ) + K * τ' ^ (-δ) := by
  have h1 : Tendsto (fun R : ℝ => τ ^ m / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun R : ℝ => τ' ^ m / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun R : ℝ => K * (τ ^ (-δ) + τ ^ m / R) + K * (τ' ^ (-δ) + τ' ^ m / R))
      atTop (𝓝 (K * (τ ^ (-δ) + 0) + K * (τ' ^ (-δ) + 0))) :=
    ((tendsto_const_nhds.add h1).const_mul K).add ((tendsto_const_nhds.add h2).const_mul K)
  have key := ge_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    calc ‖Q τ - Q τ'‖ = ‖(A R - Q τ') - (A R - Q τ)‖ := by congr 1; abel
      _ ≤ ‖A R - Q τ'‖ + ‖A R - Q τ‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [h τ R hτ hR, h τ' R hτ' hR])
  rwa [add_zero, add_zero] at key

/-- If the values of `Q` at two scales differ by at most the sum of two vanishing rates, then
`Q` has a limit, approached with the same rate. -/
lemma exists_limit_of_pairwise_bound {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {Q : ℝ → E} {K δ : ℝ} (hδ : 0 < δ)
    (hQ : ∀ τ τ' : ℝ, 1 ≤ τ → 1 ≤ τ' → ‖Q τ - Q τ'‖ ≤ K * τ ^ (-δ) + K * τ' ^ (-δ)) :
    ∃ L : E, ∀ τ : ℝ, 1 ≤ τ → ‖Q τ - L‖ ≤ K * τ ^ (-δ) := by
  have ht : Tendsto (fun τ : ℝ => K * τ ^ (-δ)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hδ).const_mul K
    rwa [mul_zero] at this
  have hc : CauchySeq Q := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hev : ∀ᶠ τ in atTop, 1 ≤ τ ∧ K * τ ^ (-δ) < ε / 2 :=
      (eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds (half_pos hε)))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have := hQ n N (hN n hn).1 (hN N le_rfl).1
    linarith [(hN n hn).2, (hN N le_rfl).2]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, fun τ hτ => ?_⟩
  have hlim : Tendsto (fun τ' => ‖Q τ - Q τ'‖) atTop (𝓝 ‖Q τ - L‖) :=
    (tendsto_const_nhds.sub hL).norm
  have hlim2 : Tendsto (fun τ' : ℝ => K * τ ^ (-δ) + K * τ' ^ (-δ)) atTop
      (𝓝 (K * τ ^ (-δ) + 0)) :=
    tendsto_const_nhds.add ht
  have key := le_of_tendsto_of_tendsto hlim hlim2 (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ' hτ'
    exact hQ τ τ' hτ hτ')
  rwa [add_zero] at key

/-- With the choice `τ = R^(1/(m+δ))` both error terms `τ^(-δ)` and `τ^m / R` are equal to
`R^(-δ/(m+δ))`. -/
lemma rpow_balance {m δ R : ℝ} (hδ : 0 < δ) (hm : 0 ≤ m) (hR : 1 ≤ R) :
    (R ^ (1 / (m + δ))) ^ (-δ) = R ^ (-(δ / (m + δ))) ∧
      (R ^ (1 / (m + δ))) ^ m / R = R ^ (-(δ / (m + δ))) := by
  have hR0 : 0 < R := by linarith
  have hmd : m + δ ≠ 0 := (by linarith : 0 < m + δ).ne'
  constructor
  · rw [← Real.rpow_mul hR0.le]
    congr 1
    ring
  · have he : -(δ / (m + δ)) = 1 / (m + δ) * m - 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_sub_one hmd]
      ring
    rw [← Real.rpow_mul hR0.le, he, Real.rpow_sub hR0, Real.rpow_one]

/-- Two families that approximate each other with an error depending on two scales have a
common limit, with a power rate for each of them. -/
theorem exists_limit_of_two_scale_bound {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {A Q : ℝ → E} {K δ m : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (hm : 0 ≤ m)
    (h : ∀ τ R : ℝ, 1 ≤ τ → 1 ≤ R → ‖A R - Q τ‖ ≤ K * (τ ^ (-δ) + τ ^ m / R)) :
    ∃ L : E, (∀ τ : ℝ, 1 ≤ τ → ‖Q τ - L‖ ≤ K * τ ^ (-δ)) ∧
      ∀ R : ℝ, 1 ≤ R → ‖A R - L‖ ≤ 3 * K * R ^ (-(δ / (m + δ))) := by
  obtain ⟨L, hL⟩ := exists_limit_of_pairwise_bound hδ (norm_sub_le_of_two_scale h)
  refine ⟨L, hL, fun R hR => ?_⟩
  have hmd : 0 < m + δ := by linarith
  have hτ : 1 ≤ R ^ (1 / (m + δ)) := Real.one_le_rpow hR (by positivity)
  obtain ⟨e1, e2⟩ := rpow_balance hδ hm hR
  have h1 := h (R ^ (1 / (m + δ))) R hτ hR
  have h2 := hL (R ^ (1 / (m + δ))) hτ
  rw [e1, e2] at h1
  rw [e1] at h2
  calc ‖A R - L‖ = ‖(A R - Q (R ^ (1 / (m + δ)))) + (Q (R ^ (1 / (m + δ))) - L)‖ := by
        congr 1; abel
    _ ≤ ‖A R - Q (R ^ (1 / (m + δ)))‖ + ‖Q (R ^ (1 / (m + δ))) - L‖ := norm_add_le _ _
    _ ≤ K * (R ^ (-(δ / (m + δ))) + R ^ (-(δ / (m + δ)))) + K * R ^ (-(δ / (m + δ))) :=
        add_le_add h1 h2
    _ = 3 * K * R ^ (-(δ / (m + δ))) := by ring

end EinsteinFull
