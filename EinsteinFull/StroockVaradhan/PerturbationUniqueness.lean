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

end EinsteinFull.StroockVaradhan
