import EinsteinFull.Dec19.SuccessiveIndependence
import Mathlib.Probability.IdentDistrib

/-!
# Independence and identical distribution of the blocks between restarts

Let `Y k` be the state after the `k`-th restart, let `θ` map each state to the next one, and let
`B` read one block off a state. Suppose that under both laws `P` and `P'` the block of the first
state is independent of the next state, and that after the first restart the state has under `P`
the law of the first state under `P'`, a law which is invariant under one restart. Then the blocks
are mutually independent under `P`, and from the first restart on each of them has the law of the
first block under `P'`.
-/

open MeasureTheory ProbabilityTheory

namespace EinsteinFull

/-- Pushing a measure forward along an almost everywhere measurable map and then along a
measurable map is the same as pushing it forward along the composition. -/
lemma map_comp_eq_map_map {Ω S U : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace U] {μ : Measure Ω} {f : Ω → S} {g : S → U} (hg : Measurable g)
    (hf : AEMeasurable f μ) : μ.map (g ∘ f) = (μ.map f).map g :=
  (AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hf).symm

/-- If the blocks of the first state are independent of the next state under two laws, and the
states after the first restart have under `P` the law of the first state under the invariant law
`P'`, then the blocks are independent under `P`, and from the first one on they have the law of
the first block under `P'`. -/
theorem iIndepFun_and_identDistrib_of_restart {Ω S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace T] {P P' : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {Y : ℕ → Ω → S} {θ : S → S} {B : S → T}
    (hθ : Measurable θ) (hB : Measurable B)
    (hY : ∀ k, AEMeasurable (Y k) P) (hY' : ∀ k, AEMeasurable (Y k) P')
    (hstep : ∀ k, Y (k + 1) =ᵐ[P] θ ∘ Y k) (hstep' : Y 1 =ᵐ[P'] θ ∘ Y 0)
    (hlaw : P.map (Y 1) = P'.map (Y 0)) (hlaw' : P'.map (Y 1) = P'.map (Y 0))
    (hind : IndepFun (fun ω => B (Y 0 ω)) (Y 1) P)
    (hind' : IndepFun (fun ω => B (Y 0 ω)) (Y 1) P') :
    iIndepFun (fun k ω => B (Y k ω)) P ∧
      ∀ k, 1 ≤ k → IdentDistrib (fun ω => B (Y k ω)) (fun ω => B (Y 0 ω)) P P' := by
  -- Every state after the first restart has under `P` the law of the first state under `P'`.
  have hlawk : ∀ k, P.map (Y (k + 1)) = P'.map (Y 0) := by
    intro k
    induction k with
    | zero => exact hlaw
    | succ k ih =>
      rw [Measure.map_congr (hstep (k + 1)), map_comp_eq_map_map hθ (hY _), ih,
        ← map_comp_eq_map_map hθ (hY' 0), ← Measure.map_congr hstep', hlaw']
  -- Hence the same holds for the blocks.
  have hblock : ∀ k, P.map (fun ω => B (Y (k + 1) ω)) = P'.map (fun ω => B (Y 0 ω)) := by
    intro k
    change P.map (B ∘ Y (k + 1)) = P'.map (B ∘ Y 0)
    rw [map_comp_eq_map_map hB (hY _), map_comp_eq_map_map hB (hY' _), hlawk]
  -- Each block is independent of the next state: the joint law of the block and the next state
  -- is the image of the law of the state, which after the first restart is that under `P'`.
  have hpair : ∀ k, IndepFun (fun ω => B (Y k ω)) (Y (k + 1)) P := by
    intro k
    cases k with
    | zero => exact hind
    | succ m =>
      have ha : AEMeasurable (fun ω => B (Y (m + 1) ω)) P := hB.comp_aemeasurable (hY _)
      have ha' : AEMeasurable (fun ω => B (Y 0 ω)) P' := hB.comp_aemeasurable (hY' _)
      rw [indepFun_iff_map_prod_eq_prod_map_map ha (hY _)]
      rw [indepFun_iff_map_prod_eq_prod_map_map ha' (hY' _)] at hind'
      have hq : Measurable (fun s => (B s, θ s)) := hB.prodMk hθ
      have e1 : P.map (fun ω => (B (Y (m + 1) ω), Y (m + 1 + 1) ω))
          = P.map ((fun s => (B s, θ s)) ∘ Y (m + 1)) := by
        apply Measure.map_congr
        filter_upwards [hstep (m + 1)] with ω hω
        rw [hω]
        rfl
      have e2 : P'.map (fun ω => (B (Y 0 ω), Y 1 ω))
          = P'.map ((fun s => (B s, θ s)) ∘ Y 0) := by
        apply Measure.map_congr
        filter_upwards [hstep'] with ω hω
        rw [hω]
        rfl
      rw [e1, map_comp_eq_map_map hq (hY _), hlawk m, ← map_comp_eq_map_map hq (hY' 0), ← e2,
        hind', hblock m, hlawk (m + 1), hlaw']
  -- Each block is independent of the sequence of all later blocks, since that sequence is almost
  -- surely a measurable function of the next state.
  have htail : ∀ k, IndepFun (fun ω => B (Y k ω)) (fun ω (j : ℕ) => B (Y (k + 1 + j) ω)) P := by
    intro k
    have hG : Measurable (fun s (j : ℕ) => B (θ^[j] s)) :=
      measurable_pi_iff.2 fun j => hB.comp (hθ.iterate j)
    have h1 := (hpair k).comp measurable_id hG
    refine h1.congr Filter.EventuallyEq.rfl ?_
    have hit : ∀ j, ∀ᵐ ω ∂P, θ^[j] (Y (k + 1) ω) = Y (k + 1 + j) ω := by
      intro j
      induction j with
      | zero => exact Filter.Eventually.of_forall fun ω => rfl
      | succ j ih =>
        filter_upwards [ih, hstep (k + 1 + j)] with ω h1 h2
        rw [Function.iterate_succ_apply', h1, show k + 1 + (j + 1) = k + 1 + j + 1 by omega]
        exact h2.symm
    filter_upwards [ae_all_iff.2 hit] with ω hω
    funext j
    simp only [Function.comp_apply, hω j]
  refine ⟨iIndepFun_of_indepFun_tail (fun k => hB.comp_aemeasurable (hY k)) htail, ?_⟩
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ⟨hB.comp_aemeasurable (hY _), hB.comp_aemeasurable (hY' _), hblock m⟩

end EinsteinFull
