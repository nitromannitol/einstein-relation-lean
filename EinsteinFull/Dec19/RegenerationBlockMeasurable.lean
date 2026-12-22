import EinsteinFull.Dec19.Definitions
import EinsteinFull.Work.W1.RegenerationReuseSupport

/-!
# Measurability of the regeneration blocks

The `k`-th regeneration block is built from the path, the `k`-th and the next regeneration time
by a continuous operation on paths and times. Since the regeneration times are measurable, the
block is a measurable function of the coupled sample.
-/

open MeasureTheory EinsteinRelation
open scoped NNReal ENNReal

namespace EinsteinFull

/-- The stopped segment `u ↦ γ (min (s + u) t) - γ s` depends continuously on the path `γ` and on
the two times `s` and `t`. -/
theorem continuous_stoppedSegment {d : ℕ} :
    Continuous (fun p : Path d × ℝ≥0 × ℝ≥0 => Dec19.stoppedSegment p.1 p.2.1 p.2.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((continuous_fst.fst).eval
      ((continuous_fst.snd.fst.add continuous_snd).min continuous_fst.snd.snd)).sub
    ((continuous_fst.fst).eval continuous_fst.snd.fst)

/-- The value of a measurable path at a measurable time is measurable, since evaluation is jointly
continuous on paths and times. -/
theorem measurable_path_apply {d : ℕ} {α : Type*} [MeasurableSpace α] {f : α → Path d}
    {g : α → ℝ≥0} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => f a (g a)) :=
  (continuous_eval.measurable).comp (hf.prodMk hg)

/-- The `k`-th regeneration block is a measurable function of the path and the coins. -/
theorem measurable_regenerationBlock {d : ℕ} (hd : 2 ≤ d) (lam r₁ : ℝ) (k : ℕ) :
    Measurable (Dec19.regenerationBlock hd lam r₁ k) := by
  have hS := measurable_regenerationTime hd lam r₁ k
  have hT := measurable_regenerationTime hd lam r₁ (k + 1)
  have hs := hS.ennreal_toNNReal
  have ht := hT.ennreal_toNNReal
  change Measurable (fun z => Dec19.regenerationBlock hd lam r₁ k z)
  simp only [Dec19.regenerationBlock, Dec19.regenerationIncrement]
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact continuous_stoppedSegment.measurable.comp
      (measurable_fst.prodMk (hs.prodMk (ht.sub_const _)))
  · exact (measurable_path_apply measurable_fst ht).sub (measurable_path_apply measurable_fst hs)
  · exact hT.sub hS

end EinsteinFull
