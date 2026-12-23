import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import EinsteinFullAudit.Vocabulary.EinsteinRelation.Environment.Basic

/-! Vocabulary for `EinsteinRelation.Probability.LocalSigma`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

namespace EinsteinRelation.Probability

/-- Joint continuity for the compact-open topology on coefficient pairs. -/
theorem continuous_translate {d : ℕ} :
    Continuous (fun p : Vec d × FieldPair d => translate p.1 p.2) := by
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_fst.snd.fst).eval (continuous_fst.fst.add continuous_snd)
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_fst.snd.snd).eval (continuous_fst.fst.add continuous_snd)

/-- Fixed translations are measurable for the canonical coefficient law. -/
theorem measurable_translate {d : ℕ} (x : Vec d) : Measurable (translate x) :=
  (continuous_translate.comp (continuous_const.prodMk continuous_id)).measurable

end EinsteinRelation.Probability
