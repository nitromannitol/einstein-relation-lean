import EinsteinFull.Dec19.RegenerationBlockMeasurable
import EinsteinFull.Regeneration.RecordCycleObservables
import EinsteinRelation.Regeneration.TrialBounds

/-!
# The regeneration blocks are read from the regeneration records

The record at the `k`-th regeneration time holds the path after that time, translated to start at
the origin, and the coins after that time. The first regeneration time of the record is the time
between the `k`-th and the next regeneration time, so the `k`-th block is the first block of the
record. Hence one measurable function of the record gives every block.
-/

open MeasureTheory EinsteinRelation
open scoped NNReal ENNReal

namespace EinsteinFull

/-- Adding a time `s` to a time stopped one grid step before `T` gives the time `s + u` stopped one
grid step before `s + T`, provided the grid step does not exceed `T`. -/
theorem add_min_tsub_eq {s T u Δ : ℝ≥0} (h : Δ ≤ T) :
    s + min u (T - Δ) = min (s + u) (s + T - Δ) := by
  rw [add_tsub_assoc_of_le h, min_add_add_left]

/-- The `k`-th regeneration block is one fixed measurable function of the record at the `k`-th
regeneration time, namely the first block of the path and the coins of the record. -/
theorem exists_measurable_block_of_record {d : ℕ} (hd : 2 ≤ d) {lam r₁ : ℝ} (hlam : 0 < lam)
    (hr₁ : 0 < r₁) :
    ∃ B : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (r₁ / lam) →
        Path d × Vec d × ℝ≥0∞, Measurable B ∧
      ∀ (k : ℕ) (q : FieldPair d × Regeneration.CoupledSample d),
        regenerationTime hd lam r₁ k q.2 ≠ ⊤ → regenerationTime hd lam r₁ (k + 1) q.2 ≠ ⊤ →
        B (regenerationRecord hd lam r₁ k q) = Dec19.regenerationBlock hd lam r₁ k q.2 := by
  refine ⟨fun y => Dec19.regenerationBlock hd lam r₁ 0 (Regeneration.recordSample y),
    (measurable_regenerationBlock hd lam r₁ 0).comp (Regeneration.measurable_recordSample _ _),
    ?_⟩
  intro k q hk hk1
  set Δ := Regeneration.Renewal.regenDelta lam with hΔdef
  set i := Regeneration.Renewal.forceCoord hd
  set R := r₁ / lam
  set τ := Regeneration.regenerationTime Δ lam R q.2 i k with hτ
  set G := Regeneration.firstRegenerationTime Δ lam R
    (Regeneration.sampleTimeShift Δ q.2 τ.toNNReal) i with hG
  have hk' : τ ≠ ⊤ := hk
  have hsucc : Regeneration.regenerationTime Δ lam R q.2 i (k + 1) = τ + G :=
    EinsteinRelation.regenerationTime_succ_eq Δ lam R q.2 i k hk'
  have hGtop : G ≠ ⊤ := by
    intro h
    apply hk1
    change Regeneration.regenerationTime Δ lam R q.2 i (k + 1) = ⊤
    rw [hsucc, h, add_top]
  have hF : Regeneration.firstRegenerationTime Δ lam R
      (Regeneration.recordSample (regenerationRecord hd lam r₁ k q)) i = G := by
    rw [regenerationRecord_eq_iteratedRecord]
    exact Regeneration.firstRegenerationTime_iteratedRecord Δ lam R i k q
  have hΔpos : 0 < Δ := Real.toNNReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos hlam))
  have hR : 0 < R := div_pos hr₁ hlam
  have hΔG : Δ ≤ G.toNNReal := by
    have h2 := Regeneration.two_step_le_firstRegenerationTime Δ hΔpos lam R hlam hR
      (Regeneration.sampleTimeShift Δ q.2 τ.toNNReal) i
    have h1 : (Δ : ℝ≥0∞) ≤ G :=
      le_trans (by
        calc (Δ : ℝ≥0∞) = 1 * (Δ : ℝ≥0∞) := (one_mul _).symm
          _ ≤ 2 * (Δ : ℝ≥0∞) := by gcongr; norm_num) h2
    simpa using ENNReal.toNNReal_mono hGtop h1
  set y := regenerationRecord hd lam r₁ k q with hy
  have h1 : regenerationTime hd lam r₁ 1 (Regeneration.recordSample y) = G := by
    rw [regenerationTime_one_eq_first]
    exact hF
  have h0 : regenerationTime hd lam r₁ 0 (Regeneration.recordSample y) = 0 := rfl
  have hkk : regenerationTime hd lam r₁ k q.2 = τ := rfl
  have hk1' : regenerationTime hd lam r₁ (k + 1) q.2 = τ + G := hsucc
  have hpath : ∀ u : ℝ≥0, y.1 u = q.2.1 (τ.toNNReal + u) - q.2.1 τ.toNNReal := fun u => rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext u j
    change y.1 (min ((regenerationTime hd lam r₁ 0 (Regeneration.recordSample y)).toNNReal + u)
        ((regenerationTime hd lam r₁ 1 (Regeneration.recordSample y)).toNNReal - Δ)) j -
        y.1 (regenerationTime hd lam r₁ 0 (Regeneration.recordSample y)).toNNReal j =
      q.2.1 (min ((regenerationTime hd lam r₁ k q.2).toNNReal + u)
        ((regenerationTime hd lam r₁ (k + 1) q.2).toNNReal - Δ)) j -
        q.2.1 (regenerationTime hd lam r₁ k q.2).toNNReal j
    rw [h0, h1, hk1', hkk, ENNReal.toNNReal_add hk' hGtop]
    simp only [hpath, ENNReal.toNNReal_zero, zero_add, add_zero, add_min_tsub_eq hΔG,
      Pi.sub_apply, sub_self, sub_zero]
  · change y.1 (regenerationTime hd lam r₁ 1 (Regeneration.recordSample y)).toNNReal -
        y.1 (regenerationTime hd lam r₁ 0 (Regeneration.recordSample y)).toNNReal =
      q.2.1 (regenerationTime hd lam r₁ (k + 1) q.2).toNNReal -
        q.2.1 (regenerationTime hd lam r₁ k q.2).toNNReal
    rw [h0, h1, hk1', hkk, ENNReal.toNNReal_add hk' hGtop]
    simp only [hpath, ENNReal.toNNReal_zero, add_zero, sub_self, sub_zero]
  · change regenerationTime hd lam r₁ 1 (Regeneration.recordSample y) -
        regenerationTime hd lam r₁ 0 (Regeneration.recordSample y) =
      regenerationTime hd lam r₁ (k + 1) q.2 - regenerationTime hd lam r₁ k q.2
    rw [h0, h1, hk1', hkk, tsub_zero, ENNReal.add_sub_cancel_left hk']

end EinsteinFull
