import Mathlib.Probability.Independence.InfinitePi

/-!
# Independence from successive independence

If every variable of a sequence is independent of the sequence of all later variables,
then the whole sequence is mutually independent.
-/

open MeasureTheory ProbabilityTheory

namespace EinsteinFull

/-- Under successive independence, the probability that `n` consecutive variables starting at
index `m` lie in prescribed measurable sets is the product of the individual probabilities. -/
lemma measure_biInter_range_eq_prod {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (h : ∀ k, IndepFun (X k) (fun ω (j : ℕ) => X (k + 1 + j) ω) P)
    {A : ℕ → Set S} (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    ∀ m, P (⋂ j ∈ Finset.range n, X (m + j) ⁻¹' A (m + j))
      = ∏ j ∈ Finset.range n, P (X (m + j) ⁻¹' A (m + j)) := by
  induction n with
  | zero => intro m; simp
  | succ n ih =>
    intro m
    -- The event for the indices after `m` is the preimage of a measurable set of sequences
    -- under the map sending an outcome to the sequence of later variables.
    have hT : MeasurableSet (⋂ j ∈ Finset.range n, (fun x : ℕ → S => x j) ⁻¹' A (m + 1 + j)) :=
      Finset.measurableSet_biInter _ fun j _ => measurable_pi_apply j (hA _)
    have hset : (⋂ j ∈ Finset.range (n + 1), X (m + j) ⁻¹' A (m + j))
        = X m ⁻¹' A m ∩ (fun ω (j : ℕ) => X (m + 1 + j) ω) ⁻¹'
            (⋂ j ∈ Finset.range n, (fun x : ℕ → S => x j) ⁻¹' A (m + 1 + j)) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Finset.mem_range]
      constructor
      · intro hω
        refine ⟨by simpa using hω 0 (by omega), fun j hj => ?_⟩
        have := hω (j + 1) (by omega)
        rwa [show m + (j + 1) = m + 1 + j by omega] at this
      · rintro ⟨h0, hrest⟩ j hj
        rcases j with _ | j
        · simpa using h0
        · have := hrest j (by omega)
          rwa [show m + (j + 1) = m + 1 + j by omega]
    have hpre : (fun ω (j : ℕ) => X (m + 1 + j) ω) ⁻¹'
            (⋂ j ∈ Finset.range n, (fun x : ℕ → S => x j) ⁻¹' A (m + 1 + j))
        = ⋂ j ∈ Finset.range n, X ((m + 1) + j) ⁻¹' A ((m + 1) + j) := by
      ext ω; simp
    have hprod : ∏ j ∈ Finset.range (n + 1), P (X (m + j) ⁻¹' A (m + j))
        = P (X m ⁻¹' A m) * ∏ j ∈ Finset.range n, P (X (m + 1 + j) ⁻¹' A (m + 1 + j)) := by
      rw [Finset.prod_range_succ', mul_comm (∏ j ∈ Finset.range n, _)]
      simp only [add_zero]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [show m + (j + 1) = m + 1 + j by omega]
    rw [hset, (h m).measure_inter_preimage_eq_mul _ _ (hA m) hT, hpre, ih (m + 1), hprod]

/-- If each variable of a sequence is independent of the sequence of all later variables,
then the whole sequence is mutually independent. -/
theorem iIndepFun_of_indepFun_tail {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : ∀ k, AEMeasurable (X k) P)
    (h : ∀ k, IndepFun (X k) (fun ω (j : ℕ) => X (k + 1 + j) ω) P) :
    iIndepFun X P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  classical
  -- Extend the given sets by the whole space outside the finite index set.
  let A : ℕ → Set S := fun i => if i ∈ s then sets i else Set.univ
  have hA : ∀ i, MeasurableSet (A i) := by
    intro i
    by_cases hi : i ∈ s
    · simp [A, hi, hsets i hi]
    · simp [A, hi]
  obtain ⟨n, hn⟩ : ∃ n, s ⊆ Finset.range n :=
    ⟨s.sup id + 1, fun i hi =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  have key := measure_biInter_range_eq_prod h hA n 0
  simp only [zero_add] at key
  have hinter : (⋂ i ∈ s, X i ⁻¹' sets i) = ⋂ j ∈ Finset.range n, X j ⁻¹' A j := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, A]
    constructor
    · intro hω j _
      split_ifs with hj
      · exact hω j hj
      · trivial
    · intro hω i hi
      have := hω i (hn hi)
      rwa [if_pos hi] at this
  -- The factors with index outside the finite set equal one.
  have hprod : ∏ i ∈ s, P (X i ⁻¹' sets i) = ∏ j ∈ Finset.range n, P (X j ⁻¹' A j) := by
    rw [← Finset.prod_subset hn]
    · exact Finset.prod_congr rfl fun i hi => by simp [A, hi]
    · intro i _ hi
      simp [A, hi]
  rw [hinter, hprod, key]

end EinsteinFull
