import EinsteinFull.Homogenization.QSHIdentification

/-!
# Inputs from Armstrong, Kuusi and Mourrat from the statements of the book library

The library QuantitativeStochasticHomogenization proves its frozen statements `QSH.Frozen.*`, the
forms of results of Armstrong, Kuusi and Mourrat, *Quantitative Stochastic Homogenization and
Large-Scale Regularity*, used here. Through the identification of `QSHIdentification`, this file
derives from them:

* `akmAveragedCorrectorStmt_of_averagedCorrectorGradient`: Theorem 4.1, (4.2), with `s = 1`, the
  statement of `akm_averaged_corrector`;
* `akmCoarsenedCoefficientEstimatesStmt_of_coarsenedCoefficientEstimates`: Lemma 5.24 with
  `s = 1`, the statement of `akm_coarsened_coefficient_estimates`;
* `akmLocalizedEnergyStmt_of_localizedEnergy`: (5.85), the statement of `akm_localized_energy`;
* `akmNegativeSobolevStmt_of_negativeSobolevCorrector`: (4.126) with `s = 1`, the statement of
  `akm_negative_sobolev`.

The block estimates of Lemma 5.29 are derived in `AKMFrozenBlockBridge`.
-/

open MeasureTheory

noncomputable section

namespace EinsteinFull.QSHBridge

open EinsteinRelation EinsteinRelation.External.AKM
open EinsteinRelation.Environment.AKMTestIntegralSupport EinsteinFull.External.Source.AKM

/-- Theorem 4.1, (4.2), with `s = 1`, the statement of `akm_averaged_corrector`, from the frozen
statement `QSH.Frozen.averagedCorrectorGradient`. -/
theorem akmAveragedCorrectorStmt_of_averagedCorrectorGradient
    (h : QSH.Frozen.averagedCorrectorGradient) :
    EinsteinFull.External.Draft.akmAveragedCorrectorStmt := by
  intro d hd K hK
  obtain ⟨C, hC, hs⟩ := h d hd K hK
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨S, hS⟩ := hs (P.map equiv) (lawHypotheses_map hP)
  refine ⟨objectsOfQSH S, fun e he z r hr => ?_⟩
  obtain ⟨hI, hg⟩ := hS e he z r hr
  exact ⟨ae_map_iff'.1 hI, osBound_comp hg⟩

/-- Lemma 5.24 with `s = 1`, the statement of `akm_coarsened_coefficient_estimates`, from the
frozen statement `QSH.Frozen.coarsenedCoefficientEstimates`. -/
theorem akmCoarsenedCoefficientEstimatesStmt_of_coarsenedCoefficientEstimates
    (h : QSH.Frozen.coarsenedCoefficientEstimates) :
    EinsteinFull.External.Draft.akmCoarsenedCoefficientEstimatesStmt := by
  intro d hd K hK
  obtain ⟨C, hC, hs⟩ := h d hd K hK
  refine ⟨C, hC, fun P hP S z r hr => ?_⟩
  obtain ⟨h1, h2⟩ := hs (P.map equiv) (lawHypotheses_map hP) (objectsToQSH S) z r hr
  have h1' := aeOsBound_comp h1
  have h2' := aeOsBound_comp h2
  simp only [coarsenedCoefficient_toQSH, coarseFluxDefect_toQSH] at h1' h2'
  exact ⟨h1', h2'⟩

/-- (5.85), the statement of `akm_localized_energy`, from the frozen statement
`QSH.Frozen.localizedEnergy`. -/
theorem akmLocalizedEnergyStmt_of_localizedEnergy (h : QSH.Frozen.localizedEnergy) :
    EinsteinFull.External.Draft.akmLocalizedEnergyStmt := by
  intro d hd K s δ γ hK hs1 hs2 hδ hγ1 hγ2
  obtain ⟨α, σ, θ, C₀, C, ⟨hα, hαd, hαγ, hσ, hσ2, hθ, hθ2, hC₀, hC⟩, hW⟩ :=
    h d hd K s δ γ hK hs1 hs2 hδ hγ1 hγ2
  refine ⟨α, σ, θ, C₀, C, hα, hαd, hαγ, hσ, hσ2, hθ, hθ2, hC₀, hC, fun P hP => ?_⟩
  obtain ⟨W, hWp⟩ := hW (P.map equiv) (lawHypotheses_map hP)
  refine ⟨fun a z r hr => basisOfQSH (W (toQSH a) z r hr), fun z r hr p q hp hq => ?_⟩
  obtain ⟨hm, hb⟩ := hWp z r hr p q hp hq
  refine ⟨hm.comp (measurable_toQSH_local _), ?_⟩
  have hb' := aeOsBound_comp hb
  simp only [J1Heat_toQSH] at hb'
  exact hb'

/-- (4.126) with `s = 1`, the statement of `akm_negative_sobolev`, from the frozen statement
`QSH.Frozen.negativeSobolevCorrector`. -/
theorem akmNegativeSobolevStmt_of_negativeSobolevCorrector
    (h : QSH.Frozen.negativeSobolevCorrector) :
    EinsteinFull.External.Draft.akmNegativeSobolevStmt := by
  intro d hd K hK m hm
  obtain ⟨C, hC, hs⟩ := h d hd K hK m hm
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨S, hS⟩ := hs (P.map equiv) (lawHypotheses_map hP)
  refine ⟨objectsOfQSH S, fun e he ε hε hε2 => ?_⟩
  obtain ⟨Z, hZm, hZ, hle⟩ := hS e he ε hε hε2
  exact ⟨fun a => Z (toQSH a), hZm.comp measurable_toQSH, osBound_comp hZ, ae_map_iff'.1 hle⟩

end EinsteinFull.QSHBridge
