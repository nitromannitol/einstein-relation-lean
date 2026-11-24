import QuantitativeStochasticHomogenization.Frozen.BlockBoundary
import QuantitativeStochasticHomogenization.Frozen.BlockChange
import EinsteinFull.External.Draft.AKMBlockEstimates
import EinsteinFull.Homogenization.QSHIdentification

/-!
# Inputs from Armstrong, Kuusi and Mourrat from the statements of the book library

The library QuantitativeStochasticHomogenization proves its frozen statements `QSH.Frozen.*`, the
forms of results of Armstrong, Kuusi and Mourrat, *Quantitative Stochastic Homogenization and
Large-Scale Regularity*, used here. Through the identification of `QSHIdentification`, this file
derives from them:

* `akmAveragedCorrectorStmt_of_averagedCorrectorGradient`: Theorem 4.1, (4.2), with `s = 1`, the
  statement of `akm_averaged_corrector`;
* `akmBlockCltStmt_of_blockCLT`, `akmBlockBoundaryStmt_of_blockBoundary` and
  `akmBlockChangeStmt_of_blockChange`: Lemma 5.29 (i), (ii) and (iii), the statements of
  `akm_block_clt`, `akm_block_boundary` and `akm_block_change`.

The last three are stated for the localization selected from (5.85), the input
`akm_localized_energy`; the book library proves Lemma 5.29 for every localization whose error is
bounded as in (5.85), and the selected one is such a localization (`isLocalization_selectedFamily`).
-/

open MeasureTheory

noncomputable section

namespace EinsteinFull.QSHBridge

open EinsteinRelation EinsteinRelation.External.AKM
open EinsteinRelation.Environment.AKMTestIntegralSupport EinsteinFull.External.Source.AKM

local notation "eLocalSigma" => EinsteinRelation.Environment.AKMTestIntegralSupport.localSigma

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

/-- The constants and the two properties of (5.85) for the localization selected from
`akm_localized_energy`. -/
theorem selection_spec (d : ℕ) (hd : 2 ≤ d) (K s δ γ : ℝ) (hK : 1 < K) (hs : 1 < s)
    (hs' : s < 2) (hδ : 0 < δ) (hγ : (d : ℝ) / 2 * (1 + δ) < γ)
    (hγ' : γ < min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ)) :
    ∃ C' : ℝ, QSH.LocalizationConstants d δ γ
        (sourceLocalizationSelection d hd K s δ γ hK hs hs' hδ hγ hγ').1
        (sourceLocalizationSelection d hd K s δ γ hK hs hs' hδ hγ hγ').2.1
        (sourceLocalizationSelection d hd K s δ γ hK hs hs' hδ hγ hγ').2.2.1
        (sourceLocalizationSelection d hd K s δ γ hK hs hs' hδ hγ hγ').2.2.2.1 C' ∧
      ∀ (P : Measure (Coefficient d K)) (hP : LawHypotheses P),
      ∀ (z : Vec d) (r : ℝ) (hr : 2 ≤ r) (p q : Vec d),
        euclideanNorm p < 1 → euclideanNorm q < 1 →
        @Measurable (Coefficient d K) ℝ (eLocalSigma (ball z (localizationOuterRadius δ r)))
          inferInstance (fun a => localizedEnergyJ1
            ((sourceLocalizationSelection d hd K s δ γ hK hs hs' hδ hγ hγ').2.2.2.2 P hP a z r hr)
            r p q) ∧
        OsBound P (fun a => |gaussianEnergyJ1 a z r p q - localizedEnergyJ1
            ((sourceLocalizationSelection d hd K s δ γ hK hs hs' hδ hγ hγ').2.2.2.2 P hP a z r hr)
            r p q|) s (C' * r ^ (-γ)) := by
  have hex := EinsteinFull.External.akm_localized_energy d hd K s δ γ hK hs hs' hδ hγ hγ'
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec hex))))
  obtain ⟨hα, hαd, hαγ, hσ, hσ2, hθ, hθ2, hC₀, hC, hW⟩ := hspec
  refine ⟨_, ⟨hα, hαd, hαγ, hσ, hσ2, hθ, hθ2, hC₀, hC⟩, fun P hP => ?_⟩
  exact Classical.choose_spec (hW P hP)

/-- The localization selected from `akm_localized_energy` as a localized family of the book
library. -/
def selectedFamily (d : ℕ) (hd : 2 ≤ d) (K s δ γ : ℝ) (hK : 1 < K) (hs : 1 < s)
    (hs' : s < 2) (hδ : 0 < δ) (hγ : (d : ℝ) / 2 * (1 + δ) < γ)
    (hγ' : γ < min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ))
    (P : Measure (Coefficient d K)) (hP : LawHypotheses P) :
    QSH.LocalizedFamily d K δ γ
      (sourceLocalizationSelection d hd K s δ γ hK hs hs' hδ hγ hγ').1
      (sourceLocalizationSelection d hd K s δ γ hK hs hs' hδ hγ hγ').2.1
      (sourceLocalizationSelection d hd K s δ γ hK hs hs' hδ hγ hγ').2.2.1
      (sourceLocalizationSelection d hd K s δ γ hK hs hs' hδ hγ hγ').2.2.2.1 :=
  fun a z r hr => basisToQSH
    ((sourceLocalizationSelection d hd K s δ γ hK hs hs' hδ hγ hγ').2.2.2.2 P hP (ofQSH a) z r hr)

/-- The selected localization satisfies (5.85) under the image law. -/
theorem isLocalization_selectedFamily (d : ℕ) (hd : 2 ≤ d) (K s δ γ : ℝ) (hK : 1 < K)
    (hs : 1 < s) (hs' : s < 2) (hδ : 0 < δ) (hγ : (d : ℝ) / 2 * (1 + δ) < γ)
    (hγ' : γ < min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ)) (C' : ℝ)
    (hsel : ∀ (P : Measure (Coefficient d K)) (hP : LawHypotheses P),
      ∀ (z : Vec d) (r : ℝ) (hr : 2 ≤ r) (p q : Vec d),
        euclideanNorm p < 1 → euclideanNorm q < 1 →
        @Measurable (Coefficient d K) ℝ (eLocalSigma (ball z (localizationOuterRadius δ r)))
          inferInstance (fun a => localizedEnergyJ1
            ((sourceLocalizationSelection d hd K s δ γ hK hs hs' hδ hγ hγ').2.2.2.2 P hP a z r hr)
            r p q) ∧
        OsBound P (fun a => |gaussianEnergyJ1 a z r p q - localizedEnergyJ1
            ((sourceLocalizationSelection d hd K s δ γ hK hs hs' hδ hγ hγ').2.2.2.2 P hP a z r hr)
            r p q|) s (C' * r ^ (-γ)))
    (P : Measure (Coefficient d K)) (hP : LawHypotheses P) :
    QSH.IsLocalization (P.map equiv) s δ γ _ _ _ _ C'
      (selectedFamily d hd K s δ γ hK hs hs' hδ hγ hγ' P hP) := by
  intro z r hr p q hp hq
  obtain ⟨hm, hb⟩ := hsel P hP z r hr p q hp hq
  refine ⟨hm.comp (measurable_ofQSH_local _), ?_⟩
  obtain ⟨hX, hs0, hθ, hbound⟩ := osBound_map (X := fun a => |QSH.J1Heat a z r p q -
    QSH.localizedJ1 (selectedFamily d hd K s δ γ hK hs hs' hδ hγ hγ' P hP a z r hr) r p q|)
    (by simp only [J1Heat_toQSH]; exact hb)
  exact ⟨hX.aemeasurable, hs0, hθ, hbound⟩

theorem centeredBlock_selected (d : ℕ) (hd : 2 ≤ d) (K s δ γ : ℝ) (hK : 1 < K)
    (hs : 1 < s) (hs' : s < 2) (hδ : 0 < δ) (hγ : (d : ℝ) / 2 * (1 + δ) < γ)
    (hγ' : γ < min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ))
    (P : Measure (Coefficient d K)) (hP : LawHypotheses P) (a : Coefficient d K) (z : Vec d)
    (R r : ℝ) (f : Vec d → ℝ) (p q : Vec d) :
    QSH.centeredBlock (P.map equiv)
        (QSH.familyJ1 (selectedFamily d hd K s δ γ hK hs hs' hδ hγ hγ' P hP)) (toQSH a)
        z R r f p q =
      sourceCenteredBlock P (sourceSelectedLocalizedEnergy d hd K s δ γ hK hs hs' hδ hγ hγ' P hP)
        a z R r f p q := by
  rw [centeredBlock_map]
  rfl

/-- Lemma 5.29 (i), the statement of `akm_block_clt`, from the frozen statement
`QSH.Frozen.blockCLT`. -/
theorem akmBlockCltStmt_of_blockCLT (h : QSH.Frozen.blockCLT) :
    EinsteinFull.External.Draft.akmBlockCltStmt := by
  intro d hd K s δ γ η hK hw
  obtain ⟨C', hconst, hsel⟩ :=
    selection_spec d hd K s δ γ hK hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1
  obtain ⟨C, hC, hb⟩ := h d hd K s δ γ η hK hw _ _ _ _ C' hconst
  refine ⟨C, hC, fun P hP => ?_⟩
  intro J R r hR hr hlo hhi z p q hp hq f hf hfb
  have h1 := osBound_comp (hb (P.map equiv) (lawHypotheses_map hP) _
    (isLocalization_selectedFamily d hd K s δ γ hK hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1
      C' hsel P hP) R r hR hr hlo hhi z p q hp hq f hf hfb)
  simp only [centeredBlock_selected] at h1
  exact h1

/-- Lemma 5.29 (ii), the statement of `akm_block_boundary`, from the frozen statement
`QSH.Frozen.blockBoundary`. -/
theorem akmBlockBoundaryStmt_of_blockBoundary (h : QSH.Frozen.blockBoundary) :
    EinsteinFull.External.Draft.akmBlockBoundaryStmt := by
  intro d hd K s δ γ η hK hw β hβ0 hβ1
  obtain ⟨C', hconst, hsel⟩ :=
    selection_spec d hd K s δ γ hK hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1
  obtain ⟨C, hC, hb⟩ := h d hd K s δ γ η hK hw β hβ0 hβ1 _ _ _ _ C' hconst
  refine ⟨C, hC, fun P hP => ?_⟩
  intro J R r hR hr hlo hhi z p q hp hq f hf hfb hfs
  have h1 := osBound_comp (hb (P.map equiv) (lawHypotheses_map hP) _
    (isLocalization_selectedFamily d hd K s δ γ hK hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1
      C' hsel P hP) R r hR hr hlo hhi z p q hp hq f hf hfb hfs)
  simp only [centeredBlock_selected] at h1
  exact h1

/-- Lemma 5.29 (iii), the statement of `akm_block_change`, from the frozen statement
`QSH.Frozen.blockChange`. -/
theorem akmBlockChangeStmt_of_blockChange (h : QSH.Frozen.blockChange) :
    EinsteinFull.External.Draft.akmBlockChangeStmt := by
  intro d hd s δ γ η hw β hηβ hβ
  obtain ⟨ε, hε, hb⟩ := h d hd s δ γ η hw β hηβ hβ
  refine ⟨ε, hε, fun K hK => ?_⟩
  obtain ⟨C', hconst, hsel⟩ :=
    selection_spec d hd K s δ γ hK hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1
  obtain ⟨C, hC, hb'⟩ := hb K hK _ _ _ _ C' hconst
  refine ⟨C, hC, fun P hP => ?_⟩
  intro J R r hR hR2 hlo hhi z p q hp hq
  have h1 := osBound_comp (hb' (P.map equiv) (lawHypotheses_map hP) _
    (isLocalization_selectedFamily d hd K s δ γ hK hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1
      C' hsel P hP) R r hR hR2 hlo hhi z p q hp hq)
  simp only [centeredBlock_selected] at h1
  exact h1

end EinsteinFull.QSHBridge
