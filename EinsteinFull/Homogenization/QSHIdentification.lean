import QuantitativeStochasticHomogenization.Frozen.AveragedCorrectorGradient
import QuantitativeStochasticHomogenization.Frozen.CoarsenedCoefficientEstimates
import QuantitativeStochasticHomogenization.Frozen.LocalizedEnergy
import QuantitativeStochasticHomogenization.Frozen.NegativeSobolevCorrector
import EinsteinFull.External.Draft.AKMAveragedCorrector
import EinsteinFull.External.Draft.AKMCoarsenedCoefficientEstimates
import EinsteinFull.External.Draft.AKMLocalizedEnergy
import EinsteinFull.External.Draft.AKMNegativeSobolev

/-!
# The objects of Armstrong, Kuusi and Mourrat in the book library and here

The library QuantitativeStochasticHomogenization formalizes Armstrong, Kuusi and Mourrat,
*Quantitative Stochastic Homogenization and Large-Scale Regularity*, in the notation of the book.
Its coefficient fields, tests, σ-algebras and translations are the ones used here, with the same
fields. This file identifies the two coefficient spaces by a measurable equivalence (`equiv`) that
preserves the field, the translations and the local σ-algebras, transports the law hypotheses
(0.10)-(0.11) and the stochastic bounds `O_s` of (A.1), and identifies the correctors, the
homogenized matrix, the class `A₁`, the energy `J₁` of (4.8), the coarsened coefficients and flux
defect of (5.62)-(5.64), and the minimizing local fields of the localization of Section 4.4.

The book library imports the root declarations `gradient` and `translate` of mathlib. The aliases
`EinsteinFull.gradient` and `EinsteinFull.translate` keep these names, inside the namespace
`EinsteinFull`, for the spatial gradient `EinsteinRelation.gradient` and the translation of
environments `EinsteinRelation.translate`.
-/

open MeasureTheory

noncomputable section

namespace EinsteinFull.QSHBridge

open EinsteinRelation EinsteinRelation.External.AKM
open EinsteinRelation.Environment.AKMTestIntegralSupport EinsteinFull.External.Source.AKM

local notation "eLocalSigma" => EinsteinRelation.Environment.AKMTestIntegralSupport.localSigma
local notation "eCoefficientSigma" =>
  EinsteinRelation.Environment.AKMTestIntegralSupport.coefficientSigma

variable {d : ℕ} {K : ℝ}

/-! ### The coefficient spaces -/

/-- A coefficient field as a coefficient field of the book library. -/
def toQSH (a : Coefficient d K) : QSH.CoefficientField d K :=
  ⟨a.field, a.locally_integrable, a.symmetric, a.elliptic⟩

/-- A coefficient field of the book library as a coefficient field. -/
def ofQSH (a : QSH.CoefficientField d K) : Coefficient d K :=
  ⟨a.field, a.locally_integrable, a.symmetric, a.elliptic⟩

/-- A smooth compactly supported test as a test of the book library. -/
def testToQSH (u : SmoothCompactTest d) : QSH.SmoothCompactTest d :=
  ⟨u.toFun, u.smooth, u.compact⟩

/-- A smooth compactly supported test of the book library as a test. -/
def testOfQSH (u : QSH.SmoothCompactTest d) : SmoothCompactTest d :=
  ⟨u.toFun, u.smooth, u.compact⟩

theorem comap_toQSH_le_localSigma (U : Set (Vec d)) :
    MeasurableSpace.comap (toQSH (K := K)) (QSH.localSigma U) ≤ eLocalSigma U := by
  unfold QSH.localSigma EinsteinRelation.Environment.AKMTestIntegralSupport.localSigma
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le fun u => iSup_le fun i => iSup_le fun j => ?_
  exact le_iSup_of_le ⟨testOfQSH u.1, u.2⟩ (le_iSup_of_le i (le_iSup_of_le j le_rfl))

theorem comap_ofQSH_le_localSigma (U : Set (Vec d)) :
    MeasurableSpace.comap (ofQSH (K := K)) (eLocalSigma U) ≤ QSH.localSigma U := by
  unfold QSH.localSigma EinsteinRelation.Environment.AKMTestIntegralSupport.localSigma
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le fun u => iSup_le fun i => iSup_le fun j => ?_
  exact le_iSup_of_le ⟨testToQSH u.1, u.2⟩ (le_iSup_of_le i (le_iSup_of_le j le_rfl))

theorem measurable_toQSH : Measurable (toQSH (d := d) (K := K)) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap toQSH (⨆ u : QSH.SmoothCompactTest d, ⨆ i : Fin d, ⨆ j : Fin d,
    MeasurableSpace.comap (fun a : QSH.CoefficientField d K => QSH.testIntegral a u i j)
      inferInstance) ≤ eCoefficientSigma
  unfold EinsteinRelation.Environment.AKMTestIntegralSupport.coefficientSigma
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le fun u => iSup_le fun i => iSup_le fun j => ?_
  exact le_iSup_of_le (testOfQSH u) (le_iSup_of_le i (le_iSup_of_le j le_rfl))

theorem measurable_ofQSH : Measurable (ofQSH (d := d) (K := K)) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap ofQSH eCoefficientSigma ≤
    (⨆ u : QSH.SmoothCompactTest d, ⨆ i : Fin d, ⨆ j : Fin d,
    MeasurableSpace.comap (fun a : QSH.CoefficientField d K => QSH.testIntegral a u i j)
      inferInstance)
  unfold EinsteinRelation.Environment.AKMTestIntegralSupport.coefficientSigma
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le fun u => iSup_le fun i => iSup_le fun j => ?_
  exact le_iSup_of_le (testToQSH u) (le_iSup_of_le i (le_iSup_of_le j le_rfl))

theorem measurable_toQSH_local (U : Set (Vec d)) :
    @Measurable _ _ (eLocalSigma U) (QSH.localSigma U) (toQSH (K := K)) :=
  (@measurable_iff_comap_le _ _ (eLocalSigma U) (QSH.localSigma U) _).2
    (comap_toQSH_le_localSigma U)

theorem measurable_ofQSH_local (U : Set (Vec d)) :
    @Measurable _ _ (QSH.localSigma U) (eLocalSigma U) (ofQSH (K := K)) :=
  (@measurable_iff_comap_le _ _ (QSH.localSigma U) (eLocalSigma U) _).2
    (comap_ofQSH_le_localSigma U)

/-- The measurable identification of the two coefficient spaces. -/
def equiv : Coefficient d K ≃ᵐ QSH.CoefficientField d K where
  toFun := toQSH
  invFun := ofQSH
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := measurable_toQSH
  measurable_invFun := measurable_ofQSH

/-! ### The law and the stochastic bounds -/

/-- The law hypotheses (0.10)-(0.11) hold for the image law. -/
theorem lawHypotheses_map {P : Measure (Coefficient d K)} (hP : LawHypotheses P) :
    QSH.LawHypotheses (P.map (equiv (d := d) (K := K))) := by
  obtain ⟨hprob, hstat, hrange⟩ := hP
  refine ⟨(Measure.isProbabilityMeasure_map_iff equiv.measurable.aemeasurable).2 hprob,
    fun z => ?_, ?_⟩
  · have hT : Measurable (QSH.translate (Λ := K) (QSH.latticeShift z)) := by
      have : QSH.translate (Λ := K) (QSH.latticeShift z) =
          (equiv : Coefficient d K ≃ᵐ QSH.CoefficientField d K) ∘
            translateCoefficient (latticeShift z) ∘ equiv.symm := rfl
      rw [this]
      exact equiv.measurable.comp ((measurable_translateCoefficient _).comp equiv.symm.measurable)
    rw [Measure.map_map hT equiv.measurable]
    have hc : QSH.translate (QSH.latticeShift z) ∘ (equiv : Coefficient d K ≃ᵐ _) =
        equiv ∘ translateCoefficient (latticeShift z) := rfl
    rw [hc, ← Measure.map_map equiv.measurable (measurable_translateCoefficient _), hstat z]
  · intro U W hU hW hsep
    have hind := hrange U W hU hW hsep
    rw [ProbabilityTheory.Indep_iff] at hind ⊢
    intro A B hA hB
    rw [MeasurableEquiv.map_apply, MeasurableEquiv.map_apply, MeasurableEquiv.map_apply,
      Set.preimage_inter]
    exact hind _ _ (comap_toQSH_le_localSigma U _ ⟨A, hA, rfl⟩)
      (comap_toQSH_le_localSigma W _ ⟨B, hB, rfl⟩)

/-- A bound `X ≤ O_s(θ)` under the image law is a bound for `X ∘ toQSH`. -/
theorem osBound_comp {P : Measure (Coefficient d K)} {X : QSH.CoefficientField d K → ℝ}
    {s θ : ℝ} (h : QSH.OsBound (P.map equiv) X s θ) : OsBound P (fun a => X (toQSH a)) s θ := by
  obtain ⟨hX, hs, hθ, hb⟩ := h
  refine ⟨hX.comp equiv.measurable, hs, hθ, ?_⟩
  rw [lintegral_map_equiv] at hb
  exact hb

/-- A bound for `X ∘ toQSH` is a bound `X ≤ O_s(θ)` under the image law. -/
theorem osBound_map {P : Measure (Coefficient d K)} {X : QSH.CoefficientField d K → ℝ}
    {s θ : ℝ} (h : OsBound P (fun a => X (toQSH a)) s θ) : QSH.OsBound (P.map equiv) X s θ := by
  obtain ⟨hX, hs, hθ, hb⟩ := h
  refine ⟨hX.comp measurable_ofQSH, hs, hθ, ?_⟩
  rw [lintegral_map_equiv]
  exact hb

/-- An almost surely measurable bound under the image law is a bound for `X ∘ toQSH`. -/
theorem aeOsBound_comp {P : Measure (Coefficient d K)} {X : QSH.CoefficientField d K → ℝ}
    {s θ : ℝ} (h : QSH.AEOsBound (P.map equiv) X s θ) :
    AEOsBound P (fun a => X (toQSH a)) s θ := by
  obtain ⟨hX, hs, hθ, hb⟩ := h
  refine ⟨equiv.measurableEmbedding.aemeasurable_map_iff.1 hX, hs, hθ, ?_⟩
  rw [lintegral_map_equiv] at hb
  exact hb

/-- An almost surely measurable bound for `X ∘ toQSH` is a bound under the image law. -/
theorem aeOsBound_map {P : Measure (Coefficient d K)} {X : QSH.CoefficientField d K → ℝ}
    {s θ : ℝ} (h : AEOsBound P (fun a => X (toQSH a)) s θ) :
    QSH.AEOsBound (P.map equiv) X s θ := by
  obtain ⟨hX, hs, hθ, hb⟩ := h
  refine ⟨equiv.measurableEmbedding.aemeasurable_map_iff.2 hX, hs, hθ, ?_⟩
  rw [lintegral_map_equiv]
  exact hb

theorem ae_map_iff' {P : Measure (Coefficient d K)} {p : QSH.CoefficientField d K → Prop} :
    (∀ᵐ a ∂P.map equiv, p a) ↔ ∀ᵐ a ∂P, p (toQSH a) :=
  equiv.measurableEmbedding.ae_map_iff

theorem integral_map' {P : Measure (Coefficient d K)} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : QSH.CoefficientField d K → E) :
    ∫ a, f a ∂P.map equiv = ∫ a, f (toQSH a) ∂P :=
  integral_map_equiv equiv f

/-! ### Correctors and the homogenized matrix -/

/-- A corrector of Definition 3.14 under the image law as a corrector under the law. -/
def correctorOfQSH {P : Measure (Coefficient d K)} {e : Vec d}
    (φ : QSH.Corrector (P.map equiv) e) : SourceCorrector P e where
  potential a := φ.potential (toQSH a)
  grad a := φ.grad (toQSH a)
  measurable_grad := φ.measurable_grad.comp (measurable_toQSH.prodMap measurable_id)
  weak_gradient := ae_map_iff'.1 φ.weak_gradient
  locally_square_integrable := ae_map_iff'.1 φ.locally_square_integrable
  stationary := fun z => ae_map_iff'.1 (φ.stationary z)
  harmonic := ae_map_iff'.1 φ.harmonic
  sublinear := ae_map_iff'.1 φ.sublinear

/-- A corrector under the law as a corrector of Definition 3.14 under the image law. -/
def correctorToQSH {P : Measure (Coefficient d K)} {e : Vec d} (φ : SourceCorrector P e) :
    QSH.Corrector (P.map equiv) e where
  potential a := φ.potential (ofQSH a)
  grad a := φ.grad (ofQSH a)
  measurable_grad := φ.measurable_grad.comp (measurable_ofQSH.prodMap measurable_id)
  weak_gradient := ae_map_iff'.2 φ.weak_gradient
  locally_square_integrable := ae_map_iff'.2 φ.locally_square_integrable
  stationary := fun z => ae_map_iff'.2 (φ.stationary z)
  harmonic := ae_map_iff'.2 φ.harmonic
  sublinear := ae_map_iff'.2 φ.sublinear

theorem integral_dirichletEnergy_map (P : Measure (Coefficient d K)) (e : Vec d) :
    (fun n : ℕ => ∫ a, QSH.dirichletEnergy a (QSH.triadicCube d n) e ∂P.map equiv) =
      fun n : ℕ => ∫ a, sourceDirichletEnergy a (sourceTriadicCube d n) e ∂P :=
  funext fun _ => integral_map' _

/-- The correctors and the homogenized matrix under the image law as those under the law. -/
def objectsOfQSH {P : Measure (Coefficient d K)} (S : QSH.HomogenizationData (P.map equiv)) :
    SourceObjects P where
  corrector e := correctorOfQSH (S.corrector e)
  homogenized := S.homogenized
  symmetric := S.symmetric
  variational_limit e := by
    have h := S.variational_limit e
    rw [integral_dirichletEnergy_map] at h
    exact h

/-- The correctors and the homogenized matrix under the law as those under the image law. -/
def objectsToQSH {P : Measure (Coefficient d K)} (S : SourceObjects P) :
    QSH.HomogenizationData (P.map equiv) where
  corrector e := correctorToQSH (S.corrector e)
  homogenized := S.homogenized
  symmetric := S.symmetric
  variational_limit e := by
    rw [integral_dirichletEnergy_map]
    exact S.variational_limit e

/-! ### The energy `J₁`, the coarsened coefficients and the localization -/

/-- An element of `A₁` of the book library as an element of `A₁`. -/
def a1OfQSH {a : Coefficient d K} (w : QSH.HarmonicA1 (toQSH a)) : SubquadraticHarmonic a :=
  ⟨w.potential, w.grad, w.weak_gradient, w.local_energy, w.harmonic, w.growth⟩

/-- An element of `A₁` as an element of `A₁` of the book library. -/
def a1ToQSH {a : Coefficient d K} (w : SubquadraticHarmonic a) : QSH.HarmonicA1 (toQSH a) :=
  ⟨w.potential, w.grad, w.weak_gradient, w.local_energy, w.harmonic, w.growth⟩

theorem J1_toQSH (a : Coefficient d K) (mask : Vec d → ℝ) (p q : Vec d) :
    QSH.J1 (toQSH a) mask p q = energyJ1 a mask p q := by
  unfold QSH.J1 energyJ1
  congr 1
  ext t
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨a1OfQSH w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨a1ToQSH w, rfl⟩

theorem J1Heat_toQSH (a : Coefficient d K) (z : Vec d) (r : ℝ) (p q : Vec d) :
    QSH.J1Heat (toQSH a) z r p q = gaussianEnergyJ1 a z r p q :=
  J1_toQSH a _ p q

theorem coarsenedCoefficient_toQSH (a : Coefficient d K) (A : Mat d) (z : Vec d) (r : ℝ) :
    QSH.coarsenedCoefficient (toQSH a) A z r = coarsenedCoefficient a A z r := by
  funext j k
  simp only [QSH.coarsenedCoefficient, coarsenedCoefficient, J1Heat_toQSH]
  rfl

theorem coarseFluxDefect_toQSH (a : Coefficient d K) (A : Mat d) (z : Vec d) (r : ℝ) :
    QSH.coarseFluxDefect (toQSH a) A z r =
      EinsteinFull.External.Draft.normalizedCoarseFluxDefect a A z r := by
  unfold QSH.coarseFluxDefect EinsteinFull.External.Draft.normalizedCoarseFluxDefect
  rw [coarsenedCoefficient_toQSH]
  congr 1
  ext t
  constructor
  · rintro ⟨w, h1, h2, rfl⟩
    exact ⟨a1OfQSH w, h1, h2, rfl⟩
  · rintro ⟨w, h1, h2, rfl⟩
    exact ⟨a1ToQSH w, h1, h2, rfl⟩

/-- A local `a`-harmonic field of the book library as a local `a`-harmonic field. -/
def lhOfQSH {a : Coefficient d K} {z : Vec d} {T : ℝ} (w : QSH.LocalHarmonic (toQSH a) z T) :
    LocalHarmonic a z T :=
  ⟨w.potential, w.grad, w.square_integrable, w.gradient_square_integrable, w.weak_gradient,
    w.harmonic⟩

/-- A local `a`-harmonic field as a local `a`-harmonic field of the book library. -/
def lhToQSH {a : Coefficient d K} {z : Vec d} {T : ℝ} (w : LocalHarmonic a z T) :
    QSH.LocalHarmonic (toQSH a) z T :=
  ⟨w.potential, w.grad, w.square_integrable, w.gradient_square_integrable, w.weak_gradient,
    w.harmonic⟩

theorem isLeastNorm_ofQSH {a : Coefficient d K} {z : Vec d} {T S σ θ C : ℝ} {i : Fin d}
    {w : QSH.LocalHarmonic (toQSH a) z T}
    (h : QSH.IsLeastNormCoordinateMinimizer S σ θ C i w) :
    IsLeastNormCoordinateMinimizer S σ θ C i (lhOfQSH w) := by
  obtain ⟨⟨hadm, hmin⟩, hleast⟩ := h
  refine ⟨⟨hadm, fun v hv => hmin (lhToQSH v) hv⟩, fun v hv => hleast (lhToQSH v) ?_⟩
  obtain ⟨hvadm, hvmin⟩ := hv
  exact ⟨hvadm, fun u hu => hvmin (lhOfQSH u) hu⟩

theorem isLeastNorm_toQSH {a : Coefficient d K} {z : Vec d} {T S σ θ C : ℝ} {i : Fin d}
    {w : LocalHarmonic a z T} (h : IsLeastNormCoordinateMinimizer S σ θ C i w) :
    QSH.IsLeastNormCoordinateMinimizer S σ θ C i (lhToQSH w) := by
  obtain ⟨⟨hadm, hmin⟩, hleast⟩ := h
  refine ⟨⟨hadm, fun v hv => hmin (lhOfQSH v) hv⟩, fun v hv => hleast (lhOfQSH v) ?_⟩
  obtain ⟨hvadm, hvmin⟩ := hv
  exact ⟨hvadm, fun u hu => hvmin (lhToQSH u) hu⟩

/-- A localized basis of the book library as a localized basis. -/
def basisOfQSH {a : Coefficient d K} {z : Vec d} {T S σ θ C : ℝ}
    (W : QSH.LocalizedBasis (toQSH a) z T S σ θ C) : LocalizedBasis a z T S σ θ C :=
  ⟨fun i => lhOfQSH (W.coordinate i), fun i => isLeastNorm_ofQSH (W.selected i)⟩

/-- A localized basis as a localized basis of the book library. -/
def basisToQSH {a : Coefficient d K} {z : Vec d} {T S σ θ C : ℝ}
    (W : LocalizedBasis a z T S σ θ C) : QSH.LocalizedBasis (toQSH a) z T S σ θ C :=
  ⟨fun i => lhToQSH (W.coordinate i), fun i => isLeastNorm_toQSH (W.selected i)⟩

end EinsteinFull.QSHBridge

namespace EinsteinFull

export EinsteinRelation (gradient translate)

end EinsteinFull
