import EinsteinFull.Frozen.GaussianAverage
import EinsteinFull.Calculus.SpatialPairingSupport
import EinsteinFull.Calculus.C4SmoothedDuhamelSupport

/-!
# Bilinear pairing of spatial averages of stationary fields

For integrable weights `f` and `g` and square integrable fields `Θ₁`, `Θ₂` on the
reduced law, the bilinear pairing (without complex conjugation) of the spatial
averages `∫ f(x) T_x Θ₁ dx` and `∫ g(y) T_y Θ₂ dy` equals the double integral of
`f(x) g(y)` against the covariance `∫ Θ₁ · T_{y-x} Θ₂`.
-/

open MeasureTheory EinsteinRelation

namespace EinsteinFull

/-- A translation preserves the bilinear pairing of two square integrable fields,
because it preserves the stationary law. -/
theorem integral_complexTranslation_mul_complexTranslation {d : ℕ}
    (Q : Measure (FieldPair d)) (hQ : IsStationary Q) (x : Vec d) (u v : Lp ℂ 2 Q) :
    ∫ ω, (complexTranslation Q hQ x u : Lp ℂ 2 Q) ω *
        (complexTranslation Q hQ x v : Lp ℂ 2 Q) ω ∂Q =
      ∫ ω, u ω * v ω ∂Q := by
  have hm := measurePreserving_translate Q hQ x
  have h1 : (fun ω => (complexTranslation Q hQ x u : Lp ℂ 2 Q) ω *
        (complexTranslation Q hQ x v : Lp ℂ 2 Q) ω) =ᵐ[Q]
      fun ω => u (translate x ω) * v (translate x ω) := by
    filter_upwards [coeFn_complexTranslation Q hQ x u,
      coeFn_complexTranslation Q hQ x v] with ω hu hv
    rw [hu, hv]
  rw [integral_congr_ae h1]
  have h2 := integral_map (μ := Q) hm.measurable.aemeasurable
    (f := fun ω => u ω * v ω)
    (by rw [hm.map_eq]; exact (Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable v))
  rw [hm.map_eq] at h2
  exact h2.symm

/-- Complex scalars come out of both slots of the bilinear pairing. -/
theorem c4EndpointPairing_smul_smul {d : ℕ} {Λ r : ℝ} (Q : EnvironmentLaw d Λ r)
    (a b : ℂ) (u v : Lp ℂ 2 (reducedLaw Q)) :
    c4EndpointPairing Q (a • u) (b • v) = a * b * c4EndpointPairing Q u v := by
  rw [c4EndpointPairing_apply, c4EndpointPairing_apply, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a u, Lp.coeFn_smul b v] with ω h1 h2
  rw [h1, h2]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- An integrable weight times the translates of a fixed field is Bochner integrable
in `L²`, since the translates depend continuously on the shift and have constant norm. -/
theorem integrable_smul_complexTranslation {d : ℕ} (Q : Measure (FieldPair d))
    [IsProbabilityMeasure Q] (hQ : IsStationary Q) {f : Vec d → ℂ}
    (hf : Integrable f) (U : Lp ℂ 2 Q) :
    Integrable (fun x => f x • complexTranslation Q hQ x U) := by
  have ht : Continuous (fun x : Vec d => complexTranslation Q hQ x U) :=
    (continuous_complexTranslation Q hQ).comp (continuous_id.prodMk continuous_const)
  apply (hf.norm.mul_const ‖U‖).mono' (hf.aestronglyMeasurable.smul ht.aestronglyMeasurable)
  filter_upwards [] with x
  show ‖f x • complexTranslation Q hQ x U‖ ≤ ‖f x‖ * ‖U‖
  rw [norm_smul, norm_complexTranslation]

/-- The bilinear pairing of two spatial averages of stationary fields is the
double integral of the weights against the covariance of the fields. -/
theorem integral_translation_average_mul {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (Θ₁ Θ₂ : Lp ℂ 2 (reducedLaw Q)) {f g : Vec d → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ ω, (∫ x : Vec d, f x • complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) x Θ₁ :
          Lp ℂ 2 (reducedLaw Q)) ω *
        (∫ y : Vec d, g y • complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) y Θ₂ :
          Lp ℂ 2 (reducedLaw Q)) ω ∂reducedLaw Q =
      ∫ x : Vec d, ∫ y : Vec d, f x * g y *
        ∫ ω, Θ₁ ω * (complexTranslation (reducedLaw Q) (reducedLaw_stationary Q) (y - x) Θ₂ :
          Lp ℂ 2 (reducedLaw Q)) ω ∂reducedLaw Q := by
  haveI := reducedLaw_probability Q
  have hst := reducedLaw_stationary Q
  set T := complexTranslation (reducedLaw Q) hst with hT
  have hF : Integrable (fun x => f x • T x Θ₁) :=
    integrable_smul_complexTranslation (reducedLaw Q) hst hf Θ₁
  have hG : Integrable (fun y => g y • T y Θ₂) :=
    integrable_smul_complexTranslation (reducedLaw Q) hst hg Θ₂
  rw [← c4EndpointPairing_apply]
  have step1 : c4EndpointPairing Q (∫ x, f x • T x Θ₁) (∫ y, g y • T y Θ₂) =
      ∫ x, c4EndpointPairing Q (f x • T x Θ₁) (∫ y, g y • T y Θ₂) := by
    have h := ((c4EndpointPairing Q).flip (∫ y, g y • T y Θ₂)).integral_comp_comm hF
    simp only [ContinuousLinearMap.flip_apply] at h
    exact h.symm
  rw [step1]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← ((c4EndpointPairing Q) (f x • T x Θ₁)).integral_comp_comm hG]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [c4EndpointPairing_smul_smul]
  have hy : T y Θ₂ = T x (T (y - x) Θ₂) := by
    rw [hT, ← complexTranslation_add]
    simp
  rw [hy, c4EndpointPairing_apply, integral_complexTranslation_mul_complexTranslation]

end EinsteinFull
