import EinsteinFull.Calculus.PhysicalComplexEvolution
import EinsteinFull.Calculus.C7EndpointUniformProjection
import EinsteinFull.Calculus.C8EndpointTransposeProjection

/-!
# Smooth compactly supported functions in the physical generator graphs

For a smooth coefficient field `a`, a smooth compactly supported complex function lies in the
domain of the forward and of the transpose physical generator, and both generators act on it by
the classical differential expressions. The proof only differentiates the smooth function
classically and integrates by parts against an arbitrary element of the physical H¹ graph.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace EinsteinFull
open EinsteinRelation

/-- A real smooth function, viewed as a complex function, is smooth. -/
theorem sgp_ofReal_contDiff {d : ℕ} (f : Vec d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => (f y : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

/-- A coordinate derivative of a smooth function is smooth. -/
theorem sgp_fderiv_contDiff {d : ℕ} (g : Vec d → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (k : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ g y (unitVector k)) :=
  ((contDiff_infty_iff_fderiv.mp hg).2).clm_apply contDiff_const

/-- A finite sum of compactly supported functions is compactly supported. -/
theorem sgp_compact_sum {d : ℕ} {f : Fin d → Vec d → ℂ} (h : ∀ k, HasCompactSupport (f k)) :
    HasCompactSupport (fun x => ∑ k, f k x) := by
  convert HasCompactSupport.finset_sum (s := Finset.univ) (f := f) (fun k _ => h k) using 1
  funext x
  simp only [Finset.sum_apply]

/-- A combination of the coordinate derivatives of a smooth function with smooth real
coefficients is smooth. -/
theorem sgp_grad_comb_contDiff {d : ℕ} (c : Fin d → Vec d → ℝ)
    (hc : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (c k)) (g : Vec d → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => ∑ k, (c k y : ℂ) * fderiv ℝ g y (unitVector k)) :=
  ContDiff.sum fun k _ => (sgp_ofReal_contDiff (c k) (hc k)).mul (sgp_fderiv_contDiff g hg k)

/-- A combination of the coordinate derivatives of a compactly supported function is compactly
supported. -/
theorem sgp_grad_comb_compact {d : ℕ} (c : Fin d → Vec d → ℝ) (g : Vec d → ℂ)
    (hc : HasCompactSupport g) :
    HasCompactSupport (fun y => ∑ k, (c k y : ℂ) * fderiv ℝ g y (unitVector k)) :=
  sgp_compact_sum (f := fun k y => (c k y : ℂ) * fderiv ℝ g y (unitVector k))
    (fun k => (hc.fderiv_apply ℝ (unitVector k)).mul_left)

/-- A smooth compactly supported function is square integrable. -/
theorem sgp_memLp {d : ℕ} (F : Vec d → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : HasCompactSupport F) : MemLp F 2 (volume : Measure (Vec d)) :=
  hF.continuous.memLp_of_hasCompactSupport hc

/-- A coordinate derivative of a smooth compactly supported function is square integrable. -/
theorem sgp_memLp_fderiv {d : ℕ} (F : Vec d → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : HasCompactSupport F) (j : Fin d) :
    MemLp (fun x => fderiv ℝ F x (unitVector j)) 2 (volume : Measure (Vec d)) :=
  ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ (unitVector j))

/-- A smooth compactly supported complex function belongs to the physical H¹ graph, with its
classical coordinate derivatives as weak gradient. -/
theorem sgp_smooth_compact_h1 {d : ℕ} (F : Vec d → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : HasCompactSupport F) :
    ∃ (U : Lp ℂ 2 (volume : Measure (Vec d)))
      (H : Fin d → Lp ℂ 2 (volume : Measure (Vec d))),
      IsPhysicalH1Graph volume (Or.inl rfl) U H ∧
      (U : Vec d → ℂ) =ᵐ[volume] F ∧
      ∀ j, (H j : Vec d → ℂ) =ᵐ[volume] (fun x => fderiv ℝ F x (unitVector j)) := by
  have hU := sgp_memLp F hF hc
  have hH (j : Fin d) := sgp_memLp_fderiv F hF hc j
  refine ⟨hU.toLp _, fun j => (hH j).toLp _, ?_, hU.coeFn_toLp, fun j => (hH j).coeFn_toLp⟩
  apply (isPhysicalH1Graph_iff_representatives volume (Or.inl rfl) _ _ _ _
    hU.coeFn_toLp (fun j => (hH j).coeFn_toLp)).mpr
  have hdiff : Differentiable ℝ F := hF.differentiable (by simp)
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by simp)
  constructor
  · intro j
    -- The real part is differentiated through the real linear map `re`.
    have heq : coordinateDerivative j (fun x => (F x).re) =
        fun x => (fderiv ℝ F x (unitVector j)).re := by
      funext x
      have hd : HasFDerivAt (fun y => (F y).re) (Complex.reCLM.comp (fderiv ℝ F x)) x :=
        Complex.reCLM.hasFDerivAt.comp x (hdiff x).hasFDerivAt
      show fderiv ℝ (fun y => (F y).re) x (unitVector j) = _
      rw [hd.fderiv]
      simp
    have h := hasWeakPartialDerivative_of_contDiff j (fun x => (F x).re)
      (Complex.reCLM.contDiff.comp hF1)
    rw [heq] at h
    exact h
  · intro j
    -- The imaginary part is differentiated through the real linear map `im`.
    have heq : coordinateDerivative j (fun x => (F x).im) =
        fun x => (fderiv ℝ F x (unitVector j)).im := by
      funext x
      have hd : HasFDerivAt (fun y => (F y).im) (Complex.imCLM.comp (fderiv ℝ F x)) x :=
        Complex.imCLM.hasFDerivAt.comp x (hdiff x).hasFDerivAt
      show fderiv ℝ (fun y => (F y).im) x (unitVector j) = _
      rw [hd.fderiv]
      simp
    have h := hasWeakPartialDerivative_of_contDiff j (fun x => (F x).im)
      (Complex.imCLM.contDiff.comp hF1)
    rw [heq] at h
    exact h

/-- Splitting the pairing of a linear combination of two square integrable functions with an
element of `L²`. -/
theorem sgp_split_add {d : ℕ} (S b : Vec d → ℂ) (hS : MemLp S 2 (volume : Measure (Vec d)))
    (hb : MemLp b 2 (volume : Measure (Vec d))) (v : Lp ℂ 2 (volume : Measure (Vec d)))
    (c₁ c₂ : ℂ) :
    (∫ x, (c₁ * S x + c₂ * b x) * v x) =
      c₁ * (∫ x, S x * v x) + c₂ * (∫ x, b x * v x) := by
  have e : (fun x => (c₁ * S x + c₂ * b x) * v x) =
      fun x => c₁ * (S x * v x) + c₂ * (b x * v x) := by
    funext x
    ring
  have i1 : Integrable (fun x => S x * v x) volume := hS.integrable_mul (Lp.memLp v)
  have i2 : Integrable (fun x => b x * v x) volume := hb.integrable_mul (Lp.memLp v)
  rw [e, integral_add (i1.const_mul c₁) (i2.const_mul c₂), integral_const_mul,
    integral_const_mul]

/-- Splitting the pairing of a difference of two square integrable functions with an element of
`L²`. -/
theorem sgp_split_sub {d : ℕ} (S b : Vec d → ℂ) (hS : MemLp S 2 (volume : Measure (Vec d)))
    (hb : MemLp b 2 (volume : Measure (Vec d))) (v : Lp ℂ 2 (volume : Measure (Vec d)))
    (c₁ c₂ : ℂ) :
    (∫ x, (c₁ * S x - c₂ * b x) * v x) =
      c₁ * (∫ x, S x * v x) - c₂ * (∫ x, b x * v x) := by
  have e : (fun x => (c₁ * S x - c₂ * b x) * v x) =
      fun x => c₁ * (S x * v x) - c₂ * (b x * v x) := by
    funext x
    ring
  have i1 : Integrable (fun x => S x * v x) volume := hS.integrable_mul (Lp.memLp v)
  have i2 : Integrable (fun x => b x * v x) volume := hb.integrable_mul (Lp.memLp v)
  rw [e, integral_sub (i1.const_mul c₁) (i2.const_mul c₂), integral_const_mul,
    integral_const_mul]

/-- Integration by parts of one coordinate derivative of a smooth compactly supported function
against an element of the physical H¹ graph. -/
theorem sgp_integral_by_parts {d : ℕ} (P : Vec d → ℂ) (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hPc : HasCompactSupport P) (v : Lp ℂ 2 (volume : Measure (Vec d)))
    (Gv : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hv : IsPhysicalH1Graph volume (Or.inl rfl) v Gv) (j : Fin d) :
    (∫ x, fderiv ℝ P x (unitVector j) * v x) = -(∫ x, P x * Gv j x) := by
  obtain ⟨U, H, hU, heU, heH⟩ := sgp_smooth_compact_h1 P hP hPc
  have hh := physicalH1Graph_integral_mul_gradient U v H Gv hU hv j
  have hl : (∫ x, U x * Gv j x) = ∫ x, P x * Gv j x :=
    integral_congr_ae (heU.fun_mul EventuallyEq.rfl)
  have hr : (∫ x, H j x * v x) = ∫ x, fderiv ℝ P x (unitVector j) * v x :=
    integral_congr_ae ((heH j).fun_mul EventuallyEq.rfl)
  rw [hl, hr] at hh
  linear_combination hh

/-- The divergence of a smooth compactly supported complex flux, integrated against an element
of the physical H¹ graph, equals minus the pairing of the flux with its weak gradient. -/
theorem sgp_flux_integral {d : ℕ} (P : Fin d → Vec d → ℂ)
    (hP : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (P j)) (hPc : ∀ j, HasCompactSupport (P j))
    (v : Lp ℂ 2 (volume : Measure (Vec d)))
    (Gv : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hv : IsPhysicalH1Graph volume (Or.inl rfl) v Gv) :
    (∫ x, (∑ j, fderiv ℝ (P j) x (unitVector j)) * v x) =
      -(∫ x, ∑ j, P j x * Gv j x) := by
  have h1 (j : Fin d) : Integrable (fun x => fderiv ℝ (P j) x (unitVector j) * v x) volume :=
    (sgp_memLp_fderiv (P j) (hP j) (hPc j) j).integrable_mul (Lp.memLp v)
  have h2 (j : Fin d) : Integrable (fun x => P j x * Gv j x) volume :=
    (sgp_memLp (P j) (hP j) (hPc j)).integrable_mul (Lp.memLp (Gv j))
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun j _ => h1 j), integral_finsetSum _ (fun j _ => h2 j),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => sgp_integral_by_parts (P j) (hP j) (hPc j) v Gv hv j

/-- The weak identity of the forward generator for a smooth compactly supported function. -/
theorem sgp_forward_identity {d : ℕ}
    (a : Vec d → Mat d) (ha : ∀ j k, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x j k))
    (i : Fin d) (ζ : ℂ) (g : Vec d → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) (G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (heG : ∀ k, (G k : Vec d → ℂ) =ᵐ[volume] (fun x => fderiv ℝ g x (unitVector k)))
    (v : Lp ℂ 2 (volume : Measure (Vec d)))
    (Gv : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hv : IsPhysicalH1Graph volume (Or.inl rfl) v Gv) :
    (∫ x, ((1 / 2 : ℂ) * (∑ j, fderiv ℝ
            (fun y => ∑ k, (a y j k : ℂ) * fderiv ℝ g y (unitVector k)) x (unitVector j)) +
          ζ * ∑ j, (a x j i : ℂ) * fderiv ℝ g x (unitVector j)) * v x) =
      -(1 / 2 : ℂ) * (∫ x, ∑ j, ∑ k, (a x j k : ℂ) * G k x * Gv j x) +
        ζ * (∫ x, (∑ j, (a x j i : ℂ) * G j x) * v x) := by
  have hD (j : Fin d) : ContDiff ℝ (⊤ : ℕ∞)
      (fun y => ∑ k, (a y j k : ℂ) * fderiv ℝ g y (unitVector k)) :=
    sgp_grad_comb_contDiff (fun k y => a y j k) (fun k => ha j k) g hg
  have hDc (j : Fin d) : HasCompactSupport
      (fun y => ∑ k, (a y j k : ℂ) * fderiv ℝ g y (unitVector k)) :=
    sgp_grad_comb_compact (fun k y => a y j k) g hc
  have hS : MemLp (fun x => ∑ j, fderiv ℝ
      (fun y => ∑ k, (a y j k : ℂ) * fderiv ℝ g y (unitVector k)) x (unitVector j)) 2 volume :=
    memLp_finsetSum Finset.univ fun j _ => sgp_memLp_fderiv _ (hD j) (hDc j) j
  have hb : MemLp (fun x => ∑ j, (a x j i : ℂ) * fderiv ℝ g x (unitVector j)) 2 volume :=
    sgp_memLp _ (sgp_grad_comb_contDiff (fun j y => a y j i) (fun j => ha j i) g hg)
      (sgp_grad_comb_compact (fun j y => a y j i) g hc)
  have hflux : (∫ x, (∑ j, fderiv ℝ
      (fun y => ∑ k, (a y j k : ℂ) * fderiv ℝ g y (unitVector k)) x (unitVector j)) * v x) =
      -(∫ x, ∑ j, (∑ k, (a x j k : ℂ) * fderiv ℝ g x (unitVector k)) * Gv j x) :=
    sgp_flux_integral (fun j y => ∑ k, (a y j k : ℂ) * fderiv ℝ g y (unitVector k))
      hD hDc v Gv hv
  have e1 : (∫ x, ∑ j, (∑ k, (a x j k : ℂ) * fderiv ℝ g x (unitVector k)) * Gv j x) =
      ∫ x, ∑ j, ∑ k, (a x j k : ℂ) * G k x * Gv j x := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr heG] with x hx
    simp only [hx, Finset.sum_mul]
  have e2 : (∫ x, (∑ j, (a x j i : ℂ) * fderiv ℝ g x (unitVector j)) * v x) =
      ∫ x, (∑ j, (a x j i : ℂ) * G j x) * v x := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr heG] with x hx
    simp only [hx]
  rw [sgp_split_add _ _ hS hb v, hflux, e1, e2]
  ring

/-- The weak identity of the transpose generator for a smooth compactly supported function. -/
theorem sgp_transpose_identity {d : ℕ}
    (a : Vec d → Mat d) (ha : ∀ j k, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x j k))
    (i : Fin d) (ζ : ℂ) (g : Vec d → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) (u : Lp ℂ 2 (volume : Measure (Vec d)))
    (heu : (u : Vec d → ℂ) =ᵐ[volume] g) (G : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (heG : ∀ k, (G k : Vec d → ℂ) =ᵐ[volume] (fun x => fderiv ℝ g x (unitVector k)))
    (v : Lp ℂ 2 (volume : Measure (Vec d)))
    (Gv : Fin d → Lp ℂ 2 (volume : Measure (Vec d)))
    (hv : IsPhysicalH1Graph volume (Or.inl rfl) v Gv) :
    (∫ x, ((1 / 2 : ℂ) * (∑ j, fderiv ℝ
            (fun y => ∑ k, (a y k j : ℂ) * fderiv ℝ g y (unitVector k)) x (unitVector j)) -
          ζ * ∑ j, fderiv ℝ (fun y => (a y j i : ℂ) * g y) x (unitVector j)) * v x) =
      -(1 / 2 : ℂ) * (∫ x, ∑ j, ∑ k, (a x k j : ℂ) * G k x * Gv j x) +
        ζ * (∫ x, u x * (∑ j, (a x j i : ℂ) * Gv j x)) := by
  have hE (j : Fin d) : ContDiff ℝ (⊤ : ℕ∞)
      (fun y => ∑ k, (a y k j : ℂ) * fderiv ℝ g y (unitVector k)) :=
    sgp_grad_comb_contDiff (fun k y => a y k j) (fun k => ha k j) g hg
  have hEc (j : Fin d) : HasCompactSupport
      (fun y => ∑ k, (a y k j : ℂ) * fderiv ℝ g y (unitVector k)) :=
    sgp_grad_comb_compact (fun k y => a y k j) g hc
  have hC (j : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun y => (a y j i : ℂ) * g y) :=
    (sgp_ofReal_contDiff _ (ha j i)).mul hg
  have hCc (j : Fin d) : HasCompactSupport (fun y => (a y j i : ℂ) * g y) := hc.mul_left
  have hS : MemLp (fun x => ∑ j, fderiv ℝ
      (fun y => ∑ k, (a y k j : ℂ) * fderiv ℝ g y (unitVector k)) x (unitVector j)) 2 volume :=
    memLp_finsetSum Finset.univ fun j _ => sgp_memLp_fderiv _ (hE j) (hEc j) j
  have hb : MemLp (fun x => ∑ j, fderiv ℝ (fun y => (a y j i : ℂ) * g y) x (unitVector j))
      2 volume :=
    memLp_finsetSum Finset.univ fun j _ => sgp_memLp_fderiv _ (hC j) (hCc j) j
  have hflux1 : (∫ x, (∑ j, fderiv ℝ
      (fun y => ∑ k, (a y k j : ℂ) * fderiv ℝ g y (unitVector k)) x (unitVector j)) * v x) =
      -(∫ x, ∑ j, (∑ k, (a x k j : ℂ) * fderiv ℝ g x (unitVector k)) * Gv j x) :=
    sgp_flux_integral (fun j y => ∑ k, (a y k j : ℂ) * fderiv ℝ g y (unitVector k))
      hE hEc v Gv hv
  have hflux2 : (∫ x, (∑ j, fderiv ℝ (fun y => (a y j i : ℂ) * g y) x (unitVector j)) * v x) =
      -(∫ x, ∑ j, (a x j i : ℂ) * g x * Gv j x) :=
    sgp_flux_integral (fun j y => (a y j i : ℂ) * g y) hC hCc v Gv hv
  have e1 : (∫ x, ∑ j, (∑ k, (a x k j : ℂ) * fderiv ℝ g x (unitVector k)) * Gv j x) =
      ∫ x, ∑ j, ∑ k, (a x k j : ℂ) * G k x * Gv j x := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr heG] with x hx
    simp only [hx, Finset.sum_mul]
  have e3 : (∫ x, ∑ j, (a x j i : ℂ) * g x * Gv j x) =
      ∫ x, u x * (∑ j, (a x j i : ℂ) * Gv j x) := by
    apply integral_congr_ae
    filter_upwards [heu] with x hx
    rw [hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [sgp_split_sub _ _ hS hb v, hflux1, hflux2, e1, e3]
  ring

/-- A smooth compactly supported function lies in the domain of the forward and of the adjoint
generator, and both generators act on it by the classical formulas. -/
theorem physical_generator_pairs_of_smooth_compact {d : ℕ}
    (a : Vec d → Mat d) (ha : ∀ j k, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x j k))
    (i : Fin d) (ζ : ℂ) (g : Vec d → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) :
    ∃ u V W : Lp ℂ 2 (volume : Measure (Vec d)),
      (u : Vec d → ℂ) =ᵐ[volume] g ∧
      (V : Vec d → ℂ) =ᵐ[volume] (fun x =>
        (1 / 2 : ℂ) * (∑ j, fderiv ℝ
            (fun y => ∑ k, (a y j k : ℂ) * fderiv ℝ g y (unitVector k)) x (unitVector j)) +
          ζ * ∑ j, (a x j i : ℂ) * fderiv ℝ g x (unitVector j)) ∧
      (W : Vec d → ℂ) =ᵐ[volume] (fun x =>
        (1 / 2 : ℂ) * (∑ j, fderiv ℝ
            (fun y => ∑ k, (a y k j : ℂ) * fderiv ℝ g y (unitVector k)) x (unitVector j)) -
          ζ * ∑ j, fderiv ℝ (fun y => (a y j i : ℂ) * g y) x (unitVector j)) ∧
      IsPhysicalComplexGeneratorPair a i ζ u V ∧
      IsPhysicalComplexTransposeGeneratorPair a i ζ u W := by
  have hD (j : Fin d) : ContDiff ℝ (⊤ : ℕ∞)
      (fun y => ∑ k, (a y j k : ℂ) * fderiv ℝ g y (unitVector k)) :=
    sgp_grad_comb_contDiff (fun k y => a y j k) (fun k => ha j k) g hg
  have hDc (j : Fin d) : HasCompactSupport
      (fun y => ∑ k, (a y j k : ℂ) * fderiv ℝ g y (unitVector k)) :=
    sgp_grad_comb_compact (fun k y => a y j k) g hc
  have hE (j : Fin d) : ContDiff ℝ (⊤ : ℕ∞)
      (fun y => ∑ k, (a y k j : ℂ) * fderiv ℝ g y (unitVector k)) :=
    sgp_grad_comb_contDiff (fun k y => a y k j) (fun k => ha k j) g hg
  have hEc (j : Fin d) : HasCompactSupport
      (fun y => ∑ k, (a y k j : ℂ) * fderiv ℝ g y (unitVector k)) :=
    sgp_grad_comb_compact (fun k y => a y k j) g hc
  have hC (j : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun y => (a y j i : ℂ) * g y) :=
    (sgp_ofReal_contDiff _ (ha j i)).mul hg
  have hCc (j : Fin d) : HasCompactSupport (fun y => (a y j i : ℂ) * g y) := hc.mul_left
  have hVm : MemLp (fun x =>
      (1 / 2 : ℂ) * (∑ j, fderiv ℝ
          (fun y => ∑ k, (a y j k : ℂ) * fderiv ℝ g y (unitVector k)) x (unitVector j)) +
        ζ * ∑ j, (a x j i : ℂ) * fderiv ℝ g x (unitVector j)) 2 volume :=
    ((memLp_finsetSum Finset.univ fun j _ =>
        sgp_memLp_fderiv _ (hD j) (hDc j) j).const_mul (1 / 2 : ℂ)).add
      ((sgp_memLp _ (sgp_grad_comb_contDiff (fun j y => a y j i) (fun j => ha j i) g hg)
        (sgp_grad_comb_compact (fun j y => a y j i) g hc)).const_mul ζ)
  have hWm : MemLp (fun x =>
      (1 / 2 : ℂ) * (∑ j, fderiv ℝ
          (fun y => ∑ k, (a y k j : ℂ) * fderiv ℝ g y (unitVector k)) x (unitVector j)) -
        ζ * ∑ j, fderiv ℝ (fun y => (a y j i : ℂ) * g y) x (unitVector j)) 2 volume :=
    ((memLp_finsetSum Finset.univ fun j _ =>
        sgp_memLp_fderiv _ (hE j) (hEc j) j).const_mul (1 / 2 : ℂ)).sub
      ((memLp_finsetSum Finset.univ fun j _ =>
        sgp_memLp_fderiv _ (hC j) (hCc j) j).const_mul ζ)
  obtain ⟨u, G, hu, heu, heG⟩ := sgp_smooth_compact_h1 g hg hc
  refine ⟨u, hVm.toLp _, hWm.toLp _, heu, hVm.coeFn_toLp, hWm.coeFn_toLp,
    ⟨G, hu, fun v Gv hv => ?_⟩, ⟨G, hu, fun v Gv hv => ?_⟩⟩
  · rw [integral_congr_ae (hVm.coeFn_toLp.fun_mul EventuallyEq.rfl)]
    exact sgp_forward_identity a ha i ζ g hg hc G heG v Gv hv
  · rw [integral_congr_ae (hWm.coeFn_toLp.fun_mul EventuallyEq.rfl)]
    exact sgp_transpose_identity a ha i ζ g hg hc u heu G heG v Gv hv

end EinsteinFull
