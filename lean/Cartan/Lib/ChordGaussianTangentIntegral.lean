import Cartan.Defs
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section

open Set Filter MeasureTheory Module
open scoped Topology

namespace Cartan.ChordGaussianTangentIntegral

theorem gaussian_integrable (dim : ℕ) {decay : ℝ} (hd : 0 < decay) :
    Integrable (fun point : Vec dim => Real.exp (-decay * ‖point‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hd]
  positivity

theorem tangent_integral {half amb : ℕ} (linear : Vec (2 * half) →L[ℝ] Vec amb)
    (hinj : Function.Injective linear) :
    (∫ point, linear.normDet * Real.exp (-(‖linear point‖ ^ 2))) = Real.pi ^ half := by
  let source := Vec (2 * half)
  let tangent := linear.toLinearMap.range
  let equiv := LinearEquiv.ofInjective linear.toLinearMap hinj
  obtain ⟨basis⟩ := (linear.toLinearMap.normDet_ne_zero_tfae.out 5 4).mp hinj
  let iso : tangent ≃ₗᵢ[ℝ] source := basis.equiv (stdOrthonormalBasis ℝ source) (Equiv.refl _)
  let coord : source ≃L[ℝ] source := equiv.toContinuousLinearEquiv.trans iso.toContinuousLinearEquiv
  have hdet : |coord.toContinuousLinearMap.det| = linear.normDet := by
    change |(iso.toLinearEquiv.toLinearMap ∘ₗ linear.toLinearMap.rangeRestrict).det| = _
    rw [← LinearMap.normDet_eq_abs_det, LinearMap.normDet_comp_of_finrank_eq _ _ equiv.finrank_eq]
    change iso.toLinearIsometry.toLinearMap.normDet * linear.toLinearMap.rangeRestrict.normDet = _
    rw [iso.toLinearIsometry.normDet_eq_one, one_mul, LinearMap.normDet_codRestrict]
  have heq (point : source) : ‖coord point‖ = ‖linear point‖ := iso.norm_map (equiv point)
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul (μ := (volume : Measure source))
    (s := (univ : Set source)) (f := coord) MeasurableSet.univ
    (fun _ _ => coord.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt) coord.injective.injOn
    (fun point => Real.exp (-(‖point‖ ^ 2)))
  rw [image_univ, coord.surjective.range_eq, setIntegral_univ, setIntegral_univ] at hchange
  simp only [hdet, heq, smul_eq_mul] at hchange
  rw [← hchange]
  have hflat := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vec (2 * half)) (b := 1) one_pos
  simpa [source, finrank_euclideanSpace_fin, Real.rpow_natCast] using hflat

end Cartan.ChordGaussianTangentIntegral
