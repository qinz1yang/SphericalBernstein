-- Adapted from code by Zhengyang Zhang (Apache-2.0)
import Cartan.Lib.ReflectedAxialLift
import Mathlib.Analysis.InnerProductSpace.NormDet

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Cartan.PatchHausdorffArea

theorem normDet_eq_areaElement {dim amb : ℕ} (chart : Round.Space dim → Round.Space amb)
    (base : Round.Space dim) : (fderiv ℝ chart base).normDet = Axial.areaElement chart base := by
  have hgram : Matrix.gram ℝ (fun index => (fderiv ℝ chart base)
      (EuclideanSpace.basisFun (Fin dim) ℝ index)) = Round.metric chart base := by
    ext row col
    simp [Round.metric, Round.first, Round.axis, EuclideanSpace.basisFun_apply]
  have hsquare : (fderiv ℝ chart base).normDet ^ 2 = (Round.metric chart base).det := by
    rw [← hgram]
    exact LinearMap.normDet_sq_eq_det_gram (fderiv ℝ chart base).toLinearMap
      (EuclideanSpace.basisFun (Fin dim) ℝ)
  rw [Axial.areaElement, ← hsquare, Real.sqrt_sq (fderiv ℝ chart base).normDet_nonneg]

noncomputable def normalization (dim : ℕ) : ℝ≥0 :=
  Measure.addHaarScalarFactor (μH[dim] : Measure (Round.Space dim)) volume

theorem normalization_pos (dim : ℕ) : 0 < normalization dim :=
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

theorem integral_normDet_eq_gram {dim amb : ℕ} (chart : Round.Space dim → Round.Space amb)
    (piece : Set (Round.Space dim)) :
    (∫⁻ base in piece, ENNReal.ofReal (fderiv ℝ chart base).normDet ∂μH[dim]) =
      ∫⁻ base in piece, ENNReal.ofReal ((normalization dim : ℝ) * Axial.areaElement chart base) := by
  have hmeasure : (μH[dim] : Measure (Round.Space dim)) = normalization dim • volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  simp_rw [hmeasure, Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    normDet_eq_areaElement, ENNReal.ofReal_mul (normalization dim).coe_nonneg,
    ENNReal.ofReal_coe_nnreal, lintegral_const_mul' _ _ ENNReal.coe_ne_top]

end Cartan.PatchHausdorffArea
