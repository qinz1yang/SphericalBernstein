import Cartan.Lib.AngularAreaRegularity
import Cartan.Lib.ReflectedAxialLift
import Mathlib.Analysis.InnerProductSpace.NormDet

noncomputable section

open Cartan.Round Cartan.Axial
open scoped ContDiff Matrix InnerProductSpace

namespace Cartan.RoundAreaTransport

variable {dim amb : ℕ}

theorem areaElement_normDet (chart : Space dim → Space amb) (base : Space dim) :
    areaElement chart base = (fderiv ℝ chart base).toLinearMap.normDet := by
  let lin := (fderiv ℝ chart base).toLinearMap
  have hgram : metric chart base = Matrix.gram ℝ (fun idx => lin (EuclideanSpace.basisFun (Fin dim) ℝ idx)) := by
    ext row col
    simp only [EuclideanSpace.basisFun_apply]
    rfl
  rw [areaElement, hgram, ← lin.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin dim) ℝ)]
  exact Real.sqrt_sq lin.normDet_nonneg

theorem areaElement_comp {chart : Space dim → Space amb} {coord : Space dim → Space dim}
    {base : Space dim} (hc : DifferentiableAt ℝ chart (coord base))
    (hd : DifferentiableAt ℝ coord base) :
    areaElement (chart ∘ coord) base = areaElement chart (coord base) * areaElement coord base := by
  simp only [areaElement_normDet, fderiv_comp base hc hd, ContinuousLinearMap.toLinearMap_comp]
  exact LinearMap.normDet_comp_of_finrank_eq _ _ rfl

theorem areaElement_congr {chart other : Space dim → Space amb} {base : Space dim}
    (heq : Filter.EventuallyEq (nhds base) chart other) : areaElement chart base = areaElement other base := by
  simp only [areaElement_normDet, heq.fderiv_eq]

theorem areaElement_pos {chart : Space dim → Space amb} {base : Space dim}
    (hinj : Function.Injective (fderiv ℝ chart base)) : 0 < areaElement chart base :=
  Real.sqrt_pos.2 (Cartan.Angular.metric_det_pos hinj)

theorem continuousAt_areaElement {chart : Space dim → Space amb} {base : Space dim}
    (hc : ContDiffAt ℝ ∞ chart base) : ContinuousAt (areaElement chart) base := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ chart) base := hc.fderiv_right (by simp)
  have hfirst (idx : Fin dim) : ContDiffAt ℝ 1 (fun val => first chart val idx) base :=
    hd.clm_apply contDiffAt_const
  exact (Cartan.Angular.contDiffAt_coordinateDet (field := metric chart)
    (fun row col => (hfirst row).inner ℝ (hfirst col))).continuousAt.sqrt

end Cartan.RoundAreaTransport
