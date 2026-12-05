import Cartan.Lib.PhysicalChamberOrbitSigns
import Cartan.Lib.PhysicalChamberJets

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace Cartan.PhysicalChamberCoefficientContinuity

open PhysicalSectionRealization PhysicalChamberForms PhysicalChamberJets PhysicalChamberOrbitSigns

theorem normal_continuousOn {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal) :
    ContinuousOn (Function.uncurry (compactNormal (physicalPoint center))) chamber := by
  obtain ⟨parametrize, _, _, realizes, smooth, _⟩ := tube.parametrization
  have cont := (readSection_smooth dim).continuous.comp (smooth.continuous.comp (sourceFoot_smooth dim).continuous)
  apply cont.continuousOn.congr
  intro pair member
  have foot := realizes pair.1 (mem_box member).1 pair.2 (mem_box member).2 1 (sectionAxis dim)
    (sectionAxis_unit dim) (sourceFoot dim pair) rfl
  change compactNormal (physicalPoint center) pair.1 pair.2 = readSection dim (normal (parametrize (sourceFoot dim pair)).val)
  rw [foot, action_identity, tube.sectionNormal _ _ member _ (sectionAxis_unit dim), meridian_eq_section, read_sectionPoint]

private theorem axis_contDiffAt {points : Field (Vec 4)} {pair : ℝ × ℝ} {order : ℕ∞ω}
    (smooth : ContDiffAt ℝ (order + 1) (Function.uncurry points) pair) (index : Fin 2) :
    ContDiffAt ℝ order (Function.uncurry (derivAxis index points)) pair := by
  apply (smooth.fderiv_right_succ.clm_apply contDiffAt_const).congr_of_eventuallyEq
  exact axis_germ smooth (by simp) index

theorem regular_at {dim : ℕ} {points : Field (Vec 4)} {pair : ℝ × ℝ}
    (smooth : ContDiffAt ℝ 4 (Function.uncurry points) pair)
    (nor : ContinuousAt (Function.uncurry (compactNormal points)) pair)
    (det : (physicalGeometry dim points pair.1 pair.2).metric.det ≠ 0)
    (axial : points pair.1 pair.2 2 ≠ 0) (gaps : ∀ index, gap (points pair.1 pair.2).ofLp index ≠ 0) :
    ContinuousAt (fun arg : ℝ × ℝ => (physicalGeometry dim points arg.1 arg.2).density) pair ∧
    ContinuousAt (fun arg : ℝ × ℝ => (physicalGeometry dim points arg.1 arg.2).metric⁻¹) pair ∧
    ContinuousAt (fun arg : ℝ × ℝ => (physicalGeometry dim points arg.1 arg.2).potential) pair := by
  let geom (arg : ℝ × ℝ) := physicalGeometry dim points arg.1 arg.2
  have vel (index : Fin 2) : ContDiffAt ℝ 2 (Function.uncurry (derivAxis index points)) pair :=
    axis_contDiffAt (smooth.of_le (by norm_num)) index
  have acc (first second : Fin 2) : ContinuousAt (Function.uncurry (derivAxis first (derivAxis second points))) pair :=
    (axis_contDiffAt (order := 1) (vel second) first).continuousAt
  have metric : ContinuousAt (fun arg => (geom arg).metric) pair := continuousAt_pi.mpr fun first =>
    continuousAt_pi.mpr fun second => (vel first).continuousAt.inner (vel second).continuousAt
  have form : ContinuousAt (fun arg => (geom arg).secondForm) pair := continuousAt_pi.mpr fun first =>
    continuousAt_pi.mpr fun second => (acc first second).inner nor
  have inverse : ContinuousAt (fun arg => (geom arg).metric⁻¹) pair :=
    (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ det)).comp metric
  have gapPt (index : Fin 3) := (gap_continuous index).continuousAt.comp smooth.continuousAt
  have gapNor (index : Fin 3) := (gap_continuous index).continuousAt.comp nor
  have axisEval := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).continuous
  have axisPt := axisEval.continuousAt.comp smooth.continuousAt
  have axisNor := axisEval.continuousAt.comp nor
  have gapShape (index : Fin 3) : ContinuousAt (fun arg => (geom arg).gapCurv index) pair :=
    ((gapNor index).div (gapPt index) (gaps index)).neg
  have axisShape : ContinuousAt (fun arg => (geom arg).axialCurv) pair := axisNor.neg.div axisPt axial
  have gapProd : ContinuousAt (fun arg : ℝ × ℝ => ∏ index : Fin 3, gap (points arg.1 arg.2).ofLp index) pair := by
    simp only [Fin.prod_univ_three]
    exact ((gapPt 0).mul (gapPt 1)).mul (gapPt 2)
  have sumSq : ContinuousAt (fun arg => ∑ index : Fin 3, (geom arg).gapCurv index ^ 2) pair := by
    simp only [Fin.sum_univ_three]
    exact (((gapShape 0).pow 2).add ((gapShape 1).pow 2)).add ((gapShape 2).pow 2)
  have square := (inverse.mul form).mul (inverse.mul form)
  refine ⟨?_, inverse, ?_⟩
  · exact (((continuous_id.matrix_det.continuousAt.comp metric).sqrt.mul gapProd).mul (axisPt.pow (dim - 1)))
  · exact ((continuousAt_const.add (continuous_id.matrix_trace.continuousAt.comp square)).add sumSq).add
      (continuousAt_const.mul (axisShape.pow 2))

end Cartan.PhysicalChamberCoefficientContinuity
