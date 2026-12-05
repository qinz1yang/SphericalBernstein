import Cartan.Lib.FoldedBindingCollar

noncomputable section

open Filter Topology

namespace Cartan.Proof.BindingTransition

theorem coordinateProduct (profile : ℝ → ℝ) (field : Coords 6 → ℝ) (coord : Coords 6)
    (profileDiff : DifferentiableAt ℝ profile (coord 0)) (fieldDiff : DifferentiableAt ℝ field coord)
    (index : Fin 6) :
    coordinateDeriv (fun point => profile (point 0) * field point) coord index =
      (if index = 0 then deriv profile (coord 0) else 0) * field coord +
      profile (coord 0) * coordinateDeriv field coord index := by
  have cutoffLine : HasDerivAt (fun arg => profile (Function.update coord index arg 0))
      (if index = 0 then deriv profile (coord 0) else 0) (coord index) := by
    by_cases same : index = 0
    · subst index
      simpa using profileDiff.hasDerivAt
    · simpa [Function.update_of_ne (Ne.symm same), same] using
        (hasDerivAt_const (coord index) (profile (coord 0)))
  have fieldAt : DifferentiableAt ℝ field (Function.update coord index (coord index)) := by
    simpa using fieldDiff
  have fieldLine := fieldAt.comp (coord index) (hasDerivAt_update coord index (coord index)).differentiableAt
  simpa [coordinateDeriv, Function.comp_def, Pi.mul_def] using (cutoffLine.mul fieldLine.hasDerivAt).deriv

theorem coordinateZeroOfGerm (field : Coords 6 → ℝ) (coord : Coords 6)
    (germ : field =ᶠ[𝓝 coord] fun _ => 0) : coordinateDeriv field coord = 0 := by
  funext index
  have lineLimit : Tendsto (Function.update coord index) (𝓝 (coord index)) (𝓝 coord) := by
    simpa using (hasDerivAt_update coord index (coord index)).continuousAt.tendsto
  exact (germ.comp_tendsto lineLimit).deriv_eq.trans (deriv_const _ _)

theorem selectScale {metricWidth jetWidth tolerance : ℝ} (metricPos : 0 < metricWidth)
    (jetPos : 0 < jetWidth) (tolPos : 0 < tolerance) (bound factor metric : ℝ) :
    ∃ scale > (0 : ℝ), 2 * scale < metricWidth ∧ 2 * scale < jetWidth ∧
      bound * (2 * scale) < tolerance ∧
      metric * (3 * (factor * (bound * (2 * scale))) ^ 2) < tolerance ^ 2 := by
  have widthCont : Continuous (fun scale : ℝ => 2 * scale) := by fun_prop
  have valueCont : Continuous (fun scale : ℝ => bound * (2 * scale)) := by fun_prop
  have quadCont : Continuous (fun scale : ℝ => metric * (3 * (factor * (bound * (2 * scale))) ^ 2)) := by fun_prop
  have smallMetric := widthCont.continuousAt.eventually_lt (g := fun _ => metricWidth) continuousAt_const
    (x₀ := (0 : ℝ)) (by simpa using metricPos)
  have smallJet := widthCont.continuousAt.eventually_lt (g := fun _ => jetWidth) continuousAt_const
    (x₀ := (0 : ℝ)) (by simpa using jetPos)
  have smallValue := valueCont.continuousAt.eventually_lt (g := fun _ => tolerance) continuousAt_const
    (x₀ := (0 : ℝ)) (by simpa using tolPos)
  have smallQuad := quadCont.continuousAt.eventually_lt (g := fun _ => tolerance ^ 2) continuousAt_const
    (x₀ := (0 : ℝ)) (by simpa using sq_pos_of_pos tolPos)
  have bounds := smallMetric.and (smallJet.and (smallValue.and smallQuad))
  have positive : ∀ᶠ scale : ℝ in 𝓝[>] 0, 0 < scale := self_mem_nhdsWithin
  exact (positive.and (bounds.filter_mono nhdsWithin_le_nhds)).exists

end Cartan.Proof.BindingTransition
