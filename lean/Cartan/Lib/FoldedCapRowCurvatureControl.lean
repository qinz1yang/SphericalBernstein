import Cartan.Lib.FoldedHessianPreparedCoefficients
import Cartan.Proof.cartan_folded_smoothed_slice_buffer

noncomputable section

namespace Cartan.FoldedCapRowCurvatureControl

open Set Folded FoldedCenterPreparation FoldedSquareTube

attribute [local irreducible] Folded.roundSection Folded.fittedRows

theorem enlarge {original rows : BandRows} {small large : ℝ}
    (close : SixJetClose original rows small) (bound : small ≤ large) : SixJetClose original rows large :=
  fun band order degree value inside => (close band order degree value inside).trans_le bound

set_option maxHeartbeats 1000000 in
theorem fitted_section_buffer {data : MovingData} {param : ℝ} (tube : BufferedTube data param) :
    SectionBuffer (roundSection data (fittedRows data param)) := by
  have descent := (Proof.folded_square_radial_stability data param tube).1
  have chart := Proof.folded_square_reference_chart data param tube descent
  obtain ⟨chord,hch,chords⟩ := Proof.folded_square_parallel_chord data param tube chart
  obtain ⟨gap,hg,gaps⟩ := Proof.folded_square_parallel_gaps data param tube chart
  obtain ⟨tol,positive,transfer⟩ := Proof.folded_square_buffer_transfer (fittedPoints data param)
    chord gap hch hg chords gaps
  apply transfer _ descent
  constructor
  · intro square inside pair member
    simpa only [fittedPoints,sub_self,norm_zero] using positive.le
  · intro square inside first left second right
    simp only [fittedPoints,sub_self,dist_self]
    exact mul_nonneg positive.le dist_nonneg
  · intro square inside pair member
    have diff := SquareStripUniformEstimate.fitted_differentiable (square := square) chart inside pair member
    change DifferentiableAt ℝ ((strip (fittedPoints data param) square) ∘ (fun label : ℝ => (label,pair.2))) pair.1
    exact diff.comp (g := strip (fittedPoints data param) square) (f := fun label : ℝ => (label,pair.2))
      pair.1 (differentiableAt_id.prodMk (differentiableAt_const _))
  · intros
    rfl

theorem curvature_cutoff {data : MovingData} {param tol : ℝ} (hp : 0 ≤ param)
    (tube : BufferedTube data param) (cylinder : CylinderBounds data param) (positive : 0 < tol) :
    ∃ cutoff : ℝ, 0 < cutoff ∧ ∀ rows, SmoothCapRows (fittedRows data param) rows →
      SixJetClose (fittedRows data param) rows cutoff → ∀ time label, label ∈ Ioo (0 : ℝ) (Real.pi / 6) →
        ‖(measureSlice (sectionSlice (roundSection data rows)) param time label).curv -
          (measureSlice (angularSlice data param) param time label).curv‖ ≤ tol := by
  let eps := min (tol / 15) (1 / 2000000)
  have he : 0 < eps := lt_min (by positivity) (by norm_num)
  have scale : 15 * eps ≤ tol := by linarith only [show eps ≤ tol / 15 from min_le_left ..]
  obtain ⟨cutM,hm,meridian⟩ := FoldedHessianMeridianUniform.rows_good hp tube he
  obtain ⟨cutG,hg,geometry⟩ := FoldedHessianPreparedCoefficients.rows_gaps tube he
  refine ⟨min cutM cutG,lt_min hm hg,?_⟩
  intro rows caps close time label interior
  have hl : label ∈ labels := ⟨by linarith [interior.1, Real.pi_pos], interior.2.le⟩
  have good := meridian rows caps (enlarge close (min_le_left ..)) (time,label) hl
  have gaps := geometry rows caps (enlarge close (min_le_right ..)) time label hl
  have sheet := (tube.regular time label 0 interior (by norm_num)).1
  have bounds := cylinder.slice time label interior
  have cosine : 0 < Real.cos (3 * label) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [interior.1, Real.pi_pos], by linarith [interior.2]⟩
  have coeff := FoldedHessianPreparedCoefficients.coefficients_at (min_le_right ..) he.le good gaps
    sheet.1 cosine sheet.2.2.1 bounds.1.le bounds.2.1.le bounds.2.2.1.le
  exact (pi_norm_le_iff_of_nonneg positive.le).2 (fun index => (coeff.2.2.1 index).trans scale)

end Cartan.FoldedCapRowCurvatureControl
