import Cartan.Proof.cartan_binding_polar_curvature_extension.Frame
import Cartan.Proof.cartan_binding_polar_curvature_extension.Wall

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Cartan.Proof.BindingPolarCurvature

open FoldedBindingCollar

variable {param : ℝ} {sectionMap : Field (Vec 4)} (frame : PolarFrame param sectionMap)

abbrev wallGap (field : ℝ × ℝ → Vec 3) (pair : ℝ × ℝ) := sliceGap (field pair) 2

theorem divided_point_nonzero {label : ℝ} (hz : label ∈ Icc 0 wall) :
    dividedGap (wallGap frame.point) (0, label) ≠ 0 := by
  have base : (0 : ℝ) ∈ Icc 0 frame.width := ⟨le_rfl, frame.positive.le⟩
  have trig (angle : ℝ) (ha : angle ∈ Icc 0 wall) :
      wallGap frame.point (0, angle) = 2 * Real.sin (wall - angle) := by
    unfold wallGap
    rw [(frame.limit_frame angle ha).1]
    exact FoldedOrbitGapForms.source_two angle
  by_cases atWall : label = wall
  · subst label
    rw [dividedGap_wall]
    have dtrig : HasDerivAt (fun angle : ℝ => 2 * Real.sin (wall - angle)) (-2) wall := by
      simpa using ((((hasDerivAt_id wall).const_sub wall).sin).const_mul 2)
    rw [labelJet_of_eqOn hz ((gap_smooth frame.point_smooth 2 0 base wall hz).differentiableAt
      (by simp)) trig dtrig]
    norm_num
  · have positive := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (lt_of_le_of_ne hz.2 atWall))
      (show wall - label < Real.pi by unfold wall; linarith [hz.1, Real.pi_pos])
    have factored := dividedGap_factor (gap_smooth frame.point_smooth 2) base hz (frame.wall 0 base).1
    intro zero
    change dividedGap (fun pair => sliceGap (frame.point pair) 2) (0, label) = 0 at zero
    rw [zero, mul_zero] at factored
    have eqn := trig label hz
    change sliceGap (frame.point (0, label)) 2 = _ at eqn
    linarith

def RegularDenominators (point : ℝ × ℝ → Vec 3) (pair : ℝ × ℝ) : Prop :=
  labelJet point pair ≠ 0 ∧ sliceGap (point pair) 0 ≠ 0 ∧ sliceGap (point pair) 1 ≠ 0 ∧
    dividedGap (wallGap point) pair ≠ 0

theorem exists_regular_strip : ∃ width > 0, width ≤ frame.width ∧ ∀ radial ∈ Icc 0 width,
    ∀ label ∈ Icc 0 wall, RegularDenominators frame.point (radial, label) := by
  apply shrink_strip frame.positive
  intro label hz
  have base : (0 : ℝ) ∈ Icc 0 frame.width := ⟨le_rfl, frame.positive.le⟩
  have first := first_gaps_positive frame hz
  exact ((labelJet_smooth frame.point_smooth 0 base label hz).continuousAt.eventually_ne
    (tangent_nonzero frame hz)).and
    (((gap_smooth frame.point_smooth 0 0 base label hz).continuousAt.eventually_ne first.1.ne').and
    (((gap_smooth frame.point_smooth 1 0 base label hz).continuousAt.eventually_ne first.2.ne').and
    ((dividedGap_smooth (gap_smooth frame.point_smooth 2) 0 base label hz).continuousAt.eventually_ne
      (divided_point_nonzero frame hz))))

end Cartan.Proof.BindingPolarCurvature
