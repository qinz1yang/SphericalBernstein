import Cartan.Lib.FoldedHessianMeridianUniform
import Cartan.Lib.FoldedSourceDensityCollars
import Cartan.Lib.FoldedSquareCapFibers

namespace Cartan.FoldedFrozenCapSource

open Set Folded FoldedCenterPreparation FoldedSquareTube FoldedRadialRowCollars
open SquarePerturbedCapLevels SquareRadialSelector FoldedHessianMeridianUniform

theorem exterior_radius {moving : MovingData} {param : ℝ} (tube : BufferedTube moving param)
    (desc : RadialDescent (roundSection moving (fittedRows moving param))) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ time : ℝ, radius < |time| →
      FoldedSlice.targetLevel time ∉ middleLevels moving param := by
  have continuous : ContinuousOn logTime (middleLevels moving param) := by
    intro square member
    obtain ⟨positive, below⟩ := levels_interior desc member
    apply ContinuousAt.continuousWithinAt
    unfold logTime
    fun_prop (disch := first | positivity | linarith | exact div_ne_zero positive.ne' (sub_ne_zero.mpr below.ne'))
  obtain ⟨radius, positive, bound⟩ :=
    ((compact_levels tube).image_of_continuousOn continuous).isBounded.exists_pos_norm_le
  refine ⟨radius, positive, ?_⟩
  intro time outside member
  exact outside.not_ge (bound time ⟨_, member, logTime_target time⟩)

theorem density_at_feet {moving : MovingData} {param : ℝ} {rows : BandRows}
    (caps : SmoothCapRows (fittedRows moving param) rows)
    (desc : RadialDescent (roundSection moving (fittedRows moving param)))
    (actual : RadialDescent (roundSection moving rows)) (dim : ℕ) (time label : ℝ)
    (outside : FoldedSlice.targetLevel time ∉ middleLevels moving param) :
    let first := roundSection moving rows
    let fitted := roundSection moving (fittedRows moving param)
    FoldedBindingSourceLoad.density dim first (sectionBeta first time label) label =
      FoldedBindingSourceLoad.density dim fitted (sectionBeta fitted time label) label := by
  intro first fitted
  let square := FoldedSlice.targetLevel time
  let radial := root fitted square label
  have valid := Ioo_subset_Icc_self (FoldedSlice.targetLevel_mem time)
  obtain ⟨bounds, levelEq⟩ := root_spec desc valid label
  change radial ∈ Icc (0 : ℝ) 1 at bounds
  change level fitted radial label = square at levelEq
  have cap : InCap radial := by
    by_contra away
    exact outside ⟨(radial, regularLabel label), middle_of_not_cap bounds (regularLabel_mem _) away,
      (level_regularLabel moving _ radial label).trans levelEq⟩
  have position : first (beta radial) label = fitted (beta radial) label :=
    FoldedSquareCapFibers.cap_section_eq caps bounds cap label
  have value : level first radial label = square := by
    change (first (beta radial) label 2) ^ 2 = square
    rw [position]
    exact levelEq
  have foot : radial = root first square label := eq_root actual valid bounds value
  change FoldedBindingSourceLoad.density dim first (beta (root first square label)) label =
    FoldedBindingSourceLoad.density dim fitted (beta radial) label
  rw [← foot]
  apply FoldedSourceDensityCollars.cap_density (site := (beta radial, label)) caps _ dim
  simpa only [sin_beta_sq bounds] using cap

end Cartan.FoldedFrozenCapSource
