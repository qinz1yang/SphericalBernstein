import Cartan.Lib.FoldedFocalMeridianCoordinates
import Cartan.Lib.FoldedAxialRadiusDerivatives
import Cartan.Lib.AxialFocalWeightedEuler

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.AxialFocalSignedTubeChart

open Folded SharpContinuation FoldedCenterPreparation FoldedAngularReflectionLaw FoldedTraceMotion
open FoldedAxialRadiusDerivatives FoldedSignedAxialSlice FoldedSignedParallelCoordinates
open FoldedPhysicalParallelCoordinates AxialFocalWeightedEuler

abbrev Input := Plane × ℝ

def signedInput (point : Input) : Parameter := (compactAxis point.1.1, wall - point.1.2, point.2)

def tubeChart (data : MovingData) (rows : BandRows) (param : ℝ) : Input → Vec 4 :=
  packedChart data rows param ∘ signedInput

theorem input_smooth : ContDiff ℝ ∞ signedInput := by
  unfold signedInput compactAxis
  fun_prop (disch := intro point; positivity)

private theorem radius_recovery (radius : ℝ) : compactAxis radius / √(1 - compactAxis radius ^ 2) = radius := by
  have positive : 0 < 1 + radius ^ 2 := by positivity
  have sub : 1 - radius ^ 2 / (1 + radius ^ 2) = 1 / (1 + radius ^ 2) := by
    field_simp; ring
  rw [compactAxis_sq, sub, Real.sqrt_div zero_le_one, Real.sqrt_one, compactAxis]
  field_simp [(Real.sqrt_pos.mpr positive).ne']

theorem input_rank (point : Input) : Injective (fderiv ℝ signedInput point) := by
  let read := fun arg : Parameter => ((arg.1 / √(1 - arg.1 ^ 2), wall - arg.2.1), arg.2.2)
  have left : read ∘ signedInput = id := by funext arg; simp [read, signedInput, radius_recovery]
  have positive : 0 < 1 - (signedInput point).1 ^ 2 := sub_pos.mpr (compactAxis_lt _)
  have readD : DifferentiableAt ℝ read (signedInput point) := by
    have nz := positive.ne'
    have root := (Real.sqrt_pos.mpr positive).ne'
    unfold read; fun_prop (disch := assumption)
  have eqn := fderiv_comp point readD (input_smooth.differentiable (by simp) point)
  rw [left, fderiv_id] at eqn
  exact (show Injective ((fderiv ℝ read (signedInput point)) ∘ fderiv ℝ signedInput point) by
    change Injective ((fderiv ℝ read (signedInput point)).comp (fderiv ℝ signedInput point))
    rw [← eqn]; exact injective_id).of_comp

private theorem compactAxis_log {radius : ℝ} (positive : 0 < radius) : compactAxis radius = timeAxis (Real.log radius) := by
  apply (sq_eq_sq₀ (div_nonneg positive.le (Real.sqrt_nonneg _)) (FoldedTestPackedPath.axis_inside _).1.le).mp
  change compactAxis radius ^ 2 = _
  rw [compactAxis_sq, timeAxis_sq, FoldedSquareInverse.logSquare, FoldedSlice.targetLevel,
    two_mul, Real.exp_add, Real.exp_log positive, pow_two]

theorem positive_sample (data : MovingData) (rows : BandRows) (param : ℝ) (height : Field ℝ)
    {point : Plane} (positive : 0 < point.1) :
    tubeChart data rows param (point, height (Real.log point.1) (wall - point.2)) =
      FoldedTestPackedPath.meridian data rows param height (Real.log point.1, wall - point.2) := by
  simp only [tubeChart, comp_apply, signedInput, compactAxis_log positive, FoldedTestPackedPath.meridian,
    FoldedTestPackedPath.input, uncurry]

variable {data : MovingData} {param : ℝ} {rows : BandRows}

theorem chart_smooth (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (point : Input) (valid : wall - point.1.2 ∈ labels) : ContDiffAt ℝ ∞ (tubeChart data rows param) point :=
  (FoldedTestPackedPath.packed_smooth positive tube cap buffer (p := signedInput point) (compactAxis_lt _) valid).comp
    point input_smooth.contDiffAt

theorem chart_rank (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (point : Input) (valid : wall - point.1.2 ∈ labels) (small : |point.2| ≤ 1 / 2 ^ 18) :
    Injective (fderiv ℝ (tubeChart data rows param) point) := by
  let source := signedInput point
  let frame := chart (signedAngular data rows)
  have bound : source.1 ^ 2 < 1 := compactAxis_lt _
  obtain ⟨smooth, rank⟩ := FoldedCompactChartRecovery.signed_chart_regular tube rows cap buffer source bound valid small
  have packD := (FoldedPhysicalCenterFrame.pack_smooth positive (p := frame source) bound).differentiableAt (by simp)
  have frameD : DifferentiableAt ℝ frame source := smooth.self_of_nhds.differentiableAt (by simp)
  change Injective (fderiv ℝ ((pack param ∘ frame) ∘ signedInput) point)
  rw [fderiv_comp point (packD.comp source frameD) (input_smooth.differentiable (by simp) point),
    fderiv_comp source packD frameD]
  exact ((FoldedPhysicalCenterFrame.pack_injective_deriv (p := frame source) positive bound).comp rank).comp (input_rank point)

theorem reflect_radius (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (radius offset amount : ℝ) : tubeChart data rows param ((-radius, offset), amount) =
      Mirror.axial.linear (tubeChart data rows param ((radius, offset), amount)) := by
  have neg : compactAxis (-radius) = -compactAxis radius := by simp [compactAxis, neg_div]
  have eqn := chart_image positive tube rows cap buffer .axial (p := signedInput ((radius,offset),amount)) (compactAxis_lt _)
  simpa only [tubeChart, comp_apply, signedInput, neg, action, axisImage, Mirror.swapAxis,
    ite_true, Mirror.label, Mirror.sign, one_mul] using eqn

theorem reflect_offset (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (radius offset amount : ℝ) : tubeChart data rows param ((radius, -offset), amount) =
      Mirror.wall.linear (tubeChart data rows param ((radius, offset), amount)) := by
  have eqn := chart_image positive tube rows cap buffer .wall (p := signedInput ((radius,offset),amount)) (compactAxis_lt _)
  have angle : 2 * (Real.pi / 6) - (wall - offset) = wall - -offset := by unfold wall; ring
  simpa only [tubeChart, comp_apply, signedInput, action, axisImage, Mirror.swapAxis, Bool.false_eq_true,
    ite_false, Mirror.label, Mirror.labelOrigin, Mirror.sign, one_mul, angle] using eqn

theorem transfer (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (property : Vec 4 → Prop) (axial : ∀ vec, property vec → property (Mirror.axial.linear vec))
    (focal : ∀ vec, property vec → property (Mirror.wall.linear vec)) (point : Plane) (amount : ℝ)
    (folded : property (tubeChart data rows param ((|point.1|, |point.2|),amount))) :
    property (tubeChart data rows param (point,amount)) := by
  obtain ⟨radius, offset⟩ := point
  change property (tubeChart data rows param ((|radius|, |offset|),amount)) at folded
  have half : property (tubeChart data rows param ((|radius|, offset),amount)) := by
    rcases le_total 0 offset with sign | sign
    · simpa only [abs_of_nonneg sign] using folded
    · have eqn := reflect_offset positive tube cap buffer |radius| (-offset) amount
      rw [neg_neg] at eqn
      rw [eqn]
      exact focal _ (abs_of_nonpos sign ▸ folded)
  rcases le_total 0 radius with sign | sign
  · simpa only [abs_of_nonneg sign] using half
  · have eqn := reflect_radius positive tube cap buffer (-radius) offset amount
    rw [neg_neg] at eqn
    rw [eqn]
    exact axial _ (abs_of_nonpos sign ▸ half)

end Cartan.AxialFocalSignedTubeChart
