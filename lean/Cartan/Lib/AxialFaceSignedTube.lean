import Cartan.Lib.AxialFocalWeightedEuler
import Cartan.Lib.FoldedAxialRadiusDerivatives
import Cartan.Lib.FoldedFocalMeridianCoordinates

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.AxialFaceSignedTube

open Folded SharpContinuation FoldedCenterPreparation FoldedSignedParallelCoordinates FoldedAxialRadiusDerivatives
open FoldedPhysicalParallelCoordinates FoldedSignedAxialSlice FoldedAngularReflectionLaw FoldedTraceMotion
open AxialFocalWeightedEuler

abbrev Input := Plane × ℝ

def toParameters (arg : Input) : Parameter := (compactAxis arg.1.1,wall - arg.1.2,arg.2)

def chart (data : MovingData) (rows : BandRows) (param : ℝ) : Input → Vec 4 :=
  packedChart data rows param ∘ toParameters

theorem parameters_smooth : ContDiff ℝ ∞ toParameters := by
  have positive : ∀ point : Input, 0 < 1 + point.1.1 ^ 2 := fun _ => by positivity
  unfold toParameters compactAxis
  fun_prop (disch := first | exact fun point => (Real.sqrt_pos.mpr (positive point)).ne' | exact fun point => (positive point).ne' | positivity)

theorem signed_read_radius (radius : ℝ) : compactAxis radius / √(1 - compactAxis radius ^ 2) = radius := by
  have hp : 0 < 1 + radius ^ 2 := by positivity
  have eq : 1 - compactAxis radius ^ 2 = 1 / (1 + radius ^ 2) := by rw [compactAxis_sq]; field_simp [hp.ne']; ring
  rw [eq, Real.sqrt_div zero_le_one, Real.sqrt_one, compactAxis]
  field_simp [(Real.sqrt_pos.mpr hp).ne']

theorem parameters_rank (point : Input) : Injective (fderiv ℝ toParameters point) := by
  let read := fun pos : Parameter => ((pos.1 / √(1-pos.1^2),wall-pos.2.1),pos.2.2)
  have identity : read ∘ toParameters = id := by funext arg; simp [read,toParameters,signed_read_radius]
  have den : 0 < 1 - (toParameters point).1 ^ 2 := sub_pos.mpr (compactAxis_lt _)
  have inv : DifferentiableAt ℝ read (toParameters point) := by
    dsimp only [read]; fun_prop (disch := first | exact den.ne' | exact (Real.sqrt_pos.mpr den).ne')
  have eqn := fderiv_comp point inv (parameters_smooth.differentiable (by simp) point)
  rw [identity, fderiv_id] at eqn
  exact (show Injective ((fderiv ℝ read (toParameters point)) ∘ fderiv ℝ toParameters point) by
    change Injective ((fderiv ℝ read (toParameters point)).comp (fderiv ℝ toParameters point))
    rw [← eqn]; exact injective_id).of_comp

theorem time_parameter {radius : ℝ} (positive : 0 < radius) : compactAxis radius = timeAxis (Real.log radius) := by
  have nonneg : 0 ≤ compactAxis radius := div_nonneg positive.le (Real.sqrt_nonneg _)
  apply (sq_eq_sq₀ nonneg (show 0 ≤ timeAxis (Real.log radius) from Real.sqrt_nonneg _)).mp
  rw [compactAxis_sq, timeAxis_sq]
  simp [FoldedSquareInverse.logSquare,FoldedSlice.targetLevel,two_mul,Real.exp_add,Real.exp_log positive,pow_two]

variable {data : MovingData} {param : ℝ} {rows : BandRows}

theorem smooth (positive : 0 < param) (tube : BufferedTube data param) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) (point : Input) (label : wall - point.1.2 ∈ labels) :
    ContDiffAt ℝ ∞ (chart data rows param) point :=
  (FoldedTestPackedPath.packed_smooth positive tube cap buffer (p := toParameters point) (compactAxis_lt _) label).comp point parameters_smooth.contDiffAt

theorem rank (positive : 0 < param) (tube : BufferedTube data param) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) (point : Input) (label : wall - point.1.2 ∈ labels)
    (small : |point.2| ≤ 1 / 2 ^ 18) : Injective (fderiv ℝ (chart data rows param) point) := by
  let pos := toParameters point
  let frame := FoldedSignedParallelCoordinates.chart (signedAngular data rows)
  have bound : pos.1 ^ 2 < 1 := compactAxis_lt _
  obtain ⟨sm,rank⟩ := FoldedCompactChartRecovery.signed_chart_regular tube rows cap buffer pos bound label small
  have packD := (FoldedPhysicalCenterFrame.pack_smooth positive (p := frame pos) bound).differentiableAt (by simp)
  have frameD : DifferentiableAt ℝ frame pos := sm.self_of_nhds.differentiableAt (by simp)
  change Injective (fderiv ℝ ((pack param ∘ frame) ∘ toParameters) point)
  rw [fderiv_comp point (packD.comp pos frameD) (parameters_smooth.differentiable (by simp) point), fderiv_comp pos packD frameD]
  exact ((FoldedPhysicalCenterFrame.pack_injective_deriv (p := frame pos) positive bound).comp rank).comp (parameters_rank point)

theorem axial_reflect (positive : 0 < param) (tube : BufferedTube data param) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) (radius distance amount : ℝ) :
    chart data rows param ((-radius,distance),amount) = Mirror.axial.linear (chart data rows param ((radius,distance),amount)) := by
  have eqn := chart_image positive tube rows cap buffer .axial (p := toParameters ((radius,distance),amount)) (compactAxis_lt radius)
  simpa [chart,toParameters,compactAxis,action,axisImage,Mirror.swapAxis,Mirror.label,Mirror.sign,neg_div] using eqn

theorem focal_reflect (positive : 0 < param) (tube : BufferedTube data param) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) (radius distance amount : ℝ) :
    chart data rows param ((radius,-distance),amount) = Mirror.wall.linear (chart data rows param ((radius,distance),amount)) := by
  have eqn := chart_image positive tube rows cap buffer .wall (p := toParameters ((radius,distance),amount)) (compactAxis_lt radius)
  have labelEq : 2 * (Real.pi / 6) - (wall - distance) = wall - -distance := by unfold wall; ring
  simpa only [chart,toParameters,comp_apply,action,axisImage,Mirror.swapAxis,Mirror.label,Mirror.labelOrigin,Mirror.sign,
    Bool.false_eq_true, ↓reduceIte,one_mul,labelEq] using eqn

theorem log_chart {radius : ℝ} (positive : 0 < radius) (distance amount : ℝ) :
    chart data rows param ((radius,distance),amount) = FoldedFocalMeridianCoordinates.tubeMap data rows param
      ((Real.log radius,wall-distance),amount) := by
  simp only [chart,toParameters,FoldedFocalMeridianCoordinates.tubeMap,FoldedFocalMeridianCoordinates.logInput,
    comp_apply,time_parameter positive]

end Cartan.AxialFaceSignedTube
